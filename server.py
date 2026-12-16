import os, secrets, hashlib, hmac, re, time, threading, base64, binascii
from datetime import datetime
from zoneinfo import ZoneInfo
from pathlib import Path
from flask import Flask, request, jsonify, send_from_directory, make_response, Response
import psycopg
from psycopg.types.json import Jsonb
from io import BytesIO
from PIL import Image, ImageOps, UnidentifiedImageError
from pillow_heif import register_heif_opener
register_heif_opener()
Image.MAX_IMAGE_PIXELS=40000000

app=Flask(__name__, static_folder=None)
app.config['MAX_CONTENT_LENGTH']=16000
BASE=Path(__file__).resolve().parent
# Use a separate secret rather than a manually edited URL.
SUPABASE_PASSWORD=os.environ.get('SUPABASE_DB_PASSWORD','')
if SUPABASE_PASSWORD:
    DB=psycopg.conninfo.make_conninfo(
        host='aws-0-ap-south-1.pooler.supabase.com', port=5432,
        dbname='postgres', user='postgres.hytvnzymsuasbqaiczsc',
        password=SUPABASE_PASSWORD, sslmode='require', connect_timeout=10)
else:
    DB=os.environ['DATABASE_URL']
ADMIN=os.environ['ADMIN_PASSWORD']
if len(ADMIN)<12: raise RuntimeError('Set a strong ADMIN_PASSWORD')
TZ=ZoneInfo('Asia/Seoul')
def stamp(): return datetime.now(TZ).isoformat(timespec='seconds')
def uid(): return secrets.token_hex(16)
def digest(t): return hashlib.sha256(t.encode()).hexdigest()
def password_hash(p,s): return hashlib.pbkdf2_hmac('sha256',p.encode(),bytes.fromhex(s),300000).hex()
def clean(v,n=100,required=True):
    if not isinstance(v,str) or len(v.strip())>n or (required and not v.strip()): raise ValueError('입력 내용을 확인해 주세요.')
    return v.strip()
def number(v,lo,hi):
    if type(v) is not int or not lo<=v<=hi: raise ValueError('숫자 범위를 확인해 주세요.')
    return v
def initial(): return dict(users={},sessions={},items=[],requests=[],orders=[],settings={'visit':100,'loan':150})
# One-time, guarded cutover. Never silently fall back to the expiring database.
# Row 2 is a private migration marker; all application data remains in row 1.
def ensure_supabase_cutover():
    with psycopg.connect(DB) as target:
        target.execute("SET LOCAL lock_timeout = '15s'")
        row=target.execute("SELECT data, md5(data::text) FROM public.library_state WHERE id=1 FOR UPDATE").fetchone()
        if not row:
            raise RuntimeError('Supabase state not initialized; refusing to start with empty data')
        if target.execute("SELECT 1 FROM public.library_state WHERE id=2").fetchone():
            return
        # The pre-copied snapshot must not have been independently modified.
        with psycopg.connect(os.environ['DATABASE_URL'], connect_timeout=10) as source:
            source.execute("SET LOCAL lock_timeout = '15s'")
            source.execute("LOCK TABLE public.library_state IN ACCESS EXCLUSIVE MODE")
            source_row=source.execute("SELECT data, md5(data::text) FROM public.library_state WHERE id=1").fetchone()
            if not source_row:
                raise RuntimeError('Original state not found')
            if row[1] not in ('9fec68c047df47badfe057cb1e4f9775',source_row[1]):
                raise RuntimeError('Destination data changed independently; refusing to overwrite')
            target.execute("UPDATE public.library_state SET data=%s WHERE id=1",(Jsonb(source_row[0]),))
            verified=target.execute("SELECT md5(data::text) FROM public.library_state WHERE id=1").fetchone()[0]
            if verified!=source_row[1]:
                raise RuntimeError('Migration checksum mismatch')
            # Freeze the legacy copy before releasing its lock, so old workers
            # cannot acknowledge a write that would be missing from Supabase.
            source.execute("CREATE OR REPLACE FUNCTION public.library_legacy_readonly() RETURNS trigger LANGUAGE plpgsql AS 'BEGIN RAISE EXCEPTION ''Library database migrated''; END;'")
            source.execute("DROP TRIGGER IF EXISTS library_legacy_readonly ON public.library_state")
            source.execute("CREATE TRIGGER library_legacy_readonly BEFORE INSERT OR UPDATE OR DELETE ON public.library_state FOR EACH STATEMENT EXECUTE FUNCTION public.library_legacy_readonly()")
            target.execute("INSERT INTO public.library_state(id,data) VALUES (2,%s)",(Jsonb({'cutover':'render_to_supabase_v1','source_checksum':verified}),))
        # Commit destination only after the old database has been frozen.
    print('Library Supabase cutover verified', flush=True)

if SUPABASE_PASSWORD:
    try:
        ensure_supabase_cutover()
    except Exception as exc:
        # Only log the exception class and SQLSTATE, never credentials or raw error text.
        print('Supabase cutover diagnostic:', type(exc).__name__, getattr(exc, 'sqlstate', None), flush=True)
        raise RuntimeError('Supabase cutover failed; check connection and migration status') from None
else:
    # Keep the original service available until the new secret is configured.
    with psycopg.connect(DB) as c:
        if c.execute("SELECT EXISTS(SELECT 1 FROM pg_trigger WHERE tgrelid='public.library_state'::regclass AND tgname='library_legacy_readonly')").fetchone()[0]:
            raise RuntimeError('Legacy database already frozen; Supabase secret required')
        if not c.execute("SELECT 1 FROM public.library_state WHERE id=1").fetchone():
            raise RuntimeError('Legacy state missing')
    print('Legacy database active; Supabase password not configured', flush=True)
def load(c,lock=False):
    return c.execute('SELECT data FROM library_state WHERE id=1'+(' FOR UPDATE' if lock else '')).fetchone()[0]
def save(c,s): c.execute('UPDATE library_state SET data=%s WHERE id=1',(Jsonb(s),))
def fail(msg,code=400): return jsonify(error=msg),code
def session(s,role):
    t=digest(request.cookies.get(role+'_session',''))
    r=s['sessions'].get(t)
    return r['uid'] if r and r['role']==role and r['expires']>time.time() else None
def balance(s,u):
    return sum(r['points'] for r in s['requests'] if r['uid']==u and r['status']=='approved')-sum(r['points'] for r in s['orders'] if r['uid']==u)
def login_response(s,role,u):
    t=secrets.token_urlsafe(32)
    s['sessions']={k:v for k,v in s['sessions'].items() if v['expires']>time.time()}
    s['sessions'][digest(t)]={'uid':u,'role':role,'expires':int(time.time())+604800}
    r=jsonify(ok=True)
    r.set_cookie(role+'_session',t,max_age=604800,secure=True,httponly=True,samesite='Strict')
    return r
def public_user(s,u):
    v=s['users'].get(u)
    return {'login':u,'alias':v['alias']} if v else None
def enrich(s,r):
    return {**r,'login':r['uid'],'alias':s['users'].get(r['uid'],{}).get('alias','')}
RATE={}; LOCK=threading.Lock()
def rate():
    ip=request.headers.get('X-Forwarded-For',request.remote_addr or '').split(',')[-1].strip()
    t=time.time()
    with LOCK:
        if len(RATE)>5000: RATE.clear()
        old=[x for x in RATE.get(ip,[]) if x>t-600]
        if len(old)>=25: return False
        RATE[ip]=old+[t]
        return True
@app.after_request
def headers(r):
    r.headers['Cache-Control']='no-store'
    r.headers['X-Content-Type-Options']='nosniff'
    r.headers['X-Frame-Options']='DENY'
    r.headers['Referrer-Policy']='no-referrer'
    return r
@app.get('/')
@app.get('/index.html')
def student_page(): return send_from_directory(BASE,'index.html')
@app.get('/admin')
@app.get('/admin.html')
def admin_page(): return send_from_directory(BASE,'admin.html')
# PWA assets: only the public student shell is installable.
@app.get('/manifest.webmanifest')
def pwa_manifest():
    r=jsonify({
        'id':'/', 'name':'환일고 도서관 · LIBRARY UP', 'short_name':'환일고 도서관',
        'lang':'ko', 'start_url':'/', 'scope':'/', 'display':'standalone',
        'theme_color':'#123b31', 'background_color':'#f6f7f3',
        'description':'환일고 도서관 이벤트, 포인트, 인기 및 신간 도서',
        'icons':[{'src':f'/pwa-icon-{n}.png','sizes':f'{n}x{n}','type':'image/png','purpose':'any maskable'} for n in (192,512)]
    })
    r.mimetype='application/manifest+json'
    return r

@app.get('/pwa-icon-<int:size>.png')
def pwa_icon(size):
    import struct, zlib
    from flask import Response, abort
    if size not in (192,512): abort(404)
    # Original book mark, centered in the maskable safe zone.
    rows=[]
    for y in range(size):
        row=bytearray()
        for x in range(size):
            u,v=x/size,y/size
            rgb=(18,59,49)
            if .23<=u<=.77 and .31<=v<=.70:
                left=u<.5
                top=.33+.10*(u-.23)/.27 if left else .43-.10*(u-.5)/.27
                bottom=top+.26
                if top<=v<=bottom and abs(u-.5)>.012:
                    rgb=(246,247,243)
                    if .29<u<.44 or .56<u<.71:
                        if any(abs(v-top-t)<.007 for t in (.07,.12,.17)):
                            rgb=(114,158,132)
            if .475<=u<=.525 and .40<=v<=.69:
                rgb=(175,129,57)
            row.extend(rgb)
        rows.append(b'\x00'+bytes(row))
    def chunk(kind,payload):
        return struct.pack('!I',len(payload))+kind+payload+struct.pack('!I',zlib.crc32(kind+payload)&0xffffffff)
    png=b'\x89PNG\r\n\x1a\n'+chunk(b'IHDR',struct.pack('!2I5B',size,size,8,2,0,0,0))+chunk(b'IDAT',zlib.compress(b''.join(rows),9))+chunk(b'IEND',b'')
    return Response(png,mimetype='image/png')

@app.get('/sw.js')
def pwa_worker():
    from flask import Response
    return Response("""self.addEventListener('install',event=>event.waitUntil(self.skipWaiting()));
self.addEventListener('activate',event=>event.waitUntil(self.clients.claim()));
self.addEventListener('fetch',event=>{
  const u=new URL(event.request.url);
  if(event.request.mode!=='navigate'||u.origin!==self.location.origin||!['/','/index.html'].includes(u.pathname)) return;
  event.respondWith(fetch(event.request).catch(()=>new Response('<!doctype html><html lang="ko"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>환일고 도서관</title><body style="font-family:system-ui;background:#f6f7f3;color:#123b31;padding:32px"><h1>환일고 도서관</h1><p>인터넷 연결이 필요합니다. 포인트와 도서 정보를 안전하게 불러오기 위해 온라인에서 다시 접속해 주세요.</p><button onclick="location.reload()">다시 연결</button></body></html>',{headers:{'Content-Type':'text/html; charset=utf-8','Cache-Control':'no-store'}})));
});""",mimetype='application/javascript')

@app.get('/health')
def health():
    with psycopg.connect(DB) as c:
        if not c.execute('SELECT 1 FROM public.library_state WHERE id=1').fetchone(): return fail('데이터베이스 오류',503)
    return jsonify(ok=True)
@app.get('/api/student')
def student():
    with psycopg.connect(DB) as c: s=load(c)
    u=session(s,'student'); user=public_user(s,u)
    return jsonify(user=user,items=[i for i in s['items'] if i['active']],settings=s['settings'],balance=balance(s,u) if user else 0,requests=[r for r in s['requests'] if r['uid']==u] if user else [],orders=[r for r in s['orders'] if r['uid']==u] if user else [])
@app.get('/api/admin')
def admin():
    with psycopg.connect(DB) as c: s=load(c)
    if not session(s,'admin'): return fail('관리자 로그인이 필요합니다.',401)
    return jsonify(items=s['items'],settings=s['settings'],requests=[enrich(s,r) for r in s['requests']],orders=[enrich(s,r) for r in s['orders']])
@app.get('/book-cover/<item_id>/<version>')
def book_cover(item_id,version):
    if not re.fullmatch(r'[0-9a-f]{32}',item_id) or not re.fullmatch(r'[0-9a-f]{32}',version):
        return fail('사진을 찾을 수 없습니다.',404)
    with psycopg.connect(DB) as c:
        s=load(c)
        item=next((i for i in s['items'] if i['id']==item_id and i['kind'] in ('popular','new','required') and i.get('cover_version')==version),None)
        if not item or (not item['active'] and not session(s,'admin')):
            return fail('사진을 찾을 수 없습니다.',404)
        row=c.execute('SELECT image FROM public.library_book_covers WHERE item_id=%s AND version=%s',(item_id,version)).fetchone()
        if not row: return fail('사진을 찾을 수 없습니다.',404)
        return Response(bytes(row[0]),mimetype='image/jpeg')

def cover_bytes(value):
    if not isinstance(value,str) or len(value)>163840:
        raise ValueError('사진 용량이 너무 큽니다.')
    try:
        raw=base64.b64decode(value,validate=True)
    except (ValueError,binascii.Error):
        raise ValueError('사진 형식을 확인해 주세요.')
    if not 4<=len(raw)<=122880 or not raw.startswith(bytes.fromhex('ffd8ff')) or not raw.endswith(bytes.fromhex('ffd9')):
        raise ValueError('JPEG 사진만 등록할 수 있습니다.')
    return raw

def normalize_cover(file):
    try:
        with Image.open(file.stream) as im:
            if im.width*im.height>40000000:
                raise ValueError('사진 해상도가 너무 큽니다. 4천만 픽셀 이하의 사진을 선택해 주세요.')
            im.seek(0)
            # Resize before creating any full-size RGB copy.
            im.thumbnail((720,720))
            im=ImageOps.exif_transpose(im)
            rgba=im.convert('RGBA')
            rgb=Image.new('RGB',rgba.size,'white')
            rgb.paste(rgba,mask=rgba.getchannel('A'))
            for size in (720,540,360,240):
                rgb.thumbnail((size,size))
                for quality in (85,70,55,40):
                    out=BytesIO()
                    rgb.save(out,format='JPEG',quality=quality,optimize=True)
                    if out.tell()<=122880: return out.getvalue()
        raise ValueError('사진을 압축할 수 없습니다.')
    except (UnidentifiedImageError, OSError, Image.DecompressionBombError, SyntaxError):
        raise ValueError('사진 파일을 읽을 수 없습니다. 손상되었거나 지원하지 않는 형식입니다.')

@app.post('/api/<path:action>')
def change(action):
    if request.headers.get('X-Library-Request')!='1' or request.headers.get('Sec-Fetch-Site')=='cross-site': return fail('허용되지 않은 요청입니다.',403)
    upload=None
    if action=='admin/save' and request.mimetype=='multipart/form-data':
        request.max_content_length=26*1024*1024
        import json
        try:
            d=json.loads(request.form.get('data','{}'))
        except (ValueError,TypeError):
            return fail('잘못된 요청입니다.')
        upload=request.files.get('cover_file')
    else:
        if action=='admin/save': request.max_content_length=180000
        d=request.get_json(silent=True)
    if not isinstance(d,dict): return fail('잘못된 요청입니다.')
    try:
        with psycopg.connect(DB) as c:
            s=load(c,True)
            role='admin' if action.startswith('admin/') else 'student'
            u=session(s,role)
            if action in ('signup','login','admin/login'):
                if not rate(): return fail('로그인 시도가 너무 많습니다.',429)
                p=clean(d.get('password'),128)
                if role=='admin':
                    if not hmac.compare_digest(p.encode(),ADMIN.encode()): return fail('관리자 비밀번호가 다릅니다.',401)
                    u='admin'
                else:
                    u=clean(d.get('login'),30).lower()
                    if not re.fullmatch(r'[a-z0-9_-]{3,30}',u): raise ValueError('아이디는 영문·숫자 3~30자로 입력하세요.')
                    if action=='signup':
                        if len(p)<8: raise ValueError('비밀번호는 8자 이상이어야 합니다.')
                        if u in s['users']: return fail('이미 등록된 아이디입니다.',409)
                        if len(s['users'])>=500: return fail('시범 운영 가입 인원이 초과되었습니다.',409)
                        salt=secrets.token_hex(16)
                        s['users'][u]={'alias':clean(d.get('alias'),24),'salt':salt,'hash':password_hash(p,salt)}
                    else:
                        v=s['users'].get(u)
                        if not v or not hmac.compare_digest(password_hash(p,v['salt']),v['hash']): return fail('아이디 또는 비밀번호가 다릅니다.',401)
                r=login_response(s,role,u)
                save(c,s)
                return r
            if not u: return fail('로그인이 필요합니다.',401)
            if action in ('logout','admin/logout'):
                s['sessions'].pop(digest(request.cookies.get(role+'_session','')),None)
                save(c,s); r=jsonify(ok=True); r.delete_cookie(role+'_session',secure=True,httponly=True,samesite='Strict'); return r
            if action=='request':
                k=d.get('kind'); item=''; note=clean(d.get('note',''),500,k=='loan')
                if k in ('visit','loan'): title='도서관 출석' if k=='visit' else '도서 대출'; points=s['settings'][k]
                elif k=='event':
                    item=clean(d.get('item'),64)
                    it=next((i for i in s['items'] if i['id']==item and i['kind']=='event' and i['active']),None)
                    if not it: raise ValueError('신청 가능한 이벤트가 아닙니다.')
                    title,points=it['title'],it['points']
                else: raise ValueError('인증 유형이 올바르지 않습니다.')
                day=stamp()[:10]
                if any(r['uid']==u and r['kind']==k and r['item']==item and r['status']!='rejected' and (k=='event' or r['day']==day) for r in s['requests']): return fail('이미 신청했습니다.',409)
                s['requests'].insert(0,dict(id=uid(),uid=u,kind=k,item=item,title=title,note=note,points=points,day=day,created=stamp(),status='pending',response=''))
            elif action=='redeem':
                it=next((i for i in s['items'] if i['id']==d.get('id') and i['kind']=='reward' and i['active']),None)
                if not it or it['stock']==0: raise ValueError('구매할 수 없는 상품입니다.')
                if balance(s,u)<it['points']: raise ValueError('포인트가 부족합니다.')
                s['orders'].insert(0,dict(id=uid(),uid=u,item=it['id'],title=it['title'],points=it['points'],created=stamp(),status='pending'))
                if it['stock']>0: it['stock']-=1
            elif action=='admin/save':
                k=d.get('kind')
                if k not in ('event','popular','new','required','reward'): raise ValueError('항목 유형을 확인해 주세요.')
                it=dict(kind=k,title=clean(d.get('title'),100),description=clean(d.get('description',''),800,False),detail=clean(d.get('detail',''),100,False),points=number(d.get('points'),1,100000) if k in ('event','reward') else 0,stock=number(d.get('stock'),-1,100000) if k=='reward' else -1,active=int(d.get('active') is True))
                if d.get('id'):
                    old=next((i for i in s['items'] if i['id']==d['id'] and i['kind']==k),None)
                    if not old: raise ValueError('등록 항목을 찾을 수 없습니다.')
                    old.update(it)
                else:
                    old=dict(id=uid(),**it)
                    s['items'].insert(0,old)
                if k in ('popular','new','required'):
                    if upload or d.get('cover_data'):
                        raw=normalize_cover(upload) if upload else cover_bytes(d['cover_data'])
                        # Keep cover storage bounded on the free plan.
                        total=c.execute('SELECT COALESCE(SUM(octet_length(image)),0) FROM public.library_book_covers WHERE item_id<>%s',(old['id'],)).fetchone()[0]
                        if total+len(raw)>40*1024*1024: raise ValueError('표지 저장 공간이 부족합니다. 사용하지 않는 사진을 삭제해 주세요.')
                        version=uid()
                        c.execute('INSERT INTO public.library_book_covers(item_id,version,image) VALUES (%s,%s,%s) ON CONFLICT(item_id) DO UPDATE SET version=EXCLUDED.version,image=EXCLUDED.image',(old['id'],version,raw))
                        old['cover_version']=version
                    elif d.get('remove_cover') is True:
                        c.execute('DELETE FROM public.library_book_covers WHERE item_id=%s',(old['id'],))
                        old.pop('cover_version',None)
            elif action in ('admin/book/visibility','admin/book/delete'):
                book=next((i for i in s['items'] if i['id']==d.get('id') and i['kind'] in ('popular','new','required')),None)
                if not book: return fail('등록된 도서를 찾을 수 없습니다.',404)
                if action=='admin/book/delete':
                    c.execute('DELETE FROM public.library_book_covers WHERE item_id=%s',(book['id'],))
                    s['items'].remove(book)
                else:
                    if type(d.get('active')) is not bool: raise ValueError('공개 상태를 확인해 주세요.')
                    book['active']=int(d['active'])
            elif action=='admin/review':
                status=d.get('status')
                if status not in ('approved','rejected'): raise ValueError('처리 상태를 확인해 주세요.')
                r=next((r for r in s['requests'] if r['id']==d.get('id') and r['status']=='pending'),None)
                if not r: raise ValueError('이미 처리되었거나 없는 신청입니다.')
                r.update(status=status,response=clean(d.get('response',''),200,False),reviewed=stamp())
            elif action=='admin/fulfill':
                o=next((o for o in s['orders'] if o['id']==d.get('id') and o['status']=='pending'),None)
                if not o: raise ValueError('이미 처리된 구매입니다.')
                o['status']='fulfilled'
            elif action=='admin/settings':
                s['settings']={k:number(d.get(k),1,100000) for k in ('visit','loan')}
            else: return fail('페이지를 찾을 수 없습니다.',404)
            save(c,s)
            return jsonify(ok=True)
    except (ValueError,TypeError) as e: return fail(str(e) or '입력값을 확인해 주세요.')
    except Exception:
        app.logger.exception('Library operation failed')
        return fail('서버 오류가 발생했습니다.',500)
