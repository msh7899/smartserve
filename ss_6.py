# cf_2.py - Cafe/Restaurant Management System
# v3: modern UI, theme manager, multi-image upload with progress, hardened backend
# + loyalty club (باشگاه مشتریان): phone + PIN identification, discount after N delivered orders
# powered by elexify
import extra
import os
import re
import copy
import time
import json
import html
import hmac
import shlex
import secrets
import threading
import subprocess
import hashlib
import shutil
import socket
import uuid
import urllib.request
from datetime import datetime, timedelta, date
from functools import wraps
from io import BytesIO

from flask import Flask, request, jsonify, session, send_from_directory, send_file
from werkzeug.security import generate_password_hash, check_password_hash
import RPi.GPIO as GPIO

try:
    import qrcode
    QR_AVAILABLE = True
except ImportError:
    QR_AVAILABLE = False

# ===============================
# Config
# ===============================
HOTSPOT_CONNECTION_NAME = "cafe-hotspot"
WIFI_INTERFACE = "wlan0"
USB_MOUNT = "/media/usb"
UPDATE_URL = "https://raw.githubusercontent.com/msh7899/PR/refs/heads/main/msh.py"

# LED
LED_PIN = 14
GPIO.setmode(GPIO.BCM)
GPIO.setup(LED_PIN, GPIO.OUT)
GPIO.output(LED_PIN, GPIO.LOW)

# Shutdown pin
SHUTDOWN_PIN = 17
GPIO.setup(SHUTDOWN_PIN, GPIO.IN, pull_up_down=GPIO.PUD_UP)

# ریست اطلاعات ورود: ۵ بار فشردن سریع همان دکمه‌ی GPIO17 (نگه‌داشتن ۵ ثانیه همچنان خاموش‌کردن است)
RESET_PRESS_COUNT = 5                    # تعداد دفعات فشردن
RESET_PRESS_MAX_SECONDS = 1.5            # فشردنِ بلندتر از این «فشردن سریع» حساب نمی‌شود و شمارش را صفر می‌کند
RESET_PRESS_GAP_SECONDS = 2.0            # حداکثر فاصله‌ی بین دو فشردن پشت‌سرهم
RESET_DEBOUNCE_SECONDS = 0.03            # فشردن‌های کوتاه‌تر از این نویز دکمه است

# زمان خنک‌شدن بین دو درخواست گارسون (ثانیه)
CALL_COOLDOWN_SECONDS = 25

# حداکثر تعداد تصویر برای هر آیتم منو و حداکثر حجم هر تصویر/فونت
MAX_IMAGES_PER_ITEM = 10
MAX_IMAGE_BYTES = 20 * 1024 * 1024
MAX_FONT_BYTES = 5 * 1024 * 1024

# بخش «لحظه‌های مشتریان»
MAX_MOMENT_BYTES = 10 * 1024 * 1024      # حداکثر حجم هر عکس (کلاینت قبل از ارسال فشرده‌اش می‌کند)
MAX_MOMENTS = 300                        # سقف تعداد عکس؛ با رسیدن به سقف، قدیمی‌ترین‌ها خودکار پاک می‌شوند
MOMENTS_PAGE_SIZE = 12                   # تعداد عکس در هر بار بارگذاری تایم‌لاین
MOMENT_MIN_FREE_MB = 200                 # اگر فضای خالی فلش کمتر از این باشد آپلود رد می‌شود
ALLOWED_MOMENT_EXTENSIONS = {'png', 'jpg', 'jpeg', 'webp'}

# باشگاه مشتریان (تخفیف وفاداری)
LOYALTY_PIN_LEN = 4                      # طول رمز مشتری (فقط رقم)
LOYALTY_MAX_PIN_FAILS = 5                # تعداد ورود ناموفق مجاز برای هر شماره قبل از قفل موقت
LOYALTY_LOCK_SECONDS = 900               # مدت قفل موقت شماره بعد از تلاش‌های ناموفق (۱۵ دقیقه)
LOYALTY_MAX_CUSTOMERS = 20000            # سقف تعداد مشتری ثبت‌شده روی دستگاه


def factory_reset_credentials():
    """
    بازگرداندن نام کاربری/رمز مدیر (admin / admin123) و نام/رمز هات‌اسپات (CafeDevice / 12345678)
    به حالت اولیه. بقیه‌ی اطلاعات (منو، سفارش‌ها، مشتریان، تنظیمات ظاهر) دست‌نخورده می‌ماند.
    """
    try:
        d = _default_config()
        cfg = load_config()
        cfg['admin_username'] = d['admin_username']
        cfg['admin_password_hash'] = hash_password('admin123')
        cfg['wifi_ssid'] = d['wifi_ssid']
        cfg['wifi_password'] = d['wifi_password']
        ok = save_config(cfg)
        with _attempts_lock:                 # قفل ورودهای ناموفق هم پاک شود
            _attempts.clear()
        print(f"[RESET] credentials reset -> admin/admin123, hotspot {d['wifi_ssid']}/{d['wifi_password']} (saved={ok})")
        try:
            for _ in range(6):               # بازخورد: LED شش بار چشمک می‌زند
                GPIO.output(LED_PIN, GPIO.HIGH); time.sleep(0.15)
                GPIO.output(LED_PIN, GPIO.LOW); time.sleep(0.15)
            GPIO.output(LED_PIN, GPIO.HIGH if usb_connected else GPIO.LOW)
        except Exception as e:
            print(f"[RESET] led: {e}")
        create_hotspot(d['wifi_ssid'], d['wifi_password'])     # هات‌اسپات با نام و رمز اولیه دوباره بالا می‌آید
        return ok
    except Exception as e:
        print(f"[RESET] failed: {e}")
        return False


def shutdown_button_monitor(threshold_seconds=5.0, poll_interval=0.05):
    """
    دکمه‌ی GPIO17:
      • نگه‌داشتن ≥ ۵ ثانیه  → خاموش‌شدن
      • ۵ بار فشردن سریع (هر بار کمتر از ۱٫۵ ثانیه، فاصله‌ی بین فشردن‌ها حداکثر ۲ ثانیه) → ریست اطلاعات ورود
    """
    pin = SHUTDOWN_PIN
    presses = 0
    last_release = 0.0
    while True:
        try:
            if presses and time.time() - last_release > RESET_PRESS_GAP_SECONDS:
                presses = 0
            if GPIO.input(pin) == GPIO.LOW:
                t0 = time.time()
                while GPIO.input(pin) == GPIO.LOW:
                    elapsed = time.time() - t0
                    if elapsed >= threshold_seconds:
                        print(f"[SHUTDOWN] Held {elapsed:.1f}s -> shutting down")
                        try:
                            subprocess.call(['sudo', 'shutdown', '-h', 'now'])
                        except Exception as e:
                            print(f"[SHUTDOWN] failed: {e}")
                        return
                    time.sleep(poll_interval)
                held = time.time() - t0
                if held < RESET_DEBOUNCE_SECONDS:
                    continue
                if held <= RESET_PRESS_MAX_SECONDS:
                    presses += 1
                    last_release = time.time()
                    print(f"[RESET] press {presses}/{RESET_PRESS_COUNT}")
                    if presses >= RESET_PRESS_COUNT:
                        presses = 0
                        threading.Thread(target=factory_reset_credentials, daemon=True).start()
                else:
                    presses = 0
            else:
                time.sleep(poll_interval)
        except Exception as ex:
            print(f"[SHUTDOWN] error: {ex}")
            time.sleep(1.0)


# Storage paths
FLASH_DATA_DIR = "/media/usb/cafe_data"
FLASH_CONFIG_FILE = "/media/usb/cafe_data/config.json"

HOME_DIR = os.path.expanduser("~")
if not os.path.exists(HOME_DIR):
    HOME_DIR = "/home/pi" if os.path.exists("/home/pi") else "/root"

RASPBERRY_DATA_DIR = os.path.join(HOME_DIR, "cafe_data")
RASPBERRY_CONFIG_FILE = os.path.join(RASPBERRY_DATA_DIR, "config.json")
SECRET_KEY_FILE = os.path.join(RASPBERRY_DATA_DIR, "secret.key")

ALLOWED_IMAGE_EXTENSIONS = {'png', 'jpg', 'jpeg', 'gif', 'bmp', 'webp'}
ALLOWED_EXTENSIONS = ALLOWED_IMAGE_EXTENSIONS
ALLOWED_FONT_EXTENSIONS = {'woff2', 'woff', 'ttf', 'otf'}

current_mount = None
usb_connected = False
system_enabled = False
led_blinking = False
led_thread = None


def load_or_create_secret():
    """کلید session را یک‌بار می‌سازد و روی دستگاه نگه می‌دارد (به‌جای کلید ثابت داخل کد)."""
    try:
        os.makedirs(RASPBERRY_DATA_DIR, exist_ok=True)
        if os.path.exists(SECRET_KEY_FILE):
            with open(SECRET_KEY_FILE, 'r', encoding='utf-8') as f:
                key = f.read().strip()
            if len(key) >= 32:
                return key
        key = secrets.token_hex(32)
        with open(SECRET_KEY_FILE, 'w', encoding='utf-8') as f:
            f.write(key)
        try:
            os.chmod(SECRET_KEY_FILE, 0o600)
        except Exception:
            pass
        return key
    except Exception as e:
        print(f"[SECRET] {e}")
        return secrets.token_hex(32)


app = Flask(__name__)
app.secret_key = load_or_create_secret()
app.config['MAX_CONTENT_LENGTH'] = 100 * 1024 * 1024
app.config['SESSION_COOKIE_HTTPONLY'] = True
app.config['SESSION_COOKIE_SAMESITE'] = 'Lax'
app.config['PERMANENT_SESSION_LIFETIME'] = timedelta(hours=12)


# ===============================
# LED
# ===============================
def blink_led():
    global led_blinking, usb_connected
    led_blinking = True
    while led_blinking and not usb_connected:
        GPIO.output(LED_PIN, GPIO.HIGH); time.sleep(0.5)
        GPIO.output(LED_PIN, GPIO.LOW); time.sleep(0.5)
    if usb_connected:
        GPIO.output(LED_PIN, GPIO.HIGH)


def start_led_blinking():
    global led_thread, led_blinking
    if led_thread and led_thread.is_alive():
        led_blinking = False
        led_thread.join(timeout=1)
    led_blinking = True
    led_thread = threading.Thread(target=blink_led, daemon=True)
    led_thread.start()


def stop_led_blinking():
    global led_blinking
    led_blinking = False
    if usb_connected:
        GPIO.output(LED_PIN, GPIO.HIGH)


# ===============================
# Data Storage helpers (thread-safe + atomic writes)
# ===============================
data_lock = threading.RLock()


def data_path(name):
    return os.path.join(FLASH_DATA_DIR, name)


def load_json(path, default):
    try:
        if os.path.exists(path):
            with open(path, 'r', encoding='utf-8') as f:
                return json.load(f)
    except Exception as e:
        print(f"[LOAD_JSON] {path}: {e}")
    return default


def save_json(path, data):
    """نوشتن اتمیک: اول فایل موقت، بعد جایگزینی؛ تا قطع برق فایل را خراب نکند."""
    try:
        with data_lock:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            tmp = path + '.tmp'
            with open(tmp, 'w', encoding='utf-8') as f:
                json.dump(data, f, ensure_ascii=False, indent=2)
                f.flush()
                try:
                    os.fsync(f.fileno())
                except Exception:
                    pass
            os.replace(tmp, path)
        return True
    except Exception as e:
        print(f"[SAVE_JSON] {path}: {e}")
        return False


# ===============================
# Menu / Tables / Staff / Orders
# ===============================
def menu_file():    return data_path("menu.json")
def tables_file():  return data_path("tables.json")
def staff_file():   return data_path("staff.json")
def orders_file():  return data_path("orders.json")
def calls_file():   return data_path("calls.json")
def categories_file(): return data_path("categories.json")
def moments_file(): return data_path("moments.json")
def customers_file(): return data_path("customers.json")

DEFAULT_CATEGORIES = ['نوشیدنی', 'غذا', 'دسر', 'پیش‌غذا']

def load_menu():    return load_json(menu_file(), [])
def save_menu(d):   return save_json(menu_file(), d)
def load_tables():  return load_json(tables_file(), [])
def save_tables(d): return save_json(tables_file(), d)
def load_staff():   return load_json(staff_file(), [])
def save_staff(d):  return save_json(staff_file(), d)
def load_orders():  return load_json(orders_file(), [])
def save_orders(d): return save_json(orders_file(), d)
def load_calls():   return load_json(calls_file(), [])
def save_calls(d):  return save_json(calls_file(), d)
def load_categories():  return load_json(categories_file(), list(DEFAULT_CATEGORIES))
def save_categories(d): return save_json(categories_file(), d)
def load_moments():  return load_json(moments_file(), [])
def save_moments(d): return save_json(moments_file(), d)
def load_customers():
    d = load_json(customers_file(), {})
    return d if isinstance(d, dict) else {}
def save_customers(d): return save_json(customers_file(), d)
def moments_folder(): return os.path.join(FLASH_DATA_DIR, "media", "moments")


def init_data_files():
    if not check_usb_connected():
        return
    os.makedirs(FLASH_DATA_DIR, exist_ok=True)
    os.makedirs(os.path.join(FLASH_DATA_DIR, "media", "menu"), exist_ok=True)
    os.makedirs(os.path.join(FLASH_DATA_DIR, "media", "staff"), exist_ok=True)
    os.makedirs(os.path.join(FLASH_DATA_DIR, "media", "font"), exist_ok=True)
    os.makedirs(os.path.join(FLASH_DATA_DIR, "media", "logo"), exist_ok=True)
    os.makedirs(os.path.join(FLASH_DATA_DIR, "media", "moments"), exist_ok=True)
    for p, d in [(menu_file(), []), (tables_file(), []), (staff_file(), []),
                 (orders_file(), []), (calls_file(), []), (moments_file(), []), (customers_file(), {}),
                 (categories_file(), list(DEFAULT_CATEGORIES))]:
        if not os.path.exists(p):
            save_json(p, d)


# ===============================
# Auth helpers
# ===============================
def hash_password(p):
    return generate_password_hash(p, method='pbkdf2:sha256:100000')


def is_legacy_hash(h):
    return bool(h) and not str(h).startswith(('pbkdf2:', 'scrypt:'))


def verify_password(stored, p):
    """هم هش جدید (pbkdf2) و هم هش قدیمی (sha256) را می‌پذیرد."""
    if not stored:
        return False
    try:
        if is_legacy_hash(stored):
            return hmac.compare_digest(str(stored), hashlib.sha256(p.encode()).hexdigest())
        return check_password_hash(stored, p)
    except Exception:
        return False


_attempts = {}
_attempts_lock = threading.Lock()


def too_many_attempts(scope, limit=8, window=300):
    key = f"{scope}:{request.remote_addr}"
    now = time.time()
    with _attempts_lock:
        lst = [t for t in _attempts.get(key, []) if now - t < window]
        _attempts[key] = lst
        return len(lst) >= limit


def record_failure(scope):
    key = f"{scope}:{request.remote_addr}"
    with _attempts_lock:
        _attempts.setdefault(key, []).append(time.time())


def clear_failures(scope):
    key = f"{scope}:{request.remote_addr}"
    with _attempts_lock:
        _attempts.pop(key, None)


def admin_required(f):
    @wraps(f)
    def deco(*a, **k):
        if not session.get('admin_logged_in'):
            return jsonify({'success': False, 'message': 'نیاز به احراز هویت'}), 401
        return f(*a, **k)
    return deco


def staff_required(f):
    @wraps(f)
    def deco(*a, **k):
        if not session.get('staff_logged_in'):
            return jsonify({'success': False, 'message': 'نیاز به ورود پرسنل'}), 401
        return f(*a, **k)
    return deco


def req_data():
    """بدنه درخواست را چه JSON باشد چه form برمی‌گرداند."""
    if request.is_json:
        d = request.get_json(silent=True)
        return d if isinstance(d, dict) else {}
    return request.form.to_dict()


def parse_bool(v, default=True):
    if isinstance(v, bool):
        return v
    if v is None:
        return default
    return str(v).strip().lower() in ('1', 'true', 'yes', 'on')


def parse_price(v):
    try:
        n = int(float(str(v if v is not None else 0).replace(',', '').strip() or 0))
        return n if n >= 0 else None
    except Exception:
        return None


# ===============================
# Theme engine (رنگ‌بندی، فونت و اندازه‌ها)
# ===============================
DEFAULT_THEME = {
    'primary': '#c2410c',
    'bg': '#fafaf9',
    'surface': '#ffffff',
    'text': '#1c1917',
    'muted': '#78716c',
    'header_bg': '#1c1917',
    'header_text': '#fafaf9',
    'font': 'system',
    'custom_font': '',
    'font_base': 15,
    'title_size': 24,
    'subtitle_size': 13,
    'item_size': 15,
    'radius': 14,
    'logo_shape': 'circle',
    'logo_size': 96,
}

COLOR_KEYS = ('primary', 'bg', 'surface', 'text', 'muted', 'header_bg', 'header_text')
NUM_RANGES = {
    'font_base': (12, 20),
    'title_size': (16, 40),
    'subtitle_size': (11, 20),
    'item_size': (12, 20),
    'radius': (0, 28),
    'logo_size': (56, 160),
}
LOGO_SHAPES = ('circle', 'rounded', 'free')

FONT_STACKS = {
    'system': "Vazirmatn,'Segoe UI',Tahoma,system-ui,-apple-system,'Helvetica Neue',Arial,sans-serif",
    'tahoma': "Tahoma,'Segoe UI',Arial,sans-serif",
    'segoe': "'Segoe UI',system-ui,-apple-system,Roboto,Arial,sans-serif",
    'arial': "Arial,Helvetica,sans-serif",
    'serif': "'Times New Roman',Georgia,'Noto Naskh Arabic',serif",
}
FONT_LABELS = {
    'system': 'پیش‌فرض (Vazirmatn / سیستم)',
    'tahoma': 'Tahoma',
    'segoe': 'Segoe UI',
    'arial': 'Arial',
    'serif': 'Serif (Times / Georgia)',
}

THEME_PRESETS = {
    'warm':   {'label': 'گرم و کلاسیک', 'primary': '#c2410c', 'bg': '#fafaf9', 'surface': '#ffffff', 'text': '#1c1917', 'muted': '#78716c', 'header_bg': '#1c1917', 'header_text': '#fafaf9'},
    'ocean':  {'label': 'اقیانوسی',      'primary': '#0369a1', 'bg': '#f8fafc', 'surface': '#ffffff', 'text': '#0f172a', 'muted': '#64748b', 'header_bg': '#0c4a6e', 'header_text': '#f0f9ff'},
    'forest': {'label': 'جنگلی',         'primary': '#15803d', 'bg': '#f7faf7', 'surface': '#ffffff', 'text': '#14231a', 'muted': '#5f7366', 'header_bg': '#14532d', 'header_text': '#f0fdf4'},
    'rose':   {'label': 'رز',            'primary': '#be123c', 'bg': '#fff7f8', 'surface': '#ffffff', 'text': '#2a1015', 'muted': '#8a6670', 'header_bg': '#881337', 'header_text': '#fff1f2'},
    'mono':   {'label': 'مینیمال سیاه‌وسفید', 'primary': '#18181b', 'bg': '#fafafa', 'surface': '#ffffff', 'text': '#18181b', 'muted': '#71717a', 'header_bg': '#ffffff', 'header_text': '#18181b'},
    'dark':   {'label': 'تیره',          'primary': '#f59e0b', 'bg': '#0f1115', 'surface': '#181b21', 'text': '#f3f4f6', 'muted': '#9ca3af', 'header_bg': '#181b21', 'header_text': '#f3f4f6'},
}

_COLOR_RE = re.compile(r'^#[0-9a-fA-F]{6}$')
_FONTFILE_RE = re.compile(r'^[A-Za-z0-9_.-]{3,80}$')


def _hex_rgb(h):
    h = h.lstrip('#')
    return int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)


def _rgb_hex(r, g, b):
    return '#%02x%02x%02x' % (max(0, min(255, int(r))), max(0, min(255, int(g))), max(0, min(255, int(b))))


def _shade(h, f):
    """f<0 تیره‌تر، f>0 روشن‌تر."""
    r, g, b = _hex_rgb(h)
    if f < 0:
        return _rgb_hex(r * (1 + f), g * (1 + f), b * (1 + f))
    return _rgb_hex(r + (255 - r) * f, g + (255 - g) * f, b + (255 - b) * f)


def _lum(h):
    r, g, b = _hex_rgb(h)
    return (0.299 * r + 0.587 * g + 0.114 * b) / 255.0


def font_dir():
    return os.path.join(FLASH_DATA_DIR, "media", "font")


def custom_font_ok(name):
    return bool(name) and bool(_FONTFILE_RE.match(name)) and os.path.isfile(os.path.join(font_dir(), name))


def custom_font_family(name):
    return 'CF' + re.sub(r'\W', '', os.path.splitext(name)[0])


def sanitize_theme(raw):
    """هر ورودی تم را اعتبارسنجی می‌کند (جلوگیری از تزریق CSS)."""
    t = dict(DEFAULT_THEME)
    if not isinstance(raw, dict):
        return t
    for k in COLOR_KEYS:
        v = raw.get(k)
        if isinstance(v, str) and _COLOR_RE.match(v.strip()):
            t[k] = v.strip().lower()
    for k, (lo, hi) in NUM_RANGES.items():
        try:
            n = int(round(float(raw.get(k, t[k]))))
            t[k] = max(lo, min(hi, n))
        except Exception:
            pass
    f = raw.get('font')
    if f in FONT_STACKS or f == 'custom':
        t['font'] = f
    ls = raw.get('logo_shape')
    if ls in LOGO_SHAPES:
        t['logo_shape'] = ls
    cf = raw.get('custom_font')
    if isinstance(cf, str) and (cf == '' or _FONTFILE_RE.match(cf)):
        t['custom_font'] = cf
    return t


def theme_font_stack(t):
    if t.get('font') == 'custom' and custom_font_ok(t.get('custom_font')):
        return "'%s',Tahoma,'Segoe UI',sans-serif" % custom_font_family(t['custom_font'])
    if t.get('font') in FONT_STACKS:
        return FONT_STACKS[t['font']]
    return FONT_STACKS['system']


def theme_vars(t):
    p = t['primary']
    pr, pg, pb = _hex_rgb(p)
    tr, tg, tb = _hex_rgb(t['text'])
    rad = t['radius']
    return {
        '--primary': p,
        '--primary-600': _shade(p, -0.14),
        '--primary-soft': 'rgba(%d,%d,%d,.12)' % (pr, pg, pb),
        '--on-primary': '#1c1917' if _lum(p) > 0.62 else '#ffffff',
        '--bg': t['bg'],
        '--surface': t['surface'],
        '--text': t['text'],
        '--muted': t['muted'],
        '--border': 'rgba(%d,%d,%d,.12)' % (tr, tg, tb),
        '--border-strong': 'rgba(%d,%d,%d,.22)' % (tr, tg, tb),
        '--header-bg': t['header_bg'],
        '--header-text': t['header_text'],
        '--radius': '%dpx' % rad,
        '--radius-sm': '%dpx' % max(4, round(rad * 0.6)),
        '--radius-lg': '%dpx' % (rad + 8),
        '--fs-base': '%dpx' % t['font_base'],
        '--fs-title': '%dpx' % t['title_size'],
        '--fs-sub': '%dpx' % t['subtitle_size'],
        '--fs-item': '%dpx' % t['item_size'],
        '--primary-glow': 'rgba(%d,%d,%d,.38)' % (pr, pg, pb),
        '--bg-glass': 'rgba(%d,%d,%d,.82)' % _hex_rgb(t['bg']),
        '--logo-size': '%dpx' % t['logo_size'],
        '--logo-radius': {'circle': '50%', 'rounded': '26%', 'free': '12px'}.get(t['logo_shape'], '50%'),
    }


ADMIN_VAR_KEYS = ('--primary', '--primary-600', '--primary-soft', '--on-primary',
                  '--radius', '--radius-sm', '--radius-lg', '--fs-base', '--font')


def theme_css(t, scope='full'):
    """scope='full' برای صفحه مشتری/پرسنل؛ scope='admin' فقط رنگ اصلی، فونت و گردی گوشه‌ها."""
    v = theme_vars(t)
    v['--font'] = theme_font_stack(t)
    if scope == 'admin':
        v = {k: val for k, val in v.items() if k in ADMIN_VAR_KEYS}
    css = ''
    cf = t.get('custom_font')
    if custom_font_ok(cf):
        ext = cf.rsplit('.', 1)[-1].lower()
        fmt = {'woff2': 'woff2', 'woff': 'woff', 'ttf': 'truetype', 'otf': 'opentype'}.get(ext, 'truetype')
        css += "@font-face{font-family:'%s';src:url('/media/font/%s') format('%s');font-display:swap}" % (
            custom_font_family(cf), cf, fmt)
    css += ':root{' + ';'.join('%s:%s' % (k, val) for k, val in v.items()) + '}'
    return css


def custom_font_info(t):
    cf = t.get('custom_font')
    if custom_font_ok(cf):
        return {'name': cf, 'family': custom_font_family(cf), 'url': '/media/font/' + cf}
    return None


# ===============================
# Logo
# ===============================
ALLOWED_LOGO_EXTENSIONS = {'png', 'jpg', 'jpeg', 'webp', 'gif'}
MAX_LOGO_BYTES = 5 * 1024 * 1024


def logo_dir():
    return os.path.join(FLASH_DATA_DIR, "media", "logo")


def logo_ok(name):
    return bool(name) and bool(_FONTFILE_RE.match(str(name))) and os.path.isfile(os.path.join(logo_dir(), name))


def logo_url(cfg):
    name = (cfg or {}).get('logo')
    return '/media/logo/' + name if logo_ok(name) else ''


# ===============================
# Config (با کش در حافظه)
# ===============================
_cfg_cache = None
_cfg_lock = threading.RLock()


def invalidate_config_cache():
    global _cfg_cache
    with _cfg_lock:
        _cfg_cache = None


def _default_config():
    return {
        'admin_username': 'admin',
        'admin_password_hash': '',
        'wifi_ssid': 'CafeDevice',
        'wifi_password': '12345678',
        'site_title': 'کافه و رستوران',
        'site_description': 'منوی سفارش آنلاین',
        'currency': 'تومان',
        'tax_percent': 9,
        'service_percent': 5,
        'enable_tax': False,
        'enable_service': False,
        'printer_enabled': False,
        'moments_enabled': False,
        'loyalty_enabled': False,
        'loyalty_percent': 10,
        'loyalty_orders': 3,
        'loyalty_max_discount': 0,
        'loyalty_one_per_day': True,
        'welcome_message': 'به کافه ما خوش آمدید',
        'logo': '',
        'timezone': 'Asia/Tehran',
        'clock_offset': 0.0,
        'clock_boot_id': '',
        'clock_synced_at': 0.0,
        'theme': dict(DEFAULT_THEME),
        'created_at': datetime.now().isoformat(),
    }


def _read_config_file(path):
    try:
        with open(path, 'r', encoding='utf-8') as f:
            d = json.load(f)
        return d if isinstance(d, dict) else None
    except Exception as e:
        print(f"[CONFIG] {path}: {e}")
        return None


def load_config():
    global _cfg_cache
    with _cfg_lock:
        if _cfg_cache is not None:
            return copy.deepcopy(_cfg_cache)
        cfg = _default_config()
        if os.path.exists(RASPBERRY_CONFIG_FILE):
            d = _read_config_file(RASPBERRY_CONFIG_FILE)
            if d:
                cfg.update(d)
        if check_usb_connected() and os.path.exists(FLASH_CONFIG_FILE):
            d = _read_config_file(FLASH_CONFIG_FILE)
            if d:
                cfg.update(d)
        cfg['theme'] = sanitize_theme(cfg.get('theme'))
        if not cfg.get('admin_password_hash'):
            cfg['admin_password_hash'] = hash_password('admin123')
        _cfg_cache = cfg
        return copy.deepcopy(cfg)


def save_config(config):
    global _cfg_cache
    ok = False
    with _cfg_lock:
        config['theme'] = sanitize_theme(config.get('theme'))
        try:
            os.makedirs(os.path.dirname(RASPBERRY_CONFIG_FILE), exist_ok=True)
            tmp = RASPBERRY_CONFIG_FILE + '.tmp'
            with open(tmp, 'w', encoding='utf-8') as f:
                json.dump(config, f, indent=2, ensure_ascii=False)
            os.replace(tmp, RASPBERRY_CONFIG_FILE)
            ok = True
        except Exception as e:
            print(f"[SAVE CONFIG RPi] {e}")
        if check_usb_connected():
            try:
                os.makedirs(os.path.dirname(FLASH_CONFIG_FILE), exist_ok=True)
                tmp = FLASH_CONFIG_FILE + '.tmp'
                with open(tmp, 'w', encoding='utf-8') as f:
                    json.dump(config, f, indent=2, ensure_ascii=False)
                os.replace(tmp, FLASH_CONFIG_FILE)
                ok = True
            except Exception as e:
                print(f"[SAVE CONFIG USB] {e}")
        if ok:
            _cfg_cache = copy.deepcopy(config)
    return ok


def initialize_config():
    cfg = load_config()
    save_config(cfg)
    return cfg


# ===============================
# USB / Network
# ===============================
def check_usb_connected():
    return usb_connected


def q(s):
    """quote امن برای پارامترهای شل (جلوگیری از command injection)."""
    return shlex.quote(str(s))


def run_cmd_out(cmd, timeout=20):
    proc = subprocess.Popen(cmd, shell=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        out, _ = proc.communicate(timeout=timeout)
        return proc.returncode, out.decode(errors='ignore')
    except subprocess.TimeoutExpired:
        proc.kill()
        return -1, "Timeout"


def bring_down_hotspot():
    return run_cmd_out(f"sudo nmcli connection down {q(HOTSPOT_CONNECTION_NAME)}")


def connect_to_wifi(ssid, psk, timeout=30):
    if not shutil.which("nmcli"):
        return False, "nmcli not installed"
    try:
        cmd = f"sudo nmcli device wifi connect {q(ssid)}"
        if psk:
            cmd += f" password {q(psk)}"
        cmd += f" ifname {q(WIFI_INTERFACE)}"
        rc, out = run_cmd_out(cmd, timeout=timeout)
        return rc == 0, out
    except Exception as e:
        return False, str(e)


def apply_hotspot_settings(ssid, psk):
    if not ssid:
        return False, "Empty SSID"
    ssid = str(ssid).strip()
    psk = str(psk or "").strip()
    if psk and len(psk) < 8:
        return False, "PSK min 8"
    name = q(HOTSPOT_CONNECTION_NAME)
    run_cmd_out(f"sudo nmcli connection delete {name}")
    rc, out = run_cmd_out(
        f"sudo nmcli connection add type wifi ifname {q(WIFI_INTERFACE)} con-name {name} ssid {q(ssid)}"
    )
    if rc != 0:
        return False, out
    rc, out = run_cmd_out(
        f"sudo nmcli connection modify {name} "
        f"802-11-wireless.mode ap 802-11-wireless.band bg 802-11-wireless.channel 6 "
        f"ipv4.method shared wifi-sec.key-mgmt wpa-psk wifi-sec.psk {q(psk)}"
    )
    if rc != 0:
        return False, out
    return run_cmd_out(f"sudo nmcli connection up {name}")


def create_hotspot(ssid="CafeDevice", psk="12345678"):
    apply_hotspot_settings(ssid, psk)


def get_device_ip():
    rc, out = run_cmd_out("hostname -I | awk '{print $1}' 2>/dev/null")
    if rc == 0 and out.strip():
        return out.strip().split()[0]
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        return "192.168.0.1"


def get_disk_info():
    try:
        if usb_connected and current_mount:
            u = shutil.disk_usage(current_mount)
            return {'free_mb': u.free // (1024 * 1024), 'total_mb': u.total // (1024 * 1024)}
    except Exception:
        pass
    return None


def get_system_info(private=True):
    cfg = load_config()
    info = {
        'usb_connected': usb_connected,
        'system_enabled': system_enabled,
        'currency': cfg.get('currency', 'تومان'),
        'site_title': cfg.get('site_title', ''),
    }
    if private:
        info.update({
            'ssid': cfg.get('wifi_ssid', 'CafeDevice'),
            'ip': get_device_ip(),
            'username': cfg.get('admin_username', 'admin'),
            'site_description': cfg.get('site_description', ''),
            'tax_percent': cfg.get('tax_percent', 9),
            'service_percent': cfg.get('service_percent', 5),
            'enable_tax': cfg.get('enable_tax', False),
            'enable_service': cfg.get('enable_service', False),
            'disk': get_disk_info(),
            'logo': logo_url(cfg),
        })
    return info


# ===============================
# USB mount
# ===============================
def try_mount(device, mount_point, fstype_hint=None):
    os.makedirs(mount_point, exist_ok=True)
    extra.verify_serial()
    d, m = q(device), q(mount_point)
    attempts = [
        f"sudo mount -o uid=1000,gid=1000,utf8 {d} {m} 2>/dev/null",
        f"sudo mount -t vfat -o uid=1000,gid=1000,umask=000,utf8 {d} {m} 2>/dev/null",
        f"sudo mount -t exfat -o uid=1000,gid=1000,umask=000,utf8 {d} {m} 2>/dev/null",
        f"sudo mount -t ntfs-3g -o uid=1000,gid=1000 {d} {m} 2>/dev/null",
    ]
    out = ''
    for cmd in attempts:
        code, out = run_cmd_out(cmd)
        if code == 0 and os.path.ismount(mount_point):
            return True, out
    return False, out


def find_removable_partitions():
    rc, out = run_cmd_out("lsblk -J -o NAME,FSTYPE,TYPE,MOUNTPOINT,RM 2>/dev/null")
    if rc != 0:
        return []
    try:
        j = json.loads(out)
    except Exception:
        return []
    parts = []

    def walk(dev):
        for c in dev.get("children", []) or []:
            if c.get("type") == "part" and (
                str(c.get("rm")) == "1" or str(dev.get("rm")) == "1" or c.get("name", "").startswith("sd")
            ):
                parts.append({"name": c.get("name"), "fstype": c.get("fstype"), "mountpoint": c.get("mountpoint")})
            walk(c)
    for d in j.get("blockdevices", []):
        walk(d)
    return parts


def usb_monitor_loop():
    global current_mount, usb_connected, system_enabled
    while True:
        mounted = None
        for p in find_removable_partitions():
            device = f"/dev/{p['name']}"
            if p["mountpoint"] and os.path.ismount(p["mountpoint"]):
                mounted = p["mountpoint"]; break
            ok, _ = try_mount(device, USB_MOUNT, p["fstype"])
            if ok:
                mounted = USB_MOUNT; break
        prev = usb_connected
        current_mount = mounted
        usb_connected = current_mount is not None
        system_enabled = usb_connected
        if usb_connected != prev:
            invalidate_config_cache()
            if usb_connected:
                print(f"[USB] connected: {current_mount}")
                stop_led_blinking()
                init_data_files()
            else:
                print("[USB] disconnected")
                start_led_blinking()
        time.sleep(2)


# ===============================
# File / Image helpers
# ===============================
def allowed_image(filename):
    return bool(filename) and '.' in filename and filename.rsplit('.', 1)[1].lower() in ALLOWED_IMAGE_EXTENSIONS


def sniff_image(path):
    """بررسی امضای فایل تا فقط تصویر واقعی ذخیره شود."""
    try:
        with open(path, 'rb') as f:
            h = f.read(16)
    except Exception:
        return False
    return (h.startswith(b'\xff\xd8\xff') or h.startswith(b'\x89PNG\r\n\x1a\n')
            or h[:6] in (b'GIF87a', b'GIF89a') or h[:2] == b'BM'
            or (h[:4] == b'RIFF' and h[8:12] == b'WEBP'))


def sniff_font(path):
    try:
        with open(path, 'rb') as f:
            h = f.read(4)
    except Exception:
        return False
    return h in (b'wOF2', b'wOFF', b'\x00\x01\x00\x00', b'true', b'OTTO')


def save_image(file, folder, max_bytes=None, exts=None):
    """یک تصویر را ذخیره می‌کند؛ نام فایل یا None برمی‌گرداند."""
    path = None
    try:
        os.makedirs(folder, exist_ok=True)
        ext = file.filename.rsplit('.', 1)[1].lower() if '.' in file.filename else 'jpg'
        if exts is not None and ext not in exts:
            return None
        ts = datetime.now().strftime("%Y%m%d_%H%M%S_%f")[:-3]
        fname = f"{ts}_{uuid.uuid4().hex[:6]}.{ext}"
        path = os.path.join(folder, fname)
        file.save(path)
        if os.path.getsize(path) > (max_bytes or MAX_IMAGE_BYTES) or not sniff_image(path):
            os.remove(path)
            return None
        return fname
    except Exception as e:
        print(f"[SAVE IMAGE] {e}")
        try:
            if path and os.path.exists(path):
                os.remove(path)
        except Exception:
            pass
        return None


def menu_folder(item_id):
    return os.path.join(FLASH_DATA_DIR, "media", "menu", item_id)


# ===============================
# QR code
# ===============================
def make_qr_png(data):
    if not QR_AVAILABLE:
        return None
    qr = qrcode.QRCode(version=None, box_size=10, border=2,
                       error_correction=qrcode.constants.ERROR_CORRECT_M)
    qr.add_data(data); qr.make(fit=True)
    img = qr.make_image(fill_color="black", back_color="white")
    buf = BytesIO()
    img.save(buf, format='PNG')
    buf.seek(0)
    return buf


# ===============================
# Time engine (منبع واحد و قابل‌اعتماد زمان)
# ===============================
# اصول:
#  1) فقط ساعت همین دستگاه (سرور) معیار است؛ ساعت گوشی مشتری و گارسون هیچ نقشی ندارد.
#  2) هر رویداد با epoch (ثانیه از 1970، مستقل از منطقه‌ی زمانی) ذخیره می‌شود.
#  3) «چند دقیقه پیش» روی سرور محاسبه می‌شود و مرورگر فقط با ساعت درونی monotonic خودش جلو می‌برد.
#  4) نمایش تاریخ/ساعت همیشه با منطقه‌ی زمانی تنظیم‌شده‌ی مدیر انجام می‌شود، نه منطقه‌ی گوشی.
#  5) رزبری پای RTC ندارد؛ پس ساعتش قابل اتکا نیست مگر تأیید شود (NTP یا تنظیم دستی مدیر)،
#     و هنگام ری‌استارت هرگز اجازه نمی‌دهیم زمان از آخرین زمان ثبت‌شده عقب‌تر برود.
from datetime import timezone

try:
    from zoneinfo import ZoneInfo
except Exception:  # pragma: no cover
    ZoneInfo = None

DEFAULT_TZ = 'Asia/Tehran'
# (شناسه، برچسب، آفست دقیقه‌ای برای حالتی که tzdata روی سیستم نباشد)
TZ_CHOICES = [
    ('Asia/Tehran', 'ایران (تهران) — UTC+۳:۳۰', 210),
    ('Asia/Kabul', 'افغانستان (کابل) — UTC+۴:۳۰', 270),
    ('Asia/Dubai', 'امارات (دبی) — UTC+۴', 240),
    ('Asia/Baku', 'آذربایجان (باکو) — UTC+۴', 240),
    ('Asia/Baghdad', 'عراق (بغداد) — UTC+۳', 180),
    ('Europe/Istanbul', 'ترکیه (استانبول) — UTC+۳', 180),
    ('Asia/Tashkent', 'ازبکستان (تاشکند) — UTC+۵', 300),
    ('Europe/London', 'لندن', 0),
    ('UTC', 'UTC', 0),
]
TZ_NAMES = {c[0] for c in TZ_CHOICES}
_tz_cache = {}
TS_BASES = ('created', 'updated', 'accepted', 'ready', 'delivered', 'cancelled', 'resolved')
CLOCK_STATE_FILE = os.path.join(RASPBERRY_DATA_DIR, "clock_state.json")


from flask.sessions import SecureCookieSessionInterface
from itsdangerous import BadSignature


class ClockSafeSession(SecureCookieSessionInterface):
    """
    انقضای نشست را از امضای کوکی حذف می‌کند (max_age=None). دلیل: اگر ساعت دستگاه به عقب تصحیح شود،
    کوکی‌هایی که با زمان «آینده» امضا شده‌اند نامعتبر می‌شدند و مدیر/پرسنل از پنل بیرون می‌افتادند.
    مدت اعتبار همچنان با Expires خود کوکی (۱۲ ساعت) کنترل می‌شود.
    """
    def open_session(self, app, request):
        ser = self.get_signing_serializer(app)
        if ser is None:
            return None
        val = request.cookies.get(self.get_cookie_name(app))
        if not val:
            return self.session_class()
        try:
            return self.session_class(ser.loads(val, max_age=None))
        except BadSignature:
            return self.session_class()


app.session_interface = ClockSafeSession()


def get_boot_id():
    try:
        with open('/proc/sys/kernel/random/boot_id', 'r') as f:
            return f.read().strip()
    except Exception:
        pass
    try:
        with open('/proc/stat', 'r') as f:
            for line in f:
                if line.startswith('btime'):
                    return 'btime-' + line.split()[1]
    except Exception:
        pass
    return 'unknown'


CLOCK = {'offset': 0.0, 'boot_id': get_boot_id(), 'gen': 0, 'synced': False,
         'synced_at': 0.0, 'reason': '', 'ntp': False, 'ntp_at': -999.0,
         'watch': (time.time(), time.monotonic())}


def get_tz(name):
    if name in _tz_cache:
        return _tz_cache[name]
    tz = None
    if ZoneInfo is not None:
        try:
            tz = ZoneInfo(name)
        except Exception:
            tz = None
    if tz is None:
        mins = next((c[2] for c in TZ_CHOICES if c[0] == name), 210)
        tz = timezone(timedelta(minutes=mins))
    _tz_cache[name] = tz
    return tz


def cfg_tz_name():
    c = _cfg_cache
    n = c.get('timezone') if isinstance(c, dict) else None
    if not n:
        n = load_config().get('timezone')
    return n if n in TZ_NAMES else DEFAULT_TZ


def now_ts():
    """زمان فعلی (epoch) طبق ساعت اصلاح‌شده‌ی دستگاه."""
    return time.time() + CLOCK['offset']


def local_dt(ts):
    """epoch → تاریخ/ساعت دیواری (naive) در منطقه‌ی زمانی تنظیم‌شده."""
    return datetime.fromtimestamp(ts, get_tz(cfg_tz_name())).replace(tzinfo=None)


def now_local():
    return local_dt(now_ts())


def gen_id():
    return '%s:%d' % (CLOCK['boot_id'][:8], CLOCK['gen'])


def stamp(rec, base, ts=None):
    """ثبت زمان یک رویداد روی رکورد: *_ts (مرجع) + *_at (رشته‌ی خوانا، سازگار با نسخه‌ی قبل)."""
    ts = now_ts() if ts is None else ts
    rec[base + '_ts'] = ts
    rec[base + '_at'] = local_dt(ts).isoformat()
    rec.setdefault('tsg', {})[base] = gen_id()
    return ts


def ev_ts(rec, base):
    """epoch یک رویداد؛ برای رکوردهای قدیمی (فقط رشته‌ی بدون منطقه) از ساعت سیستم تفسیر می‌شود."""
    v = rec.get(base + '_ts')
    if isinstance(v, (int, float)):
        return float(v)
    s = rec.get(base + '_at')
    if s:
        try:
            return datetime.fromisoformat(str(s)).timestamp()
        except Exception:
            return None
    return None


def ev_local(rec, base):
    ts = ev_ts(rec, base)
    return local_dt(ts) if ts is not None else None


def age_seconds(rec, base='created', now=None):
    ts = ev_ts(rec, base)
    if ts is None:
        return 0.0
    return max(0.0, (now_ts() if now is None else now) - ts)


def fmt_hm(ts):
    return local_dt(ts).strftime('%H:%M') if ts is not None else ''


def fmt_jdt(ts):
    if ts is None:
        return ''
    d = local_dt(ts)
    return '%s %s' % (jdate(d.date()), d.strftime('%H:%M'))


def ntp_synced():
    """آیا ساعت دستگاه با اینترنت (NTP) همگام است؟ (نتیجه ۳۰ ثانیه کش می‌شود)"""
    mono = time.monotonic()
    if mono - CLOCK['ntp_at'] < 30:
        return CLOCK['ntp']
    CLOCK['ntp_at'] = mono
    ok = False
    try:
        rc, out = run_cmd_out("timedatectl show -p NTPSynchronized --value 2>/dev/null", timeout=5)
        ok = (rc == 0 and out.strip().lower() == 'yes')
    except Exception:
        ok = False
    CLOCK['ntp'] = ok
    return ok


def clock_trusted():
    return bool(CLOCK['synced']) or ntp_synced()


def _set_system_time(target):
    """تلاش برای تنظیم ساعت سیستم؛ موفقیت را با خواندن دوباره‌ی ساعت می‌سنجد، نه با کد خروجی."""
    run_cmd_out("sudo date -s @%d 2>/dev/null" % int(target), timeout=10)
    run_cmd_out("sudo fake-hwclock save 2>/dev/null", timeout=10)
    run_cmd_out("sudo hwclock -w 2>/dev/null", timeout=10)
    return abs(time.time() - target) < 5


def clock_init():
    """هنگام راه‌اندازی: آفست ذخیره‌شده فقط در همان بوت معتبر است؛ ساعت هرگز از آخرین زمان ثبت‌شده عقب‌تر نمی‌رود."""
    cfg = load_config()
    if cfg.get('clock_boot_id') == CLOCK['boot_id']:
        CLOCK['offset'] = float(cfg.get('clock_offset') or 0.0)
        CLOCK['synced'] = True
        CLOCK['synced_at'] = float(cfg.get('clock_synced_at') or 0.0)
    else:
        CLOCK['offset'] = 0.0
        CLOCK['synced'] = False
    st = load_json(CLOCK_STATE_FILE, {})
    try:
        last = float(st.get('last_ts') or 0)
    except Exception:
        last = 0.0
    if last and now_ts() < last - 5:
        if _set_system_time(last):
            CLOCK['offset'] = 0.0
        else:
            CLOCK['offset'] = last - time.time()
        CLOCK['reason'] = 'ساعت دستگاه پس از خاموشی عقب‌تر از آخرین زمان ثبت‌شده بود و جلو کشیده شد؛ لطفاً ساعت را تأیید کنید.'
        print('[CLOCK] time went backwards; corrected to last known time')
    CLOCK['watch'] = (time.time(), time.monotonic())


def clock_check_jump():
    """
    پرش ساعت دیواری را با مقایسه‌ی آن با ساعت monotonic تشخیص می‌دهد (مثلاً NTP که ساعت را ناگهان
    اصلاح کند یا کسی `date -s` بزند). زمان‌های ثبت‌شده‌ی همین «نسل ساعت» به اندازه‌ی پرش جابه‌جا می‌شوند
    تا اختلاف ساعت، سن و ترتیب سفارش‌ها را خراب نکند.
    """
    with data_lock:
        wall, mono = time.time(), time.monotonic()
        bw, bm = CLOCK['watch']
        jump = (wall - bw) - (mono - bm)
        CLOCK['watch'] = (wall, mono)
        if abs(jump) < 3:
            return 0.0
        gid = gen_id()
        orders = load_orders()
        n = _shift_recs(orders, gid, jump)
        if n:
            save_orders(orders)
        calls = load_calls()
        if _shift_recs(calls, gid, jump):
            save_calls(calls)
        CLOCK['gen'] += 1
        print('[CLOCK] wall-clock jump of %.1fs detected; %d timestamps adjusted' % (jump, n))
        return jump


def clock_watch_loop(interval=5, save_every=120):
    """هر چند ثانیه پرش ساعت را بررسی و هر چند دقیقه «آخرین زمان معتبر» را ذخیره می‌کند."""
    last_save = -save_every
    while True:
        try:
            clock_check_jump()
            mono = time.monotonic()
            if mono - last_save >= save_every:
                last_save = mono
                st = load_json(CLOCK_STATE_FILE, {})
                if now_ts() > float(st.get('last_ts') or 0):
                    save_json(CLOCK_STATE_FILE, {'last_ts': now_ts(), 'boot_id': CLOCK['boot_id']})
        except Exception as e:
            print('[CLOCK] watch error: %s' % e)
        time.sleep(interval)


def _shift_recs(recs, gid, delta):
    n = 0
    for r in recs:
        g = r.get('tsg') or {}
        for b in TS_BASES:
            v = r.get(b + '_ts')
            if g.get(b) == gid and isinstance(v, (int, float)):
                r[b + '_ts'] = v + delta
                r[b + '_at'] = local_dt(v + delta).isoformat()
                n += 1
    return n


def clock_sync(target):
    """
    ساعت دستگاه را روی target (epoch) تنظیم می‌کند. زمان‌های ثبت‌شده در همین «نسل ساعت»
    (یعنی تا قبل از تصحیح و در همین بوت) به اندازه‌ی اختلاف جابه‌جا می‌شوند تا سفارش‌های
    در جریان هم زمان درست پیدا کنند.
    """
    with data_lock:
        old = now_ts()
        gid = gen_id()
        if _set_system_time(target):
            CLOCK['offset'] = 0.0
            sys_ok = True
        else:
            CLOCK['offset'] = target - time.time()
            sys_ok = False
        new = now_ts()
        CLOCK['watch'] = (time.time(), time.monotonic())
        delta = new - old
        CLOCK['synced'] = True
        CLOCK['synced_at'] = new
        CLOCK['reason'] = ''
        cfg = load_config()
        cfg['clock_offset'] = CLOCK['offset']
        cfg['clock_boot_id'] = CLOCK['boot_id']
        cfg['clock_synced_at'] = new
        save_config(cfg)
        save_json(CLOCK_STATE_FILE, {'last_ts': new, 'boot_id': CLOCK['boot_id']})
        shifted = 0
        orders = load_orders()
        shifted += _shift_recs(orders, gid, delta)
        save_orders(orders)
        calls = load_calls()
        shifted += _shift_recs(calls, gid, delta)
        save_calls(calls)
        moments = load_moments()
        if moments:
            shifted += _shift_recs(moments, gid, delta)
            save_moments(moments)
        CLOCK['gen'] += 1
    return delta, sys_ok, shifted


# ---- routes ----
@app.route('/api/time')
def api_time():
    """زمان سرور؛ برای اندازه‌گیری تأخیر شبکه هنگام همگام‌سازی."""
    return jsonify({'ts': now_ts()})


@app.route('/admin/api/clock')
@admin_required
def admin_clock():
    return jsonify({
        'success': True, 'ts': now_ts(), 'tz': cfg_tz_name(),
        'tz_options': [{'id': c[0], 'label': c[1]} for c in TZ_CHOICES],
        'trusted': clock_trusted(), 'ntp': ntp_synced(), 'synced': CLOCK['synced'],
        'synced_at': CLOCK['synced_at'], 'reason': CLOCK['reason'], 'offset': CLOCK['offset'],
    })


@app.route('/admin/api/clock/sync', methods=['POST'])
@admin_required
def admin_clock_sync():
    try:
        d = req_data()
        client_ts = float(d.get('client_ts'))
        rtt = max(0.0, float(d.get('rtt_ms') or 0))
    except Exception:
        return jsonify({'success': False, 'message': 'داده‌ی زمان نامعتبر است'}), 400
    if rtt > 3000:
        return jsonify({'success': False, 'message': 'اتصال کند است؛ لطفاً نزدیک‌تر شوید و دوباره تلاش کنید'}), 400
    target = client_ts + rtt / 2000.0
    if not (1.7e9 < target < 4.1e9):
        return jsonify({'success': False, 'message': 'ساعت این دستگاه نامعتبر به نظر می‌رسد'}), 400
    delta, sys_ok, shifted = clock_sync(target)
    return jsonify({'success': True, 'delta': delta, 'system_clock_set': sys_ok,
                    'shifted': shifted, 'ts': now_ts()})


@app.route('/admin/api/clock/timezone', methods=['POST'])
@admin_required
def admin_clock_timezone():
    tz = str(req_data().get('tz') or '')
    if tz not in TZ_NAMES:
        return jsonify({'success': False, 'message': 'منطقه‌ی زمانی نامعتبر است'}), 400
    with data_lock:
        cfg = load_config()
        cfg['timezone'] = tz
        save_config(cfg)
    return jsonify({'success': True, 'tz': tz})

# ===============================
# Shared UI (design system, icons, footer)
# ===============================
ICONS = {
    'bell': '<path d="M18 8A6 6 0 0 0 6 8c0 7-3 9-3 9h18s-3-2-3-9"/><path d="M13.73 21a2 2 0 0 1-3.46 0"/>',
    'list': '<path d="M8 6h13M8 12h13M8 18h13M3 6h.01M3 12h.01M3 18h.01"/>',
    'bag': '<path d="M6 2 3 6v14a2 2 0 0 0 2 2h14a2 2 0 0 0 2-2V6l-3-4z"/><path d="M3 6h18"/><path d="M16 10a4 4 0 0 1-8 0"/>',
    'search': '<circle cx="11" cy="11" r="8"/><path d="m21 21-4.3-4.3"/>',
    'plus': '<path d="M12 5v14M5 12h14"/>',
    'minus': '<path d="M5 12h14"/>',
    'x': '<path d="M18 6 6 18M6 6l12 12"/>',
    'check': '<path d="M20 6 9 17l-5-5"/>',
    'trash': '<path d="M3 6h18"/><path d="M19 6l-1 14a2 2 0 0 1-2 2H8a2 2 0 0 1-2-2L5 6"/><path d="M10 11v6M14 11v6"/><path d="M9 6V4a1 1 0 0 1 1-1h4a1 1 0 0 1 1 1v2"/>',
    'edit': '<path d="M12 20h9"/><path d="M16.5 3.5a2.1 2.1 0 0 1 3 3L7 19l-4 1 1-4z"/>',
    'copy': '<rect x="9" y="9" width="13" height="13" rx="2"/><path d="M5 15H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v1"/>',
    'image': '<rect x="3" y="3" width="18" height="18" rx="2"/><circle cx="8.5" cy="8.5" r="1.5"/><path d="m21 15-5-5L5 21"/>',
    'upload': '<path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4"/><path d="m17 8-5-5-5 5"/><path d="M12 3v12"/>',
    'star': '<path d="m12 2 3.1 6.3 6.9 1-5 4.9 1.2 6.8-6.2-3.3L5.8 21 7 14.2 2 9.3l6.9-1z"/>',
    'logout': '<path d="M9 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h4"/><path d="m16 17 5-5-5-5"/><path d="M21 12H9"/>',
    'coffee': '<path d="M17 8h1a4 4 0 0 1 0 8h-1"/><path d="M3 8h14v9a4 4 0 0 1-4 4H7a4 4 0 0 1-4-4z"/><path d="M6 1v3M10 1v3M14 1v3"/>',
    'dashboard': '<rect x="3" y="3" width="7" height="9" rx="1"/><rect x="14" y="3" width="7" height="5" rx="1"/><rect x="14" y="12" width="7" height="9" rx="1"/><rect x="3" y="16" width="7" height="5" rx="1"/>',
    'users': '<path d="M17 21v-2a4 4 0 0 0-4-4H5a4 4 0 0 0-4 4v2"/><circle cx="9" cy="7" r="4"/><path d="M23 21v-2a4 4 0 0 0-3-3.87"/><path d="M16 3.13a4 4 0 0 1 0 7.75"/>',
    'qr': '<rect x="3" y="3" width="7" height="7"/><rect x="14" y="3" width="7" height="7"/><rect x="3" y="14" width="7" height="7"/><path d="M14 14h3v3h-3zM20 14v.01M14 20v.01M20 20v.01"/>',
    'palette': '<circle cx="13.5" cy="6.5" r="1"/><circle cx="17.5" cy="10.5" r="1"/><circle cx="8.5" cy="7.5" r="1"/><circle cx="6.5" cy="12.5" r="1"/><path d="M12 2a10 10 0 0 0 0 20c1.1 0 2-.9 2-2 0-.5-.2-1-.5-1.3-.3-.3-.5-.8-.5-1.3 0-1.1.9-2 2-2h2.4a4.6 4.6 0 0 0 4.6-4.6C22 6 17.5 2 12 2z"/>',
    'gear': '<circle cx="12" cy="12" r="3"/><path d="M19.4 15a1.7 1.7 0 0 0 .3 1.8l.1.1a2 2 0 1 1-2.8 2.8l-.1-.1a1.7 1.7 0 0 0-1.8-.3 1.7 1.7 0 0 0-1 1.5V21a2 2 0 1 1-4 0v-.1a1.7 1.7 0 0 0-1.1-1.5 1.7 1.7 0 0 0-1.8.3l-.1.1a2 2 0 1 1-2.8-2.8l.1-.1a1.7 1.7 0 0 0 .3-1.8 1.7 1.7 0 0 0-1.5-1H3a2 2 0 1 1 0-4h.1a1.7 1.7 0 0 0 1.5-1.1 1.7 1.7 0 0 0-.3-1.8l-.1-.1a2 2 0 1 1 2.8-2.8l.1.1a1.7 1.7 0 0 0 1.8.3H9a1.7 1.7 0 0 0 1-1.5V3a2 2 0 1 1 4 0v.1a1.7 1.7 0 0 0 1 1.5 1.7 1.7 0 0 0 1.8-.3l.1-.1a2 2 0 1 1 2.8 2.8l-.1.1a1.7 1.7 0 0 0-.3 1.8V9a1.7 1.7 0 0 0 1.5 1H21a2 2 0 1 1 0 4h-.1a1.7 1.7 0 0 0-1.5 1z"/>',
    'clipboard': '<path d="M16 4h2a2 2 0 0 1 2 2v14a2 2 0 0 1-2 2H6a2 2 0 0 1-2-2V6a2 2 0 0 1 2-2h2"/><rect x="8" y="2" width="8" height="4" rx="1"/>',
    'utensils': '<path d="M3 2v7c0 1.1.9 2 2 2h4a2 2 0 0 0 2-2V2M7 2v20M21 15V2a5 5 0 0 0-5 5v6c0 1.1.9 2 2 2h3zm0 0v7"/>',
    'chevron': '<path d="m6 9 6 6 6-6"/>',
    'download': '<path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4"/><path d="m7 10 5 5 5-5"/><path d="M12 15V3"/>',
    'refresh': '<path d="M23 4v6h-6M1 20v-6h6"/><path d="M3.5 9a9 9 0 0 1 14.9-3.4L23 10M1 14l4.6 4.4A9 9 0 0 0 20.5 15"/>',
    'volume': '<path d="M11 5 6 9H2v6h4l5 4z"/><path d="M15.5 8.5a5 5 0 0 1 0 7M19 5a10 10 0 0 1 0 14"/>',
    'volume-x': '<path d="M11 5 6 9H2v6h4l5 4z"/><path d="m23 9-6 6M17 9l6 6"/>',
    'user': '<path d="M20 21v-2a4 4 0 0 0-4-4H8a4 4 0 0 0-4 4v2"/><circle cx="12" cy="7" r="4"/>',
    'type': '<path d="M4 7V4h16v3M9 20h6M12 4v16"/>',
    'camera': '<path d="M23 19a2 2 0 0 1-2 2H3a2 2 0 0 1-2-2V8a2 2 0 0 1 2-2h4l2-3h6l2 3h4a2 2 0 0 1 2 2z"/><circle cx="12" cy="13" r="4"/>',
    'heart': '<path d="M20.8 4.6a5.5 5.5 0 0 0-7.8 0L12 5.7l-1-1.1a5.5 5.5 0 0 0-7.8 7.8l1 1.1L12 21.2l7.8-7.7 1-1.1a5.5 5.5 0 0 0 0-7.8z"/>',
}


def icon(name):
    return ('<svg class="ic" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" '
            'stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">' + ICONS.get(name, '') + '</svg>')


FOOTER_HTML = '<footer class="site-footer">powered by <b>elexify</b></footer>'

BASE_CSS = r"""
:root{--primary:#c2410c;--primary-600:#9a3412;--primary-soft:rgba(194,65,12,.12);--on-primary:#fff;--bg:#fafaf9;--surface:#fff;--text:#1c1917;--muted:#78716c;--border:rgba(28,25,23,.12);--border-strong:rgba(28,25,23,.22);--header-bg:#1c1917;--header-text:#fafaf9;--radius:14px;--radius-sm:8px;--radius-lg:22px;--fs-base:15px;--fs-title:24px;--fs-sub:13px;--fs-item:15px;--font:Tahoma,'Segoe UI',sans-serif;--ok:#10b981;--warn:#f59e0b;--info:#3b82f6;--danger:#ef4444;--safe-b:env(safe-area-inset-bottom,0px);--safe-t:env(safe-area-inset-top,0px);--primary-glow:rgba(194,65,12,.38);--bg-glass:rgba(250,250,249,.82);--logo-size:96px;--logo-radius:50%}
*{box-sizing:border-box;margin:0;padding:0;-webkit-tap-highlight-color:transparent}
html{font-size:var(--fs-base);-webkit-text-size-adjust:100%}
body{font-family:var(--font);background:var(--bg);color:var(--text);line-height:1.7;min-height:100vh;min-height:100dvh;display:flex;flex-direction:column;-webkit-font-smoothing:antialiased}
button,input,select,textarea{font-family:inherit;font-size:inherit;color:inherit}
button{cursor:pointer;border:0;background:none}
a{color:var(--primary)}
img{max-width:100%}
.ic{width:1.15em;height:1.15em;flex-shrink:0;vertical-align:-.2em}
:focus-visible{outline:2px solid var(--primary);outline-offset:2px}
.wrap{width:100%;max-width:1100px;margin:0 auto;padding:0 1rem}
.muted{color:var(--muted)}
.hide{display:none!important}

.btn{display:inline-flex;align-items:center;justify-content:center;gap:.4rem;min-height:42px;padding:0 1.1rem;border-radius:var(--radius-sm);font-weight:600;font-size:.93rem;border:1px solid transparent;white-space:nowrap;transition:background .15s,opacity .15s,transform .05s}
.btn:active{transform:scale(.98)}
.btn[disabled]{opacity:.55;cursor:not-allowed}
.btn-primary{background:var(--primary);color:var(--on-primary)}
.btn-primary:hover:not([disabled]){background:var(--primary-600)}
.btn-ghost{color:var(--text);border-color:var(--border-strong)}
.btn-ghost:hover:not([disabled]){background:var(--primary-soft)}
.btn-danger{background:rgba(239,68,68,.12);color:var(--danger)}
.btn-danger:hover:not([disabled]){background:rgba(239,68,68,.22)}
.btn-ok{background:rgba(16,185,129,.14);color:var(--ok)}
.btn-sm{min-height:34px;padding:0 .8rem;font-size:.82rem}
.btn-block{width:100%}
.btn-icon{min-width:38px;padding:0}

input:not([type=checkbox]):not([type=radio]):not([type=range]):not([type=color]):not([type=file]),select,textarea{width:100%;min-height:44px;padding:.55rem .85rem;border:1px solid var(--border-strong);border-radius:var(--radius-sm);background:var(--surface);color:var(--text);font-size:16px}
textarea{resize:vertical;min-height:76px}
input:focus,select:focus,textarea:focus{outline:none;border-color:var(--primary);box-shadow:0 0 0 3px var(--primary-soft)}
label.lbl{display:block;font-size:.82rem;color:var(--muted);margin-bottom:.35rem;font-weight:600}

.chips{display:flex;gap:.5rem;overflow-x:auto;scrollbar-width:none;padding:.1rem 0;-webkit-overflow-scrolling:touch}
.chips::-webkit-scrollbar{display:none}
.chip{flex-shrink:0;min-height:36px;padding:0 1rem;border-radius:999px;border:1px solid var(--border-strong);background:var(--surface);color:var(--muted);font-weight:600;font-size:.88rem;display:inline-flex;align-items:center;gap:.35rem}
.chip.active{background:var(--primary);color:var(--on-primary);border-color:var(--primary)}

.badge{display:inline-flex;align-items:center;padding:.1rem .65rem;border-radius:999px;font-size:.74rem;font-weight:700;white-space:nowrap}
.st-new{background:rgba(245,158,11,.16);color:#d97706}
.st-preparing{background:rgba(59,130,246,.16);color:#3b82f6}
.st-ready{background:rgba(16,185,129,.16);color:#10b981}
.st-delivered{background:rgba(127,127,127,.18);color:var(--muted)}
.st-cancelled{background:rgba(239,68,68,.16);color:#ef4444}

.empty{text-align:center;padding:2.5rem 1rem;color:var(--muted);font-size:.9rem}

.modal{position:fixed;inset:0;z-index:200;display:none;align-items:flex-end;justify-content:center;background:rgba(10,10,10,.5);backdrop-filter:blur(3px);-webkit-backdrop-filter:blur(3px)}
.modal.show{display:flex}
.sheet{width:100%;max-width:560px;max-height:92vh;max-height:92dvh;overflow-y:auto;background:var(--surface);color:var(--text);border-radius:var(--radius-lg) var(--radius-lg) 0 0;padding:1.2rem 1.2rem calc(1.2rem + var(--safe-b));animation:sheetUp .22s ease-out;overscroll-behavior:contain}
.sheet-head{display:flex;align-items:center;justify-content:space-between;gap:.5rem;margin-bottom:1rem}
.sheet-head h2,.sheet-head h3{font-size:1.1rem;font-weight:700}
@media(min-width:640px){.modal{align-items:center;padding:1rem}.sheet{border-radius:var(--radius-lg)}}
@keyframes sheetUp{from{transform:translateY(24px);opacity:0}to{transform:none;opacity:1}}

.toast{position:fixed;top:calc(.9rem + var(--safe-t));left:50%;transform:translateX(-50%);max-width:92vw;background:#1c1917;color:#fff;padding:.7rem 1.2rem;border-radius:var(--radius-sm);font-size:.9rem;font-weight:600;z-index:400;display:none;box-shadow:0 8px 28px rgba(0,0,0,.25)}
.toast.show{display:block;animation:toastIn .25s ease-out}
.toast.err{background:#b91c1c}
.toast.ok{background:#047857}
@keyframes toastIn{from{opacity:0;transform:translate(-50%,-10px)}to{opacity:1;transform:translate(-50%,0)}}

.pbar{height:6px;border-radius:999px;background:var(--border);overflow:hidden}
.pbar>i{display:block;height:100%;width:0;background:var(--primary);border-radius:999px;transition:width .15s linear}

.site-footer{margin-top:auto;padding:1.2rem 1rem 1.4rem;text-align:center;font-size:.76rem;color:var(--muted);direction:ltr;letter-spacing:.05em;opacity:.85}
.site-footer b{font-weight:700;color:var(--text);opacity:.8}

body.auth{background:radial-gradient(90% 55% at 85% -5%,var(--primary-glow),transparent 62%),radial-gradient(70% 45% at 0% 100%,var(--primary-soft),transparent 60%),var(--bg)}
.auth-box{width:100%;max-width:380px;margin:auto;padding:1.2rem}
.auth-logo img{width:100%;height:100%;object-fit:cover;border-radius:50%}
.auth-card{background:var(--surface);border:1px solid var(--border);border-radius:calc(var(--radius-lg) + 4px);padding:2rem 1.5rem;box-shadow:0 24px 60px -20px rgba(0,0,0,.25);animation:rise .5s both}
@keyframes rise{from{opacity:0;transform:translateY(14px)}to{opacity:1;transform:none}}
.auth-card h1{font-size:1.25rem;text-align:center;margin-bottom:.2rem}
.auth-card .sub{text-align:center;color:var(--muted);font-size:.84rem;margin-bottom:1.3rem}
.auth-card .field{margin-bottom:.8rem}
.auth-card .msg{color:var(--danger);text-align:center;margin-top:.8rem;font-size:.84rem;min-height:1.2em}
.auth-logo{width:64px;height:64px;border-radius:50%;background:var(--primary-soft);color:var(--primary);display:flex;align-items:center;justify-content:center;margin:0 auto .9rem;overflow:hidden;box-shadow:0 0 0 5px var(--primary-soft)}
.auth-logo .ic{width:26px;height:26px}
@media(prefers-reduced-motion:reduce){*{animation:none!important;transition:none!important}}
"""

SHARED_JS = r"""
'use strict';
const $=function(id){return document.getElementById(id);};
const esc=function(s){return String(s==null?'':s).replace(/[&<>"']/g,function(c){return {'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c];});};
const fmt=function(n){return Number(n||0).toLocaleString('fa-IR');};
const ic=function(n){return '<svg class="ic" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'+(ICONS[n]||'')+'</svg>';};
let _toastT=null;
function toast(msg,ok){
  const t=$('toast');if(!t)return;
  t.textContent=msg;
  t.className='toast show'+(ok===true?' ok':(ok===false?' err':''));
  clearTimeout(_toastT);
  _toastT=setTimeout(function(){t.className='toast';},2600);
}
function openModal(id){const m=$(id);if(m){m.classList.add('show');document.body.style.overflow='hidden';}}
function closeModal(id){
  const m=$(id);if(m)m.classList.remove('show');
  if(!document.querySelector('.modal.show'))document.body.style.overflow='';
}
document.addEventListener('click',function(e){
  if(e.target.classList&&e.target.classList.contains('modal')){closeModal(e.target.id);}
});
document.addEventListener('keydown',function(e){
  if(e.key==='Escape'){document.querySelectorAll('.modal.show').forEach(function(m){closeModal(m.id);});}
});
function statusLabel(s){const m={new:'جدید',preparing:'در حال آماده‌سازی',ready:'آماده',delivered:'تحویل شده',cancelled:'لغو شده'};return m[s]||s;}
function fa(s){return String(s==null?'':s).replace(/\d/g,function(d){return '۰۱۲۳۴۵۶۷۸۹'[d];});}
/* «چند وقت پیش» — ورودی: ثانیه‌ی سپری‌شده طبق ساعت سرور. هیچ‌جا از ساعت یا منطقه‌ی زمانی گوشی استفاده نمی‌شود. */
function ageText(sec){
  const s=Math.max(0,Math.floor(sec));
  if(s<10)return 'هم‌اکنون';
  if(s<60)return fmt(s)+' ثانیه پیش';
  if(s<3600)return fmt(Math.floor(s/60))+' دقیقه پیش';
  if(s<86400)return fmt(Math.floor(s/3600))+' ساعت پیش';
  return fmt(Math.floor(s/86400))+' روز پیش';
}
"""


def js_const(name, value):
    s = json.dumps(value, ensure_ascii=True).replace('</', '<\\/')
    return "const %s=%s;\n" % (name, s)


def esc(s):
    return html.escape(str(s if s is not None else ''), quote=True)


def logo_img(cfg, cls='logo-img'):
    u = logo_url(cfg)
    return ('<img class="%s" src="%s" alt="">' % (cls, esc(u))) if u else ''


def build_page(title, body, css='', js='', cfg=None, scope='full', head_js='', body_class='', js2=''):
    """قالب مشترک همه‌ی صفحات؛ فوتر «powered by elexify» همیشه در همین‌جا اضافه می‌شود."""
    cfg = cfg or load_config()
    t = sanitize_theme(cfg.get('theme'))
    js_all = js_const('ICONS', ICONS) + head_js + SHARED_JS + js
    lu = logo_url(cfg)
    fav = ('<link rel="icon" href="' + esc(lu) + '"><link rel="apple-touch-icon" href="' + esc(lu) + '">\n') if lu else ''
    cls = (' class="' + esc(body_class) + '"') if body_class else ''
    return (
        '<!DOCTYPE html>\n<html lang="fa" dir="rtl"><head>\n'
        '<meta charset="utf-8">\n'
        '<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">\n'
        + '<meta name="theme-color" content="' + esc(t['header_bg']) + '">\n'
        + '<title>' + esc(title) + '</title>\n'
        + fav
        + '<style>' + BASE_CSS + theme_css(t, scope) + css + '</style>\n'
        + '</head><body' + cls + '>\n' + body + '\n' + FOOTER_HTML + '\n'
        + '<div class="toast" id="toast"></div>\n'
        + '<script>' + js_all + '</script>\n'
        + (('<script>' + js2 + '</script>\n') if js2 else '')
        + '</body></html>'
    )


def message_page(heading, text, cfg=None):
    css = ".msgbox{margin:auto;text-align:center;padding:2rem 1.2rem;max-width:420px}.msgbox h1{font-size:1.3rem;margin-bottom:.5rem}.msgbox p{color:var(--muted)}"
    body = '<div class="msgbox"><h1>' + esc(heading) + '</h1><p>' + esc(text) + '</p></div>'
    return build_page(heading, body, css=css, cfg=cfg)


# ===============================
# Customer page
# ===============================
CUSTOMER_CSS = r"""
body{padding-bottom:calc(108px + var(--safe-b))}
@keyframes rise{from{opacity:0;transform:translateY(16px)}to{opacity:1;transform:none}}
@keyframes pop{from{opacity:0;transform:scale(.6)}to{opacity:1;transform:none}}
@keyframes float{0%,100%{transform:translateY(0)}50%{transform:translateY(-5px)}}
@keyframes shimmer{from{background-position:200% 0}to{background-position:-200% 0}}
@keyframes bump{40%{transform:scale(1.1)}}
@keyframes ping{0%{box-shadow:0 0 0 0 rgba(16,185,129,.6)}100%{box-shadow:0 0 0 8px rgba(16,185,129,0)}}

.hero{position:relative;isolation:isolate;overflow:hidden;background:var(--header-bg);color:var(--header-text);padding:calc(2.1rem + var(--safe-t)) 0 3.6rem;text-align:center;border-radius:0 0 36px 36px}
.hero-bg{position:absolute;inset:-40px;z-index:-3;background-size:cover;background-position:center;filter:blur(30px) saturate(1.4);opacity:.38;transform:scale(1.15)}
.hero::before{content:"";position:absolute;inset:0;z-index:-2;background:radial-gradient(85% 100% at 92% -10%,var(--primary-glow),transparent 62%),radial-gradient(65% 80% at 0% 110%,var(--primary-soft),transparent 66%)}
.hero::after{content:"";position:absolute;inset:0;z-index:-1;background-image:radial-gradient(rgba(127,127,127,.22) 1px,transparent 1.4px);background-size:20px 20px;-webkit-mask-image:linear-gradient(to bottom,#000,transparent 85%);mask-image:linear-gradient(to bottom,#000,transparent 85%)}
.logo{position:relative;width:var(--logo-size);height:var(--logo-size);margin:0 auto 1.1rem;border-radius:var(--logo-radius);background:var(--surface);padding:6px;box-shadow:0 0 0 5px rgba(127,127,127,.2),0 22px 44px -12px rgba(0,0,0,.6);animation:pop .8s cubic-bezier(.2,1.4,.4,1) both,float 6s ease-in-out 1.2s infinite}
.logo img{width:100%;height:100%;object-fit:cover;border-radius:inherit;display:block}
.logo.free{background:none;padding:0;box-shadow:none;width:auto;height:var(--logo-size);border-radius:0;filter:drop-shadow(0 14px 24px rgba(0,0,0,.5))}
.logo.free img{width:auto;max-width:min(78vw,340px);object-fit:contain;border-radius:0}
.logo.mono{display:flex;align-items:center;justify-content:center;padding:0;font-size:calc(var(--logo-size)*.44);font-weight:800;background:linear-gradient(135deg,var(--primary),var(--primary-600));color:var(--on-primary)}
.hero h1{font-size:var(--fs-title);font-weight:800;line-height:1.4;letter-spacing:-.01em;animation:rise .7s .15s both}
.hero p{font-size:var(--fs-sub);opacity:.82;margin-top:.3rem;animation:rise .7s .25s both}
.tchip{display:inline-flex;align-items:center;gap:.5rem;margin-top:1rem;padding:.3rem 1rem;border-radius:999px;font-size:.82rem;font-weight:700;background:rgba(127,127,127,.22);backdrop-filter:blur(8px);animation:rise .7s .35s both}
.tchip i{width:8px;height:8px;border-radius:50%;background:#10b981;animation:ping 1.8s infinite}

.finder{position:relative;z-index:45;margin-top:-1.75rem}
.search{display:flex;align-items:center;gap:.6rem;background:var(--surface);border:1px solid var(--border);border-radius:999px;padding:0 1.1rem;box-shadow:0 16px 36px -14px rgba(0,0,0,.35)}
.search:focus-within{border-color:var(--primary);box-shadow:0 16px 36px -14px var(--primary-glow),0 0 0 3px var(--primary-soft)}
.search .ic{color:var(--muted);width:1.25em;height:1.25em}
.search input{border:0!important;outline:0!important;box-shadow:none!important;background:transparent!important;min-height:52px!important;padding:0!important}
.sticky{position:sticky;top:0;z-index:40;margin-top:.9rem;background:var(--bg-glass);-webkit-backdrop-filter:blur(16px) saturate(1.5);backdrop-filter:blur(16px) saturate(1.5);border-bottom:1px solid var(--border);padding:.65rem 0}
.sticky .chip{min-height:38px;background:var(--surface);box-shadow:0 1px 2px rgba(0,0,0,.05);transition:.2s}
.sticky .chip.active{background:var(--primary);color:var(--on-primary);border-color:var(--primary);box-shadow:0 8px 18px -6px var(--primary-glow)}

.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:.85rem;padding:.6rem 0 1.6rem}
@media(min-width:640px){.grid{grid-template-columns:repeat(auto-fill,minmax(220px,1fr));gap:1.2rem}}
.sec{grid-column:1/-1;display:flex;align-items:center;gap:.7rem;margin:1rem 0 .1rem;font-size:1.12rem;font-weight:800}
.sec span::before{content:"";display:inline-block;width:6px;height:1.05em;border-radius:3px;background:var(--primary);margin-inline-end:.55rem;vertical-align:-.17em}
.sec em{font-style:normal;font-size:.72rem;font-weight:700;color:var(--primary);background:var(--primary-soft);padding:.05rem .65rem;border-radius:999px}
.sec::after{content:"";flex:1;height:1px;background:linear-gradient(to left,transparent,var(--border-strong))}
.mcard{position:relative;display:flex;flex-direction:column;background:var(--surface);border:1px solid var(--border);border-radius:var(--radius-lg);cursor:pointer;text-align:right;box-shadow:0 1px 2px rgba(0,0,0,.04);transition:transform .25s,box-shadow .25s,border-color .25s;animation:rise .6s both;animation-delay:calc(var(--i,0)*45ms)}
.mcard:hover{transform:translateY(-4px);box-shadow:0 22px 40px -16px rgba(0,0,0,.3);border-color:var(--border-strong)}
.mcard:active{transform:scale(.98)}
.mimg{position:relative;aspect-ratio:1/1;margin:.45rem .45rem 0;border-radius:calc(var(--radius-lg) - 6px);overflow:hidden;background:linear-gradient(135deg,var(--primary-soft),transparent);display:flex;align-items:center;justify-content:center;color:var(--primary)}
.mimg img{width:100%;height:100%;object-fit:cover;display:block;transition:transform .6s}
.mcard:hover .mimg img{transform:scale(1.08)}
@media(min-width:640px){.mimg{aspect-ratio:4/3}}
.mimg>.ic{width:2.4rem;height:2.4rem;opacity:.45}
.mimg .more{position:absolute;top:.5rem;right:.5rem;background:rgba(0,0,0,.5);-webkit-backdrop-filter:blur(6px);backdrop-filter:blur(6px);color:#fff;font-size:.7rem;font-weight:700;padding:.05rem .6rem;border-radius:999px;display:flex;align-items:center;gap:.3rem}
.mimg .more .ic{width:.85rem;height:.85rem}
.qadd{position:absolute;bottom:.55rem;left:.55rem;width:40px;height:40px;border-radius:50%;background:var(--primary);color:var(--on-primary);display:flex;align-items:center;justify-content:center;box-shadow:0 10px 20px -6px var(--primary-glow);transition:transform .2s}
.qadd:hover{transform:scale(1.1)}.qadd:active{transform:scale(.9)}
.qadd .ic{width:1.3rem;height:1.3rem}
.mbody{padding:.65rem .9rem .9rem}
.mname{font-size:var(--fs-item);font-weight:800;line-height:1.5}
.mdesc{font-size:.76rem;color:var(--muted);line-height:1.6;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden;min-height:2.4em;margin:.1rem 0 .45rem}
.mprice{display:flex;align-items:baseline;gap:.3rem;color:var(--primary);font-weight:800;font-size:1rem}
.mprice small{font-size:.7rem;font-weight:600;color:var(--muted)}
.sk{border-radius:var(--radius-lg);aspect-ratio:3/4;background:linear-gradient(100deg,var(--border) 30%,var(--primary-soft) 50%,var(--border) 70%);background-size:200% 100%;animation:shimmer 1.4s infinite linear}

.dock{position:fixed;left:50%;transform:translateX(-50%);bottom:calc(.75rem + var(--safe-b));width:min(calc(100% - 1.4rem),560px);z-index:90;background:var(--bg-glass);-webkit-backdrop-filter:blur(20px) saturate(1.6);backdrop-filter:blur(20px) saturate(1.6);border:1px solid var(--border-strong);border-radius:28px;padding:.45rem;box-shadow:0 22px 50px -14px rgba(0,0,0,.45)}
.dock-in{display:flex;gap:.4rem;align-items:stretch}
.dk{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:.05rem;min-height:54px;min-width:68px;padding:0 .8rem;border-radius:20px;color:var(--muted);font-size:.7rem;font-weight:700;transition:.2s}
.dk .ic{width:1.35rem;height:1.35rem}
.dk:disabled{opacity:.5}
.dk:hover:not(:disabled){background:var(--primary-soft);color:var(--primary)}
.dk-cart{flex:1;flex-direction:row;gap:.6rem;background:var(--primary)!important;color:var(--on-primary)!important;font-size:.95rem;box-shadow:0 12px 26px -8px var(--primary-glow)}
.dk-cart:hover{background:var(--primary-600)!important}
.dk-cart.bump{animation:bump .4s}
.dk-cart .cnt{background:var(--on-primary);color:var(--primary);min-width:1.7rem;height:1.7rem;border-radius:999px;display:inline-flex;align-items:center;justify-content:center;font-size:.8rem;padding:0 .4rem}
.dk-cart .tot{opacity:.92;font-size:.82rem;font-weight:700}

.sheet .grab{width:42px;height:4px;border-radius:99px;background:var(--border-strong);margin:-.4rem auto .9rem}
.gal-wrap{position:relative;margin-bottom:1rem}
.gal{display:flex;overflow-x:auto;scroll-snap-type:x mandatory;border-radius:var(--radius-lg);scrollbar-width:none;background:var(--primary-soft)}
.gal::-webkit-scrollbar{display:none}
.gal img{flex:0 0 100%;scroll-snap-align:center;aspect-ratio:4/3;object-fit:cover}
.gal-ph{aspect-ratio:16/9;border-radius:var(--radius-lg);background:linear-gradient(135deg,var(--primary-soft),transparent);display:flex;align-items:center;justify-content:center;color:var(--primary)}
.gal-ph .ic{width:3rem;height:3rem;opacity:.5}
.x-float{position:absolute;top:.7rem;left:.7rem;z-index:3;width:38px;height:38px;border-radius:50%;background:rgba(0,0,0,.5);-webkit-backdrop-filter:blur(8px);backdrop-filter:blur(8px);color:#fff;display:flex;align-items:center;justify-content:center}
.dots{display:flex;justify-content:center;gap:.35rem;margin-top:.6rem}
.dots i{width:6px;height:6px;border-radius:50%;background:var(--border-strong);transition:.25s}
.dots i.on{background:var(--primary);width:18px;border-radius:99px}
.i-head{display:flex;justify-content:space-between;align-items:flex-start;gap:.8rem}
.i-title{font-size:1.2rem;font-weight:800;line-height:1.5}
.i-price{background:var(--primary-soft);color:var(--primary);padding:.15rem .9rem;border-radius:999px;font-weight:800;white-space:nowrap;font-size:.95rem}
.i-desc{color:var(--muted);font-size:.9rem;margin:.5rem 0 .9rem;white-space:pre-line}
.stepper{display:inline-flex;align-items:center;border:1px solid var(--border-strong);border-radius:999px;background:var(--surface)}
.stepper button{width:40px;height:40px;display:flex;align-items:center;justify-content:center;border-radius:50%}
.stepper button:hover{background:var(--primary-soft)}
.stepper span{min-width:2rem;text-align:center;font-weight:800}
.add-row{display:flex;gap:.7rem;align-items:center;margin-top:1rem}
.add-row .btn{flex:1;min-height:52px;border-radius:999px;font-size:1rem;box-shadow:0 12px 24px -8px var(--primary-glow)}

.cl{display:flex;gap:.7rem;align-items:center;padding:.8rem 0;border-bottom:1px solid var(--border)}
.cl .ci{flex:1;min-width:0}
.cl .cn{font-weight:800;font-size:.95rem}
.cl .cnote{font-size:.76rem;color:var(--muted)}
.cl .cp{font-size:.82rem;color:var(--primary);font-weight:800;margin-top:.1rem}
.cl .stepper button{width:32px;height:32px}
.trow{display:flex;justify-content:space-between;padding:.35rem 0;font-size:.9rem;color:var(--muted)}
.trow.final{font-size:1.1rem;font-weight:800;color:var(--text);border-top:1px dashed var(--border-strong);margin-top:.4rem;padding-top:.8rem}
.ocard{border:1px solid var(--border);border-radius:var(--radius-lg);padding:1rem;margin-bottom:.8rem;background:var(--surface)}
.ocard .oh{display:flex;justify-content:space-between;align-items:center}
.ocard .ol{font-size:.85rem;color:var(--muted)}
.ocard .ot{margin-top:.5rem;font-weight:800;color:var(--primary)}
.track{display:flex;gap:.3rem;margin:.7rem 0 .5rem}
.track i{flex:1;height:5px;border-radius:99px;background:var(--border-strong);transition:.4s}
.track i.on{background:var(--primary)}
.big-empty{display:flex;flex-direction:column;align-items:center;gap:.6rem;padding:2rem 1rem;color:var(--muted)}
.big-empty .ic{width:3rem;height:3rem;opacity:.4}
.loy-bar{display:flex;align-items:center;gap:.75rem;width:100%;margin-top:.9rem;padding:.7rem .9rem;background:var(--surface);border:1px solid var(--border);border-radius:var(--radius-lg);cursor:pointer;text-align:right;box-shadow:0 1px 2px rgba(0,0,0,.04);animation:rise .5s both}
.loy-bar:hover{border-color:var(--border-strong)}
.loy-bar .li{width:40px;height:40px;border-radius:50%;background:var(--primary-soft);color:var(--primary);display:flex;align-items:center;justify-content:center;flex:none}
.loy-bar .li .ic{width:1.3rem;height:1.3rem}
.loy-bar .lt{flex:1;min-width:0;font-size:.88rem;font-weight:800;line-height:1.6}
.loy-bar .lt small{display:block;color:var(--muted);font-weight:600;font-size:.76rem}
.loy-bar>.ic{color:var(--muted);flex:none}
.loy-bar.win{border-color:var(--primary);background:var(--primary-soft)}
.loy-box{background:var(--primary-soft);border-radius:var(--radius);padding:.9rem 1rem;margin-bottom:.8rem}
.loy-box .who{font-weight:800;font-size:1rem}
.loy-box .sub{font-size:.8rem;color:var(--muted)}
.loy-big{font-size:1.05rem;font-weight:800;color:var(--primary);margin-top:.4rem}
.loy-dots{display:flex;gap:.35rem;flex-wrap:wrap;margin:.7rem 0 .2rem}
.loy-dots i{width:26px;height:26px;border-radius:50%;border:2px solid var(--border-strong);display:inline-flex;align-items:center;justify-content:center;font-style:normal;color:var(--on-primary)}
.loy-dots i.on{background:var(--primary);border-color:var(--primary)}
.loy-dots i .ic{width:.85rem;height:.85rem}
.loy-rules{font-size:.8rem;color:var(--muted);line-height:1.95;margin:.4rem 0 .9rem}
.loy-f{margin-bottom:.7rem}
.loy-f input.ltr{direction:ltr;text-align:left}
.loy-msg{color:var(--danger);font-size:.84rem;min-height:1.3em;text-align:center;margin:.2rem 0 .4rem}
.loy-cta{display:flex;justify-content:space-between;align-items:center;gap:.6rem;padding:.6rem .8rem;border:1px dashed var(--border-strong);border-radius:var(--radius);font-size:.82rem;margin-top:.7rem}
.trow.disc{color:#059669;font-weight:700}
"""

CUSTOMER_JS = r"""
let menuData=[],cart=[],currentItem=null,searchQuery='',activeCategory='all',orderNoteVal='';
const CART_KEY='cafe_cart_'+TABLE_ID;
function loadCart(){try{cart=JSON.parse(localStorage.getItem(CART_KEY)||'[]')||[];}catch(e){cart=[];}}
function saveCart(){try{localStorage.setItem(CART_KEY,JSON.stringify(cart));}catch(e){}}
function imgUrl(it,fn){return '/media/menu/'+encodeURIComponent(it.id)+'/'+encodeURIComponent(fn);}
const STEP={new:1,preparing:2,ready:3,delivered:4};

async function loadMenu(){
  const g=$('menuGrid');
  g.innerHTML='<div class="sk"></div><div class="sk"></div><div class="sk"></div><div class="sk"></div>';
  try{
    const r=await fetch('/api/menu');
    const d=await r.json();
    if(!r.ok||!d.success){g.innerHTML='<div class="empty" style="grid-column:1/-1">منو در دسترس نیست</div>';return;}
    menuData=d.menu||[];
    const byId={};menuData.forEach(function(m){byId[m.id]=m;});
    cart=cart.filter(function(x){return byId[x.id];});
    cart.forEach(function(x){x.price=byId[x.id].price;x.name=byId[x.id].name;});
    saveCart();updateDock(false);
    renderTabs();renderMenu();
  }catch(e){g.innerHTML='<div class="empty" style="grid-column:1/-1">خطا در بارگذاری منو</div>';}
}
function renderTabs(){
  const cats=['all'],seen={};
  menuData.forEach(function(i){const c=i.category||'عمومی';if(!seen[c]){seen[c]=1;cats.push(c);}});
  $('tabs').innerHTML=cats.map(function(c){
    return '<button class="chip'+(c===activeCategory?' active':'')+'" data-cat="'+esc(c)+'">'+(c==='all'?'همه':esc(c))+'</button>';
  }).join('');
}
function cardHTML(it,idx){
  const n=(it.images||[]).length;
  const img=n?'<img loading="lazy" alt="" src="'+imgUrl(it,it.images[0])+'">':ic('utensils');
  const more=n>1?'<span class="more">'+ic('image')+fmt(n)+'</span>':'';
  return '<article class="mcard" data-id="'+esc(it.id)+'" style="--i:'+Math.min(idx,14)+'"><div class="mimg">'+img+more+
    '<button class="qadd" data-quick="'+esc(it.id)+'" aria-label="افزودن سریع">'+ic('plus')+'</button></div>'+
    '<div class="mbody"><div class="mname">'+esc(it.name)+'</div><div class="mdesc">'+esc(it.description||'')+'</div>'+
    '<div class="mprice">'+fmt(it.price)+'<small>'+esc(CURRENCY)+'</small></div></div></article>';
}
function renderMenu(){
  const g=$('menuGrid');
  let items=activeCategory==='all'?menuData:menuData.filter(function(i){return (i.category||'عمومی')===activeCategory;});
  if(searchQuery){
    const q=searchQuery.toLowerCase();
    items=items.filter(function(i){return (i.name||'').toLowerCase().indexOf(q)>=0||(i.description||'').toLowerCase().indexOf(q)>=0;});
  }
  if(!items.length){g.innerHTML='<div class="big-empty" style="grid-column:1/-1">'+ic('search')+'<div>آیتمی یافت نشد</div></div>';return;}
  let idx=0,h='';
  if(activeCategory==='all'&&!searchQuery){
    const groups={},order=[];
    items.forEach(function(i){const c=i.category||'عمومی';if(!groups[c]){groups[c]=[];order.push(c);}groups[c].push(i);});
    order.forEach(function(c){
      h+='<h2 class="sec"><span>'+esc(c)+'</span><em>'+fmt(groups[c].length)+'</em></h2>';
      groups[c].forEach(function(i){h+=cardHTML(i,idx++);});
    });
  }else{items.forEach(function(i){h+=cardHTML(i,idx++);});}
  g.innerHTML=h;
}

function openItem(id){
  const it=menuData.find(function(x){return x.id===id;});if(!it)return;
  currentItem={id:it.id,name:it.name,price:it.price,qty:1};
  const imgs=it.images||[];
  const media=imgs.length
    ?'<div class="gal" id="gal">'+imgs.map(function(f){return '<img alt="" src="'+imgUrl(it,f)+'">';}).join('')+'</div>'+
      (imgs.length>1?'<div class="dots" id="dots">'+imgs.map(function(_,i){return '<i class="'+(i===0?'on':'')+'"></i>';}).join('')+'</div>':'')
    :'<div class="gal-ph">'+ic('utensils')+'</div>';
  $('itemBody').innerHTML=
    '<div class="grab"></div><div class="gal-wrap"><button class="x-float" data-act="close-item" aria-label="بستن">'+ic('x')+'</button>'+media+'</div>'+
    '<div class="i-head"><div class="i-title">'+esc(it.name)+'</div><div class="i-price">'+fmt(it.price)+' '+esc(CURRENCY)+'</div></div>'+
    (it.description?'<div class="i-desc">'+esc(it.description)+'</div>':'<div style="height:.7rem"></div>')+
    '<textarea id="itemNote" placeholder="یادداشت (مثلاً: بدون پیاز)" rows="2" maxlength="200"></textarea>'+
    '<div class="add-row"><div class="stepper"><button data-act="qty-minus" aria-label="کم">'+ic('minus')+'</button><span id="qtyDisplay">1</span><button data-act="qty-plus" aria-label="زیاد">'+ic('plus')+'</button></div>'+
    '<button class="btn btn-primary" id="addBtn" data-act="add-cart"></button></div>';
  updateAddBtn();
  const gl=$('gal');
  if(gl&&imgs.length>1){
    gl.addEventListener('scroll',function(){
      const i=Math.round(Math.abs(gl.scrollLeft)/Math.max(1,gl.clientWidth));
      document.querySelectorAll('#dots i').forEach(function(d,k){d.classList.toggle('on',k===i);});
    });
  }
  openModal('itemModal');
}
function updateAddBtn(){
  const b=$('addBtn');if(!b||!currentItem)return;
  b.innerHTML=ic('plus')+' افزودن · '+fmt(currentItem.price*currentItem.qty)+' '+esc(CURRENCY);
  const q=$('qtyDisplay');if(q)q.textContent=fmt(currentItem.qty);
}
function pushToCart(it,qty,note){
  const ex=cart.find(function(x){return x.id===it.id&&x.note===note;});
  if(ex)ex.qty=Math.min(50,ex.qty+qty);
  else cart.push({id:it.id,name:it.name,price:it.price,qty:qty,note:note});
  saveCart();updateDock(true);
}
function addToCart(){
  const noteEl=$('itemNote');
  pushToCart(currentItem,currentItem.qty,noteEl?(noteEl.value||'').trim():'');
  closeModal('itemModal');toast('به سبد اضافه شد',true);
}
function quickAdd(id){
  const it=menuData.find(function(x){return x.id===id;});if(!it)return;
  pushToCart(it,1,'');toast(it.name+' اضافه شد',true);
}
function cartSums(){
  const sub=cart.reduce(function(s,x){return s+x.qty*x.price;},0);
  const disc=loyDiscount(sub);
  const base=sub-disc;
  const tax=ENABLE_TAX?Math.round(base*TAX_PERCENT/100):0;
  const service=ENABLE_SERVICE?Math.round(base*SERVICE_PERCENT/100):0;
  return {sub:sub,disc:disc,tax:tax,service:service,total:base+tax+service};
}
function updateDock(anim){
  const n=cart.reduce(function(s,x){return s+x.qty;},0);
  $('cartCount').textContent=fmt(n);
  $('cartTotal').textContent=n?fmt(cartSums().total)+' '+CURRENCY:'';
  if(anim){const b=document.querySelector('.dk-cart');b.classList.remove('bump');void b.offsetWidth;b.classList.add('bump');}
}
function renderCart(){
  const b=$('cartBody');
  if(!cart.length){b.innerHTML='<div class="big-empty">'+ic('bag')+'<div>سبد خرید خالی است</div></div>';$('submitBtn').classList.add('hide');return;}
  $('submitBtn').classList.remove('hide');
  let h='';
  cart.forEach(function(x,i){
    h+='<div class="cl"><div class="ci"><div class="cn">'+esc(x.name)+'</div>'+(x.note?'<div class="cnote">'+esc(x.note)+'</div>':'')+
      '<div class="cp">'+fmt(x.price*x.qty)+' '+esc(CURRENCY)+'</div></div>'+
      '<div class="stepper"><button data-act="c-minus" data-i="'+i+'" aria-label="کم">'+ic(x.qty>1?'minus':'trash')+'</button><span>'+fmt(x.qty)+'</span><button data-act="c-plus" data-i="'+i+'" aria-label="زیاد">'+ic('plus')+'</button></div></div>';
  });
  const s=cartSums();
  h+='<div style="margin-top:.6rem"><div class="trow"><span>جمع اقلام</span><span>'+fmt(s.sub)+' '+esc(CURRENCY)+'</span></div>';
  if(s.disc)h+='<div class="trow disc"><span>تخفیف باشگاه ('+fmt(LOY.percent)+'٪)</span><span>−'+fmt(s.disc)+' '+esc(CURRENCY)+'</span></div>';
  if(ENABLE_TAX)h+='<div class="trow"><span>مالیات ('+fmt(TAX_PERCENT)+'٪)</span><span>'+fmt(s.tax)+' '+esc(CURRENCY)+'</span></div>';
  if(ENABLE_SERVICE)h+='<div class="trow"><span>هزینه سرویس ('+fmt(SERVICE_PERCENT)+'٪)</span><span>'+fmt(s.service)+' '+esc(CURRENCY)+'</span></div>';
  h+='<div class="trow final"><span>مبلغ قابل پرداخت</span><span>'+fmt(s.total)+' '+esc(CURRENCY)+'</span></div></div>'+loyCartNote()+
     '<textarea id="orderNote" style="margin-top:.8rem" placeholder="یادداشت کلی سفارش…" rows="2" maxlength="300">'+esc(orderNoteVal)+'</textarea>';
  b.innerHTML=h;
}
function showCart(){renderCart();openModal('cartModal');}
async function submitOrder(){
  if(!cart.length){toast('سبد خالی است',false);return;}
  const btn=$('submitBtn');btn.disabled=true;
  const items=cart.map(function(x){return {menu_item_id:x.id,qty:x.qty,note:x.note||''};});
  const noteEl=$('orderNote');
  const note=noteEl?(noteEl.value||'').trim():orderNoteVal;
  try{
    const r=await fetch('/api/order',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({table_id:TABLE_ID,items:items,note:note})});
    const d=await r.json();
    if(d.success){
      cart=[];orderNoteVal='';saveCart();updateDock(false);closeModal('cartModal');
      toast(d.reward_used?('سفارش ثبت شد؛ '+fmt(d.discount)+' '+CURRENCY+' تخفیف باشگاه اعمال شد'):'سفارش شما ثبت شد',true);
      loadMyOrders();openModal('ordersModal');loadLoyalty();
    }else toast(d.message||'خطا در ثبت سفارش',false);
  }catch(e){toast('خطا در ارتباط با سرور',false);}
  finally{btn.disabled=false;}
}
let callBusy=false;
async function callWaiter(){
  if(callBusy)return;
  callBusy=true;const btn=$('callBtn');btn.disabled=true;
  try{
    const r=await fetch('/api/call',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({table_id:TABLE_ID,table_name:TABLE_NAME})});
    const d=await r.json();
    toast(d.message||(d.success?'درخواست ارسال شد':'خطا در ارسال درخواست'),!!d.success);
  }catch(e){toast('خطا در ارتباط با سرور',false);}
  finally{setTimeout(function(){callBusy=false;btn.disabled=false;},3000);}
}
async function loadMyOrders(){
  const b=$('ordersBody');
  try{
    const r=await fetch('/api/orders/table/'+encodeURIComponent(TABLE_ID));
    const d=await r.json();
    if(!d.success||!d.orders.length){b.innerHTML='<div class="big-empty">'+ic('list')+'<div>هنوز سفارشی ثبت نشده</div></div>';return;}
    b.innerHTML=d.orders.map(function(o){
      const items=o.items.map(function(i){return '<div class="ol">• '+esc(i.name)+' × '+fmt(i.qty)+(i.note?' <span>('+esc(i.note)+')</span>':'')+'</div>';}).join('');
      const st=STEP[o.status]||0;
      const track=o.status==='cancelled'?'':'<div class="track">'+[1,2,3,4].map(function(k){return '<i class="'+(k<=st?'on':'')+'"></i>';}).join('')+'</div>';
      return '<div class="ocard"><div class="oh"><strong>سفارش #'+esc(String(o.id).slice(-4))+'</strong><span class="ol">'+esc(fa(o.created_time||''))+'</span><span class="badge st-'+esc(o.status)+'">'+esc(statusLabel(o.status))+'</span></div>'+track+items+
        (o.discount?'<div class="ol" style="color:#059669">تخفیف باشگاه: −'+fmt(o.discount)+' '+esc(CURRENCY)+'</div>':'')+'<div class="ot">'+fmt(o.total)+' '+esc(CURRENCY)+'</div></div>';
    }).join('');
  }catch(e){b.innerHTML='<div class="empty">خطا در بارگذاری سفارش‌ها</div>';}
}

/* ---------- باشگاه مشتریان ---------- */
let LOY={enabled:false,logged_in:false,percent:0,orders:0,max_discount:0,one_per_day:true,pin_len:4,customer:null},loyTab='login';
function loyDiscount(sub){
  const c=LOY.customer;
  if(!LOY.enabled||!LOY.logged_in||!c||!(c.rewards>0)||sub<=0)return 0;
  let d=Math.round(sub*LOY.percent/100);
  if(LOY.max_discount>0)d=Math.min(d,LOY.max_discount);
  return Math.max(0,Math.min(d,sub));
}
function loyCartNote(){
  if(!LOY.enabled)return '';
  if(!LOY.logged_in)return '<div class="loy-cta"><span>عضو باشگاه شوید: بعد از هر '+fmt(LOY.orders)+' سفارش، '+fmt(LOY.percent)+'٪ تخفیف بگیرید</span><button class="btn btn-ghost btn-sm" data-act="loy-open">ورود / ثبت‌نام</button></div>';
  const c=LOY.customer||{};
  if(c.rewards>0)return '';
  return '<div class="loy-cta"><span>'+fmt(c.remaining)+' سفارش تحویل‌شده‌ی دیگر تا تخفیف '+fmt(LOY.percent)+'٪ بعدی</span></div>';
}
async function loadLoyalty(){
  try{
    const r=await fetch('/api/loyalty/status');
    const d=await r.json();
    if(!d||!d.success)return;
    LOY=Object.assign({enabled:false,logged_in:false,customer:null,pin_len:4},d);
  }catch(e){return;}
  renderLoyBar();updateDock(false);
  const lm=$('loyModal');if(lm&&lm.classList.contains('show'))renderLoyModal();
  const cm=$('cartModal');if(cm&&cm.classList.contains('show'))renderCart();
}
function renderLoyBar(){
  const b=$('loyBar');if(!b)return;
  if(!LOY.enabled){b.className='loy-bar hide';return;}
  const c=LOY.customer;
  if(!LOY.logged_in||!c){
    b.className='loy-bar';
    b.innerHTML='<span class="li">'+ic('star')+'</span><span class="lt">باشگاه مشتریان<small>بعد از هر '+fmt(LOY.orders)+' سفارش، '+fmt(LOY.percent)+'٪ تخفیف بگیرید — ورود / ثبت‌نام</small></span>'+ic('chevron');
  }else if(c.rewards>0){
    b.className='loy-bar win';
    b.innerHTML='<span class="li">'+ic('star')+'</span><span class="lt">'+fmt(LOY.percent)+'٪ تخفیف برای سفارش بعدی شما فعال است<small>هنگام ثبت سفارش خودکار اعمال می‌شود</small></span>'+ic('chevron');
  }else{
    b.className='loy-bar';
    b.innerHTML='<span class="li">'+ic('star')+'</span><span class="lt">'+fmt(c.remaining)+' سفارش دیگر تا '+fmt(LOY.percent)+'٪ تخفیف<small>'+fmt(c.progress)+' از '+fmt(c.need)+' سفارش تحویل‌شده</small></span>'+ic('chevron');
  }
}
function renderLoyModal(){
  const b=$('loyBody');if(!b)return;
  if(!LOY.enabled){b.innerHTML='<div class="big-empty">'+ic('star')+'<div>باشگاه مشتریان فعال نیست</div></div>';return;}
  const rules='<div class="loy-rules">• بعد از هر '+fmt(LOY.orders)+' سفارش تحویل‌شده، سفارش بعدی شما '+fmt(LOY.percent)+'٪ تخفیف می‌گیرد'+(LOY.max_discount>0?' (حداکثر '+fmt(LOY.max_discount)+' '+esc(CURRENCY)+')':'')+'.<br>'+
    '• شناسایی شما با شماره موبایل و رمز است؛ از هر گوشی دیگری هم می‌توانید وارد شوید.'+(LOY.one_per_day?'<br>• در هر روز فقط یک سفارش در شمارش حساب می‌شود.':'')+'</div>';
  if(LOY.logged_in&&LOY.customer){
    const c=LOY.customer;
    let dots='';
    if(c.need<=24){dots='<div class="loy-dots">';for(let k=0;k<c.need;k++)dots+='<i class="'+(k<c.progress?'on':'')+'">'+(k<c.progress?ic('check'):'')+'</i>';dots+='</div>';}
    b.innerHTML='<div class="loy-box"><div class="who">'+esc(c.name||'مشتری باشگاه')+'</div><div class="sub"><bdi dir="ltr">'+esc(c.phone_masked)+'</bdi></div>'+
      (c.rewards>0?'<div class="loy-big">'+fmt(c.rewards)+' تخفیف '+fmt(LOY.percent)+'٪ آماده‌ی استفاده است</div>':'<div class="loy-big">'+fmt(c.remaining)+' سفارش دیگر تا تخفیف بعدی</div>')+
      dots+'<div class="sub">'+fmt(c.progress)+' از '+fmt(c.need)+' سفارش تحویل‌شده'+(c.visits?' · کل سفارش‌های تحویل‌شده: '+fmt(c.visits):'')+'</div></div>'+rules+
      '<button class="btn btn-ghost btn-block" data-act="loy-logout" style="min-height:46px;border-radius:999px">'+ic('logout')+' خروج از باشگاه</button>';
    return;
  }
  const reg=loyTab==='register',n=LOY.pin_len||4;
  b.innerHTML=rules+
    '<nav class="chips" style="margin-bottom:.9rem"><button class="chip'+(!reg?' active':'')+'" data-act="loy-tab" data-t="login">ورود</button><button class="chip'+(reg?' active':'')+'" data-act="loy-tab" data-t="register">ثبت‌نام</button></nav>'+
    '<div class="loy-f"><label class="lbl" for="loyPhone">شماره موبایل</label><input id="loyPhone" class="ltr" type="tel" inputmode="numeric" autocomplete="tel" placeholder="09123456789" maxlength="14"></div>'+
    (reg?'<div class="loy-f"><label class="lbl" for="loyName">نام (اختیاری)</label><input id="loyName" maxlength="40" autocomplete="name"></div>':'')+
    '<div class="loy-f"><label class="lbl" for="loyPin">'+(reg?'یک رمز ':'رمز ')+fmt(n)+' رقمی'+(reg?' برای خودتان انتخاب کنید':'')+'</label><input id="loyPin" class="ltr" type="password" inputmode="numeric" maxlength="'+n+'" autocomplete="'+(reg?'new-password':'current-password')+'" placeholder="••••"></div>'+
    (reg?'<div class="loy-rules" style="margin-top:-.2rem">این رمز را فراموش نکنید؛ برای ورود از گوشی دیگر لازم است. در صورت فراموشی، مدیر کافه می‌تواند آن را ریست کند.</div>':'')+
    '<div class="loy-msg" id="loyMsg"></div>'+
    '<button class="btn btn-primary btn-block" id="loySubmit" data-act="loy-submit" style="min-height:50px;border-radius:999px;font-size:1rem">'+ic('check')+' '+(reg?'ثبت‌نام و ورود':'ورود')+'</button>';
}
async function loySubmit(){
  const phoneEl=$('loyPhone'),pinEl=$('loyPin'),msg=$('loyMsg'),btn=$('loySubmit');
  if(!phoneEl||!pinEl)return;
  const phone=(phoneEl.value||'').trim(),pin=(pinEl.value||'').trim();
  msg.textContent='';
  if(!phone||!pin){msg.textContent='شماره موبایل و رمز را وارد کنید';return;}
  const body={phone:phone,pin:pin};
  if(loyTab==='register'){const nm=$('loyName');body.name=nm?(nm.value||'').trim():'';}
  btn.disabled=true;
  try{
    const r=await fetch('/api/loyalty/'+(loyTab==='register'?'register':'login'),{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)});
    const d=await r.json();
    if(d.success){toast(loyTab==='register'?'ثبت‌نام انجام شد؛ خوش آمدید':'وارد باشگاه شدید',true);await loadLoyalty();}
    else msg.textContent=d.message||'خطا';
  }catch(e){msg.textContent='خطا در ارتباط با سرور';}
  finally{btn.disabled=false;}
}
async function loyLogout(){
  try{await fetch('/api/loyalty/logout',{method:'POST'});}catch(e){}
  await loadLoyalty();renderLoyModal();toast('از باشگاه خارج شدید',true);
}
document.addEventListener('keydown',function(e){
  if(e.key==='Enter'&&(e.target.id==='loyPin'||e.target.id==='loyPhone'||e.target.id==='loyName'))loySubmit();
});

document.addEventListener('click',function(e){
  const quick=e.target.closest('[data-quick]');
  if(quick){e.stopPropagation();quickAdd(quick.dataset.quick);return;}
  const cat=e.target.closest('[data-cat]');
  if(cat){activeCategory=cat.dataset.cat;renderTabs();renderMenu();return;}
  const card=e.target.closest('.mcard');
  if(card){openItem(card.dataset.id);return;}
  const b=e.target.closest('[data-act]');if(!b)return;
  const a=b.dataset.act,i=parseInt(b.dataset.i,10);
  if(a==='close-item')closeModal('itemModal');
  else if(a==='qty-plus'){currentItem.qty=Math.min(50,currentItem.qty+1);updateAddBtn();}
  else if(a==='qty-minus'){currentItem.qty=Math.max(1,currentItem.qty-1);updateAddBtn();}
  else if(a==='add-cart')addToCart();
  else if(a==='c-plus'){cart[i].qty=Math.min(50,cart[i].qty+1);saveCart();updateDock(false);renderCart();}
  else if(a==='c-minus'){cart[i].qty-=1;if(cart[i].qty<1)cart.splice(i,1);saveCart();updateDock(false);renderCart();if(!cart.length)closeModal('cartModal');}
  else if(a==='cart')showCart();
  else if(a==='close-cart')closeModal('cartModal');
  else if(a==='submit')submitOrder();
  else if(a==='call')callWaiter();
  else if(a==='orders'){loadMyOrders();openModal('ordersModal');}
  else if(a==='close-orders')closeModal('ordersModal');
  else if(a==='loy-open'){closeModal('cartModal');renderLoyModal();openModal('loyModal');}
  else if(a==='loy-close')closeModal('loyModal');
  else if(a==='loy-tab'){const ph=$('loyPhone')?$('loyPhone').value:'';loyTab=b.dataset.t==='register'?'register':'login';renderLoyModal();if(ph&&$('loyPhone'))$('loyPhone').value=ph;}
  else if(a==='loy-submit')loySubmit();
  else if(a==='loy-logout')loyLogout();
});
document.addEventListener('input',function(e){
  if(e.target.id==='q'){searchQuery=e.target.value.trim();renderMenu();}
  if(e.target.id==='orderNote'){orderNoteVal=e.target.value;}
});
setInterval(function(){const m=$('ordersModal');if(m&&m.classList.contains('show'))loadMyOrders();},4000);
document.addEventListener('DOMContentLoaded',function(){loadCart();updateDock(false);loadMenu();loadLoyalty();});
"""



# ===============================
# Customer: Moments (لحظه‌های مشتریان)
# این بخش جدا از منو بارگذاری می‌شود (اسکریپت مستقل، فقط وقتی مدیر فعالش کرده)؛
# هیچ خطایی در آن روی منو و سفارش اثر ندارد.
# ===============================
MOMENTS_CSS = r"""
.dock-in .dk{min-width:58px;padding:0 .5rem}
.mo-sheet{max-width:620px}
.mo-actions{display:flex;gap:.6rem;margin-bottom:1rem}
.mo-actions .btn{flex:1;min-height:48px;border-radius:999px}
.mo-feed{display:flex;flex-direction:column;gap:1.1rem}
.mo-card{border:1px solid var(--border);border-radius:var(--radius-lg);background:var(--surface);overflow:hidden;animation:rise .45s both}
.mo-img{position:relative;width:100%;max-height:75vh;aspect-ratio:4/5;background:linear-gradient(135deg,var(--primary-soft),transparent);overflow:hidden}
.mo-img img{width:100%;height:100%;object-fit:cover;display:block}
.mo-meta{display:flex;align-items:center;justify-content:space-between;gap:.6rem;padding:.55rem .9rem .2rem}
.mo-age{font-size:.76rem;color:var(--muted)}
.mo-like{display:inline-flex;align-items:center;gap:.4rem;min-height:40px;padding:0 .9rem;border-radius:999px;border:1px solid var(--border-strong);color:var(--muted);font-weight:800;font-size:.9rem;transition:.2s}
.mo-like .ic{width:1.25rem;height:1.25rem}
.mo-like.on{color:#e11d48;border-color:rgba(225,29,72,.4);background:rgba(225,29,72,.08)}
.mo-like.on .ic{fill:currentColor}
.mo-like:active{transform:scale(.94)}
.mo-cap{padding:.1rem .95rem .9rem;font-size:.9rem;line-height:1.8;word-break:break-word;white-space:pre-line}
.mo-more{margin:1rem auto 0;display:flex}
.mo-prev{border-radius:var(--radius-lg);overflow:hidden;background:var(--primary-soft);margin-bottom:.9rem;max-height:50vh;display:flex;justify-content:center}
.mo-prev img{max-width:100%;max-height:50vh;object-fit:contain;display:block}
.mo-field{margin-bottom:.8rem}
.mo-hint{font-size:.78rem;color:var(--muted);margin:.5rem 0 .9rem;line-height:1.7}
.mo-row{display:flex;gap:.6rem}
"""

MOMENTS_JS = r"""
(function(){
'use strict';
const MO={items:[],next:null,more:false,loading:false,pending:null,sending:false};
let moFallbackVid='';
function moVid(){
  try{
    let v=localStorage.getItem('cafe_vid');
    if(!v||!/^[A-Za-z0-9_-]{8,64}$/.test(v)){
      v=(window.crypto&&crypto.randomUUID)?crypto.randomUUID():(Date.now().toString(36)+Math.random().toString(36).slice(2,12)+Math.random().toString(36).slice(2,8));
      localStorage.setItem('cafe_vid',v);
    }
    return v;
  }catch(e){
    if(!moFallbackVid)moFallbackVid='v'+Date.now().toString(36)+Math.random().toString(36).slice(2,12);
    return moFallbackVid;
  }
}
function moAge(m){return ageText((m.age||0)+(Date.now()-(m._t||Date.now()))/1000);}
function moCard(m){
  const ratio=(m.w>0&&m.h>0)?' style="aspect-ratio:'+Number(m.w)+'/'+Number(m.h)+'"':'';
  return '<article class="mo-card" data-mid="'+esc(m.id)+'"><div class="mo-img"'+ratio+'><img loading="lazy" alt="" src="'+esc(m.url)+'"></div>'+
    '<div class="mo-meta"><button class="mo-like'+(m.liked?' on':'')+'" data-act="mo-like" data-mid="'+esc(m.id)+'" aria-label="پسندیدن">'+ic('heart')+'<span>'+fmt(m.likes)+'</span></button>'+
    '<span class="mo-age">'+esc(moAge(m))+'</span></div>'+
    (m.caption?'<div class="mo-cap">'+esc(m.caption)+'</div>':'')+'</article>';
}
function moRender(){
  const f=$('moFeed');if(!f)return;
  if(!MO.items.length){f.innerHTML='<div class="big-empty">'+ic('camera')+'<div>هنوز لحظه‌ای ثبت نشده؛ اولین نفر باشید!</div></div>';}
  else{
    f.innerHTML='<div class="mo-feed">'+MO.items.map(moCard).join('')+'</div>'+
      (MO.more?'<button class="btn btn-ghost mo-more" data-act="mo-more">نمایش بیشتر</button>':'');
  }
}
async function moLoad(reset){
  if(MO.loading)return;
  MO.loading=true;
  const f=$('moFeed');
  if(reset){MO.items=[];MO.next=null;MO.more=false;if(f)f.innerHTML='<div class="mo-feed"><div class="sk" style="aspect-ratio:1/1"></div><div class="sk" style="aspect-ratio:1/1"></div></div>';}
  try{
    const url='/api/moments?limit=12'+((!reset&&MO.next!=null)?'&before='+encodeURIComponent(MO.next):'');
    const r=await fetch(url,{headers:{'X-Visitor':moVid()}});
    const d=await r.json();
    if(!d.success){if(f)f.innerHTML='<div class="empty">بارگذاری لحظه‌ها ممکن نشد</div>';return;}
    if(!d.enabled){
      if(f)f.innerHTML='<div class="big-empty">'+ic('camera')+'<div>این بخش در حال حاضر فعال نیست</div></div>';
      const a=$('moActions');if(a)a.classList.add('hide');
      return;
    }
    const a=$('moActions');if(a)a.classList.remove('hide');
    (d.moments||[]).forEach(function(m){m._t=Date.now();if(!MO.items.some(function(x){return x.id===m.id;}))MO.items.push(m);});
    MO.more=!!d.has_more;MO.next=d.next;
    moRender();
  }catch(e){
    if(f&&!MO.items.length)f.innerHTML='<div class="empty">خطا در ارتباط با سرور</div>';
    else toast('خطا در ارتباط با سرور',false);
  }finally{MO.loading=false;}
}
function moOpen(){
  openModal('momentsModal');
  const sh=document.querySelector('#momentsModal .sheet');if(sh)sh.scrollTop=0;
  moLoad(true);
}
function moLikeUi(m){
  document.querySelectorAll('.mo-like[data-mid="'+m.id+'"]').forEach(function(b){
    b.classList.toggle('on',!!m.liked);
    const sp=b.querySelector('span');if(sp)sp.textContent=fmt(m.likes);
  });
}
async function moLike(btn){
  const id=btn.dataset.mid;
  const m=MO.items.find(function(x){return x.id===id;});
  if(!m||btn.dataset.busy)return;
  btn.dataset.busy='1';
  const want=!m.liked,prevL=m.liked,prevN=m.likes;
  m.liked=want;m.likes=Math.max(0,m.likes+(want?1:-1));moLikeUi(m);
  try{
    const r=await fetch('/api/moments/'+encodeURIComponent(id)+'/like',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({vid:moVid(),like:want})});
    const d=await r.json();
    if(d.success){m.liked=!!d.liked;m.likes=d.likes;}
    else{
      m.liked=prevL;m.likes=prevN;
      if(r.status===404){
        MO.items=MO.items.filter(function(x){return x.id!==id;});moRender();
        toast('این عکس دیگر موجود نیست',false);
      }else toast(d.message||'خطا',false);
    }
  }catch(e){m.liked=prevL;m.likes=prevN;toast('خطا در ارتباط با سرور',false);}
  finally{delete btn.dataset.busy;moLikeUi(m);}
}
/* ---- فشرده‌سازی عکس در گوشی قبل از ارسال (سرعت بیشتر، فضای کمتر، حذف اطلاعات مکانی EXIF) ---- */
function moCompress(file){
  return new Promise(function(resolve){
    const url=URL.createObjectURL(file),img=new Image();
    img.onload=function(){
      try{
        let w=img.naturalWidth,h=img.naturalHeight;
        if(!w||!h){URL.revokeObjectURL(url);resolve(null);return;}
        const k=Math.min(1,1600/Math.max(w,h));
        w=Math.max(1,Math.round(w*k));h=Math.max(1,Math.round(h*k));
        const c=document.createElement('canvas');c.width=w;c.height=h;
        c.getContext('2d').drawImage(img,0,0,w,h);
        c.toBlob(function(b){URL.revokeObjectURL(url);resolve(b?{blob:b,w:w,h:h}:null);},'image/jpeg',0.82);
      }catch(e){URL.revokeObjectURL(url);resolve(null);}
    };
    img.onerror=function(){URL.revokeObjectURL(url);resolve(null);};
    img.src=url;
  });
}
async function moPick(file){
  if(!file)return;
  if(file.type&&file.type.indexOf('image/')!==0){toast('فقط فایل تصویر مجاز است',false);return;}
  let res=await moCompress(file);
  if(!res){
    if(['image/jpeg','image/png','image/webp'].indexOf(file.type)>=0&&file.size<=10*1024*1024)res={blob:file,w:0,h:0};
    else{toast('این فرمت تصویر پشتیبانی نمی‌شود',false);return;}
  }
  if(res.blob.size>10*1024*1024){toast('حجم عکس زیاد است',false);return;}
  if(MO.pending&&MO.pending.url)URL.revokeObjectURL(MO.pending.url);
  MO.pending={blob:res.blob,w:res.w,h:res.h,url:URL.createObjectURL(res.blob)};
  $('moPrevImg').src=MO.pending.url;
  $('moCaption').value='';
  $('moBar').classList.add('hide');$('moBar').firstElementChild.style.width='0';
  $('moSend').disabled=false;
  openModal('momentUpModal');
}
function moCloseUp(){
  if(MO.sending)return;
  closeModal('momentUpModal');
  if(MO.pending&&MO.pending.url)URL.revokeObjectURL(MO.pending.url);
  MO.pending=null;
}
function moSend(){
  if(!MO.pending||MO.sending)return;
  MO.sending=true;
  const btn=$('moSend');btn.disabled=true;
  const bar=$('moBar');bar.classList.remove('hide');
  const fd=new FormData();
  fd.append('image',MO.pending.blob,'moment.jpg');
  fd.append('table_id',TABLE_ID);
  fd.append('vid',moVid());
  fd.append('caption',($('moCaption').value||'').trim());
  fd.append('w',String(MO.pending.w||0));
  fd.append('h',String(MO.pending.h||0));
  const x=new XMLHttpRequest();
  x.open('POST','/api/moments');x.timeout=120000;
  x.upload.onprogress=function(e){if(e.lengthComputable)bar.firstElementChild.style.width=Math.round(e.loaded/e.total*100)+'%';};
  function done(ok,msg){
    MO.sending=false;btn.disabled=false;
    if(ok){
      moCloseUp();toast('لحظه‌ی شما ثبت شد',true);
      moLoad(true);
    }else{bar.classList.add('hide');toast(msg||'ارسال ناموفق بود',false);}
  }
  x.onload=function(){
    let d=null;try{d=JSON.parse(x.responseText);}catch(e){}
    if(d&&d.success)done(true);
    else done(false,(d&&d.message)||(x.status===413?'حجم عکس زیاد است':'خطا در ارسال'));
  };
  x.onerror=function(){done(false,'خطا در ارتباط با سرور');};
  x.ontimeout=function(){done(false,'زمان ارسال به پایان رسید');};
  x.send(fd);
}
document.addEventListener('click',function(e){
  const b=e.target.closest('[data-act]');if(!b)return;
  const a=b.dataset.act;
  if(a==='moments')moOpen();
  else if(a==='mo-close')closeModal('momentsModal');
  else if(a==='mo-cam')$('moCam').click();
  else if(a==='mo-gal')$('moGal').click();
  else if(a==='mo-more')moLoad(false);
  else if(a==='mo-like')moLike(b);
  else if(a==='mo-send')moSend();
  else if(a==='mo-up-close')moCloseUp();
});
document.addEventListener('change',function(e){
  if(e.target.id==='moCam'||e.target.id==='moGal'){const f=e.target.files&&e.target.files[0];e.target.value='';moPick(f);}
});
})();
"""

MOMENTS_HTML = (
    '<div class="modal" id="momentsModal"><div class="sheet mo-sheet">'
    '<div class="sheet-head"><h2>لحظه‌های خوب مشتریان</h2>'
    '<button class="btn btn-ghost btn-icon btn-sm" data-act="mo-close" aria-label="بستن">' + icon('x') + '</button></div>'
    '<div class="mo-actions" id="moActions">'
    '<button class="btn btn-primary" data-act="mo-cam">' + icon('camera') + ' عکس بگیرید</button>'
    '<button class="btn btn-ghost" data-act="mo-gal">' + icon('image') + ' از گالری</button></div>'
    '<input type="file" id="moCam" accept="image/*" capture="environment" class="hide">'
    '<input type="file" id="moGal" accept="image/*" class="hide">'
    '<div id="moFeed"></div></div></div>'
    '<div class="modal" id="momentUpModal"><div class="sheet">'
    '<div class="sheet-head"><h3>ثبت لحظه</h3>'
    '<button class="btn btn-ghost btn-icon btn-sm" data-act="mo-up-close" aria-label="بستن">' + icon('x') + '</button></div>'
    '<div class="mo-prev"><img id="moPrevImg" alt=""></div>'
    '<div class="mo-field"><input id="moCaption" maxlength="120" placeholder="یک توضیح کوتاه (اختیاری)" autocomplete="off"></div>'
    '<div class="pbar hide" id="moBar"><i></i></div>'
    '<div class="mo-hint">با ارسال، این عکس برای سایر مشتریان این کافه هم نمایش داده می‌شود. لطفاً فقط لحظه‌های مناسب را ثبت کنید.</div>'
    '<div class="mo-row"><button class="btn btn-primary" id="moSend" data-act="mo-send" style="flex:1;min-height:48px;border-radius:999px">' + icon('upload') + ' ارسال</button>'
    '<button class="btn btn-ghost" data-act="mo-up-close" style="min-height:48px;border-radius:999px">لغو</button></div>'
    '</div></div>'
)


def render_customer_page(table):
    cfg = load_config()
    moments_on = bool(cfg.get('moments_enabled', False))
    t = sanitize_theme(cfg.get('theme'))
    title = cfg.get('site_title', 'کافه و رستوران')
    desc = cfg.get('site_description', '')
    lu = logo_url(cfg)
    head_js = (
        js_const('TABLE_ID', table['id']) +
        js_const('TABLE_NAME', table.get('name', 'میز')) +
        js_const('CURRENCY', cfg.get('currency', 'تومان')) +
        js_const('TAX_PERCENT', float(cfg.get('tax_percent', 0) or 0)) +
        js_const('SERVICE_PERCENT', float(cfg.get('service_percent', 0) or 0)) +
        js_const('ENABLE_TAX', bool(cfg.get('enable_tax'))) +
        js_const('ENABLE_SERVICE', bool(cfg.get('enable_service')))
    )
    if lu:
        shape = t['logo_shape']
        logo_html = ('<div class="logo' + (' free' if shape == 'free' else '') + '"><img src="' + esc(lu) + '" alt="' + esc(title) + '"></div>')
        bg_html = '<div class="hero-bg" style="background-image:url(\'' + esc(lu) + '\')"></div>'
    else:
        first = (title.strip()[:1] or '☕')
        logo_html = '<div class="logo mono">' + esc(first) + '</div>'
        bg_html = ''
    body = (
        '<header class="hero">' + bg_html + '<div class="wrap">' + logo_html +
        '<h1>' + esc(title) + '</h1>'
        + ('<p>' + esc(desc) + '</p>' if desc else '') +
        '<span class="tchip"><i></i>' + esc(table.get('name', 'میز')) + '</span>'
        '</div></header>'
        '<div class="wrap finder"><label class="search">' + icon('search') +
        '<input type="search" id="q" placeholder="جستجو در منو…" autocomplete="off"></label></div>'
        '<div class="wrap"><button type="button" class="loy-bar hide" id="loyBar" data-act="loy-open"></button></div>'
        '<div class="sticky"><div class="wrap"><nav class="chips" id="tabs"></nav></div></div>'
        '<main class="wrap"><div class="grid" id="menuGrid"></div></main>'
        '<nav class="dock" aria-label="عملیات"><div class="dock-in">'
        '<button class="dk" id="callBtn" data-act="call">' + icon('bell') + '<span>گارسون</span></button>'
        '<button class="dk" data-act="orders">' + icon('list') + '<span>سفارش‌ها</span></button>'
        + ('<button class="dk" data-act="moments">' + icon('camera') + '<span>لحظه‌ها</span></button>' if moments_on else '') +
        '<button class="dk dk-cart" data-act="cart">' + icon('bag') +
        '<span>سبد خرید</span><b class="cnt" id="cartCount">0</b><span class="tot" id="cartTotal"></span></button>'
        '</div></nav>'
        '<div class="modal" id="itemModal"><div class="sheet" id="itemBody"></div></div>'
        '<div class="modal" id="cartModal"><div class="sheet">'
        '<div class="sheet-head"><h2>سبد خرید</h2><button class="btn btn-ghost btn-icon btn-sm" data-act="close-cart" aria-label="بستن">' + icon('x') + '</button></div>'
        '<div id="cartBody"></div>'
        '<button class="btn btn-primary btn-block" id="submitBtn" data-act="submit" style="margin-top:.9rem;min-height:52px;border-radius:999px;font-size:1rem">' + icon('check') + ' ثبت سفارش</button>'
        '</div></div>'
        '<div class="modal" id="ordersModal"><div class="sheet">'
        '<div class="sheet-head"><h2>سفارش‌های من</h2><button class="btn btn-ghost btn-icon btn-sm" data-act="close-orders" aria-label="بستن">' + icon('x') + '</button></div>'
        '<div id="ordersBody"></div></div></div>'
        '<div class="modal" id="loyModal"><div class="sheet">'
        '<div class="sheet-head"><h2>باشگاه مشتریان</h2><button class="btn btn-ghost btn-icon btn-sm" data-act="loy-close" aria-label="بستن">' + icon('x') + '</button></div>'
        '<div id="loyBody"></div></div></div>'
        + (MOMENTS_HTML if moments_on else '')
    )
    return build_page(title, body,
                      css=CUSTOMER_CSS + (MOMENTS_CSS if moments_on else ''),
                      js=CUSTOMER_JS, cfg=cfg, head_js=head_js,
                      js2=(MOMENTS_JS if moments_on else ''))

# ===============================
# Staff page
# ===============================
STAFF_CSS = r"""
.topbar{background:var(--header-bg);color:var(--header-text);padding:calc(.7rem + var(--safe-t)) 0 .7rem;border-bottom:1px solid var(--border)}
.topbar .bar{display:flex;align-items:center;justify-content:space-between;gap:.6rem;flex-wrap:wrap}
.topbar h1{font-size:1.05rem;font-weight:800}
.tb-logo{width:38px;height:38px;border-radius:50%;object-fit:cover;box-shadow:0 0 0 2px rgba(127,127,127,.35);flex-shrink:0}
.brandrow{display:flex;align-items:center;gap:.7rem}
.order{transition:transform .2s,box-shadow .2s}.order:hover{transform:translateY(-2px);box-shadow:0 14px 30px -14px rgba(0,0,0,.3)}
.topbar .who{font-size:.78rem;opacity:.75;display:flex;align-items:center;gap:.3rem}
.topbar .btn-ghost{color:var(--header-text);border-color:rgba(127,127,127,.4)}
.sticky{position:sticky;top:0;z-index:40;background:var(--bg);border-bottom:1px solid var(--border);padding:.65rem 0}
.content{padding-top:1rem;padding-bottom:1.5rem;flex:1}
.stats{display:grid;grid-template-columns:repeat(2,1fr);gap:.7rem;margin-bottom:1rem}
@media(min-width:640px){.stats{grid-template-columns:repeat(4,1fr)}}
.stat{background:var(--surface);border:1px solid var(--border);border-radius:var(--radius);padding:.8rem;text-align:center}
.stat .v{font-size:1.6rem;font-weight:800;color:var(--primary);line-height:1.3}
.stat .l{font-size:.76rem;color:var(--muted)}
.sec-title{font-size:.95rem;font-weight:800;margin:1rem 0 .6rem;display:flex;align-items:center;gap:.4rem}
.call{display:flex;align-items:center;justify-content:space-between;gap:.7rem;padding:.8rem 1rem;border-radius:var(--radius);background:rgba(245,158,11,.14);border:1px solid rgba(245,158,11,.4);margin-bottom:.6rem;animation:pulse 1.8s infinite}
.call .ct{font-weight:800}
.call .cs{font-size:.76rem;color:var(--muted)}
@keyframes pulse{0%,100%{box-shadow:0 0 0 0 rgba(245,158,11,.35)}50%{box-shadow:0 0 0 9px rgba(245,158,11,0)}}
.orders-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(300px,1fr));gap:.8rem}
.order{background:var(--surface);border:1px solid var(--border);border-inline-start:4px solid var(--warn);border-radius:var(--radius);padding:.9rem 1rem}
.order.preparing{border-inline-start-color:var(--info)}
.order.ready{border-inline-start-color:var(--ok)}
.order.mine{box-shadow:0 0 0 2px rgba(16,185,129,.3)}
.order.urgent{animation:pulse 1.8s infinite}
.order .head{display:flex;justify-content:space-between;align-items:flex-start;gap:.5rem;margin-bottom:.4rem}
.order .tname{font-size:1.02rem;font-weight:800}
.order .tm{font-size:.74rem;color:var(--muted)}
.order ul{list-style:none;margin:.4rem 0}
.order li{display:flex;justify-content:space-between;gap:.5rem;padding:.4rem 0;border-bottom:1px dashed var(--border);font-size:.9rem}
.order li:last-child{border:0}
.order li small{display:block;color:var(--muted);font-size:.76rem}
.order .onote{background:var(--primary-soft);border-radius:var(--radius-sm);padding:.45rem .7rem;font-size:.82rem;margin-top:.5rem}
.order .tot{font-weight:800;color:var(--primary);margin-top:.6rem}
.order .by{font-size:.76rem;color:var(--ok);margin-top:.25rem;font-weight:600}
.order .actions{display:flex;gap:.5rem;margin-top:.8rem}
.order .actions .btn{flex:1}
.drow{display:flex;justify-content:space-between;gap:.6rem;padding:.55rem 0;border-bottom:1px solid var(--border);font-size:.9rem}
.drow:last-of-type{border:0}
.drow .v{font-weight:700;text-align:left}
"""

STAFF_JS = r"""
let currentFilter='active',soundEnabled=true,lastNew=-1,lastCalls=-1,ordersCache=[],RECV_AT=performance.now();
/* سن سفارش: مقدار سرور + زمان سپری‌شده روی ساعت monotonic مرورگر (مستقل از ساعت گوشی) */
function ageNow(base){return Math.max(0,(base||0)+(performance.now()-RECV_AT)/1000);}
function tickAges(){document.querySelectorAll('[data-age]').forEach(function(el){el.textContent=ageText(ageNow(parseFloat(el.dataset.age)));});}
let audioCtx=null;
function beepOnce(freq,when){
  try{
    audioCtx=audioCtx||new (window.AudioContext||window.webkitAudioContext)();
    const o=audioCtx.createOscillator(),g=audioCtx.createGain();
    o.connect(g);g.connect(audioCtx.destination);
    o.type='sine';o.frequency.value=freq;
    const t=audioCtx.currentTime+when;
    g.gain.setValueAtTime(.3,t);g.gain.exponentialRampToValueAtTime(.001,t+.45);
    o.start(t);o.stop(t+.45);
  }catch(e){}
}
function playBeep(){if(!soundEnabled)return;beepOnce(880,0);beepOnce(1100,.3);}
function toggleSound(){
  soundEnabled=!soundEnabled;
  const b=$('soundBtn');
  b.innerHTML=ic(soundEnabled?'volume':'volume-x')+' '+(soundEnabled?'صدا روشن':'صدا خاموش');
  if(soundEnabled)beepOnce(660,0);
}
async function login(){
  const u=$('u').value.trim(),p=$('p').value.trim();
  if(!u||!p){$('msg').textContent='نام کاربری و رمز را وارد کنید';return;}
  $('loginBtn').disabled=true;
  try{
    const r=await fetch('/staff/login',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({username:u,password:p})});
    const d=await r.json();
    if(d.success)location.reload();else $('msg').textContent=d.message||'خطا';
  }catch(e){$('msg').textContent='خطای ارتباط با سرور';}
  $('loginBtn').disabled=false;
}
async function logout(){await fetch('/staff/logout',{method:'POST'});location.reload();}
function setFilter(f){
  currentFilter=f;
  document.querySelectorAll('#filters .chip').forEach(function(b){b.classList.toggle('active',b.dataset.f===f);});
  renderOrders();
}
function filtered(){
  const all=ordersCache;
  if(currentFilter==='new'||currentFilter==='preparing'||currentFilter==='ready')return all.filter(function(o){return o.status===currentFilter;});
  if(currentFilter==='active')return all.filter(function(o){return ['new','preparing','ready'].indexOf(o.status)>=0;});
  return all;
}
async function loadOrders(){
  try{
    const r=await fetch('/api/staff/orders');
    if(r.status===401){location.reload();return;}
    const d=await r.json();
    if(!d.success)return;
    RECV_AT=performance.now();
    ordersCache=d.orders||[];
    const calls=d.calls||[];
    const newCount=ordersCache.filter(function(o){return o.status==='new';}).length;
    if(lastNew>=0&&newCount>lastNew){playBeep();toast('سفارش جدید رسید',true);}
    lastNew=newCount;
    if(lastCalls>=0&&calls.length>lastCalls){playBeep();}
    lastCalls=calls.length;
    renderOrders();renderCalls(calls);renderStats(d.stats||{});
  }catch(e){}
}
function renderStats(s){
  $('stats').innerHTML=[['new','جدید'],['preparing','در حال آماده‌سازی'],['ready','آماده'],['delivered_today','تحویل امروز']].map(function(x){
    return '<div class="stat"><div class="v">'+fmt(s[x[0]]||0)+'</div><div class="l">'+x[1]+'</div></div>';
  }).join('');
}
function renderCalls(calls){
  const c=$('calls');
  if(!calls.length){c.innerHTML='';return;}
  c.innerHTML='<div class="sec-title">'+ic('bell')+' فراخوان گارسون</div>'+calls.map(function(x){
    return '<div class="call"><div><div class="ct">'+esc(x.table_name||x.table_id)+'</div><div class="cs" data-age="'+(x.age_s||0)+'">'+esc(ageText(ageNow(x.age_s)))+'</div></div>'+
      '<button class="btn btn-primary btn-sm" data-act="resolve" data-id="'+esc(x.id)+'">'+ic('check')+' انجام شد</button></div>';
  }).join('');
}
function renderOrders(){
  const c=$('orders'),list=filtered();
  if(!list.length){c.innerHTML='<div class="empty">سفارشی موجود نیست</div>';return;}
  c.innerHTML='<div class="orders-grid">'+list.map(function(o){
    const items=o.items.map(function(i){
      return '<li><span>'+esc(i.name)+' × '+fmt(i.qty)+(i.note?'<small>'+esc(i.note)+'</small>':'')+'</span><span>'+fmt(i.price*i.qty)+'</span></li>';
    }).join('');
    const id=esc(o.id);let act='';
    if(o.status==='new')act='<button class="btn btn-primary" data-act="st" data-id="'+id+'" data-s="preparing">'+ic('check')+' قبول</button><button class="btn btn-danger" data-act="st" data-id="'+id+'" data-s="cancelled">لغو</button>';
    else if(o.status==='preparing')act='<button class="btn btn-primary" data-act="st" data-id="'+id+'" data-s="ready">آماده شد</button>';
    else if(o.status==='ready')act='<button class="btn btn-primary" data-act="st" data-id="'+id+'" data-s="delivered">تحویل شد</button>';
    const urgent=o.status==='new'&&ageNow(o.age_s)>120;
    const mine=o.accepted_by_id&&MY_STAFF_ID&&o.accepted_by_id===MY_STAFF_ID;
    return '<div class="order '+esc(o.status)+(mine?' mine':'')+(urgent?' urgent':'')+'">'+
      '<div class="head"><div><div class="tname">'+esc(o.table_name||o.table_id)+'</div><div class="tm" data-age="'+(o.age_s||0)+'">'+esc(ageText(ageNow(o.age_s)))+'</div></div><span class="badge st-'+esc(o.status)+'">'+esc(statusLabel(o.status))+'</span></div>'+
      '<ul>'+items+'</ul>'+
      (o.note?'<div class="onote">'+esc(o.note)+'</div>':'')+
      (o.customer_masked?'<div class="by">'+ic('star')+' مشتری باشگاه: <bdi dir="ltr">'+esc(o.customer_masked)+'</bdi>'+(o.discount?' — تخفیف '+fmt(o.loyalty_percent)+'٪ (−'+fmt(o.discount)+')':'')+'</div>':'')+
      '<div class="tot">جمع: '+fmt(o.total)+' '+esc(CURRENCY)+'</div>'+
      (o.accepted_by?'<div class="by">'+ic('user')+' '+esc(o.accepted_by)+'</div>':'')+
      '<div class="actions"><button class="btn btn-ghost" data-act="detail" data-id="'+id+'">جزئیات</button>'+act+'</div></div>';
  }).join('')+'</div>';
}
async function updateStatus(id,st){
  try{
    const r=await fetch('/api/staff/order/'+encodeURIComponent(id),{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({status:st})});
    const d=await r.json();
    toast(d.success?'وضعیت به‌روزرسانی شد':(d.message||'خطا'),!!d.success);
    loadOrders();
  }catch(e){toast('خطا در ارتباط با سرور',false);}
}
async function resolveCall(id){
  try{await fetch('/api/staff/call/'+encodeURIComponent(id),{method:'DELETE'});}catch(e){}
  loadOrders();
}
function showDetail(id){
  const o=ordersCache.find(function(x){return x.id===id;});if(!o)return;
  const rows=[['میز',o.table_name||o.table_id],['وضعیت',statusLabel(o.status)],['زمان ثبت',fa(o.created_j||'')+' — '+fa(o.created_time||'')]];
  if(o.accepted_by)rows.push(['پذیرفته شده توسط',o.accepted_by]);
  if(o.customer_masked)rows.push(['مشتری باشگاه',o.customer_masked]);
  let h=rows.map(function(r){return '<div class="drow"><span class="muted">'+r[0]+'</span><span class="v">'+esc(r[1])+'</span></div>';}).join('');
  h+='<div class="sec-title">اقلام سفارش</div>'+o.items.map(function(i){
    return '<div class="drow"><span>'+esc(i.name)+' × '+fmt(i.qty)+(i.note?'<br><small class="muted">'+esc(i.note)+'</small>':'')+'</span><span class="v">'+fmt(i.price*i.qty)+'</span></div>';
  }).join('');
  if(o.subtotal!=null&&(o.tax||o.service||o.discount)){
    h+='<div class="drow"><span class="muted">جمع اقلام</span><span class="v">'+fmt(o.subtotal)+'</span></div>';
    if(o.discount)h+='<div class="drow"><span class="muted">تخفیف باشگاه ('+fmt(o.loyalty_percent)+'٪)</span><span class="v">−'+fmt(o.discount)+'</span></div>';
    if(o.tax)h+='<div class="drow"><span class="muted">مالیات</span><span class="v">'+fmt(o.tax)+'</span></div>';
    if(o.service)h+='<div class="drow"><span class="muted">سرویس</span><span class="v">'+fmt(o.service)+'</span></div>';
  }
  if(o.note)h+='<div class="drow"><span class="muted">یادداشت</span><span class="v">'+esc(o.note)+'</span></div>';
  h+='<div class="drow"><span>جمع کل</span><span class="v">'+fmt(o.total)+' '+esc(CURRENCY)+'</span></div>';
  $('detailBody').innerHTML=h;openModal('detailModal');
}
document.addEventListener('click',function(e){
  const f=e.target.closest('#filters .chip');
  if(f){setFilter(f.dataset.f);return;}
  const b=e.target.closest('[data-act]');if(!b)return;
  const a=b.dataset.act;
  if(a==='st')updateStatus(b.dataset.id,b.dataset.s);
  else if(a==='resolve')resolveCall(b.dataset.id);
  else if(a==='detail')showDetail(b.dataset.id);
  else if(a==='close-detail')closeModal('detailModal');
  else if(a==='logout')logout();
  else if(a==='sound')toggleSound();
  else if(a==='login')login();
});
document.addEventListener('keydown',function(e){if(e.key==='Enter'&&$('loginBtn')&&e.target.id==='p')login();});
document.addEventListener('DOMContentLoaded',function(){
  if($('orders')){loadOrders();setInterval(loadOrders,3000);setInterval(tickAges,5000);}
});
"""


def render_staff_page(logged_in=False, name='', staff_id=''):
    cfg = load_config()
    if not logged_in:
        body = (
            '<div class="auth-box"><div class="auth-card">'
            '<div class="auth-logo">' + (logo_img(cfg, '') or icon('user')) + '</div>'
            '<h1>ورود پرسنل</h1><div class="sub">' + esc(cfg.get('site_title', '')) + '</div>'
            '<div class="field"><input id="u" placeholder="نام کاربری" autocomplete="username"></div>'
            '<div class="field"><input id="p" type="password" placeholder="رمز عبور" autocomplete="current-password"></div>'
            '<button class="btn btn-primary btn-block" id="loginBtn" data-act="login" style="min-height:46px">ورود</button>'
            '<div class="msg" id="msg"></div></div></div>'
        )
        return build_page('ورود پرسنل', body, css=STAFF_CSS, js=STAFF_JS, cfg=cfg, body_class='auth')

    head_js = js_const('MY_STAFF_ID', staff_id) + js_const('CURRENCY', cfg.get('currency', 'تومان'))
    body = (
        '<header class="topbar"><div class="wrap bar">'
        '<div class="brandrow">' + logo_img(cfg, 'tb-logo') + '<div><h1>پنل پرسنل</h1><div class="who">' + icon('user') + esc(name) + '</div></div></div>'
        '<div style="display:flex;gap:.5rem">'
        '<button class="btn btn-ghost btn-sm" id="soundBtn" data-act="sound">' + icon('volume') + ' صدا روشن</button>'
        '<button class="btn btn-ghost btn-sm" data-act="logout">' + icon('logout') + ' خروج</button>'
        '</div></div></header>'
        '<div class="sticky"><div class="wrap"><nav class="chips" id="filters">'
        '<button class="chip active" data-f="active">فعال</button>'
        '<button class="chip" data-f="new">جدید</button>'
        '<button class="chip" data-f="preparing">در حال آماده‌سازی</button>'
        '<button class="chip" data-f="ready">آماده</button>'
        '<button class="chip" data-f="all">همه</button>'
        '</nav></div></div>'
        '<main class="wrap content"><div class="stats" id="stats"></div><div id="calls"></div>'
        '<div class="sec-title">' + icon('clipboard') + ' سفارش‌ها</div><div id="orders"></div></main>'
        '<div class="modal" id="detailModal"><div class="sheet">'
        '<div class="sheet-head"><h3>جزئیات سفارش</h3><button class="btn btn-ghost btn-icon btn-sm" data-act="close-detail" aria-label="بستن">' + icon('x') + '</button></div>'
        '<div id="detailBody"></div></div></div>'
    )
    return build_page('پنل پرسنل', body, css=STAFF_CSS, js=STAFF_JS, cfg=cfg, head_js=head_js)

# ===============================
# Admin page
# ===============================
ICONS.update({
    'wifi': '<path d="M5 12.55a11 11 0 0 1 14.08 0"/><path d="M1.42 9a16 16 0 0 1 21.16 0"/><path d="M8.53 16.11a6 6 0 0 1 6.95 0"/><path d="M12 20h.01"/>',
    'lock': '<rect x="3" y="11" width="18" height="11" rx="2"/><path d="M7 11V7a5 5 0 0 1 10 0v4"/>',
    'server': '<rect x="2" y="2" width="20" height="8" rx="2"/><rect x="2" y="14" width="20" height="8" rx="2"/><path d="M6 6h.01M6 18h.01"/>',
    'calendar': '<rect x="3" y="4" width="18" height="18" rx="2"/><path d="M16 2v4M8 2v4M3 10h18"/>',
    'chart': '<path d="M18 20V10M12 20V4M6 20v-6"/>',
    'sheet': '<path d="M14 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V8z"/><path d="M14 2v6h6M8 13h8M8 17h8M8 9h2"/>',
    'printer': '<path d="M6 9V2h12v7"/><path d="M6 18H4a2 2 0 0 1-2-2v-5a2 2 0 0 1 2-2h16a2 2 0 0 1 2 2v5a2 2 0 0 1-2 2h-2"/><path d="M6 14h12v8H6z"/>',
    'filter': '<path d="M22 3H2l8 9.46V19l4 2v-8.54z"/>',
    'dollar': '<path d="M12 1v22"/><path d="M17 5H9.5a3.5 3.5 0 0 0 0 7h5a3.5 3.5 0 0 1 0 7H6"/>',
})

ADMIN_CSS = r"""
.shell-top{position:sticky;top:0;z-index:100;background:var(--surface);border-bottom:1px solid var(--border)}
.topbar{padding:calc(.6rem + var(--safe-t)) 0 .5rem}
.topbar .bar{display:flex;align-items:center;justify-content:space-between;gap:.6rem}
.topbar h1{font-size:1.05rem;font-weight:800;display:flex;align-items:center;gap:.45rem}
.topbar h1 .ic{color:var(--primary);width:1.3em;height:1.3em}
.brandrow{display:flex;align-items:center;gap:.6rem}
.tb-logo{width:34px;height:34px;border-radius:50%;object-fit:cover;box-shadow:0 0 0 2px var(--primary-soft)}
.logo-up{display:flex;align-items:center;gap:1rem;flex-wrap:wrap}
.logo-prev{width:104px;height:104px;border-radius:50%;background:var(--primary-soft);border:1px dashed var(--border-strong);display:flex;align-items:center;justify-content:center;color:var(--primary);overflow:hidden;flex-shrink:0}
.logo-prev img{width:100%;height:100%;object-fit:cover}
.logo-prev .ic{width:2rem;height:2rem;opacity:.6}
.tabsbar{padding-bottom:.6rem}
#adminTabs{overflow-x:auto;scrollbar-width:thin;padding-bottom:.45rem;scroll-behavior:smooth}
#adminTabs .chip{flex:none;white-space:nowrap}
#adminTabs::-webkit-scrollbar{height:6px;display:block}
#adminTabs::-webkit-scrollbar-thumb{background:var(--border-strong);border-radius:99px}
.content{padding-top:1.1rem;padding-bottom:2rem;flex:1}
.card{background:var(--surface);border:1px solid var(--border);border-radius:var(--radius);padding:1.1rem;margin-bottom:1rem}
.card-h{display:flex;align-items:center;justify-content:space-between;gap:.6rem;flex-wrap:wrap;margin-bottom:.9rem}
.card-h h2{font-size:1rem;font-weight:800}
.card-h p{color:var(--muted);font-size:.8rem;width:100%}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:.8rem}
@media(max-width:640px){.grid2{grid-template-columns:1fr}}
.field{margin-bottom:.8rem}
.btns{display:flex;gap:.6rem;flex-wrap:wrap}
.hint{font-size:.78rem;color:var(--muted);margin-top:.3rem;line-height:1.6}
.chk{display:flex;align-items:center;gap:.6rem;font-size:.9rem;cursor:pointer;margin-bottom:.6rem}
.chk input{width:18px;height:18px;accent-color:var(--primary);flex-shrink:0}
.mo-agrid{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:.8rem}
.mo-acard{border:1px solid var(--border);border-radius:var(--radius);background:var(--bg);overflow:hidden;display:flex;flex-direction:column}
.mo-athumb{display:block;aspect-ratio:1/1;background:var(--primary-soft)}
.mo-athumb img{width:100%;height:100%;object-fit:cover;display:block}
.mo-ainfo{padding:.55rem .6rem .65rem;display:flex;flex-direction:column;gap:.3rem;flex:1}
.mo-atop{display:flex;justify-content:space-between;gap:.4rem;font-size:.78rem;font-weight:700}
.mo-adate{font-size:.72rem;color:var(--muted)}
.mo-acap{font-size:.78rem;line-height:1.6;word-break:break-word;color:var(--text)}
.mo-ainfo .btn{margin-top:auto}

.kpis{display:grid;grid-template-columns:repeat(2,1fr);gap:.7rem}
@media(min-width:760px){.kpis{grid-template-columns:repeat(4,1fr)}}
.kpi{position:relative;border:1px solid var(--border);border-radius:var(--radius);padding:1rem;background:var(--bg);overflow:hidden}
.kpi .ki{position:absolute;top:.8rem;left:.8rem;width:34px;height:34px;border-radius:10px;background:var(--primary-soft);color:var(--primary);display:flex;align-items:center;justify-content:center}
.kpi.hot{background:linear-gradient(135deg,var(--primary),var(--primary-600));color:var(--on-primary);border:0;box-shadow:0 16px 30px -14px var(--primary-glow)}
.kpi.hot .l{color:inherit;opacity:.85}.kpi.hot .v.pr{color:inherit}.kpi.hot .ki{background:rgba(255,255,255,.2);color:inherit}
.card,.fold{box-shadow:0 1px 2px rgba(0,0,0,.03)}
.pv-logo{width:calc(var(--logo-size)*.6);height:calc(var(--logo-size)*.6);margin:0 auto .6rem;border-radius:var(--logo-radius);background:var(--surface);padding:3px;box-shadow:0 0 0 3px rgba(127,127,127,.2),0 10px 20px -8px rgba(0,0,0,.5);display:flex;align-items:center;justify-content:center;font-weight:800;color:var(--primary);overflow:hidden}
.pv-logo img{width:100%;height:100%;object-fit:cover;border-radius:inherit}
.pv-logo.free{background:none;padding:0;box-shadow:none;width:auto;border-radius:0}
.pv-logo.free img{width:auto;object-fit:contain;border-radius:0}
.pv-logo.mono{background:linear-gradient(135deg,var(--primary),var(--primary-600));color:var(--on-primary);padding:0;font-size:calc(var(--logo-size)*.26)}
.kpi .v{font-size:1.35rem;font-weight:800;line-height:1.4}
.kpi .v.pr{color:var(--primary)}
.kpi .l{font-size:.76rem;color:var(--muted)}
.sub-t{font-size:.85rem;color:var(--muted);font-weight:700;margin:1.2rem 0 .5rem}
.chart{display:flex;align-items:flex-end;gap:.4rem;height:190px}
.col{flex:1;min-width:0;display:flex;flex-direction:column;align-items:center;justify-content:flex-end;height:100%}
.col .val{font-size:.66rem;color:var(--muted);margin-bottom:.2rem;white-space:nowrap;height:1rem}
.col .bar{width:100%;max-width:44px;background:var(--primary);border-radius:6px 6px 0 0;min-height:3px;opacity:.92}
.col .lb{font-size:.68rem;color:var(--muted);margin-top:.3rem}

.row{display:flex;align-items:center;gap:.8rem;padding:.8rem 0;border-bottom:1px solid var(--border);flex-wrap:wrap}
.row:last-child{border-bottom:0}
.row.off{opacity:.55}
.row .grow{flex:1;min-width:150px}
.row .nm{font-weight:700;font-size:.95rem}
.row .meta{font-size:.78rem;color:var(--muted);line-height:1.6}
.row .acts{display:flex;gap:.4rem;flex-wrap:wrap}
.thumb{width:56px;height:56px;border-radius:var(--radius-sm);object-fit:cover;background:var(--primary-soft);display:flex;align-items:center;justify-content:center;color:var(--muted);flex-shrink:0;overflow:hidden}
.thumb img{width:100%;height:100%;object-fit:cover}
.qrbox{display:flex;align-items:center;gap:.8rem;margin-top:.5rem}
.qrbox img{width:96px;height:96px;border-radius:8px;border:1px solid var(--border);background:#fff;padding:4px}

.fold{background:var(--surface);border:1px solid var(--border);border-radius:var(--radius);margin-bottom:.7rem;overflow:hidden}
.fold>summary{list-style:none;cursor:pointer;display:flex;align-items:center;gap:.8rem;padding:.95rem 1.1rem;user-select:none}
.fold>summary::-webkit-details-marker{display:none}
.fold .fi{width:38px;height:38px;border-radius:10px;background:var(--primary-soft);color:var(--primary);display:flex;align-items:center;justify-content:center;flex-shrink:0}
.fold .ft{flex:1;min-width:0}
.fold .ft b{display:block;font-size:.95rem}
.fold .ft small{display:block;color:var(--muted);font-size:.78rem;line-height:1.6}
.fold .chev{color:var(--muted);transition:transform .2s}
.fold[open] .chev{transform:rotate(180deg)}
.fold[open]>summary{border-bottom:1px solid var(--border)}
.fold-body{padding:1.1rem}
.kv{display:flex;justify-content:space-between;gap:.6rem;padding:.6rem 0;border-bottom:1px solid var(--border);font-size:.9rem}
.kv:last-child{border:0}
.kv span:last-child{font-weight:700;direction:ltr}

.dropzone{border:2px dashed var(--border-strong);border-radius:var(--radius);padding:1.1rem;text-align:center;color:var(--muted);cursor:pointer;background:var(--bg);transition:.15s;font-size:.88rem;margin-top:.6rem}
.dropzone:hover,.dropzone.drag{border-color:var(--primary);background:var(--primary-soft);color:var(--primary)}
.dropzone .ic{width:1.6rem;height:1.6rem;display:block;margin:0 auto .3rem}
.tiles{display:grid;grid-template-columns:repeat(auto-fill,minmax(92px,1fr));gap:.6rem}
.tiles:empty{display:none}
.tiles+.tiles,.tiles{margin-top:.6rem}
.tile{position:relative;aspect-ratio:1;border-radius:var(--radius-sm);overflow:hidden;background:var(--primary-soft);border:1px solid var(--border)}
.tile img{width:100%;height:100%;object-fit:cover;display:block}
.tile .tb{position:absolute;top:4px;left:4px;right:4px;display:flex;justify-content:space-between;gap:4px}
.tile .tbtn{width:26px;height:26px;border-radius:50%;background:rgba(0,0,0,.65);color:#fff;display:flex;align-items:center;justify-content:center}
.tile .tbtn .ic{width:14px;height:14px}
.tile .cover{position:absolute;bottom:4px;right:4px;background:var(--primary);color:var(--on-primary);font-size:.64rem;padding:0 .5rem;border-radius:999px;font-weight:700}
.tile .tp{position:absolute;left:0;right:0;bottom:0;padding:.35rem .45rem .4rem;background:linear-gradient(transparent,rgba(0,0,0,.78));color:#fff;font-size:.66rem}
.tile .tp .pbar{height:4px;background:rgba(255,255,255,.3);margin-top:.2rem}
.tile.err{outline:2px solid var(--danger)}
.tile.done{opacity:.65}
.overall{margin-top:.8rem;padding:.7rem .8rem;border:1px solid var(--border);border-radius:var(--radius-sm);background:var(--bg)}
.overall .ov-top{display:flex;justify-content:space-between;font-size:.8rem;margin-bottom:.4rem}

.theme-layout{display:grid;gap:1rem;grid-template-columns:minmax(0,1fr)}
.pv-col{order:-1}
@media(min-width:960px){.theme-layout{grid-template-columns:minmax(0,1fr) 340px;align-items:start}.pv-col{order:0;position:sticky;top:140px}}
.presets{display:flex;gap:.5rem;flex-wrap:wrap}
.preset{display:inline-flex;align-items:center;gap:.5rem;min-height:38px;padding:0 .9rem;border:1px solid var(--border-strong);border-radius:999px;font-size:.84rem;font-weight:600;background:var(--surface)}
.preset:hover{background:var(--primary-soft)}
.preset .dots{display:inline-flex}
.preset .dots i{width:14px;height:14px;border-radius:50%;border:1px solid rgba(127,127,127,.35);margin-inline-end:-4px}
.color-row{display:flex;align-items:center;gap:.6rem;padding:.55rem 0;border-bottom:1px solid var(--border)}
.color-row:last-child{border:0}
.color-row label{flex:1;font-size:.88rem;font-weight:600}
.color-row input[type=color]{width:44px;height:36px;padding:0;border:1px solid var(--border-strong);border-radius:8px;background:none;cursor:pointer}
.color-row input.hex{width:104px!important;min-height:36px!important;direction:ltr;text-align:center;font-size:14px!important;padding:.2rem .4rem!important}
.rng{padding:.5rem 0}
.rng .rt{display:flex;justify-content:space-between;font-size:.88rem;font-weight:600;margin-bottom:.3rem}
.rng input[type=range]{width:100%;accent-color:var(--primary)}
.savebar{position:sticky;bottom:0;z-index:20;background:var(--bg);padding:.7rem 0 calc(.7rem + var(--safe-b));border-top:1px solid var(--border);margin-top:1rem;display:flex;gap:.6rem;flex-wrap:wrap}
.savebar .btn-primary{flex:1;min-height:46px}

.pv{border:1px solid var(--border-strong);border-radius:var(--radius);overflow:hidden;background:var(--bg);color:var(--text);font-family:var(--font);font-size:var(--fs-base);line-height:1.7}
.pv-hero{background:var(--header-bg);color:var(--header-text);text-align:center;padding:1.2rem .8rem}
.pv-title{font-size:var(--fs-title);font-weight:800;line-height:1.4;word-break:break-word}
.pv-sub{font-size:var(--fs-sub);opacity:.8;margin-top:.2rem}
.pv-chip{display:inline-block;margin-top:.6rem;padding:0 .8rem;border-radius:999px;background:rgba(127,127,127,.22);font-size:.78rem;font-weight:600}
.pv-body{padding:.8rem}
.pv-chips{display:flex;gap:.4rem;margin-bottom:.7rem}
.pv-c{padding:0 .8rem;border-radius:999px;border:1px solid var(--border-strong);background:var(--surface);color:var(--muted);font-size:.78rem;font-weight:600}
.pv-c.on{background:var(--primary);color:var(--on-primary);border-color:var(--primary)}
.pv-grid{display:grid;grid-template-columns:1fr 1fr;gap:.6rem}
.pv-card{background:var(--surface);border:1px solid var(--border);border-radius:var(--radius);overflow:hidden}
.pv-img{aspect-ratio:4/3;background:var(--primary-soft)}
.pv-n{font-size:var(--fs-item);font-weight:700;padding:.4rem .6rem 0}
.pv-p{font-size:.85rem;color:var(--primary);font-weight:700;padding:0 .6rem .5rem}
.pv-btn{display:block;width:100%;margin-top:.8rem;min-height:40px;border-radius:var(--radius-sm);background:var(--primary);color:var(--on-primary);font-weight:700;font-size:.9rem;text-align:center;line-height:40px}
.pv-foot{text-align:center;font-size:.7rem;color:var(--muted);padding:.5rem;direction:ltr;letter-spacing:.05em}

.clock-banner{display:flex;align-items:flex-start;gap:.8rem;flex-wrap:wrap;margin-bottom:1rem;padding:.9rem 1rem;border-radius:var(--radius);background:rgba(245,158,11,.14);border:1px solid rgba(245,158,11,.45)}
.clock-banner .cb-t{flex:1;min-width:220px;font-size:.86rem;line-height:1.8}
.clock-banner .cb-t b{display:block;margin-bottom:.15rem}
.clock-live{font-size:1.15rem;font-weight:800;line-height:1.7;margin:.2rem 0 .6rem}
.clock-st{display:inline-flex;align-items:center;gap:.4rem;font-size:.8rem;font-weight:700;padding:.1rem .8rem;border-radius:999px}
.clock-st.ok{background:rgba(16,185,129,.16);color:var(--ok)}
.clock-st.warn{background:rgba(245,158,11,.18);color:#d97706}
.rp-doc{padding:1.3rem}
.rp-head{display:flex;justify-content:space-between;align-items:flex-start;gap:1rem;flex-wrap:wrap;border-bottom:3px solid var(--primary);padding-bottom:.9rem;margin-bottom:1rem}
.rp-title{font-size:1.3rem;font-weight:800;line-height:1.5}
.rp-sub{color:var(--muted);font-size:.85rem}
.rp-meta{font-size:.78rem;color:var(--muted);text-align:left;line-height:1.8}
.rp-tags{display:flex;gap:.4rem;flex-wrap:wrap;margin-bottom:1rem}
.rp-tag{background:var(--primary-soft);color:var(--primary);padding:.1rem .75rem;border-radius:999px;font-size:.74rem;font-weight:700}
.kpis.rp .kpi .ki{position:static;margin-bottom:.5rem}
.kpis.rp .kpi .v{font-size:1.05rem;word-break:break-word}
.kpis.rp .kpi .v small{font-size:.68rem;font-weight:600;opacity:.75}
.kpis.rp .kpi .l{font-size:.74rem;margin-top:.1rem}
.kpis.rp .kpi .d{font-size:.72rem;margin-top:.25rem;font-weight:700}
.delta.up{color:var(--ok)}.delta.down{color:var(--danger)}
.kpi.hot .delta{color:inherit}
.rp-chart{display:flex;align-items:flex-end;gap:5px;height:215px;overflow-x:auto;padding-top:1.2rem;border-bottom:1px solid var(--border)}
.rp-chart.sm{height:150px}
.rp-col{flex:1 1 0;min-width:34px;display:flex;flex-direction:column;align-items:center;justify-content:flex-end;height:100%}
.rp-bar{width:68%;max-width:42px;border-radius:6px 6px 0 0;background:linear-gradient(to top,var(--primary-600),var(--primary));min-height:2px;transition:opacity .2s}
.rp-col:hover .rp-bar{opacity:.75}
.rp-val{font-size:.62rem;color:var(--muted);margin-bottom:.15rem;white-space:nowrap}
.rp-lb{font-size:.64rem;color:var(--muted);margin:.3rem 0 .2rem;white-space:nowrap}
.rp-box{border:1px solid var(--border);border-radius:var(--radius);padding:1rem;margin-bottom:.8rem;background:var(--surface)}
.rp-box h3{font-size:.9rem;font-weight:800;margin-bottom:.7rem}
.rp-line{display:flex;justify-content:space-between;gap:.6rem;padding:.4rem 0;border-bottom:1px dashed var(--border);font-size:.88rem}
.rp-line:last-child{border:0}
.rp-line.big{font-weight:800;font-size:.98rem;border-top:2px solid var(--border-strong);border-bottom:0;margin-top:.3rem;padding-top:.6rem}
.rp-line span:last-child{font-weight:700}
.stack{display:flex;height:12px;border-radius:99px;overflow:hidden;margin:.2rem 0 .8rem;background:var(--border)}
.stack i{display:block;height:100%}
.legend{display:flex;gap:.9rem;flex-wrap:wrap;font-size:.74rem;color:var(--muted);margin-bottom:.4rem}
.legend b{display:inline-block;width:9px;height:9px;border-radius:50%;margin-inline-end:.3rem}
.tbl-wrap{overflow-x:auto;border:1px solid var(--border);border-radius:var(--radius-sm)}
table.rt{width:100%;border-collapse:collapse;font-size:.83rem;min-width:620px}
.rt th{background:var(--bg);font-weight:800;text-align:right;padding:.65rem .75rem;white-space:nowrap;cursor:pointer;border-bottom:1px solid var(--border-strong);user-select:none}
.rt th:hover{color:var(--primary)}
.rt td{padding:.55rem .75rem;border-bottom:1px solid var(--border);white-space:nowrap}
.rt td.wrapc{white-space:normal;min-width:230px;max-width:340px;font-size:.78rem;color:var(--muted)}
.rt tbody tr:nth-child(even) td{background:rgba(127,127,127,.045)}
.rt tr.muted td{opacity:.5}
.rt th.num,.rt td.num{text-align:left}
.rt tfoot td{font-weight:800;background:var(--primary-soft);border-top:2px solid var(--border-strong)}
.shbar{display:inline-block;width:64px;height:6px;background:var(--border);border-radius:99px;vertical-align:middle;margin-inline-start:.5rem;overflow:hidden}
.shbar i{display:block;height:100%;background:var(--primary)}
.rp-note{font-size:.76rem;color:var(--muted);margin-top:.5rem}
.rp-pane{display:none}.rp-pane.on{display:block}
@media print{
  .shell-top,.no-print,.tabsbar,.toast,.site-footer{display:none!important}
  body{background:#fff!important;color:#000!important;padding:0!important}
  .content{padding:0!important}
  .card,.rp-box{box-shadow:none!important;border-color:#bbb!important}
  .rp-doc{padding:0!important;border:0!important}
  .rp-pane{display:block!important;break-inside:auto;margin-top:1rem}
  .rp-pane::before{content:attr(data-title);display:block;font-weight:800;font-size:1rem;margin:.8rem 0 .4rem;color:var(--primary)}
  .tbl-wrap{overflow:visible!important}
  table.rt{min-width:0!important;font-size:.7rem}
  .rt td.wrapc{max-width:none}
  .rp-chart{overflow:visible!important}
  .kpi,.rp-box,tr{break-inside:avoid}
}
"""

ADMIN_JS = r"""
let CUR=INIT_CURRENCY;
let menuCache=[],categoriesCache=[],ordersAll=[],ordersFilter='all';
let miItemId='',miExisting=[],miQueue=[],miBusy=false,qSeq=0;
let theme=null,customFont=null,logoUrl='';

async function call(url,opts){
  opts=opts||{};
  if(opts.json!==undefined){opts.method=opts.method||'POST';opts.headers={'Content-Type':'application/json'};opts.body=JSON.stringify(opts.json);delete opts.json;}
  try{
    const r=await fetch(url,opts);
    let d=null;try{d=await r.json();}catch(e){}
    if(r.status===401){toast('نشست منقضی شده؛ دوباره وارد شوید',false);setTimeout(function(){location.reload();},1300);return {success:false,message:'نشست منقضی شد'};}
    return d||{success:false,message:'پاسخ نامعتبر از سرور'};
  }catch(e){return {success:false,message:'خطا در ارتباط با سرور'};}
}
function xhrUpload(url,fd,onProgress){
  return new Promise(function(resolve){
    const x=new XMLHttpRequest();
    x.open('POST',url);x.timeout=240000;
    x.upload.onprogress=function(e){if(e.lengthComputable&&onProgress)onProgress(e.loaded/e.total);};
    x.onload=function(){
      let d=null;try{d=JSON.parse(x.responseText);}catch(e){}
      if(x.status===401){toast('نشست منقضی شده؛ دوباره وارد شوید',false);setTimeout(function(){location.reload();},1300);}
      if(!d)d={success:false,message:x.status===413?'حجم فایل بیش از حد مجاز است':'پاسخ نامعتبر ('+x.status+')'};
      resolve(d);
    };
    x.onerror=function(){resolve({success:false,message:'خطا در ارتباط با سرور'});};
    x.ontimeout=function(){resolve({success:false,message:'زمان آپلود به پایان رسید'});};
    x.send(fd);
  });
}
function compressImage(file){
  return new Promise(function(resolve){
    if(!/^image\/(jpeg|png|webp)$/.test(file.type)||file.size<900*1024){resolve(file);return;}
    const url=URL.createObjectURL(file),img=new Image();
    img.onload=function(){
      try{
        const MAX=1600;
        const s=Math.min(1,MAX/Math.max(img.naturalWidth,img.naturalHeight));
        const w=Math.round(img.naturalWidth*s),h=Math.round(img.naturalHeight*s);
        const c=document.createElement('canvas');c.width=w;c.height=h;
        const g=c.getContext('2d');g.fillStyle='#fff';g.fillRect(0,0,w,h);g.drawImage(img,0,0,w,h);
        c.toBlob(function(b){
          URL.revokeObjectURL(url);
          if(b&&b.size<file.size)resolve(new File([b],file.name.replace(/\.[^.]+$/,'')+'.jpg',{type:'image/jpeg'}));
          else resolve(file);
        },'image/jpeg',0.85);
      }catch(e){URL.revokeObjectURL(url);resolve(file);}
    };
    img.onerror=function(){URL.revokeObjectURL(url);resolve(file);};
    img.src=url;
  });
}
function mediaUrl(id,fn){return '/media/menu/'+encodeURIComponent(id)+'/'+encodeURIComponent(fn);}

/* ---------- Tabs ---------- */
const LOADERS={dashboard:loadDashboard,menu:loadMenu,tables:loadTables,staff:loadStaff,orders:loadOrders,moments:loadMoments,loyalty:loadLoyalty,report:loadReport,theme:loadTheme,settings:loadSettings};
function showTab(name){
  if(!LOADERS[name])name='dashboard';
  document.querySelectorAll('#adminTabs .chip').forEach(function(b){b.classList.toggle('active',b.dataset.tab===name);if(b.dataset.tab===name&&b.scrollIntoView)b.scrollIntoView({block:'nearest',inline:'nearest'});});
  document.querySelectorAll('.tab-content').forEach(function(c){c.classList.toggle('hide',c.dataset.tab!==name);});
  try{history.replaceState(null,'','#'+name);}catch(e){}
  LOADERS[name]();
}
async function logout(){await fetch('/logout',{method:'POST'});location.reload();}


/* ---------- Moments ---------- */
let momentsCache=[];
async function loadMoments(){
  const d=await call('/admin/api/moments');
  if(!d.success){toast(d.message||'خطا در بارگذاری',false);return;}
  momentsCache=d.moments||[];
  $('mo_enabled').checked=!!d.enabled;
  $('moCount').textContent=fmt(momentsCache.length)+' از '+fmt(d.max||0);
  renderMoments();
}
function renderMoments(){
  const box=$('moAdminList');
  if(!momentsCache.length){box.innerHTML='<div class="empty">هنوز عکسی ثبت نشده است</div>';return;}
  box.innerHTML='<div class="mo-agrid">'+momentsCache.map(function(m){
    return '<div class="mo-acard"><a href="'+esc(m.url)+'" target="_blank" rel="noopener" class="mo-athumb"><img loading="lazy" alt="" src="'+esc(m.url)+'"></a>'+
      '<div class="mo-ainfo"><div class="mo-atop"><span>'+esc(m.table_name||'—')+'</span><span>♥ '+fmt(m.likes)+'</span></div>'+
      '<div class="mo-adate">'+esc(fa(m.created||''))+'</div>'+
      (m.caption?'<div class="mo-acap">'+esc(m.caption)+'</div>':'')+
      '<button class="btn btn-danger btn-sm btn-block" data-act="mo-del" data-id="'+esc(m.id)+'">'+ic('trash')+' حذف کامل</button></div></div>';
  }).join('')+'</div>';
}
async function saveMomentsEnabled(on){
  const d=await call('/admin/api/settings',{json:{moments_enabled:on}});
  if(d.success)toast(on?'بخش لحظه‌ها فعال شد':'بخش لحظه‌ها غیرفعال شد',true);
  else{$('mo_enabled').checked=!on;toast(d.message||'خطا',false);}
}
async function deleteMoment(id){
  if(!confirm('این عکس برای همیشه از دستگاه حذف شود؟ این کار قابل بازگشت نیست.'))return;
  const d=await call('/admin/api/moments/'+encodeURIComponent(id),{method:'DELETE'});
  toast(d.success?'عکس حذف شد':(d.message||'خطا'),!!d.success);
  loadMoments();
}

document.addEventListener('wheel',function(e){const t=e.target.closest&&e.target.closest('#adminTabs');if(t&&Math.abs(e.deltaY)>Math.abs(e.deltaX)){t.scrollLeft-=e.deltaY;e.preventDefault();}},{passive:false});

/* ---------- Loyalty (باشگاه مشتریان) ---------- */
let loyCache=[],loyTimer=null;
async function loadLoyalty(){fetchLoy(true);}
async function fetchLoy(applySettings){
  const q=(($('loySearch')||{}).value||'').trim();
  const d=await call('/admin/api/customers?q='+encodeURIComponent(q));
  if(!d.success){toast(d.message||'خطا در بارگذاری',false);return;}
  CUR=d.currency||CUR;
  if(applySettings){
    const s=d.settings||{};
    $('loy_enabled').checked=!!s.enabled;$('loy_orders').value=s.orders;$('loy_percent').value=s.percent;
    $('loy_cap').value=s.max_discount||0;$('loy_oneperday').checked=!!s.one_per_day;
  }
  const sm=d.summary||{};
  $('loyKpis').innerHTML=[[fmt(sm.customers),'مشتریان ثبت‌نام‌شده','users'],[fmt(sm.pending_rewards),'تخفیف آماده‌ی استفاده','star'],[fmt(sm.rewards_used),'تخفیف استفاده‌شده','check'],[fmt(sm.total_discount),'مجموع تخفیف ('+CUR+')','dollar']].map(function(k){
    return '<div class="kpi"><span class="ki">'+ic(k[2])+'</span><div class="v">'+k[0]+'</div><div class="l">'+esc(k[1])+'</div></div>';
  }).join('');
  loyCache=d.customers||[];
  renderLoyList(d);
}
function renderLoyList(d){
  const c=$('loyList');
  if(!loyCache.length){c.innerHTML='<div class="empty">'+((($('loySearch').value||'').trim())?'مشتری‌ای یافت نشد':'هنوز مشتری‌ای ثبت‌نام نکرده است')+'</div>';return;}
  c.innerHTML=loyCache.map(function(x){
    return '<div class="row"><div class="thumb">'+ic('user')+'</div><div class="grow"><div class="nm"><bdi dir="ltr">'+esc(x.phone)+'</bdi>'+(x.name?' — '+esc(x.name):'')+'</div>'+
      '<div class="meta">سفارش تحویل‌شده: '+fmt(x.visits)+' · پیشرفت: '+fmt(x.progress)+' از '+fmt(x.need)+' · مجموع خرید: '+fmt(x.total_spent)+' '+esc(CUR)+'</div>'+
      '<div class="meta">تخفیف آماده: '+fmt(x.rewards)+' · استفاده‌شده: '+fmt(x.rewards_used)+(x.last_visit_j?' · آخرین مراجعه: '+esc(fa(x.last_visit_j)):'')+'</div></div>'+
      (x.rewards>0?'<span class="badge st-ready">'+fmt(x.rewards)+' تخفیف آماده</span>':'')+
      '<div class="acts"><button class="btn btn-ghost btn-sm btn-icon" data-act="lc-edit" data-id="'+esc(x.phone)+'" aria-label="ویرایش">'+ic('edit')+'</button></div></div>';
  }).join('')+(d&&d.truncated?'<div class="hint">فقط ۵۰۰ مورد اول از '+fmt(d.matched)+' مشتری نمایش داده شد؛ برای پیدا کردن بقیه جستجو کنید.</div>':'');
}
async function saveLoySettings(){
  const body={loyalty_orders:parseInt($('loy_orders').value,10),loyalty_percent:parseFloat($('loy_percent').value),
    loyalty_max_discount:parseInt($('loy_cap').value,10)||0,loyalty_one_per_day:$('loy_oneperday').checked,loyalty_enabled:$('loy_enabled').checked};
  if(!(body.loyalty_orders>=1)||!(body.loyalty_percent>0)){toast('تعداد سفارش و درصد تخفیف را درست وارد کنید',false);return;}
  const d=await call('/admin/api/settings',{json:body});
  toast(d.success?'تنظیمات باشگاه ذخیره شد':(d.message||'خطا'),!!d.success);
  if(d.success)fetchLoy(true);
}
async function saveLoyEnabled(on){
  const d=await call('/admin/api/settings',{json:{loyalty_enabled:on}});
  if(d.success)toast(on?'باشگاه مشتریان فعال شد':'باشگاه مشتریان غیرفعال شد',true);
  else{$('loy_enabled').checked=!on;toast(d.message||'خطا',false);}
}
function openLoyEdit(phone){
  const x=loyCache.find(function(v){return v.phone===phone;});if(!x)return;
  $('lc_phone').value=x.phone;$('lc_phone_show').textContent=x.phone;
  $('lc_name').value=x.name||'';$('lc_progress').value=x.progress;$('lc_rewards').value=x.rewards;$('lc_pin').value='';
  openModal('loyEditModal');
}
async function saveLoyCustomer(){
  const ph=$('lc_phone').value;
  const d=await call('/admin/api/customers/'+encodeURIComponent(ph),{method:'PUT',json:{name:$('lc_name').value.trim(),progress:$('lc_progress').value,rewards:$('lc_rewards').value}});
  if(d.success){toast('ذخیره شد',true);closeModal('loyEditModal');fetchLoy(false);}else toast(d.message||'خطا',false);
}
async function resetLoyPin(){
  const pin=$('lc_pin').value.trim();
  if(!/^[0-9\u06F0-\u06F9\u0660-\u0669]{4}$/.test(pin)){toast('رمز جدید باید دقیقاً ۴ رقم باشد',false);return;}
  if(!confirm('رمز این مشتری تغییر کند؟ ورودهای قبلی او از همه‌ی گوشی‌ها باطل می‌شود.'))return;
  const d=await call('/admin/api/customers/'+encodeURIComponent($('lc_phone').value)+'/reset-pin',{json:{pin:pin}});
  if(d.success){toast('رمز جدید ثبت شد؛ آن را به مشتری اطلاع دهید',true);$('lc_pin').value='';}else toast(d.message||'خطا',false);
}
async function deleteLoyCustomer(){
  if(!confirm('این مشتری و امتیازهایش برای همیشه حذف شود؟'))return;
  const d=await call('/admin/api/customers/'+encodeURIComponent($('lc_phone').value),{method:'DELETE'});
  if(d.success){toast('حذف شد',true);closeModal('loyEditModal');fetchLoy(false);}else toast(d.message||'خطا',false);
}

/* ---------- Dashboard ---------- */
async function loadDashboard(){
  const d=await call('/admin/api/dashboard');if(!d.success)return;
  CUR=d.currency||CUR;
  $('kpiGrid').innerHTML=[[fmt(d.today_revenue),'درآمد امروز ('+CUR+')','pr','dollar',' hot'],[fmt(d.today_orders),'سفارش‌های امروز','','clipboard',''],[fmt(d.week_revenue),'درآمد ۷ روز اخیر ('+CUR+')','','dashboard',''],[fmt(d.total_orders),'کل سفارش‌ها','','bag','']].map(function(k){
    return '<div class="kpi'+k[4]+'"><span class="ki">'+ic(k[3])+'</span><div class="v '+k[2]+'">'+k[0]+'</div><div class="l">'+esc(k[1])+'</div></div>';
  }).join('');
  const days=d.last7||[];
  const max=Math.max.apply(null,days.map(function(x){return x.revenue;}).concat([1]));
  $('chart').innerHTML=days.map(function(x){
    const h=Math.max(3,Math.round(x.revenue/max*120));
    const v=x.revenue>=1000?fmt(Math.round(x.revenue/1000))+'k':(x.revenue?fmt(x.revenue):'');
    return '<div class="col"><div class="val">'+v+'</div><div class="bar" style="height:'+h+'px" title="'+fmt(x.revenue)+'"></div><div class="lb">'+esc(fa(x.label))+'</div></div>';
  }).join('');
  const top=d.top_items||[];
  $('topItems').innerHTML=top.length?top.map(function(it,i){
    return '<div class="row"><div class="grow"><div class="nm">'+fmt(i+1)+'. '+esc(it.name)+'</div></div><span class="badge st-preparing">'+fmt(it.qty)+' فروش</span><span class="badge st-ready">'+fmt(it.revenue)+' '+esc(CUR)+'</span></div>';
  }).join(''):'<div class="empty">هنوز فروشی ثبت نشده</div>';
}

/* ---------- Menu ---------- */
async function loadMenu(){
  const r=await Promise.all([call('/admin/api/menu'),call('/admin/api/categories')]);
  menuCache=r[0].menu||[];categoriesCache=r[1].categories||[];
  renderMenuList();
}
function renderMenuList(){
  const q=($('menuSearch').value||'').trim().toLowerCase();
  const list=menuCache.filter(function(m){return !q||(m.name||'').toLowerCase().indexOf(q)>=0||(m.category||'').toLowerCase().indexOf(q)>=0;});
  const c=$('menuList');
  if(!list.length){c.innerHTML='<div class="empty">'+(menuCache.length?'نتیجه‌ای یافت نشد':'هنوز آیتمی در منو ثبت نشده')+'</div>';return;}
  c.innerHTML=list.map(function(it){
    const n=(it.images||[]).length,off=it.available===false;
    const th=n?'<img alt="" loading="lazy" src="'+mediaUrl(it.id,it.images[0])+'">':ic('image');
    return '<div class="row'+(off?' off':'')+'"><div class="thumb">'+th+'</div>'+
      '<div class="grow"><div class="nm">'+esc(it.name)+(off?' <span class="badge st-cancelled">غیرفعال</span>':'')+'</div>'+
      '<div class="meta">'+esc(it.category||'-')+' · '+fmt(it.price)+' '+esc(CUR)+' · '+fmt(n)+' تصویر</div></div>'+
      '<div class="acts"><button class="btn btn-sm '+(off?'btn-ok':'btn-ghost')+'" data-act="m-toggle" data-id="'+esc(it.id)+'">'+(off?'فعال کن':'غیرفعال کن')+'</button>'+
      '<button class="btn btn-ghost btn-sm btn-icon" title="ویرایش" data-act="m-edit" data-id="'+esc(it.id)+'">'+ic('edit')+'</button>'+
      '<button class="btn btn-ghost btn-sm btn-icon" title="کپی" data-act="m-copy" data-id="'+esc(it.id)+'">'+ic('copy')+'</button>'+
      '<button class="btn btn-danger btn-sm btn-icon" title="حذف" data-act="m-del" data-id="'+esc(it.id)+'">'+ic('trash')+'</button></div></div>';
  }).join('');
}
function openMenuModal(item){
  if(miBusy)return;
  miItemId=item?item.id:'';
  miExisting=item?(item.images||[]).slice():[];
  miQueue.forEach(function(q){URL.revokeObjectURL(q.url);});miQueue=[];
  $('menuModalTitle').textContent=item?'ویرایش آیتم':'افزودن آیتم';
  $('mi_id').value=miItemId;
  $('mi_name').value=item?item.name:'';
  $('mi_price').value=item?item.price:'';
  const cats=categoriesCache.slice();
  if(item&&item.category&&cats.indexOf(item.category)<0)cats.push(item.category);
  $('mi_category').innerHTML=cats.map(function(c){return '<option value="'+esc(c)+'"'+(item&&item.category===c?' selected':'')+'>'+esc(c)+'</option>';}).join('')||'<option value="عمومی">عمومی</option>';
  $('mi_desc').value=item?(item.description||''):'';
  $('mi_avail').value=item&&item.available===false?'false':'true';
  $('mi_overall').classList.add('hide');
  renderImageManager();
  openModal('menuModal');
}
function closeMenuModal(){
  if(miBusy){toast('تا پایان آپلود صبر کنید',false);return;}
  miQueue.forEach(function(q){URL.revokeObjectURL(q.url);});miQueue=[];
  closeModal('menuModal');
}
function qLabel(q){return {wait:'در صف',prep:'بهینه‌سازی…',up:fmt(Math.round(q.pct*100))+'٪',done:'ارسال شد',err:q.msg||'خطا'}[q.state]||'';}
function renderImageManager(){
  $('mi_count').textContent='('+fmt(miExisting.length+miQueue.length)+' از '+fmt(MAX_IMAGES)+')';
  $('mi_existing').innerHTML=miExisting.map(function(fn,i){
    return '<div class="tile"><img alt="" src="'+mediaUrl(miItemId,fn)+'"><div class="tb">'+
      '<button class="tbtn" title="حذف" data-act="img-del" data-fn="'+esc(fn)+'">'+ic('x')+'</button>'+
      (i>0?'<button class="tbtn" title="تصویر اصلی (کاور) شود" data-act="img-cover" data-fn="'+esc(fn)+'">'+ic('star')+'</button>':'<span></span>')+
      '</div>'+(i===0?'<span class="cover">کاور</span>':'')+'</div>';
  }).join('');
  $('mi_queue').innerHTML=miQueue.map(function(q){
    return '<div class="tile" data-qid="'+q.id+'"><img alt="" src="'+q.url+'">'+
      (miBusy?'':'<div class="tb"><button class="tbtn" title="حذف از صف" data-act="q-remove" data-qid="'+q.id+'">'+ic('x')+'</button><span></span></div>')+
      '<div class="tp"><span class="st">'+esc(qLabel(q))+'</span><div class="pbar"><i style="width:'+Math.round(q.pct*100)+'%"></i></div></div></div>';
  }).join('');
}
function updateTile(q){
  const el=document.querySelector('[data-qid="'+q.id+'"]');if(!el)return;
  el.classList.toggle('err',q.state==='err');el.classList.toggle('done',q.state==='done');
  el.querySelector('.st').textContent=qLabel(q);
  el.querySelector('.pbar>i').style.width=Math.round(q.pct*100)+'%';
}
function setOverall(i,n,p){
  const pct=Math.min(100,Math.round(((i+p)/n)*100));
  $('mi_ov_label').textContent='در حال آپلود تصویر '+fmt(i+1)+' از '+fmt(n);
  $('mi_ov_pct').textContent=fmt(pct)+'٪';
  $('mi_ov_bar').style.width=pct+'%';
}
function addFiles(list){
  const files=Array.from(list||[]).filter(function(f){return /^image\//.test(f.type)||/\.(jpe?g|png|gif|bmp|webp)$/i.test(f.name);});
  if(!files.length){toast('فایل تصویر معتبر انتخاب نشد',false);return;}
  const room=MAX_IMAGES-miExisting.length-miQueue.length;
  if(room<=0){toast('حداکثر '+fmt(MAX_IMAGES)+' تصویر برای هر آیتم مجاز است',false);return;}
  if(files.length>room)toast('فقط '+fmt(room)+' تصویر دیگر جا دارد؛ بقیه نادیده گرفته شد',false);
  files.slice(0,room).forEach(function(f){miQueue.push({id:'q'+(++qSeq),file:f,url:URL.createObjectURL(f),state:'wait',pct:0,msg:''});});
  renderImageManager();
}
function setBusy(b){
  miBusy=b;
  $('mi_save').disabled=b;$('mi_cancel').disabled=b;
  $('mi_save').innerHTML=b?'در حال ذخیره…':ic('check')+' ذخیره';
}
async function saveMenuItem(){
  if(miBusy)return;
  const name=$('mi_name').value.trim();
  if(!name){toast('نام آیتم را وارد کنید',false);return;}
  const body={name:name,price:$('mi_price').value||0,category:$('mi_category').value,description:$('mi_desc').value.trim(),available:$('mi_avail').value};
  setBusy(true);
  let id=miItemId;
  const res=id?await call('/admin/api/menu/'+encodeURIComponent(id),{method:'PUT',json:body}):await call('/admin/api/menu',{method:'POST',json:body});
  if(!res.success){toast(res.message||'خطا در ذخیره',false);setBusy(false);return;}
  if(!id){id=res.item.id;miItemId=id;$('mi_id').value=id;miExisting=[];}
  const pending=miQueue.filter(function(q){return q.state!=='done';});
  let failed=0;
  if(pending.length){
    $('mi_overall').classList.remove('hide');
    renderImageManager();
    for(let i=0;i<pending.length;i++){
      const q=pending[i];
      q.state='prep';q.pct=0;q.msg='';updateTile(q);setOverall(i,pending.length,0);
      const f=await compressImage(q.file);
      q.state='up';updateTile(q);
      const fd=new FormData();fd.append('image',f,f.name);
      const r=await xhrUpload('/admin/api/menu/'+encodeURIComponent(id)+'/images',fd,function(p){q.pct=p;updateTile(q);setOverall(i,pending.length,p);});
      if(r&&r.success){q.state='done';q.pct=1;miExisting=r.images||miExisting;}
      else{q.state='err';q.msg=(r&&r.message)||'خطا';failed++;}
      updateTile(q);setOverall(i,pending.length,1);
    }
  }
  setBusy(false);
  if(failed){
    miQueue.filter(function(q){return q.state==='done';}).forEach(function(q){URL.revokeObjectURL(q.url);});
    miQueue=miQueue.filter(function(q){return q.state!=='done';});
    $('menuModalTitle').textContent='ویرایش آیتم';
    renderImageManager();loadMenu();
    toast(fmt(failed)+' تصویر آپلود نشد؛ می‌توانید دوباره ذخیره بزنید',false);
  }else{
    miQueue.forEach(function(q){URL.revokeObjectURL(q.url);});miQueue=[];
    closeModal('menuModal');loadMenu();toast('ذخیره شد',true);
  }
}
async function menuAction(act,id){
  const it=menuCache.find(function(x){return x.id===id;});
  if(act==='m-edit'){if(it)openMenuModal(it);return;}
  if(act==='m-toggle'&&it){
    const d=await call('/admin/api/menu/'+encodeURIComponent(id),{method:'PUT',json:{available:it.available===false?'true':'false'}});
    toast(d.success?'وضعیت تغییر کرد':(d.message||'خطا'),!!d.success);if(d.success)loadMenu();return;
  }
  if(act==='m-copy'){
    const d=await call('/admin/api/menu/'+encodeURIComponent(id)+'/duplicate',{method:'POST'});
    toast(d.success?'کپی شد':(d.message||'خطا'),!!d.success);if(d.success)loadMenu();return;
  }
  if(act==='m-del'){
    if(!confirm('این آیتم و تصاویرش حذف شود؟'))return;
    const d=await call('/admin/api/menu/'+encodeURIComponent(id),{method:'DELETE'});
    toast(d.success?'حذف شد':(d.message||'خطا'),!!d.success);if(d.success)loadMenu();
  }
}
async function imgDelete(fn){
  if(!confirm('این تصویر حذف شود؟'))return;
  const d=await call('/admin/api/menu/'+encodeURIComponent(miItemId)+'/image/'+encodeURIComponent(fn),{method:'DELETE'});
  if(d.success){miExisting=d.images||[];renderImageManager();loadMenu();}else toast(d.message||'خطا',false);
}
async function imgCover(fn){
  const d=await call('/admin/api/menu/'+encodeURIComponent(miItemId)+'/image/'+encodeURIComponent(fn)+'/cover',{method:'POST'});
  if(d.success){miExisting=d.images||[];renderImageManager();loadMenu();toast('تصویر کاور تغییر کرد',true);}else toast(d.message||'خطا',false);
}

/* ---------- Categories ---------- */
async function openCategories(){
  const d=await call('/admin/api/categories');
  const list=d.categories||[];categoriesCache=list;
  $('catList').innerHTML=list.length?list.map(function(c,i){
    return '<div class="row"><div class="grow"><div class="nm">'+esc(c)+'</div></div><button class="btn btn-danger btn-sm btn-icon" data-act="cat-del" data-i="'+i+'">'+ic('trash')+'</button></div>';
  }).join(''):'<div class="empty">دسته‌ای ثبت نشده</div>';
  openModal('categoriesModal');
}
async function addCategory(){
  const name=$('newCatName').value.trim();if(!name)return;
  const d=await call('/admin/api/categories',{json:{name:name}});
  if(d.success){$('newCatName').value='';openCategories();}else toast(d.message||'خطا',false);
}

/* ---------- Tables ---------- */
let tablesCache=[];
async function loadTables(){
  const d=await call('/admin/api/tables');
  tablesCache=d.tables||[];
  const c=$('tablesList');
  if(!tablesCache.length){c.innerHTML='<div class="empty">هنوز میزی ثبت نشده</div>';return;}
  const v=Date.now();
  c.innerHTML=tablesCache.map(function(t){
    return '<div class="row"><div class="grow"><div class="nm">'+esc(t.name)+'</div><div class="meta">شناسه: '+esc(t.id)+'</div>'+
      '<div class="qrbox"><img alt="QR" src="/qr/'+encodeURIComponent(t.id)+'.png?v='+v+'"><div class="hint">مشتری با اسکن این کد، منوی همین میز را می‌بیند.<br><a href="/qr/'+encodeURIComponent(t.id)+'.png?download=1" download="table_'+esc(t.id)+'.png">'+'دانلود QR</a></div></div></div>'+
      '<div class="acts"><button class="btn btn-ghost btn-sm btn-icon" data-act="t-edit" data-id="'+esc(t.id)+'">'+ic('edit')+'</button>'+
      '<button class="btn btn-danger btn-sm btn-icon" data-act="t-del" data-id="'+esc(t.id)+'">'+ic('trash')+'</button></div></div>';
  }).join('');
}
function openTableModal(t){
  $('tableModalTitle').textContent=t?'ویرایش میز':'افزودن میز';
  $('t_id').value=t?t.id:'';$('t_name').value=t?t.name:'';
  openModal('tableModal');
}
async function saveTable(){
  const id=$('t_id').value,name=$('t_name').value.trim();
  if(!name){toast('نام میز را وارد کنید',false);return;}
  const d=id?await call('/admin/api/tables/'+encodeURIComponent(id),{method:'PUT',json:{name:name}}):await call('/admin/api/tables',{json:{name:name}});
  if(d.success){toast('ذخیره شد',true);closeModal('tableModal');loadTables();}else toast(d.message||'خطا',false);
}

/* ---------- Staff ---------- */
let staffCache=[];
async function loadStaff(){
  const d=await call('/admin/api/staff');
  staffCache=d.staff||[];
  const c=$('staffList');
  if(!staffCache.length){c.innerHTML='<div class="empty">هنوز پرسنلی ثبت نشده</div>';return;}
  c.innerHTML=staffCache.map(function(s){
    return '<div class="row"><div class="thumb">'+ic('user')+'</div><div class="grow"><div class="nm">'+esc(s.name||s.username)+'</div><div class="meta">نام کاربری: '+esc(s.username)+' · نقش: '+esc(s.role||'گارسون')+'</div></div>'+
      '<div class="acts"><button class="btn btn-ghost btn-sm btn-icon" data-act="s-edit" data-id="'+esc(s.id)+'">'+ic('edit')+'</button>'+
      '<button class="btn btn-danger btn-sm btn-icon" data-act="s-del" data-id="'+esc(s.id)+'">'+ic('trash')+'</button></div></div>';
  }).join('');
}
function openStaffModal(s){
  $('staffModalTitle').textContent=s?'ویرایش پرسنل':'افزودن پرسنل';
  $('s_id').value=s?s.id:'';$('s_name').value=s?(s.name||''):'';
  $('s_username').value=s?s.username:'';$('s_password').value='';
  $('s_role').value=s?(s.role||'گارسون'):'گارسون';
  openModal('staffModal');
}
async function saveStaff(){
  const id=$('s_id').value;
  const body={name:$('s_name').value.trim(),username:$('s_username').value.trim(),password:$('s_password').value.trim(),role:$('s_role').value.trim()};
  if(!body.username){toast('نام کاربری الزامی است',false);return;}
  if(!id&&!body.password){toast('رمز عبور الزامی است',false);return;}
  const d=id?await call('/admin/api/staff/'+encodeURIComponent(id),{method:'PUT',json:body}):await call('/admin/api/staff',{json:body});
  if(d.success){toast('ذخیره شد',true);closeModal('staffModal');loadStaff();}else toast(d.message||'خطا',false);
}

/* ---------- Orders ---------- */
async function loadOrders(){
  const d=await call('/admin/api/orders');
  ordersAll=d.orders||[];renderOrders();
}
function renderOrders(){
  const list=ordersFilter==='all'?ordersAll:ordersAll.filter(function(o){return o.status===ordersFilter;});
  const c=$('ordersList');
  if(!list.length){c.innerHTML='<div class="empty">سفارشی یافت نشد</div>';return;}
  c.innerHTML=list.map(function(o){
    return '<div class="row"><div class="grow"><div class="nm">'+esc(o.table_name||o.table_id)+'</div>'+
      '<div class="meta">'+esc(fa(o.created_j||''))+' — '+esc(fa(o.created_time||''))+' · '+fmt(o.total)+' '+esc(CUR)+'</div>'+
      '<div class="meta">'+o.items.map(function(i){return esc(i.name)+' × '+fmt(i.qty);}).join(' • ')+'</div>'+
      (o.customer_phone?'<div class="meta">'+ic('star')+' مشتری باشگاه: <bdi dir="ltr">'+esc(o.customer_phone)+'</bdi>'+(o.discount?' — تخفیف: '+fmt(o.discount)+' '+esc(CUR):'')+'</div>':'')+
      (o.accepted_by?'<div class="meta">'+ic('user')+' '+esc(o.accepted_by)+'</div>':'')+'</div>'+
      '<span class="badge st-'+esc(o.status)+'">'+esc(statusLabel(o.status))+'</span></div>';
  }).join('');
}

/* ---------- Theme ---------- */
const COLOR_FIELDS=[['primary','رنگ اصلی (دکمه‌ها و تأکیدها)'],['bg','پس‌زمینه صفحه'],['surface','پس‌زمینه کارت‌ها'],['text','رنگ متن'],['muted','رنگ متن کم‌رنگ'],['header_bg','پس‌زمینه سربرگ'],['header_text','رنگ متن سربرگ']];
const SLIDER_FIELDS=[['font_base','اندازه فونت پایه',12,20],['title_size','اندازه عنوان سایت',16,40],['subtitle_size','اندازه توضیح زیر عنوان',11,20],['item_size','اندازه نام آیتم‌های منو',12,20],['radius','گردی گوشه‌ها',0,28],['logo_size','اندازه لوگو',56,160]];
function hexRgb(h){h=h.replace('#','');return [parseInt(h.substr(0,2),16),parseInt(h.substr(2,2),16),parseInt(h.substr(4,2),16)];}
function toHex(r,g,b){return '#'+[r,g,b].map(function(v){return Math.max(0,Math.min(255,Math.round(v))).toString(16).padStart(2,'0');}).join('');}
function shade(h,f){const c=hexRgb(h);return f<0?toHex(c[0]*(1+f),c[1]*(1+f),c[2]*(1+f)):toHex(c[0]+(255-c[0])*f,c[1]+(255-c[1])*f,c[2]+(255-c[2])*f);}
function lum(h){const c=hexRgb(h);return (0.299*c[0]+0.587*c[1]+0.114*c[2])/255;}
function fontStack(t){
  if(t.font==='custom'&&customFont)return "'"+customFont.family+"',Tahoma,'Segoe UI',sans-serif";
  return FONT_STACKS[t.font]||FONT_STACKS.system;
}
function themeVars(t){
  const p=hexRgb(t.primary),x=hexRgb(t.text);
  return {
    '--primary':t.primary,'--primary-600':shade(t.primary,-0.14),'--primary-soft':'rgba('+p.join(',')+',.12)',
    '--on-primary':lum(t.primary)>0.62?'#1c1917':'#ffffff',
    '--bg':t.bg,'--surface':t.surface,'--text':t.text,'--muted':t.muted,
    '--border':'rgba('+x.join(',')+',.12)','--border-strong':'rgba('+x.join(',')+',.22)',
    '--header-bg':t.header_bg,'--header-text':t.header_text,
    '--radius':t.radius+'px','--radius-sm':Math.max(4,Math.round(t.radius*0.6))+'px','--radius-lg':(t.radius+8)+'px',
    '--fs-base':t.font_base+'px','--fs-title':t.title_size+'px','--fs-sub':t.subtitle_size+'px','--fs-item':t.item_size+'px',
    '--primary-glow':'rgba('+p.join(',')+',.38)',
    '--logo-size':t.logo_size+'px','--logo-radius':({circle:'50%',rounded:'26%',free:'12px'})[t.logo_shape]||'50%'
  };
}
function renderPreview(){
  if(!theme)return;
  const pv=$('pv'),v=themeVars(theme);
  Object.keys(v).forEach(function(k){pv.style.setProperty(k,v[k]);});
  pv.style.setProperty('--font',fontStack(theme));
  const pl=$('pv_logo');pl.className='pv-logo'+(logoUrl?(theme.logo_shape==='free'?' free':''):' mono');
  pl.innerHTML=logoUrl?'<img alt="" src="'+esc(logoUrl)+'">':esc(($('th_title').value||'ک').trim().charAt(0));
  $('pv_title').textContent=$('th_title').value||'عنوان سایت';
  $('pv_sub').textContent=$('th_desc').value;
}
function applyAdminAccent(){
  const v=themeVars(theme),keys=['--primary','--primary-600','--primary-soft','--on-primary','--radius','--radius-sm','--radius-lg','--fs-base'];
  keys.forEach(function(k){document.documentElement.style.setProperty(k,v[k]);});
  document.documentElement.style.setProperty('--font',fontStack(theme));
}
function buildThemeControls(){
  $('colorFields').innerHTML=COLOR_FIELDS.map(function(f){
    return '<div class="color-row"><label for="c_'+f[0]+'">'+f[1]+'</label><input type="color" id="c_'+f[0]+'" data-ck="'+f[0]+'"><input class="hex" id="h_'+f[0]+'" data-hk="'+f[0]+'" maxlength="7" spellcheck="false"></div>';
  }).join('');
  const sl=function(f){return '<div class="rng"><div class="rt"><span>'+f[1]+'</span><output id="o_'+f[0]+'"></output></div><input type="range" id="s_'+f[0]+'" data-sk="'+f[0]+'" min="'+f[2]+'" max="'+f[3]+'" step="1"></div>';};
  $('sliderFields').innerHTML=SLIDER_FIELDS.filter(function(f){return f[0]!=='logo_size';}).map(sl).join('');
  $('logoSlider').innerHTML=SLIDER_FIELDS.filter(function(f){return f[0]==='logo_size';}).map(sl).join('');
  $('presetList').innerHTML=Object.keys(THEME_PRESETS).map(function(k){
    const p=THEME_PRESETS[k];
    return '<button class="preset" data-act="preset" data-k="'+k+'"><span class="dots"><i style="background:'+p.header_bg+'"></i><i style="background:'+p.primary+'"></i><i style="background:'+p.bg+'"></i></span>'+esc(p.label)+'</button>';
  }).join('');
}
function fillThemeControls(){
  COLOR_FIELDS.forEach(function(f){$('c_'+f[0]).value=theme[f[0]];$('h_'+f[0]).value=theme[f[0]];});
  SLIDER_FIELDS.forEach(function(f){$('s_'+f[0]).value=theme[f[0]];$('o_'+f[0]).textContent=theme[f[0]]+' px';});
  buildFontSelect();
  renderFontInfo();
  $('th_logo_shape').value=theme.logo_shape||'circle';
}
function buildFontSelect(){
  let h=Object.keys(FONT_LABELS).map(function(k){return '<option value="'+k+'">'+esc(FONT_LABELS[k])+'</option>';}).join('');
  if(customFont)h+='<option value="custom">فونت دلخواه ('+esc(customFont.name)+')</option>';
  const s=$('th_font');s.innerHTML=h;
  if(theme.font==='custom'&&!customFont)theme.font='system';
  s.value=theme.font;
}
function renderFontInfo(){
  $('fontInfo').textContent=customFont?('فونت بارگذاری‌شده: '+customFont.name):'فونتی بارگذاری نشده است.';
  $('fontDel').classList.toggle('hide',!customFont);
}
async function loadTheme(){
  const d=await call('/admin/api/theme');
  if(!d.success){toast(d.message||'خطا در دریافت تم',false);return;}
  theme=d.theme;customFont=d.custom_font||null;logoUrl=d.logo||'';
  if(!$('colorFields').children.length)buildThemeControls();
  $('th_title').value=d.site_title||'';$('th_desc').value=d.site_description||'';
  fillThemeControls();renderPreview();
}
function setThemeColor(k,v){theme[k]=v.toLowerCase();}
function applyPreset(k){
  const p=THEME_PRESETS[k];if(!p)return;
  COLOR_FIELDS.forEach(function(f){theme[f[0]]=p[f[0]];});
  fillThemeControls();renderPreview();toast('قالب «'+p.label+'» اعمال شد؛ برای ثبت نهایی ذخیره را بزنید',true);
}
function resetTheme(){
  if(!confirm('همه‌ی رنگ‌ها، فونت و اندازه‌ها به حالت پیش‌فرض برگردد؟'))return;
  const keep=theme.custom_font;
  theme=Object.assign({},THEME_DEFAULTS,{custom_font:keep});
  fillThemeControls();renderPreview();toast('پیش‌فرض‌ها بارگذاری شد؛ برای ثبت نهایی ذخیره را بزنید',true);
}
async function saveTheme(){
  const btn=$('themeSave');btn.disabled=true;
  const d=await call('/admin/api/theme',{json:{theme:theme,site_title:$('th_title').value.trim(),site_description:$('th_desc').value.trim()}});
  btn.disabled=false;
  if(d.success){theme=d.theme;applyAdminAccent();toast('ظاهر سایت ذخیره شد',true);}else toast(d.message||'خطا در ذخیره',false);
}
async function uploadFont(file){
  if(!file)return;
  if(!/\.(woff2?|ttf|otf)$/i.test(file.name)){toast('فقط فایل woff2 / woff / ttf / otf مجاز است',false);return;}
  if(file.size>5*1024*1024){toast('حجم فونت باید کمتر از ۵ مگابایت باشد',false);return;}
  const bar=$('fontBar');bar.classList.remove('hide');bar.firstElementChild.style.width='0%';
  const fd=new FormData();fd.append('font',file,file.name);
  const d=await xhrUpload('/admin/api/theme/font',fd,function(p){bar.firstElementChild.style.width=Math.round(p*100)+'%';});
  setTimeout(function(){bar.classList.add('hide');},600);
  if(!d.success){toast(d.message||'آپلود فونت ناموفق بود',false);return;}
  customFont=d.font;
  try{const ff=new FontFace(customFont.family,'url('+customFont.url+')');await ff.load();document.fonts.add(ff);}catch(e){}
  theme.custom_font=customFont.name;theme.font='custom';
  buildFontSelect();renderFontInfo();renderPreview();
  toast('فونت بارگذاری شد؛ برای ثبت نهایی ذخیره را بزنید',true);
}
async function deleteFont(){
  if(!confirm('فونت بارگذاری‌شده حذف شود؟'))return;
  const d=await call('/admin/api/theme/font',{method:'DELETE'});
  if(!d.success){toast(d.message||'خطا',false);return;}
  customFont=null;theme.custom_font='';if(theme.font==='custom')theme.font='system';
  buildFontSelect();renderFontInfo();renderPreview();toast('فونت حذف شد',true);
}

/* ---------- Settings ---------- */
async function loadSettings(){
  loadClock();
  const d=await call('/systemInfo');
  CUR=d.currency||CUR;
  setLogoUi(d.logo||'');
  $('set_currency').value=d.currency||'';
  $('set_tax').value=d.tax_percent!=null?d.tax_percent:9;
  $('set_service').value=d.service_percent!=null?d.service_percent:5;
  $('set_enable_tax').checked=!!d.enable_tax;
  $('set_enable_service').checked=!!d.enable_service;
  $('set_ssid').value=d.ssid||'';
  $('set_admin_user').value=d.username||'';
  $('info_ip').textContent=d.ip||'-';
  $('info_ssid').textContent=d.ssid||'-';
  $('info_usb').textContent=d.usb_connected?'متصل':'قطع';
  $('info_disk').textContent=d.disk?(fmt(Math.round(d.disk.free_mb/1024*10)/10)+' GB آزاد از '+fmt(Math.round(d.disk.total_mb/1024*10)/10)+' GB'):'-';
}
async function saveSettings(which){
  let body={};
  if(which==='general')body={currency:$('set_currency').value.trim()};
  else body={tax_percent:parseFloat($('set_tax').value)||0,service_percent:parseFloat($('set_service').value)||0,enable_tax:$('set_enable_tax').checked,enable_service:$('set_enable_service').checked};
  const d=await call('/admin/api/settings',{json:body});
  if(d.success){toast('ذخیره شد',true);if(body.currency)CUR=body.currency;}else toast(d.message||'خطا',false);
}
async function saveWifi(){
  const ssid=$('set_ssid').value.trim(),password=$('set_wifi_pass').value.trim();
  if(!ssid||password.length<8){toast('نام شبکه و رمز (حداقل ۸ کاراکتر) را وارد کنید',false);return;}
  if(!confirm('با ذخیره، وای‌فای دستگاه دوباره راه‌اندازی می‌شود و اتصال فعلی قطع می‌شود. ادامه می‌دهید؟'))return;
  const d=await call('/updateWiFi',{json:{ssid:ssid,password:password}});
  if(d.success){toast('وای‌فای به‌روزرسانی شد',true);$('set_wifi_pass').value='';}else toast(d.message||'خطا',false);
}
async function changeAdmin(){
  const username=$('set_admin_user').value.trim(),password=$('set_admin_pass').value.trim(),current=$('set_admin_cur').value;
  if(!current){toast('رمز فعلی را وارد کنید',false);return;}
  if(!username||password.length<4){toast('نام کاربری و رمز جدید (حداقل ۴ کاراکتر) را وارد کنید',false);return;}
  const d=await call('/updateAdmin',{json:{username:username,password:password,current_password:current}});
  if(d.success){toast('تغییر کرد؛ دوباره وارد شوید',true);setTimeout(function(){location.reload();},1500);}else toast(d.message||'خطا',false);
}
async function checkUpdate(){
  const ssid=$('up_ssid').value.trim(),psk=$('up_pass').value.trim();
  if(!ssid||psk.length<8){toast('نام و رمز وای‌فای معتبر وارد کنید',false);return;}
  if(!confirm('دستگاه موقتاً از وای‌فای خودش خارج می‌شود تا بروزرسانی را دانلود کند. ادامه می‌دهید؟'))return;
  $('up_status').textContent='در حال بررسی…';
  const d=await call('/check_update',{json:{ssid:ssid,psk:psk}});
  $('up_status').textContent=d.message||'';
  if(d.success)setTimeout(function(){location.reload();},4000);
}

/* ---------- Logo ---------- */
function setLogoUi(url){
  logoUrl=url||'';
  $('logoPrev').innerHTML=logoUrl?'<img alt="" src="'+esc(logoUrl)+'">':ic('image');
  $('logoDel').classList.toggle('hide',!logoUrl);
  $('logoPick').innerHTML=ic('upload')+' '+(logoUrl?'تعویض لوگو':'بارگذاری لوگو');
  const tl=document.querySelector('.tb-logo');
  if(tl){if(logoUrl)tl.src=logoUrl;else tl.remove();}
  else if(logoUrl){const h=document.querySelector('.topbar h1');if(h){const im=document.createElement('img');im.className='tb-logo';im.src=logoUrl;im.alt='';h.parentNode.insertBefore(im,h);}}
}
function prepLogo(file){
  return new Promise(function(resolve){
    if(!/^image\/(png|jpeg|webp)$/.test(file.type)||file.size<300*1024){resolve(file);return;}
    const url=URL.createObjectURL(file),img=new Image();
    img.onload=function(){
      try{
        const MAX=700,s=Math.min(1,MAX/Math.max(img.naturalWidth,img.naturalHeight));
        const w=Math.round(img.naturalWidth*s),h=Math.round(img.naturalHeight*s);
        const c=document.createElement('canvas');c.width=w;c.height=h;
        c.getContext('2d').drawImage(img,0,0,w,h);
        const type=file.type==='image/jpeg'?'image/jpeg':'image/png';
        c.toBlob(function(b){
          URL.revokeObjectURL(url);
          if(b&&b.size<file.size)resolve(new File([b],file.name.replace(/\.[^.]+$/,'')+(type==='image/png'?'.png':'.jpg'),{type:type}));
          else resolve(file);
        },type,0.9);
      }catch(e){URL.revokeObjectURL(url);resolve(file);}
    };
    img.onerror=function(){URL.revokeObjectURL(url);resolve(file);};
    img.src=url;
  });
}
async function uploadLogo(file){
  if(!file)return;
  if(!/^image\//.test(file.type)&&!/\.(png|jpe?g|webp|gif)$/i.test(file.name)){toast('فقط فایل تصویر (PNG / JPG / WebP) مجاز است',false);return;}
  const bar=$('logoBar'),st=$('logoStatus');
  bar.classList.remove('hide');bar.firstElementChild.style.width='0%';st.textContent='در حال آماده‌سازی…';
  const f=await prepLogo(file);
  st.textContent='در حال آپلود…';
  const fd=new FormData();fd.append('logo',f,f.name);
  const d=await xhrUpload('/admin/api/logo',fd,function(p){bar.firstElementChild.style.width=Math.round(p*100)+'%';st.textContent='در حال آپلود… '+fmt(Math.round(p*100))+'٪';});
  setTimeout(function(){bar.classList.add('hide');},700);
  if(d.success){setLogoUi(d.url);st.textContent='لوگو ذخیره شد و در منوی مشتری نمایش داده می‌شود.';toast('لوگو ذخیره شد',true);}
  else{st.textContent='';toast(d.message||'آپلود لوگو ناموفق بود',false);}
}
async function deleteLogo(){
  if(!confirm('لوگو حذف شود؟'))return;
  const d=await call('/admin/api/logo',{method:'DELETE'});
  if(d.success){setLogoUi('');$('logoStatus').textContent='';toast('لوگو حذف شد',true);}else toast(d.message||'خطا',false);
}

/* ---------- Financial report ---------- */
let rpData=null;
const rpTables={},rpSort={};
const RP_TABS=[['summary','خلاصه'],['items','آیتم‌های منو'],['categories','دسته‌بندی‌ها'],['staff','عملکرد پرسنل'],['tables','میزها'],['orders','سفارش‌ها']];
function money(n){return fmt(n)+' <small>'+esc(CUR)+'</small>';}
function pctTxt(v){return fmt(Math.round(v*1000)/10)+'٪';}
function fmtMin(m){
  if(m==null)return '—';
  if(m<60)return fmt(Math.round(m*10)/10)+' دقیقه';
  return fmt(Math.floor(m/60))+' ساعت و '+fmt(Math.round(m%60))+' دقیقه';
}
function shortNum(n){
  if(n>=1e6)return fmt(Math.round(n/1e5)/10)+'M';
  if(n>=1e3)return fmt(Math.round(n/100)/10)+'k';
  return fmt(n);
}
function deltaHTML(ch){
  if(ch==null)return '<span class="delta">— نسبت به دوره‌ی قبل</span>';
  return '<span class="delta '+(ch>=0?'up':'down')+'">'+(ch>=0?'▲ ':'▼ ')+fmt(Math.abs(ch))+'٪ نسبت به دوره‌ی قبل</span>';
}
function reportQuery(){
  const q=new URLSearchParams();
  [['from','rp_from'],['to','rp_to'],['status','rp_status'],['group','rp_group'],['item','rp_item'],['category','rp_category'],['staff','rp_staff'],['table','rp_table'],['tax_mode','rp_taxmode'],['tax_percent','rp_tax'],['service_percent','rp_service']].forEach(function(p){
    const el=$(p[1]);if(el&&el.value!=='')q.set(p[0],el.value);
  });
  return q.toString();
}
function fillReportOptions(o){
  const opt=function(v,t){return '<option value="'+esc(v)+'">'+esc(t)+'</option>';};
  const setSel=function(id,html){const el=$(id),old=el.value;el.innerHTML=html;if(old&&el.querySelector('option[value="'+CSS.escape(old)+'"]'))el.value=old;};
  setSel('rp_item',opt('','همه‌ی آیتم‌ها')+o.items.map(function(i){return opt(i.id,i.name);}).join(''));
  setSel('rp_category',opt('','همه‌ی دسته‌ها')+o.categories.map(function(c){return opt(c,c);}).join(''));
  setSel('rp_staff',opt('','همه‌ی پرسنل')+opt('none','بدون گارسون')+o.staff.map(function(s){return opt(s.id,s.name);}).join(''));
  setSel('rp_table',opt('','همه‌ی میزها')+o.tables.map(function(t){return opt(t.id,t.name);}).join(''));
  $('rpPresets').innerHTML=o.presets.map(function(p){
    return '<button class="chip" data-act="rp-preset" data-from="'+p.from+'" data-to="'+p.to+'">'+esc(p.label)+'</button>';
  }).join('');
  if($('rp_tax').value==='')$('rp_tax').value=o.config.tax_percent;
  if($('rp_service').value==='')$('rp_service').value=o.config.service_percent;
}
async function loadReport(){
  const btn=$('rpRun');btn.disabled=true;btn.textContent='در حال ساخت گزارش…';
  const d=await call('/admin/api/report?'+reportQuery());
  btn.disabled=false;btn.innerHTML=ic('refresh')+' ساخت گزارش';
  if(!d.success){toast(d.message||'خطا در ساخت گزارش',false);return;}
  CUR=d.currency||CUR;
  fillReportOptions(d.options);
  renderReport(d);
}
function kpi(label,valueHtml,extra,cls,icn){
  return '<div class="kpi'+(cls||'')+'"><span class="ki">'+ic(icn||'dollar')+'</span><div class="v">'+valueHtml+'</div><div class="l">'+esc(label)+'</div>'+(extra?'<div class="d">'+extra+'</div>':'')+'</div>';
}
function renderReport(d){
  rpData=d;const p=d.params,s=d.summary;
  $('rp_from').value=p.from;$('rp_to').value=p.to;
  document.querySelectorAll('#rpPresets .chip').forEach(function(b){b.classList.toggle('active',b.dataset.from===p.from&&b.dataset.to===p.to);});
  $('rpDoc').classList.remove('hide');
  $('rpTitle').textContent='گزارش مالی'+(d.site_title?' — '+d.site_title:'');
  $('rpSub').textContent='بازه‌ی گزارش: '+fa(p.from_j)+' تا '+fa(p.to_j)+' ('+fmt(p.days)+' روز)';
  $('rpMeta').innerHTML='تاریخ تهیه: '+esc(fa(d.generated_j))+'<br>واحد پول: '+esc(d.currency);
  const tags=[p.status==='delivered'?'فقط سفارش‌های تحویل‌شده':'همه‌ی سفارش‌های معتبر'];
  if(p.item_name)tags.push('آیتم: '+p.item_name);
  if(p.category)tags.push('دسته: '+p.category);
  if(p.staff_name)tags.push('پرسنل: '+p.staff_name);
  if(p.table_name)tags.push('میز: '+p.table_name);
  tags.push(p.tax_mode==='custom'?('مالیات '+fmt(p.tax_percent)+'٪ و سرویس '+fmt(p.service_percent)+'٪ (دلخواه)'):'مالیات و سرویس: ثبت‌شده در سفارش‌ها');
  $('rpTags').innerHTML=tags.map(function(t){return '<span class="rp-tag">'+esc(t)+'</span>';}).join('');
  $('rpKpis').innerHTML=
    kpi('جمع کل دریافتی',money(s.gross),deltaHTML(s.gross_change),' hot','dollar')+
    kpi('فروش خالص (بدون مالیات)',money(s.net),s.discount?'پس از کسر تخفیف باشگاه':'','','bag')+
    (s.discount?kpi('تخفیف باشگاه',money(s.discount),'کسر شده از فروش خالص','','star'):'')+
    kpi('مالیات',money(s.tax),fmt(s.tax_effective)+'٪ از فروش خالص','','clipboard')+
    kpi('هزینه سرویس',money(s.service),fmt(s.service_effective)+'٪ از فروش خالص','','coffee')+
    kpi('تعداد سفارش',fmt(s.orders),deltaHTML(s.orders_change),'','list')+
    kpi('میانگین هر سفارش',money(s.avg_order),'میانگین روزانه: '+fmt(s.avg_daily),'','chart')+
    kpi('اقلام فروخته‌شده',fmt(s.qty),'','','utensils')+
    kpi('سفارش‌های لغوشده',fmt(s.cancelled_orders),money(s.cancelled_amount),'','x');
  renderTrend(d.trend);
  $('rpTabs').innerHTML=RP_TABS.map(function(t,i){return '<button class="chip'+(i===0?' active':'')+'" data-rtab="'+t[0]+'">'+t[1]+'</button>';}).join('');
  showReportTab('summary');
  renderSummaryPane(d);
  setTable('items',[
    {k:'rank',l:'#',t:'int',first:true},{k:'name',l:'آیتم',t:'text'},{k:'category',l:'دسته',t:'text'},
    {k:'qty',l:'تعداد فروش',t:'int',num:1,sum:1},{k:'orders',l:'در سفارش',t:'int',num:1},
    {k:'avg_price',l:'میانگین قیمت',t:'int',num:1,avg:['net','qty']},
    {k:'net',l:'فروش خالص',t:'int',num:1,sum:1},{k:'tax',l:'مالیات',t:'int',num:1,sum:1},{k:'service',l:'سرویس',t:'int',num:1,sum:1},
    {k:'gross',l:'جمع کل',t:'int',num:1,sum:1},{k:'share',l:'سهم از فروش',t:'share',num:1,sum:1}
  ],d.items.map(function(r,i){return Object.assign({rank:i+1},r);}),{sortDefault:'gross'});
  setTable('categories',[
    {k:'name',l:'دسته',t:'text',first:true},{k:'qty',l:'تعداد فروش',t:'int',num:1,sum:1},
    {k:'net',l:'فروش خالص',t:'int',num:1,sum:1},{k:'tax',l:'مالیات',t:'int',num:1,sum:1},{k:'service',l:'سرویس',t:'int',num:1,sum:1},
    {k:'gross',l:'جمع کل',t:'int',num:1,sum:1},{k:'share',l:'سهم از فروش',t:'share',num:1,sum:1}
  ],d.categories);
  setTable('staff',[
    {k:'name',l:'پرسنل',t:'text',first:true},{k:'role',l:'نقش',t:'text'},
    {k:'orders',l:'سفارش‌ها',t:'int',num:1,sum:1},{k:'delivered',l:'تحویل‌شده',t:'int',num:1,sum:1},{k:'cancelled',l:'لغوشده',t:'int',num:1,sum:1},
    {k:'qty',l:'اقلام',t:'int',num:1,sum:1},{k:'net',l:'فروش خالص',t:'int',num:1,sum:1},{k:'tax',l:'مالیات',t:'int',num:1,sum:1},
    {k:'service',l:'سرویس',t:'int',num:1,sum:1},{k:'gross',l:'جمع کل',t:'int',num:1,sum:1},
    {k:'avg_order',l:'میانگین سفارش',t:'int',num:1,avg:['gross','orders']},
    {k:'avg_accept_min',l:'زمان پذیرش',t:'min',num:1},{k:'avg_total_min',l:'زمان تا تحویل',t:'min',num:1},
    {k:'share',l:'سهم از فروش',t:'share',num:1,sum:1}
  ],d.staff);
  setTable('tables',[
    {k:'name',l:'میز',t:'text',first:true},{k:'orders',l:'سفارش‌ها',t:'int',num:1,sum:1},
    {k:'net',l:'فروش خالص',t:'int',num:1,sum:1},{k:'tax',l:'مالیات',t:'int',num:1,sum:1},{k:'service',l:'سرویس',t:'int',num:1,sum:1},
    {k:'gross',l:'جمع کل',t:'int',num:1,sum:1},{k:'avg_order',l:'میانگین سفارش',t:'int',num:1,avg:['gross','orders']}
  ],d.tables);
  setTable('orders',[
    {k:'date_j',l:'تاریخ',t:'date',first:true},{k:'time',l:'ساعت',t:'text'},{k:'table',l:'میز',t:'text'},
    {k:'status',l:'وضعیت',t:'status'},{k:'staff',l:'پرسنل',t:'text'},{k:'items',l:'اقلام',t:'wrap'},{k:'discount',l:'تخفیف باشگاه',t:'int',num:1,sum:1},
    {k:'net',l:'فروش خالص',t:'int',num:1,sum:1},{k:'tax',l:'مالیات',t:'int',num:1,sum:1},
    {k:'service',l:'سرویس',t:'int',num:1,sum:1},{k:'gross',l:'جمع کل',t:'int',num:1,sum:1}
  ],d.orders,{sumIf:function(r){return r.counted;},mutedIf:function(r){return !r.counted;},footLabel:'جمع (فقط محاسبه‌شده در فروش)'});
  $('rpOrdersNote').textContent=d.truncated?('فقط ۱٬۰۰۰ سفارش آخر از '+fmt(d.orders_total)+' سفارش نمایش داده شده؛ فایل اکسل شامل همه‌ی سفارش‌هاست.'):'سفارش‌های کم‌رنگ (لغوشده یا هنوز تحویل‌نشده) در جمع فروش محاسبه نمی‌شوند.';
}
function renderTrend(tr){
  const total=tr.reduce(function(a,t){return a+t.gross;},0);
  if(!total){$('rpTrend').innerHTML='<div class="empty">در این بازه فروشی ثبت نشده است.</div>';return;}
  const n=tr.length,max=Math.max.apply(null,tr.map(function(t){return t.gross;}).concat([1]));
  const many=n>16,minw=n>60?12:(n>30?16:(n>16?22:34)),step=n>60?6:(n>30?3:(n>16?2:1));
  $('rpTrend').innerHTML='<div class="rp-chart">'+tr.map(function(t,i){
    const h=Math.max(2,Math.round(t.gross/max*150));
    return '<div class="rp-col" style="min-width:'+minw+'px" title="'+esc(fa(t.full)+' — جمع کل: '+fmt(t.gross)+' | سفارش: '+fmt(t.orders))+'">'+
      (many?'':'<div class="rp-val">'+(t.gross?shortNum(t.gross):'')+'</div>')+
      '<div class="rp-bar" style="height:'+h+'px"></div><div class="rp-lb" style="'+(i%step?'visibility:hidden':'')+'">'+esc(fa(t.label))+'</div></div>';
  }).join('')+'</div>';
}
function renderSummaryPane(d){
  const s=d.summary,p=d.params,net=s.net||0,tot=Math.max(1,s.gross);
  const seg=function(v,c){return '<i style="width:'+(v/tot*100)+'%;background:'+c+'"></i>';};
  let h='<div class="grid2"><div class="rp-box"><h3>تفکیک مبلغ دریافتی</h3>'+
    '<div class="stack">'+seg(s.net,'var(--primary)')+seg(s.tax,'#f59e0b')+seg(s.service,'#3b82f6')+'</div>'+
    '<div class="legend"><span><b style="background:var(--primary)"></b>فروش خالص</span><span><b style="background:#f59e0b"></b>مالیات</span><span><b style="background:#3b82f6"></b>سرویس</span></div>'+
    '<div class="rp-line"><span>فروش خالص</span><span>'+money(s.net)+'</span></div>'+
    (s.discount?'<div class="rp-line"><span>تخفیف باشگاه (کسر شده از فروش خالص)</span><span>'+money(s.discount)+'</span></div>':'')+
    '<div class="rp-line"><span>مالیات ('+fmt(s.tax_effective)+'٪)</span><span>'+money(s.tax)+'</span></div>'+
    '<div class="rp-line"><span>هزینه سرویس ('+fmt(s.service_effective)+'٪)</span><span>'+money(s.service)+'</span></div>'+
    '<div class="rp-line big"><span>جمع کل دریافتی</span><span>'+money(s.gross)+'</span></div>'+
    '<div class="rp-note">جمع کل = فروش خالص + مالیات + سرویس'+(p.tax_mode==='custom'?' (با درصدهای دلخواه)':' (طبق مبالغ ثبت‌شده در سفارش‌ها)')+'</div></div>'+
    '<div class="rp-box"><h3>وضعیت سفارش‌ها</h3>'+
    '<div class="rp-line"><span>سفارش‌های محاسبه‌شده در فروش</span><span>'+fmt(s.orders)+'</span></div>'+
    '<div class="rp-line"><span>لغوشده</span><span>'+fmt(s.cancelled_orders)+' ('+money(s.cancelled_amount)+')</span></div>'+
    '<div class="rp-line"><span>باز و تحویل‌نشده'+(p.status==='delivered'?' (خارج از فروش)':'')+'</span><span>'+fmt(s.open_orders)+' ('+money(s.open_amount)+')</span></div>'+
    '<div class="rp-line"><span>جمع کل دوره‌ی قبل (هم‌طول)</span><span>'+money(s.prev_gross)+'</span></div>'+
    '<div class="rp-line"><span>تغییر درآمد</span><span>'+deltaHTML(s.gross_change)+'</span></div></div></div>';
  const ins=[];
  if(s.best_day)ins.push(['پرفروش‌ترین روز',fa(s.best_day.label)+' — '+fmt(s.best_day.gross)+' '+CUR]);
  if(s.top_item)ins.push(['پرفروش‌ترین آیتم',s.top_item]);
  if(s.top_category)ins.push(['پرفروش‌ترین دسته',s.top_category]);
  if(s.top_staff)ins.push(['برترین پرسنل (بر اساس فروش)',s.top_staff]);
  if(s.peak_hour)ins.push(['ساعت پیک فروش',fa(String(s.peak_hour.hour).padStart(2,'0'))+':۰۰ تا '+fa(String(s.peak_hour.hour).padStart(2,'0'))+':۵۹']);
  if(ins.length)h+='<div class="rp-box"><h3>نکات برجسته</h3>'+ins.map(function(r){return '<div class="rp-line"><span>'+r[0]+'</span><span>'+esc(r[1])+'</span></div>';}).join('')+'</div>';
  const hmax=Math.max.apply(null,d.hours.map(function(x){return x.gross;}).concat([1]));
  if(s.gross)h+='<div class="rp-box"><h3>فروش در ساعات شبانه‌روز</h3><div class="rp-chart sm">'+d.hours.map(function(x){
    return '<div class="rp-col" style="flex:1 0 22px" title="'+esc(fa(String(x.hour).padStart(2,'0'))+':۰۰ — '+fmt(x.gross)+' '+CUR+' | '+fmt(x.orders)+' سفارش')+'"><div class="rp-bar" style="height:'+Math.max(2,Math.round(x.gross/hmax*100))+'px"></div><div class="rp-lb">'+fa(x.hour)+'</div></div>';
  }).join('')+'</div></div>';
  document.querySelector('.rp-pane[data-rtab="summary"]').innerHTML=h;
}
function showReportTab(name){
  document.querySelectorAll('#rpTabs .chip').forEach(function(b){b.classList.toggle('active',b.dataset.rtab===name);});
  document.querySelectorAll('.rp-pane').forEach(function(x){x.classList.toggle('on',x.dataset.rtab===name);});
}
function setTable(id,cols,rows,opts){
  rpTables[id]={cols:cols,rows:rows,opts:opts||{}};
  if(!rpSort[id]&&opts&&opts.sortDefault)rpSort[id]={k:opts.sortDefault,dir:-1};
  renderTable(id);
}
function cellHTML(c,r){
  const v=r[c.k];
  if(c.t==='int')return fmt(v);
  if(c.t==='share')return pctTxt(v)+'<span class="shbar"><i style="width:'+Math.min(100,Math.round(v*100))+'%"></i></span>';
  if(c.t==='min')return fmtMin(v);
  if(c.t==='status')return '<span class="badge st-'+esc(r.status)+'">'+esc(r.status_label)+'</span>';
  if(c.t==='date')return esc(fa(v));
  return esc(v==null?'':v);
}
function renderTable(id){
  const t=rpTables[id],st=rpSort[id]||{},o=t.opts;
  let rows=t.rows.slice();
  if(st.k)rows.sort(function(a,b){
    let x=a[st.k],y=b[st.k];
    if(x==null)x=-Infinity;if(y==null)y=-Infinity;
    if(typeof x==='string'&&typeof y==='string')return st.dir*x.localeCompare(y,'fa');
    return st.dir*(x-y);
  });
  const head=t.cols.map(function(c){
    return '<th class="'+(c.num?'num':'')+'" data-sort="'+id+'|'+c.k+'">'+esc(c.l)+(st.k===c.k?(st.dir>0?' ▲':' ▼'):'')+'</th>';
  }).join('');
  if(!rows.length){$('tbl_'+id).innerHTML='<div class="empty">داده‌ای برای نمایش وجود ندارد.</div>';return;}
  const body=rows.map(function(r){
    return '<tr'+(o.mutedIf&&o.mutedIf(r)?' class="muted"':'')+'>'+t.cols.map(function(c){
      return '<td class="'+(c.num?'num':'')+(c.t==='wrap'?' wrapc':'')+'">'+cellHTML(c,r)+'</td>';
    }).join('')+'</tr>';
  }).join('');
  const base=o.sumIf?rows.filter(o.sumIf):rows,sums={};
  t.cols.forEach(function(c){if(c.sum)sums[c.k]=base.reduce(function(a,r){return a+(r[c.k]||0);},0);});
  const foot=t.cols.map(function(c,i){
    if(c.first)return '<td>'+esc(o.footLabel||'جمع کل')+'</td>';
    if(c.sum)return '<td class="num">'+(c.t==='share'?pctTxt(sums[c.k]):fmt(sums[c.k]))+'</td>';
    if(c.avg){const n=base.reduce(function(a,r){return a+(r[c.avg[0]]||0);},0),dn=base.reduce(function(a,r){return a+(r[c.avg[1]]||0);},0);return '<td class="num">'+fmt(dn?Math.round(n/dn):0)+'</td>';}
    return '<td></td>';
  }).join('');
  $('tbl_'+id).innerHTML='<table class="rt"><thead><tr>'+head+'</tr></thead><tbody>'+body+'</tbody><tfoot><tr>'+foot+'</tr></tfoot></table>';
}
function sortTable(spec){
  const a=spec.split('|'),id=a[0],k=a[1];
  const cur=rpSort[id]||{};
  rpSort[id]={k:k,dir:cur.k===k?-cur.dir:-1};
  renderTable(id);
}

/* ---------- Clock ---------- */
let clk=null,clkDismissed=false;
function fmtInstant(sec,tz){
  try{
    return new Intl.DateTimeFormat('fa-IR',{timeZone:tz,weekday:'long',year:'numeric',month:'long',day:'numeric',hour:'2-digit',minute:'2-digit',second:'2-digit',hour12:false}).format(new Date(sec*1000));
  }catch(e){return new Date(sec*1000).toISOString();}
}
function serverNow(){return clk?clk.ts+(performance.now()-clk.recv)/1000:null;}
function phoneNow(){return Date.now()/1000;}
async function loadClock(){
  const t0=performance.now();
  const d=await call('/admin/api/clock');
  const t1=performance.now();
  if(!d.success)return;
  clk={ts:d.ts+((t1-t0)/2000),recv:t1,tz:d.tz,trusted:d.trusted,ntp:d.ntp,synced:d.synced,synced_at:d.synced_at,reason:d.reason};
  const sel=$('clk_tz');
  if(sel){sel.innerHTML=d.tz_options.map(function(o){return '<option value="'+esc(o.id)+'"'+(o.id===d.tz?' selected':'')+'>'+esc(o.label)+'</option>';}).join('');}
  renderClock();
}
function renderClock(){
  if(!clk)return;
  const diff=phoneNow()-serverNow();
  const live=$('clkNow');
  if(live)live.textContent=fmtInstant(serverNow(),clk.tz);
  const ok=$('clkOk'),warn=$('clkWarn');
  if(ok&&warn){
    ok.classList.toggle('hide',!clk.trusted);warn.classList.toggle('hide',clk.trusted);
    ok.textContent=clk.ntp?'✔ همگام با اینترنت (NTP)':'✔ ساعت توسط مدیر تأیید شده';
    warn.textContent='⚠ ساعت دستگاه هنوز تأیید نشده';
  }
  if($('clkPhone')){
    $('clkPhone').textContent=fmtInstant(phoneNow(),clk.tz);
    const a=Math.abs(diff);
    $('clkDiff').textContent=a<5?'تقریباً بدون اختلاف':(a<90?fmt(Math.round(a))+' ثانیه':(a<5400?fmt(Math.round(a/60))+' دقیقه':fmt(Math.round(a/360)/10)+' ساعت'))+(diff>0?' (گوشی جلوتر است)':' (دستگاه جلوتر است)');
  }
  const bn=$('clockBanner');
  if(bn){
    const show=!clk.trusted&&Math.abs(diff)>60&&!clkDismissed;
    bn.classList.toggle('hide',!show);
    if(show)$('clockBannerText').innerHTML='<b>ساعت دستگاه با ساعت این گوشی فرق دارد</b>ساعت دستگاه: '+esc(fmtInstant(serverNow(),clk.tz))+'<br>ساعت این گوشی: '+esc(fmtInstant(phoneNow(),clk.tz))+'<br>اگر ساعت همین گوشی درست است، آن را روی دستگاه اعمال کنید تا زمان سفارش‌ها و گزارش‌ها دقیق شود.';
  }
}
async function syncClock(){
  if(!clk)await loadClock();
  if(!clk)return;
  if(!confirm('ساعت دستگاه: '+fmtInstant(serverNow(),clk.tz)+'\nساعت این گوشی: '+fmtInstant(phoneNow(),clk.tz)+'\n\nساعت دستگاه با ساعت این گوشی یکی شود؟\n(فقط اگر مطمئنید ساعت همین گوشی درست است ادامه دهید.)'))return;
  const t0=performance.now();
  const p=await call('/api/time');
  const rtt=performance.now()-t0;
  if(!p||p.ts==null){toast('ارتباط با دستگاه برقرار نشد',false);return;}
  const d=await call('/admin/api/clock/sync',{json:{client_ts:phoneNow(),rtt_ms:rtt}});
  if(d.success){
    toast(d.system_clock_set?'ساعت دستگاه تنظیم شد':'ساعت نرم‌افزاری دستگاه تنظیم شد',true);
    clkDismissed=false;await loadClock();
  }else toast(d.message||'خطا در تنظیم ساعت',false);
}
async function saveTz(){
  const d=await call('/admin/api/clock/timezone',{json:{tz:$('clk_tz').value}});
  if(d.success){toast('منطقه‌ی زمانی ذخیره شد',true);await loadClock();}else toast(d.message||'خطا',false);
}
setInterval(function(){if(clk&&$('clkNow')&&$('clkNow').offsetParent)renderClock();},1000);

/* ---------- Events ---------- */
document.addEventListener('click',function(e){
  const tab=e.target.closest('#adminTabs .chip');
  if(tab){showTab(tab.dataset.tab);return;}
  const rt=e.target.closest('#rpTabs .chip');
  if(rt){showReportTab(rt.dataset.rtab);return;}
  const th=e.target.closest('th[data-sort]');
  if(th){sortTable(th.dataset.sort);return;}
  const of=e.target.closest('#orderFilters .chip');
  if(of){ordersFilter=of.dataset.f;document.querySelectorAll('#orderFilters .chip').forEach(function(b){b.classList.toggle('active',b===of);});renderOrders();return;}
  const b=e.target.closest('[data-act]');if(!b)return;
  const a=b.dataset.act,id=b.dataset.id;
  if(a.indexOf('m-')===0&&['m-edit','m-toggle','m-copy','m-del'].indexOf(a)>=0)menuAction(a,id);
  else if(a==='m-add')openMenuModal();
  else if(a==='m-save')saveMenuItem();
  else if(a==='m-close')closeMenuModal();
  else if(a==='pick-images')$('mi_files').click();
  else if(a==='img-del')imgDelete(b.dataset.fn);
  else if(a==='img-cover')imgCover(b.dataset.fn);
  else if(a==='q-remove'){const q=miQueue.find(function(x){return x.id===b.dataset.qid;});if(q){URL.revokeObjectURL(q.url);miQueue=miQueue.filter(function(x){return x!==q;});renderImageManager();}}
  else if(a==='cats')openCategories();
  else if(a==='cat-add')addCategory();
  else if(a==='cat-del'){call('/admin/api/categories/'+b.dataset.i,{method:'DELETE'}).then(function(d){if(d.success)openCategories();else toast(d.message||'خطا',false);});}
  else if(a==='cat-close')closeModal('categoriesModal');
  else if(a==='t-add')openTableModal();
  else if(a==='t-edit'){const t=tablesCache.find(function(x){return x.id===id;});if(t)openTableModal(t);}
  else if(a==='t-del'){if(confirm('این میز حذف شود؟'))call('/admin/api/tables/'+encodeURIComponent(id),{method:'DELETE'}).then(function(d){toast(d.success?'حذف شد':(d.message||'خطا'),!!d.success);loadTables();});}
  else if(a==='t-save')saveTable();
  else if(a==='t-close')closeModal('tableModal');
  else if(a==='s-add')openStaffModal();
  else if(a==='s-edit'){const s=staffCache.find(function(x){return x.id===id;});if(s)openStaffModal(s);}
  else if(a==='s-del'){if(confirm('این پرسنل حذف شود؟'))call('/admin/api/staff/'+encodeURIComponent(id),{method:'DELETE'}).then(function(d){toast(d.success?'حذف شد':(d.message||'خطا'),!!d.success);loadStaff();});}
  else if(a==='s-save')saveStaff();
  else if(a==='s-close')closeModal('staffModal');
  else if(a==='preset')applyPreset(b.dataset.k);
  else if(a==='theme-save')saveTheme();
  else if(a==='theme-reset')resetTheme();
  else if(a==='font-pick')$('fontFile').click();
  else if(a==='rp-run'){loadReport();if(window.innerWidth<700)$('rpFilters').open=false;}
  else if(a==='rp-preset'){$('rp_from').value=b.dataset.from;$('rp_to').value=b.dataset.to;loadReport();if(window.innerWidth<700)$('rpFilters').open=false;}
  else if(a==='rp-xlsx'){window.location.href='/admin/api/report/export.xlsx?'+reportQuery();}
  else if(a==='rp-print')window.print();
  else if(a==='clk-sync')syncClock();
  else if(a==='clk-dismiss'){clkDismissed=true;$('clockBanner').classList.add('hide');}
  else if(a==='clk-tz')saveTz();
  else if(a==='logo-pick')$('logoFile').click();
  else if(a==='logo-del')deleteLogo();
  else if(a==='font-del')deleteFont();
  else if(a==='set-general')saveSettings('general');
  else if(a==='set-finance')saveSettings('finance');
  else if(a==='set-wifi')saveWifi();
  else if(a==='set-admin')changeAdmin();
  else if(a==='set-update')checkUpdate();
  else if(a==='mo-del')deleteMoment(id);
  else if(a==='loy-save')saveLoySettings();
  else if(a==='lc-edit')openLoyEdit(id);
  else if(a==='lc-close')closeModal('loyEditModal');
  else if(a==='lc-save')saveLoyCustomer();
  else if(a==='lc-pin')resetLoyPin();
  else if(a==='lc-del')deleteLoyCustomer();
  else if(a==='logout')logout();
});
document.addEventListener('input',function(e){
  const t=e.target;
  if(t.id==='menuSearch'){renderMenuList();return;}
  if(t.id==='loySearch'){clearTimeout(loyTimer);loyTimer=setTimeout(function(){fetchLoy(false);},300);return;}
  if(!theme)return;
  if(t.dataset.ck){setThemeColor(t.dataset.ck,t.value);$('h_'+t.dataset.ck).value=t.value;renderPreview();}
  else if(t.dataset.hk){
    let v=t.value.trim();if(/^[0-9a-f]{6}$/i.test(v))v='#'+v;
    if(/^#[0-9a-f]{6}$/i.test(v)){setThemeColor(t.dataset.hk,v);$('c_'+t.dataset.hk).value=v.toLowerCase();renderPreview();}
  }
  else if(t.dataset.sk){theme[t.dataset.sk]=parseInt(t.value,10);$('o_'+t.dataset.sk).textContent=t.value+' px';renderPreview();}
  else if(t.id==='th_font'){theme.font=t.value;renderPreview();}
  else if(t.id==='th_logo_shape'){theme.logo_shape=t.value;renderPreview();}
  else if(t.id==='th_title'||t.id==='th_desc'){renderPreview();}
});
document.addEventListener('change',function(e){
  if(e.target.id==='mo_enabled'){saveMomentsEnabled(e.target.checked);return;}
  if(e.target.id==='loy_enabled'){saveLoyEnabled(e.target.checked);return;}
  if(e.target.id==='rp_taxmode')$('rpCustomTax').classList.toggle('hide',e.target.value!=='custom');
  if(e.target.id==='mi_files'){addFiles(e.target.files);e.target.value='';}
  if(e.target.id==='fontFile'){uploadFont(e.target.files[0]);e.target.value='';}
  if(e.target.id==='logoFile'){uploadLogo(e.target.files[0]);e.target.value='';}
});
document.addEventListener('dragover',function(e){const z=e.target.closest&&e.target.closest('#dropzone');if(z){e.preventDefault();z.classList.add('drag');}});
document.addEventListener('dragleave',function(e){const z=e.target.closest&&e.target.closest('#dropzone');if(z)z.classList.remove('drag');});
document.addEventListener('drop',function(e){const z=e.target.closest&&e.target.closest('#dropzone');if(z){e.preventDefault();z.classList.remove('drag');addFiles(e.dataTransfer.files);}});
document.addEventListener('keydown',function(e){if(e.key==='Enter'&&e.target.id==='newCatName')addCategory();});
document.addEventListener('DOMContentLoaded',function(){
  showTab((location.hash||'').replace('#','')||'dashboard');
  loadClock();
});
"""

ADMIN_BODY = r"""
<div class="shell-top">
  <header class="topbar"><div class="wrap bar">
    <div class="brandrow">[[logo]]<h1>[[ic:coffee]] پنل مدیریت</h1></div>
    <button class="btn btn-ghost btn-sm" data-act="logout">[[ic:logout]] خروج</button>
  </div></header>
  <div class="wrap tabsbar"><nav class="chips" id="adminTabs">
    <button class="chip active" data-tab="dashboard">[[ic:dashboard]] داشبورد</button>
    <button class="chip" data-tab="menu">[[ic:utensils]] منو</button>
    <button class="chip" data-tab="tables">[[ic:qr]] میزها</button>
    <button class="chip" data-tab="staff">[[ic:users]] پرسنل</button>
    <button class="chip" data-tab="orders">[[ic:clipboard]] سفارش‌ها</button>
    <button class="chip" data-tab="moments">[[ic:camera]] لحظه‌ها</button>
    <button class="chip" data-tab="loyalty">[[ic:star]] باشگاه مشتریان</button>
    <button class="chip" data-tab="report">[[ic:chart]] گزارش مالی</button>
    <button class="chip" data-tab="theme">[[ic:palette]] ظاهر و تم</button>
    <button class="chip" data-tab="settings">[[ic:gear]] تنظیمات</button>
  </nav></div>
</div>

<main class="wrap content">

<div class="clock-banner hide no-print" id="clockBanner"><div class="cb-t" id="clockBannerText"></div><div class="btns"><button class="btn btn-primary btn-sm" data-act="clk-sync">[[ic:refresh]] تنظیم ساعت دستگاه با این گوشی</button><button class="btn btn-ghost btn-sm" data-act="clk-dismiss">بعداً</button></div></div>

<section class="tab-content" data-tab="dashboard">
  <div class="card"><div class="card-h"><h2>خلاصه وضعیت</h2></div>
    <div class="kpis" id="kpiGrid"></div>
    <div class="sub-t">فروش ۷ روز اخیر</div><div class="chart" id="chart"></div>
    <div class="sub-t">پرفروش‌ترین آیتم‌ها</div><div id="topItems"></div>
  </div>
</section>

<section class="tab-content hide" data-tab="menu">
  <div class="card">
    <div class="card-h"><h2>مدیریت منو</h2>
      <div class="btns"><button class="btn btn-primary btn-sm" data-act="m-add">[[ic:plus]] افزودن آیتم</button>
      <button class="btn btn-ghost btn-sm" data-act="cats">دسته‌بندی‌ها</button></div>
    </div>
    <div class="field"><input type="search" id="menuSearch" placeholder="جستجو در آیتم‌ها یا دسته‌ها…"></div>
    <div id="menuList"></div>
  </div>
</section>

<section class="tab-content hide" data-tab="tables">
  <div class="card">
    <div class="card-h"><h2>میزها و QR کد</h2><button class="btn btn-primary btn-sm" data-act="t-add">[[ic:plus]] افزودن میز</button></div>
    <div id="tablesList"></div>
  </div>
</section>

<section class="tab-content hide" data-tab="staff">
  <div class="card">
    <div class="card-h"><h2>پرسنل</h2><button class="btn btn-primary btn-sm" data-act="s-add">[[ic:plus]] افزودن پرسنل</button></div>
    <div id="staffList"></div>
  </div>
</section>

<section class="tab-content hide" data-tab="orders">
  <div class="card">
    <div class="card-h"><h2>سفارش‌ها</h2></div>
    <nav class="chips" id="orderFilters" style="margin-bottom:.6rem">
      <button class="chip active" data-f="all">همه</button><button class="chip" data-f="new">جدید</button>
      <button class="chip" data-f="preparing">در حال آماده‌سازی</button><button class="chip" data-f="ready">آماده</button>
      <button class="chip" data-f="delivered">تحویل شده</button><button class="chip" data-f="cancelled">لغو شده</button>
    </nav>
    <div id="ordersList"></div>
  </div>
</section>

<section class="tab-content hide" data-tab="moments">
  <div class="card">
    <div class="card-h"><h2>لحظه‌های مشتریان</h2></div>
    <label class="chk"><input type="checkbox" id="mo_enabled"> فعال‌سازی بخش «لحظه‌ها» برای مشتریان</label>
    <div class="hint">وقتی فعال باشد، دکمه‌ی «لحظه‌ها» در منوی مشتری نمایش داده می‌شود و مشتری‌ها می‌توانند عکس ثبت کنند، عکس بقیه را ببینند و لایک کنند. با غیرفعال‌کردن، این بخش از دید مشتری کاملاً مخفی می‌شود (عکس‌های قبلی حذف نمی‌شوند و با فعال‌سازی دوباره برمی‌گردند). هیچ‌کدام روی نمایش منو و ثبت سفارش اثر ندارد.</div>
  </div>
  <div class="card">
    <div class="card-h"><h2>عکس‌های ثبت‌شده</h2><span class="badge st-delivered" id="moCount"></span>
      <p>عکس نامناسب را با دکمه‌ی «حذف کامل» از فلش پاک کنید. حذف قابل بازگشت نیست. با رسیدن به سقف تعداد، قدیمی‌ترین عکس‌ها خودکار پاک می‌شوند.</p></div>
    <div id="moAdminList"></div>
  </div>
</section>

<section class="tab-content hide" data-tab="loyalty">
  <div class="card">
    <div class="card-h"><h2>باشگاه مشتریان (تخفیف وفاداری)</h2></div>
    <label class="chk"><input type="checkbox" id="loy_enabled"> فعال‌سازی باشگاه مشتریان</label>
    <div class="hint">وقتی فعال باشد، مشتری در صفحه‌ی منو با «شماره موبایل + رمز ۴ رقمی» ثبت‌نام یا وارد می‌شود (از هر گوشی‌ای که باشد). فقط سفارش‌هایی که پرسنل «تحویل شد» بزنند شمرده می‌شوند. بعد از رسیدن به تعداد تعیین‌شده، سفارش بعدی مشتری خودکار تخفیف می‌گیرد. با غیرفعال‌کردن، تخفیف و شمارش متوقف می‌شود ولی اطلاعات و امتیاز مشتریان حذف نمی‌شود.</div>
    <div class="grid2" style="margin-top:.9rem">
      <div class="field"><label class="lbl">بعد از چند سفارش تحویل‌شده، تخفیف بدهد؟</label><input id="loy_orders" type="number" min="1" max="100" step="1"></div>
      <div class="field"><label class="lbl">درصد تخفیف</label><input id="loy_percent" type="number" min="1" max="100" step="0.5"></div>
    </div>
    <div class="field"><label class="lbl">سقف مبلغ تخفیف برای هر سفارش (۰ = بدون سقف)</label><input id="loy_cap" type="number" min="0" step="1000">
      <div class="hint">مثلاً ۱۰٪ با سقف ۵۰٬۰۰۰: تخفیف هیچ سفارشی بیشتر از ۵۰٬۰۰۰ نمی‌شود.</div></div>
    <label class="chk"><input type="checkbox" id="loy_oneperday"> در هر روز فقط یک سفارش برای هر مشتری در شمارش حساب شود (جلوگیری از سفارش‌های پشت‌سرهم برای گرفتن تخفیف)</label>
    <div class="hint" style="margin-bottom:.8rem">تغییر تنظیمات فقط روی سفارش‌های بعدی اثر دارد. مالیات و سرویس روی مبلغ پس از تخفیف محاسبه می‌شود. سفارشی که خودش با تخفیف ثبت شده، امتیاز جدید نمی‌دهد و اگر لغو شود تخفیف به مشتری برمی‌گردد.</div>
    <button class="btn btn-primary" data-act="loy-save">ذخیره‌ی تنظیمات</button>
  </div>
  <div class="card">
    <div class="card-h"><h2>آمار باشگاه</h2></div>
    <div class="kpis" id="loyKpis"></div>
  </div>
  <div class="card">
    <div class="card-h"><h2>مشتریان</h2></div>
    <div class="field"><input id="loySearch" type="search" placeholder="جستجوی شماره موبایل یا نام…" autocomplete="off"></div>
    <div id="loyList"></div>
    <div class="hint">اگر مشتری رمزش را فراموش کرد، از دکمه‌ی ویرایش رمز جدید برایش ثبت کنید و به خودش اطلاع دهید.</div>
  </div>
</section>

<section class="tab-content hide" data-tab="report">
  <details class="fold no-print" open id="rpFilters">
    <summary><span class="fi">[[ic:filter]]</span><span class="ft"><b>فیلترها و تنظیمات گزارش</b><small>بازه‌ی زمانی، آیتم، دسته، پرسنل، میز و روش محاسبه‌ی مالیات را انتخاب کنید.</small></span><span class="chev">[[ic:chevron]]</span></summary>
    <div class="fold-body">
      <label class="lbl">بازه‌ی سریع</label>
      <div class="chips" id="rpPresets" style="margin-bottom:.9rem"></div>
      <div class="grid2">
        <div class="field"><label class="lbl">از تاریخ</label><input type="date" id="rp_from"></div>
        <div class="field"><label class="lbl">تا تاریخ</label><input type="date" id="rp_to"></div>
      </div>
      <div class="grid2">
        <div class="field"><label class="lbl">سفارش‌های محاسبه‌شده در فروش</label>
          <select id="rp_status"><option value="delivered">فقط تحویل‌شده (پیشنهادی)</option><option value="valid">همه‌ی معتبر (جدید، در حال آماده‌سازی، آماده، تحویل‌شده)</option></select></div>
        <div class="field"><label class="lbl">گروه‌بندی نمودار روند</label>
          <select id="rp_group"><option value="auto">خودکار</option><option value="day">روزانه</option><option value="week">هفتگی (از شنبه)</option><option value="month">ماهانه (شمسی)</option></select></div>
      </div>
      <div class="grid2">
        <div class="field"><label class="lbl">آیتم منو</label><select id="rp_item"></select></div>
        <div class="field"><label class="lbl">دسته‌بندی</label><select id="rp_category"></select></div>
      </div>
      <div class="grid2">
        <div class="field"><label class="lbl">پرسنل</label><select id="rp_staff"></select></div>
        <div class="field"><label class="lbl">میز</label><select id="rp_table"></select></div>
      </div>
      <div class="field"><label class="lbl">روش محاسبه‌ی مالیات و سرویس</label>
        <select id="rp_taxmode"><option value="recorded">مبلغ ثبت‌شده در هر سفارش</option><option value="custom">محاسبه با درصد دلخواه روی فروش خالص</option></select>
        <div class="hint">«ثبت‌شده»: همان مالیاتی که هنگام سفارش اعمال شده (اگر آن زمان مالیات غیرفعال بوده، صفر است). «درصد دلخواه»: مالیات و سرویس برای همه‌ی سفارش‌های بازه دوباره با درصد زیر حساب می‌شود.</div></div>
      <div class="grid2 hide" id="rpCustomTax">
        <div class="field"><label class="lbl">درصد مالیات</label><input type="number" id="rp_tax" min="0" max="100" step="0.1"></div>
        <div class="field"><label class="lbl">درصد سرویس</label><input type="number" id="rp_service" min="0" max="100" step="0.1"></div>
      </div>
      <div class="btns">
        <button class="btn btn-primary" id="rpRun" data-act="rp-run">[[ic:refresh]] ساخت گزارش</button>
        <button class="btn btn-ghost" data-act="rp-xlsx">[[ic:sheet]] خروجی اکسل (چند شیت)</button>
        <button class="btn btn-ghost" data-act="rp-print">[[ic:printer]] چاپ / PDF</button>
      </div>
    </div>
  </details>

  <div class="card rp-doc hide" id="rpDoc">
    <div class="rp-head">
      <div><div class="rp-title" id="rpTitle">گزارش مالی</div><div class="rp-sub" id="rpSub"></div></div>
      <div class="rp-meta" id="rpMeta"></div>
    </div>
    <div class="rp-tags" id="rpTags"></div>
    <div class="kpis rp" id="rpKpis"></div>
    <div class="sub-t">روند فروش (جمع کل دریافتی)</div>
    <div id="rpTrend"></div>
    <nav class="chips no-print" id="rpTabs" style="margin:1.2rem 0 .8rem"></nav>
    <div class="rp-pane on" data-rtab="summary" data-title="خلاصه‌ی مالی"></div>
    <div class="rp-pane" data-rtab="items" data-title="فروش به تفکیک آیتم منو"><div class="tbl-wrap"><div id="tbl_items"></div></div></div>
    <div class="rp-pane" data-rtab="categories" data-title="فروش به تفکیک دسته‌بندی"><div class="tbl-wrap"><div id="tbl_categories"></div></div></div>
    <div class="rp-pane" data-rtab="staff" data-title="عملکرد پرسنل"><div class="tbl-wrap"><div id="tbl_staff"></div></div><div class="rp-note">زمان پذیرش: از ثبت سفارش تا قبول‌کردن توسط گارسون. زمان تا تحویل: از ثبت سفارش تا تحویل به مشتری. برای سفارش‌های قدیمی که این زمان‌ها ثبت نشده، خالی می‌ماند.</div></div>
    <div class="rp-pane" data-rtab="tables" data-title="فروش به تفکیک میز"><div class="tbl-wrap"><div id="tbl_tables"></div></div></div>
    <div class="rp-pane" data-rtab="orders" data-title="فهرست سفارش‌ها"><div class="tbl-wrap"><div id="tbl_orders"></div></div><div class="rp-note" id="rpOrdersNote"></div></div>
  </div>
</section>

<section class="tab-content hide" data-tab="theme">
  <div class="theme-layout">
    <div>
      <details class="fold" open>
        <summary><span class="fi">[[ic:palette]]</span><span class="ft"><b>قالب‌های آماده</b><small>با یک کلیک ظاهر سایت را عوض کنید و بعد در صورت نیاز جزئیاتش را تغییر دهید.</small></span><span class="chev">[[ic:chevron]]</span></summary>
        <div class="fold-body"><div class="presets" id="presetList"></div></div>
      </details>
      <details class="fold">
        <summary><span class="fi">[[ic:image]]</span><span class="ft"><b>نمایش لوگو</b><small>شکل و اندازه‌ی لوگو در بالای منوی مشتری. خود فایل لوگو را از «تنظیمات» بارگذاری کنید.</small></span><span class="chev">[[ic:chevron]]</span></summary>
        <div class="fold-body">
          <div class="field"><label class="lbl">شکل لوگو</label><select id="th_logo_shape"><option value="circle">دایره‌ای</option><option value="rounded">گوشه‌گرد</option><option value="free">بدون قاب (لوگوی شفاف)</option></select></div>
          <div id="logoSlider"></div>
        </div>
      </details>
      <details class="fold">
        <summary><span class="fi">[[ic:type]]</span><span class="ft"><b>عنوان و توضیحات سایت</b><small>متنی که بالای صفحه‌ی منوی مشتری و صفحه‌ی اصلی نمایش داده می‌شود.</small></span><span class="chev">[[ic:chevron]]</span></summary>
        <div class="fold-body">
          <div class="field"><label class="lbl">عنوان سایت</label><input id="th_title" maxlength="80"></div>
          <div class="field"><label class="lbl">توضیحات زیر عنوان</label><input id="th_desc" maxlength="160"></div>
        </div>
      </details>
      <details class="fold">
        <summary><span class="fi">[[ic:palette]]</span><span class="ft"><b>رنگ‌بندی</b><small>رنگ اصلی، پس‌زمینه‌ها و متن‌ها. رنگ اصلی روی پنل مدیریت هم اثر می‌گذارد؛ بقیه فقط روی صفحه‌ی مشتری و پرسنل.</small></span><span class="chev">[[ic:chevron]]</span></summary>
        <div class="fold-body"><div id="colorFields"></div></div>
      </details>
      <details class="fold">
        <summary><span class="fi">[[ic:type]]</span><span class="ft"><b>فونت و اندازه‌ها</b><small>نوع فونت، اندازه‌ی متن‌ها و عنوان‌ها و میزان گردی گوشه‌ها.</small></span><span class="chev">[[ic:chevron]]</span></summary>
        <div class="fold-body">
          <div class="field"><label class="lbl">نوع فونت</label><select id="th_font"></select>
            <div class="hint">دستگاه آفلاین است؛ فونت‌های آماده فقط اگر روی گوشی مشتری نصب باشند دیده می‌شوند. برای ظاهر یکسان در همه‌ی گوشی‌ها یک فایل فونت (مثلاً Vazirmatn) بارگذاری کنید.</div></div>
          <div class="field"><label class="lbl">فونت دلخواه</label>
            <div class="hint" id="fontInfo" style="margin:0 0 .5rem"></div>
            <div class="btns"><button class="btn btn-ghost btn-sm" data-act="font-pick">[[ic:upload]] بارگذاری فایل فونت</button>
            <button class="btn btn-danger btn-sm hide" id="fontDel" data-act="font-del">[[ic:trash]] حذف فونت</button></div>
            <input type="file" id="fontFile" accept=".woff2,.woff,.ttf,.otf" class="hide">
            <div class="pbar hide" id="fontBar" style="margin-top:.6rem"><i></i></div>
            <div class="hint">فرمت‌های woff2 / woff / ttf / otf، حداکثر ۵ مگابایت.</div></div>
          <div id="sliderFields"></div>
        </div>
      </details>
      <div class="savebar">
        <button class="btn btn-primary" id="themeSave" data-act="theme-save">[[ic:check]] ذخیره‌ی ظاهر سایت</button>
        <button class="btn btn-ghost" data-act="theme-reset">بازگشت به پیش‌فرض</button>
      </div>
    </div>
    <aside class="pv-col">
      <div class="sub-t" style="margin-top:0">پیش‌نمایش زنده</div>
      <div class="pv" id="pv">
        <div class="pv-hero"><div class="pv-logo" id="pv_logo"></div><div class="pv-title" id="pv_title"></div><div class="pv-sub" id="pv_sub"></div><span class="pv-chip">میز ۱</span></div>
        <div class="pv-body">
          <div class="pv-chips"><span class="pv-c on">همه</span><span class="pv-c">نوشیدنی</span><span class="pv-c">دسر</span></div>
          <div class="pv-grid">
            <div class="pv-card"><div class="pv-img"></div><div class="pv-n">کاپوچینو</div><div class="pv-p">۱۲۰٬۰۰۰</div></div>
            <div class="pv-card"><div class="pv-img"></div><div class="pv-n">چیزکیک</div><div class="pv-p">۹۰٬۰۰۰</div></div>
          </div>
          <span class="pv-btn">افزودن به سبد</span>
        </div>
        <div class="pv-foot">powered by elexify</div>
      </div>
    </aside>
  </div>
</section>

<section class="tab-content hide" data-tab="settings">
  <details class="fold" open>
    <summary><span class="fi">[[ic:image]]</span><span class="ft"><b>لوگوی کافه</b><small>لوگوی شما بالای منوی مشتری، صفحه ورود و آیکون مرورگر نمایش داده می‌شود. شکل و اندازه‌اش را در تب «ظاهر و تم» تنظیم کنید.</small></span><span class="chev">[[ic:chevron]]</span></summary>
    <div class="fold-body">
      <div class="logo-up">
        <div class="logo-prev" id="logoPrev">[[ic:image]]</div>
        <div style="flex:1;min-width:200px">
          <div class="btns">
            <button class="btn btn-primary btn-sm" id="logoPick" data-act="logo-pick">[[ic:upload]] بارگذاری لوگو</button>
            <button class="btn btn-danger btn-sm hide" id="logoDel" data-act="logo-del">[[ic:trash]] حذف</button>
          </div>
          <input type="file" id="logoFile" accept="image/png,image/jpeg,image/webp,image/gif" class="hide">
          <div class="pbar hide" id="logoBar" style="margin-top:.7rem"><i></i></div>
          <div class="hint" id="logoStatus"></div>
          <div class="hint">پیشنهاد: تصویر مربع یا PNG شفاف، حداقل ۴۰۰×۴۰۰ پیکسل. حداکثر ۵ مگابایت.</div>
        </div>
      </div>
    </div>
  </details>
  <details class="fold">
    <summary><span class="fi">[[ic:calendar]]</span><span class="ft"><b>ساعت و زمان‌بندی</b><small>ساعت دقیق دستگاه و منطقه‌ی زمانی. همه‌ی زمان‌ها (ثبت سفارش، «چند دقیقه پیش»، گزارش‌ها) فقط از ساعت همین دستگاه محاسبه می‌شود.</small></span><span class="chev">[[ic:chevron]]</span></summary>
    <div class="fold-body">
      <div class="hint" style="margin:0">ساعت فعلی دستگاه</div>
      <div class="clock-live" id="clkNow">—</div>
      <div style="margin-bottom:.8rem"><span class="clock-st ok hide" id="clkOk"></span><span class="clock-st warn hide" id="clkWarn"></span></div>
      <div class="kv"><span>ساعت این گوشی / رایانه</span><span id="clkPhone" style="direction:rtl">—</span></div>
      <div class="kv"><span>اختلاف با ساعت دستگاه</span><span id="clkDiff" style="direction:rtl">—</span></div>
      <div class="hint" style="margin-bottom:.9rem">ساعت گوشی مشتری‌ها و گارسون‌ها هیچ اثری روی سامانه ندارد؛ فقط ساعت دستگاه ملاک است. اگر ساعت دستگاه اشتباه است (دستگاه باتری ساعت ندارد و به اینترنت وصل نیست)، با دکمه‌ی زیر آن را با ساعت همین گوشی که الان در دست دارید یکی کنید.</div>
      <div class="btns" style="margin-bottom:1rem"><button class="btn btn-primary btn-sm" data-act="clk-sync">[[ic:refresh]] همگام‌سازی ساعت دستگاه با این گوشی</button></div>
      <div class="field"><label class="lbl">منطقه‌ی زمانی</label><select id="clk_tz"></select>
        <div class="hint">فقط روی نمایش تاریخ و ساعت و بازه‌ی «امروز» در گزارش‌ها اثر دارد.</div></div>
      <button class="btn btn-ghost btn-sm" data-act="clk-tz">ذخیره‌ی منطقه‌ی زمانی</button>
    </div>
  </details>

  <details class="fold">
    <summary><span class="fi">[[ic:gear]]</span><span class="ft"><b>عمومی</b><small>واحد پولی که در منو، سبد خرید و گزارش‌ها نمایش داده می‌شود.</small></span><span class="chev">[[ic:chevron]]</span></summary>
    <div class="fold-body">
      <div class="field"><label class="lbl">واحد پول</label><input id="set_currency" maxlength="20" placeholder="تومان"></div>
      <button class="btn btn-primary" data-act="set-general">ذخیره</button>
    </div>
  </details>

  <details class="fold">
    <summary><span class="fi">[[ic:dollar]]</span><span class="ft"><b>مالیات و هزینه سرویس</b><small>درصدها را تعیین و هرکدام را فعال یا غیرفعال کنید. فقط روی سفارش‌های جدید اعمال می‌شود.</small></span><span class="chev">[[ic:chevron]]</span></summary>
    <div class="fold-body">
      <div class="grid2">
        <div class="field"><label class="lbl">درصد مالیات</label><input id="set_tax" type="number" step="0.1" min="0" max="100"></div>
        <div class="field"><label class="lbl">درصد سرویس</label><input id="set_service" type="number" step="0.1" min="0" max="100"></div>
      </div>
      <label class="chk"><input type="checkbox" id="set_enable_tax"> فعال‌سازی مالیات</label>
      <label class="chk"><input type="checkbox" id="set_enable_service"> فعال‌سازی هزینه سرویس</label>
      <button class="btn btn-primary" data-act="set-finance">ذخیره</button>
    </div>
  </details>

  <details class="fold">
    <summary><span class="fi">[[ic:wifi]]</span><span class="ft"><b>وای‌فای دستگاه</b><small>نام و رمز شبکه‌ای که مشتری‌ها برای دیدن منو به آن وصل می‌شوند. با ذخیره، وای‌فای دستگاه دوباره راه‌اندازی می‌شود.</small></span><span class="chev">[[ic:chevron]]</span></summary>
    <div class="fold-body">
      <div class="field"><label class="lbl">نام شبکه (SSID)</label><input id="set_ssid" maxlength="32" autocomplete="off"></div>
      <div class="field"><label class="lbl">رمز جدید (حداقل ۸ کاراکتر)</label><input id="set_wifi_pass" type="password" autocomplete="new-password"></div>
      <button class="btn btn-primary" data-act="set-wifi">ذخیره‌ی وای‌فای</button>
    </div>
  </details>

  <details class="fold">
    <summary><span class="fi">[[ic:lock]]</span><span class="ft"><b>حساب مدیر</b><small>نام کاربری و رمز ورود به این پنل. بعد از تغییر باید دوباره وارد شوید.</small></span><span class="chev">[[ic:chevron]]</span></summary>
    <div class="fold-body">
      <div class="field"><label class="lbl">رمز فعلی</label><input id="set_admin_cur" type="password" autocomplete="current-password"></div>
      <div class="grid2">
        <div class="field"><label class="lbl">نام کاربری جدید</label><input id="set_admin_user" autocomplete="username"></div>
        <div class="field"><label class="lbl">رمز جدید (حداقل ۴ کاراکتر)</label><input id="set_admin_pass" type="password" autocomplete="new-password"></div>
      </div>
      <button class="btn btn-primary" data-act="set-admin">تغییر اطلاعات</button>
    </div>
  </details>

  <details class="fold">
    <summary><span class="fi">[[ic:server]]</span><span class="ft"><b>اطلاعات سیستم</b><small>آی‌پی دستگاه، وضعیت فلش و فضای ذخیره‌سازی (فقط نمایشی).</small></span><span class="chev">[[ic:chevron]]</span></summary>
    <div class="fold-body">
      <div class="kv"><span>آی‌پی دستگاه</span><span id="info_ip">-</span></div>
      <div class="kv"><span>نام وای‌فای</span><span id="info_ssid">-</span></div>
      <div class="kv"><span>وضعیت فلش (USB)</span><span id="info_usb">-</span></div>
      <div class="kv"><span>فضای ذخیره‌سازی</span><span id="info_disk">-</span></div>
    </div>
  </details>

  <details class="fold">
    <summary><span class="fi">[[ic:refresh]]</span><span class="ft"><b>بروزرسانی نرم‌افزار</b><small>دستگاه موقتاً به یک وای‌فای دارای اینترنت وصل می‌شود، نسخه‌ی جدید را می‌گیرد و ری‌استارت می‌شود. در این مدت منو در دسترس نیست.</small></span><span class="chev">[[ic:chevron]]</span></summary>
    <div class="fold-body">
      <div class="grid2">
        <div class="field"><label class="lbl">وای‌فای اینترنت‌دار (SSID)</label><input id="up_ssid" autocomplete="off"></div>
        <div class="field"><label class="lbl">رمز آن وای‌فای</label><input id="up_pass" type="password" autocomplete="off"></div>
      </div>
      <button class="btn btn-primary" data-act="set-update">[[ic:refresh]] بررسی و اعمال بروزرسانی</button>
      <div id="up_status" class="hint" style="margin-top:.7rem"></div>
    </div>
  </details>
</section>

</main>

<div class="modal" id="menuModal"><div class="sheet">
  <div class="sheet-head"><h3 id="menuModalTitle">افزودن آیتم</h3><button class="btn btn-ghost btn-icon btn-sm" data-act="m-close" aria-label="بستن">[[ic:x]]</button></div>
  <input type="hidden" id="mi_id">
  <div class="grid2">
    <div class="field"><label class="lbl">نام</label><input id="mi_name" maxlength="80"></div>
    <div class="field"><label class="lbl">قیمت</label><input id="mi_price" type="number" min="0" inputmode="numeric"></div>
  </div>
  <div class="grid2">
    <div class="field"><label class="lbl">دسته‌بندی</label><select id="mi_category"></select></div>
    <div class="field"><label class="lbl">وضعیت</label><select id="mi_avail"><option value="true">فعال</option><option value="false">غیرفعال</option></select></div>
  </div>
  <div class="field"><label class="lbl">توضیحات</label><textarea id="mi_desc" maxlength="500"></textarea></div>
  <div class="field">
    <label class="lbl">تصاویر <span id="mi_count"></span></label>
    <div class="hint" style="margin:0">می‌توانید چند تصویر انتخاب کنید. تصویر اول (کاور) در کارت منو نمایش داده می‌شود و بقیه در گالری آیتم.</div>
    <div class="tiles" id="mi_existing"></div>
    <div class="dropzone" id="dropzone" data-act="pick-images">[[ic:upload]]برای انتخاب تصاویر کلیک کنید یا اینجا رها کنید</div>
    <input type="file" id="mi_files" accept="image/*" multiple class="hide">
    <div class="tiles" id="mi_queue"></div>
    <div class="overall hide" id="mi_overall">
      <div class="ov-top"><span id="mi_ov_label"></span><b id="mi_ov_pct"></b></div>
      <div class="pbar"><i id="mi_ov_bar"></i></div>
    </div>
  </div>
  <div class="btns" style="margin-top:.8rem">
    <button class="btn btn-primary" id="mi_save" data-act="m-save" style="flex:1;min-height:46px">[[ic:check]] ذخیره</button>
    <button class="btn btn-ghost" id="mi_cancel" data-act="m-close">لغو</button>
  </div>
</div></div>

<div class="modal" id="categoriesModal"><div class="sheet">
  <div class="sheet-head"><h3>دسته‌بندی‌ها</h3><button class="btn btn-ghost btn-icon btn-sm" data-act="cat-close" aria-label="بستن">[[ic:x]]</button></div>
  <div class="btns" style="flex-wrap:nowrap;margin-bottom:.8rem"><input id="newCatName" placeholder="نام دسته‌ی جدید" maxlength="40"><button class="btn btn-primary" data-act="cat-add">افزودن</button></div>
  <div id="catList"></div>
</div></div>

<div class="modal" id="tableModal"><div class="sheet">
  <div class="sheet-head"><h3 id="tableModalTitle">افزودن میز</h3><button class="btn btn-ghost btn-icon btn-sm" data-act="t-close" aria-label="بستن">[[ic:x]]</button></div>
  <input type="hidden" id="t_id">
  <div class="field"><label class="lbl">نام میز</label><input id="t_name" placeholder="میز ۱" maxlength="40"></div>
  <div class="btns"><button class="btn btn-primary" data-act="t-save" style="flex:1">ذخیره</button><button class="btn btn-ghost" data-act="t-close">لغو</button></div>
</div></div>

<div class="modal" id="loyEditModal"><div class="sheet">
  <div class="sheet-head"><h3>ویرایش مشتری باشگاه</h3><button class="btn btn-ghost btn-icon btn-sm" data-act="lc-close" aria-label="بستن">[[ic:x]]</button></div>
  <input type="hidden" id="lc_phone">
  <div class="field"><label class="lbl">شماره موبایل</label><div id="lc_phone_show" dir="ltr" style="font-weight:800;text-align:right"></div></div>
  <div class="field"><label class="lbl">نام</label><input id="lc_name" maxlength="40"></div>
  <div class="grid2">
    <div class="field"><label class="lbl">سفارش‌های شمرده‌شده تا تخفیف بعدی</label><input id="lc_progress" type="number" min="0" step="1"></div>
    <div class="field"><label class="lbl">تخفیف آماده‌ی استفاده</label><input id="lc_rewards" type="number" min="0" step="1"></div>
  </div>
  <div class="btns"><button class="btn btn-primary" data-act="lc-save" style="flex:1">ذخیره</button><button class="btn btn-ghost" data-act="lc-close">لغو</button></div>
  <div class="sub-t" style="margin-top:1.2rem">ریست رمز (فراموشی رمز)</div>
  <div class="btns" style="flex-wrap:nowrap"><input id="lc_pin" inputmode="numeric" maxlength="4" placeholder="رمز جدید ۴ رقمی" autocomplete="off"><button class="btn btn-ghost" data-act="lc-pin">ریست</button></div>
  <button class="btn btn-danger btn-block" data-act="lc-del" style="margin-top:1rem">[[ic:trash]] حذف مشتری</button>
</div></div>

<div class="modal" id="staffModal"><div class="sheet">
  <div class="sheet-head"><h3 id="staffModalTitle">افزودن پرسنل</h3><button class="btn btn-ghost btn-icon btn-sm" data-act="s-close" aria-label="بستن">[[ic:x]]</button></div>
  <input type="hidden" id="s_id">
  <div class="grid2">
    <div class="field"><label class="lbl">نام نمایشی</label><input id="s_name" maxlength="40"></div>
    <div class="field"><label class="lbl">نقش</label><input id="s_role" placeholder="گارسون" maxlength="30"></div>
  </div>
  <div class="grid2">
    <div class="field"><label class="lbl">نام کاربری</label><input id="s_username" maxlength="40" autocomplete="off"></div>
    <div class="field"><label class="lbl">رمز عبور</label><input id="s_password" type="password" placeholder="(برای ویرایش خالی بگذارید)" autocomplete="new-password"></div>
  </div>
  <div class="btns"><button class="btn btn-primary" data-act="s-save" style="flex:1">ذخیره</button><button class="btn btn-ghost" data-act="s-close">لغو</button></div>
</div></div>
"""


def render_admin_page(logged_in=False):
    cfg = load_config()
    if not logged_in:
        js = r"""
async function login(){
  const u=$('u').value.trim(),p=$('p').value.trim();
  if(!u||!p){$('msg').textContent='نام کاربری و رمز را وارد کنید';return;}
  $('loginBtn').disabled=true;
  try{
    const r=await fetch('/login',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({username:u,password:p})});
    const d=await r.json();
    if(d.success)location.reload();else $('msg').textContent=d.message||'خطا';
  }catch(e){$('msg').textContent='خطای ارتباط با سرور';}
  $('loginBtn').disabled=false;
}
document.addEventListener('click',function(e){if(e.target.closest('[data-act="login"]'))login();});
document.addEventListener('keydown',function(e){if(e.key==='Enter'&&(e.target.id==='p'||e.target.id==='u'))login();});
"""
        body = (
            '<div class="auth-box"><div class="auth-card">'
            '<div class="auth-logo">' + (logo_img(cfg, '') or icon('lock')) + '</div>'
            '<h1>ورود مدیر</h1><div class="sub">' + esc(cfg.get('site_title', '')) + '</div>'
            '<div class="field"><input id="u" placeholder="نام کاربری" autocomplete="username"></div>'
            '<div class="field"><input id="p" type="password" placeholder="رمز عبور" autocomplete="current-password"></div>'
            '<button class="btn btn-primary btn-block" id="loginBtn" data-act="login" style="min-height:46px">ورود</button>'
            '<div class="msg" id="msg"></div></div></div>'
        )
        return build_page('ورود مدیر', body, js=js, cfg=cfg, scope='admin', body_class='auth')

    head_js = (
        js_const('INIT_CURRENCY', cfg.get('currency', 'تومان')) +
        js_const('MAX_IMAGES', MAX_IMAGES_PER_ITEM) +
        js_const('FONT_STACKS', FONT_STACKS) +
        js_const('FONT_LABELS', FONT_LABELS) +
        js_const('THEME_PRESETS', THEME_PRESETS) +
        js_const('THEME_DEFAULTS', DEFAULT_THEME)
    )
    body = re.sub(r'\[\[ic:([\w-]+)\]\]', lambda m: icon(m.group(1)), ADMIN_BODY.replace('[[logo]]', logo_img(cfg, 'tb-logo')))
    return build_page('پنل مدیریت', body, css=ADMIN_CSS, js=ADMIN_JS, cfg=cfg, scope='admin', head_js=head_js)


# ===============================
# Misc helpers for routes
# ===============================
_SAFE_NAME_RE = re.compile(r'^[A-Za-z0-9_][A-Za-z0-9_.-]*$')


def safe_name(s):
    return bool(s) and bool(_SAFE_NAME_RE.match(s)) and '..' not in s


def new_item_id():
    return f"item_{now_local().strftime('%Y%m%d%H%M%S')}_{uuid.uuid4().hex[:5]}"


def storage_error():
    return jsonify({'success': False, 'message': 'فلش USB متصل نیست؛ ذخیره‌سازی ممکن نیست'}), 503


@app.after_request
def add_headers(resp):
    resp.headers.setdefault('X-Content-Type-Options', 'nosniff')
    resp.headers.setdefault('Referrer-Policy', 'same-origin')
    if resp.mimetype in ('text/html', 'application/json'):
        resp.headers['Cache-Control'] = 'no-store'
    return resp


@app.errorhandler(404)
def handle_404(e):
    if request.path.startswith(('/api', '/admin/api')):
        return jsonify({'success': False, 'message': 'یافت نشد'}), 404
    return message_page('صفحه یافت نشد', 'آدرس واردشده معتبر نیست.'), 404


@app.errorhandler(413)
def handle_413(e):
    return jsonify({'success': False, 'message': 'حجم فایل بیش از حد مجاز است'}), 413


# ===============================
# Routes - Customer
# ===============================
@app.route('/t/<table_id>')
def customer_page(table_id):
    if not system_enabled:
        return message_page('سیستم غیرفعال است', 'لطفاً کمی منتظر بمانید یا به مدیر اطلاع دهید.'), 503
    table = next((t for t in load_tables() if t['id'] == table_id), None)
    if not table:
        return message_page('میز یافت نشد', 'این QR کد معتبر نیست؛ لطفاً به مدیر اطلاع دهید.'), 404
    return render_customer_page(table)


@app.route('/')
def index():
    cfg = load_config()
    css = (".landing{margin:auto;text-align:center;padding:2rem 1.2rem;max-width:460px}"
           ".landing h1{font-size:var(--fs-title);font-weight:800;margin:.4rem 0}"
           ".landing p{color:var(--muted)}.landing .btns{justify-content:center;margin-top:1.4rem}")
    body = (
        '<main class="landing"><div class="auth-logo" style="width:96px;height:96px">' + (logo_img(cfg, '') or icon('coffee')) + '</div>'
        '<h1>' + esc(cfg.get('site_title', 'کافه')) + '</h1>'
        '<p>' + esc(cfg.get('site_description', '')) + '</p>'
        '<p style="margin-top:1.4rem;font-size:.88rem">برای ثبت سفارش، QR کد روی میز را اسکن کنید.</p>'
        '<div class="btns"><a class="btn btn-ghost" href="/staff">ورود پرسنل</a>'
        '<a class="btn btn-ghost" href="/admin">ورود مدیر</a></div></main>'
    )
    return build_page(cfg.get('site_title', 'کافه'), body, css=css, cfg=cfg, body_class='auth')


# ===============================
# Routes - Customer API
# ===============================
@app.route('/api/menu')
def api_menu():
    if not system_enabled:
        return jsonify({'success': False, 'menu': [], 'message': 'سیستم غیرفعال است'}), 503
    try:
        menu = [m for m in load_menu() if m.get('available', True)]
        return jsonify({'success': True, 'menu': menu})
    except Exception as e:
        return jsonify({'success': False, 'menu': [], 'message': str(e)}), 500


@app.route('/api/order', methods=['POST'])
def api_create_order():
    if not system_enabled:
        return jsonify({'success': False, 'message': 'سیستم غیرفعال'}), 503
    try:
        data = request.get_json(silent=True) or {}
        table_id = str(data.get('table_id', '')).strip()
        items = data.get('items', [])
        note = str(data.get('note', '') or '').strip()[:300]
        if not table_id or not isinstance(items, list) or not items:
            return jsonify({'success': False, 'message': 'داده ناقص'}), 400
        table = next((t for t in load_tables() if t['id'] == table_id), None)
        if not table:
            return jsonify({'success': False, 'message': 'میز نامعتبر است'}), 404
        menu = {m['id']: m for m in load_menu()}
        subtotal = 0
        clean_items = []
        for it in items[:100]:
            if not isinstance(it, dict):
                continue
            mid = it.get('menu_item_id')
            try:
                qty = int(it.get('qty', 0))
            except Exception:
                continue
            m = menu.get(mid)
            if not m or not m.get('available', True) or qty < 1:
                continue
            qty = min(qty, 50)
            price = int(m['price'])
            subtotal += price * qty
            clean_items.append({
                'menu_item_id': mid, 'name': m['name'], 'price': price, 'qty': qty,
                'note': str(it.get('note') or '').strip()[:200]
            })
        if not clean_items:
            return jsonify({'success': False, 'message': 'آیتم معتبری در سبد نیست'}), 400

        cfg = load_config()
        lc = loyalty_cfg(cfg)
        order_id = f"ord_{now_local().strftime('%Y%m%d%H%M%S')}_{uuid.uuid4().hex[:6]}"
        with data_lock:
            # --- باشگاه مشتریان: اگر مشتری وارد شده و تخفیف آماده دارد، همین سفارش تخفیف می‌گیرد ---
            customers, cust_phone, cust = None, None, None
            discount, reward_used = 0, False
            if lc['enabled']:
                customers = load_customers()
                cust_phone, cust = current_customer(customers)
                if cust:
                    _settle(cust, lc['orders'])
                    if int(cust.get('rewards', 0) or 0) > 0:
                        d = loyalty_discount(subtotal, lc)
                        if d > 0:
                            discount, reward_used = d, True
                            cust['rewards'] = int(cust['rewards']) - 1
            base = subtotal - discount          # مالیات و سرویس روی مبلغ پس از تخفیف محاسبه می‌شود
            tax = round(base * float(cfg.get('tax_percent', 0)) / 100) if cfg.get('enable_tax') else 0
            service = round(base * float(cfg.get('service_percent', 0)) / 100) if cfg.get('enable_service') else 0
            order = {
                'id': order_id, 'table_id': table_id, 'table_name': table['name'],
                'items': clean_items, 'subtotal': subtotal, 'discount': discount, 'tax': tax, 'service': service,
                'total': base + tax + service, 'note': note, 'status': 'new',
                'accepted_by': '', 'accepted_by_id': '',
            }
            if cust:
                order.update({
                    'customer_phone': cust_phone, 'customer_name': cust.get('name', ''),
                    'loyalty_reward_used': reward_used,
                    'loyalty_percent': lc['percent'] if reward_used else 0,
                })
            stamp(order, 'created')
            stamp(order, 'updated', order['created_ts'])
            orders = load_orders()
            orders.append(order)
            if not save_orders(orders):
                return storage_error()
            if cust is not None and not save_customers(customers):
                print("[LOYALTY] could not save customer after order")
        return jsonify({'success': True, 'order_id': order_id, 'discount': discount,
                        'total': order['total'], 'reward_used': reward_used})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/api/orders/table/<table_id>')
def api_orders_table(table_id):
    if not system_enabled:
        return jsonify({'success': False, 'orders': []})
    orders = [o for o in load_orders() if o.get('table_id') == table_id]
    orders.sort(key=lambda x: ev_ts(x, 'created') or 0, reverse=True)
    now = now_ts()
    out = []
    for o in orders[:20]:
        cts = ev_ts(o, 'created')
        out.append(dict(public_order(o), created_time=fmt_hm(cts), age_s=age_seconds(o, 'created', now)))
    return jsonify({'success': True, 'orders': out, 'server_ts': now})


@app.route('/api/call', methods=['POST'])
def api_call_waiter():
    """
    ثبت درخواست گارسون با cooldown. اگر درخواست حل‌نشده‌ی اخیری برای میز باشد،
    درخواست تکراری ثبت نمی‌شود؛ درخواست‌های قدیمی‌تر از cooldown خودکار بسته می‌شوند.
    """
    try:
        if not system_enabled:
            return jsonify({'success': False, 'message': 'سیستم غیرفعال است'}), 503
        data = request.get_json(silent=True) or {}
        table_id = str(data.get('table_id', '')).strip()
        if not table_id:
            return jsonify({'success': False, 'message': 'شناسه میز نامعتبر'}), 400
        table = next((x for x in load_tables() if x['id'] == table_id), None)
        if not table:
            return jsonify({'success': False, 'message': 'میز نامعتبر است'}), 404
        table_name = table['name']

        with data_lock:
            calls = load_calls()
            now = now_ts()
            recent = None
            for c in calls:
                if c.get('table_id') != table_id or c.get('resolved'):
                    continue
                age = now - (ev_ts(c, 'created') or now)
                if age > CALL_COOLDOWN_SECONDS:
                    c['resolved'] = True
                    c['auto_resolved'] = True
                elif recent is None:
                    recent = c
            if recent:
                save_calls(calls)
                return jsonify({'success': True, 'message': 'درخواست قبلی در حال بررسی است'})
            call = {
                'id': f"call_{uuid.uuid4().hex[:10]}", 'table_id': table_id,
                'table_name': table_name, 'resolved': False,
            }
            stamp(call, 'created', now)
            calls.append(call)
            save_calls(calls)
        return jsonify({'success': True, 'message': 'درخواست گارسون ارسال شد'})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


# ===============================
# Routes - Staff
# ===============================
@app.route('/staff')
def staff_panel():
    if session.get('staff_logged_in'):
        return render_staff_page(True, session.get('staff_name', ''), session.get('staff_id', ''))
    return render_staff_page(False)


@app.route('/staff/login', methods=['POST'])
def staff_login():
    try:
        if too_many_attempts('staff'):
            return jsonify({'success': False, 'message': 'تلاش بیش از حد؛ چند دقیقه بعد دوباره امتحان کنید'}), 429
        data = request.get_json(silent=True) or {}
        username = str(data.get('username', '')).strip()
        password = str(data.get('password', '')).strip()
        with data_lock:
            staff = load_staff()
            for s in staff:
                if s.get('username') == username and verify_password(s.get('password_hash'), password):
                    if is_legacy_hash(s.get('password_hash')):
                        s['password_hash'] = hash_password(password)
                        save_staff(staff)
                    session.permanent = True
                    session['staff_logged_in'] = True
                    session['staff_id'] = s['id']
                    session['staff_name'] = s.get('name', username)
                    clear_failures('staff')
                    return jsonify({'success': True})
        record_failure('staff')
        return jsonify({'success': False, 'message': 'نام کاربری یا رمز اشتباه'}), 401
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/staff/logout', methods=['POST'])
def staff_logout():
    for k in ('staff_logged_in', 'staff_id', 'staff_name'):
        session.pop(k, None)
    return jsonify({'success': True})


@app.route('/api/staff/orders')
@staff_required
def api_staff_orders():
    """سفارش‌های فعال؛ سفارشی که گارسون دیگری پذیرفته برای بقیه نمایش داده نمی‌شود."""
    orders = load_orders()
    staff_id = session.get('staff_id', '')
    active = []
    for o in orders:
        if o.get('status') not in ('new', 'preparing', 'ready'):
            continue
        owner = o.get('accepted_by_id') or ''
        if owner and owner != staff_id:
            continue
        active.append(o)
    active.sort(key=lambda x: ev_ts(x, 'created') or 0, reverse=True)

    now = now_ts()
    calls = [c for c in load_calls() if not c.get('resolved')]
    today = local_dt(now).date()
    stats = {
        'new': sum(1 for o in orders if o.get('status') == 'new'),
        'preparing': sum(1 for o in orders if o.get('status') == 'preparing'),
        'ready': sum(1 for o in orders if o.get('status') == 'ready'),
        'delivered_today': sum(1 for o in orders if o.get('status') == 'delivered'
                               and (ev_local(o, 'delivered') or ev_local(o, 'updated') or datetime.min).date() == today),
    }
    out_orders = []
    for o in active:
        cts = ev_ts(o, 'created')
        out_orders.append(dict(staff_order_view(o), age_s=age_seconds(o, 'created', now), created_time=fmt_hm(cts),
                               created_j=jdate(local_dt(cts).date()) if cts else ''))
    out_calls = [dict(c, age_s=age_seconds(c, 'created', now)) for c in calls]
    return jsonify({'success': True, 'orders': out_orders, 'calls': out_calls, 'stats': stats, 'server_ts': now})


@app.route('/api/staff/order/<order_id>', methods=['POST'])
@staff_required
def api_staff_update_order(order_id):
    try:
        data = request.get_json(silent=True) or {}
        new_status = data.get('status')
        if new_status not in ('preparing', 'ready', 'delivered', 'cancelled'):
            return jsonify({'success': False, 'message': 'وضعیت نامعتبر'}), 400
        staff_id = session.get('staff_id', '')
        staff_name = session.get('staff_name', '')
        with data_lock:
            orders = load_orders()
            o = next((x for x in orders if x['id'] == order_id), None)
            if not o:
                return jsonify({'success': False, 'message': 'سفارش یافت نشد'}), 404
            if o.get('status') in ('delivered', 'cancelled'):
                return jsonify({'success': False, 'message': 'این سفارش پایان یافته است'}), 409
            owner = o.get('accepted_by_id') or ''
            if owner and owner != staff_id:
                return jsonify({'success': False, 'message': 'این سفارش توسط گارسون دیگری پذیرفته شده'}), 409
            o['status'] = new_status
            ts = stamp(o, 'updated')
            if new_status == 'preparing':
                o['accepted_by'] = staff_name
                o['accepted_by_id'] = staff_id
                stamp(o, 'accepted', ts)
            elif new_status == 'ready':
                stamp(o, 'ready', ts)
            elif new_status == 'delivered':
                o['delivered_by'] = staff_name
                stamp(o, 'delivered', ts)
            elif new_status == 'cancelled':
                o['cancelled_by'] = staff_name
                o['cancelled_by_id'] = staff_id
                stamp(o, 'cancelled', ts)
            if new_status in ('delivered', 'cancelled'):
                loyalty_on_status_change(o, new_status)
            save_orders(orders)
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/api/staff/call/<call_id>', methods=['DELETE'])
@staff_required
def api_staff_resolve_call(call_id):
    with data_lock:
        calls = load_calls()
        for c in calls:
            if c['id'] == call_id:
                c['resolved'] = True
                c['resolved_by'] = session.get('staff_name', '')
                stamp(c, 'resolved')
                break
        save_calls(calls)
    return jsonify({'success': True})


# ===============================
# Routes - Admin
# ===============================
@app.route('/admin')
def admin_panel():
    return render_admin_page(session.get('admin_logged_in', False))


@app.route('/login', methods=['POST'])
def admin_login():
    try:
        if too_many_attempts('admin'):
            return jsonify({'success': False, 'message': 'تلاش بیش از حد؛ چند دقیقه بعد دوباره امتحان کنید'}), 429
        data = request.get_json(silent=True) or {}
        cfg = load_config()
        username = str(data.get('username', ''))
        password = str(data.get('password', ''))
        if (hmac.compare_digest(username, cfg['admin_username'])
                and verify_password(cfg['admin_password_hash'], password)):
            if is_legacy_hash(cfg['admin_password_hash']):
                cfg['admin_password_hash'] = hash_password(password)
                save_config(cfg)
            session.permanent = True
            session['admin_logged_in'] = True
            session['admin_username'] = cfg['admin_username']
            clear_failures('admin')
            return jsonify({'success': True})
        record_failure('admin')
        return jsonify({'success': False, 'message': 'نام کاربری یا رمز اشتباه'}), 401
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/logout', methods=['POST'])
def admin_logout():
    session.pop('admin_logged_in', None)
    session.pop('admin_username', None)
    return jsonify({'success': True})


@app.route('/admin/api/dashboard')
@admin_required
def admin_dashboard():
    orders = [o for o in load_orders() if o.get('status') != 'cancelled']
    now = now_local()
    today = now.date()
    week_start = today - timedelta(days=6)

    by_day = {}
    for o in orders:
        d = ev_local(o, 'created')
        if d:
            by_day[d.date()] = by_day.get(d.date(), 0) + o.get('total', 0)
    today_orders = [o for o in orders if (ev_local(o, 'created') or datetime.min).date() == today]
    week_orders = [o for o in orders if (ev_local(o, 'created') or datetime.min).date() >= week_start]

    last7 = []
    for i in range(6, -1, -1):
        d = today - timedelta(days=i)
        last7.append({'label': jdate(d)[5:], 'revenue': by_day.get(d, 0)})

    item_stats = {}
    for o in orders:
        for it in o.get('items', []):
            key = it.get('name', '?')
            st = item_stats.setdefault(key, {'name': key, 'qty': 0, 'revenue': 0})
            st['qty'] += it.get('qty', 0)
            st['revenue'] += it.get('price', 0) * it.get('qty', 0)
    top_items = sorted(item_stats.values(), key=lambda x: -x['qty'])[:10]

    return jsonify({
        'success': True,
        'currency': load_config().get('currency', 'تومان'),
        'today_revenue': sum(o.get('total', 0) for o in today_orders),
        'today_orders': len(today_orders),
        'week_revenue': sum(o.get('total', 0) for o in week_orders),
        'total_orders': len(orders),
        'last7': last7,
        'top_items': top_items,
    })


@app.route('/admin/api/orders')
@admin_required
def admin_orders_list():
    orders = load_orders()
    orders.sort(key=lambda x: ev_ts(x, 'created') or 0, reverse=True)
    out = []
    for o in orders[:200]:
        cts = ev_ts(o, 'created')
        out.append(dict(o, created_j=jdate(local_dt(cts).date()) if cts else '', created_time=fmt_hm(cts)))
    return jsonify({'success': True, 'orders': out})


# ---- Menu CRUD ----
@app.route('/admin/api/menu', methods=['GET'])
@admin_required
def admin_menu_list():
    return jsonify({'success': True, 'menu': load_menu(), 'max_images': MAX_IMAGES_PER_ITEM})


@app.route('/admin/api/menu', methods=['POST'])
@admin_required
def admin_menu_create():
    try:
        d = req_data()
        name = str(d.get('name', '')).strip()[:80]
        if not name:
            return jsonify({'success': False, 'message': 'نام الزامی است'}), 400
        price = parse_price(d.get('price'))
        if price is None:
            return jsonify({'success': False, 'message': 'قیمت نامعتبر است'}), 400
        item_id = new_item_id()
        images = []
        files = request.files.getlist('images')
        if files and not usb_connected:
            return storage_error()
        for f in files[:MAX_IMAGES_PER_ITEM]:
            if f and allowed_image(f.filename):
                fn = save_image(f, menu_folder(item_id))
                if fn:
                    images.append(fn)
        item = {
            'id': item_id, 'name': name,
            'description': str(d.get('description', '')).strip()[:500],
            'category': str(d.get('category', '')).strip() or 'عمومی',
            'price': price, 'available': parse_bool(d.get('available'), True),
            'images': images, 'created_at': now_local().isoformat(),
        }
        with data_lock:
            menu = load_menu()
            menu.append(item)
            save_menu(menu)
        return jsonify({'success': True, 'item': item})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/menu/<item_id>', methods=['PUT'])
@admin_required
def admin_menu_update(item_id):
    try:
        d = req_data()
        files = request.files.getlist('images')
        if files and not usb_connected:
            return storage_error()
        with data_lock:
            menu = load_menu()
            item = next((m for m in menu if m['id'] == item_id), None)
            if not item:
                return jsonify({'success': False, 'message': 'آیتم یافت نشد'}), 404
            if 'name' in d:
                nm = str(d['name']).strip()[:80]
                if not nm:
                    return jsonify({'success': False, 'message': 'نام الزامی است'}), 400
                item['name'] = nm
            if 'description' in d:
                item['description'] = str(d['description']).strip()[:500]
            if 'category' in d:
                item['category'] = str(d['category']).strip() or 'عمومی'
            if 'price' in d and str(d['price']).strip() != '':
                price = parse_price(d['price'])
                if price is None:
                    return jsonify({'success': False, 'message': 'قیمت نامعتبر است'}), 400
                item['price'] = price
            if 'available' in d:
                item['available'] = parse_bool(d['available'], True)
            item['updated_at'] = now_local().isoformat()
            for f in files:
                if len(item.get('images', [])) >= MAX_IMAGES_PER_ITEM:
                    break
                if f and allowed_image(f.filename):
                    fn = save_image(f, menu_folder(item_id))
                    if fn:
                        item.setdefault('images', []).append(fn)
            save_menu(menu)
        return jsonify({'success': True, 'item': item})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/menu/<item_id>', methods=['DELETE'])
@admin_required
def admin_menu_delete(item_id):
    with data_lock:
        save_menu([m for m in load_menu() if m['id'] != item_id])
    if safe_name(item_id):
        try:
            folder = menu_folder(item_id)
            if os.path.exists(folder):
                shutil.rmtree(folder)
        except Exception:
            pass
    return jsonify({'success': True})


@app.route('/admin/api/menu/<item_id>/images', methods=['POST'])
@admin_required
def admin_menu_add_image(item_id):
    """آپلود یک تصویر برای آیتم (کلاینت هر تصویر را جدا می‌فرستد تا progress دقیق باشد)."""
    try:
        if not usb_connected:
            return storage_error()
        if not safe_name(item_id):
            return jsonify({'success': False, 'message': 'شناسه نامعتبر'}), 400
        f = request.files.get('image')
        if not f or not allowed_image(f.filename):
            return jsonify({'success': False, 'message': 'فایل تصویر معتبر نیست'}), 400
        item = next((m for m in load_menu() if m['id'] == item_id), None)
        if not item:
            return jsonify({'success': False, 'message': 'آیتم یافت نشد'}), 404
        if len(item.get('images', [])) >= MAX_IMAGES_PER_ITEM:
            return jsonify({'success': False, 'message': f'حداکثر {MAX_IMAGES_PER_ITEM} تصویر برای هر آیتم مجاز است'}), 400
        folder = menu_folder(item_id)
        fn = save_image(f, folder)
        if not fn:
            return jsonify({'success': False, 'message': 'تصویر معتبر نیست یا حجمش زیاد است'}), 400
        with data_lock:
            menu = load_menu()
            item = next((m for m in menu if m['id'] == item_id), None)
            if not item or len(item.get('images', [])) >= MAX_IMAGES_PER_ITEM:
                try:
                    os.remove(os.path.join(folder, fn))
                except Exception:
                    pass
                return jsonify({'success': False, 'message': 'امکان افزودن تصویر نیست'}), 409
            item.setdefault('images', []).append(fn)
            save_menu(menu)
            images = list(item['images'])
        return jsonify({'success': True, 'filename': fn, 'images': images})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/menu/<item_id>/image/<filename>', methods=['DELETE'])
@admin_required
def admin_menu_delete_image(item_id, filename):
    try:
        if not (safe_name(item_id) and safe_name(filename)):
            return jsonify({'success': False, 'message': 'نام نامعتبر'}), 400
        with data_lock:
            menu = load_menu()
            item = next((m for m in menu if m['id'] == item_id), None)
            if not item:
                return jsonify({'success': False, 'message': 'آیتم یافت نشد'}), 404
            item['images'] = [i for i in item.get('images', []) if i != filename]
            save_menu(menu)
            images = list(item['images'])
        fpath = os.path.join(menu_folder(item_id), filename)
        if os.path.exists(fpath):
            try:
                os.remove(fpath)
            except Exception:
                pass
        return jsonify({'success': True, 'images': images})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/menu/<item_id>/image/<filename>/cover', methods=['POST'])
@admin_required
def admin_menu_cover_image(item_id, filename):
    """تصویر انتخاب‌شده را اول لیست (کاور کارت منو) می‌کند."""
    try:
        with data_lock:
            menu = load_menu()
            item = next((m for m in menu if m['id'] == item_id), None)
            if not item:
                return jsonify({'success': False, 'message': 'آیتم یافت نشد'}), 404
            imgs = item.get('images', [])
            if filename not in imgs:
                return jsonify({'success': False, 'message': 'تصویر یافت نشد'}), 404
            imgs.remove(filename)
            imgs.insert(0, filename)
            item['images'] = imgs
            save_menu(menu)
        return jsonify({'success': True, 'images': imgs})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/menu/<item_id>/duplicate', methods=['POST'])
@admin_required
def admin_menu_duplicate(item_id):
    try:
        with data_lock:
            menu = load_menu()
            item = next((m for m in menu if m['id'] == item_id), None)
            if not item:
                return jsonify({'success': False, 'message': 'یافت نشد'}), 404
            new_id = new_item_id()
            new_item = {**item, 'id': new_id, 'name': item['name'] + ' (کپی)',
                        'created_at': now_local().isoformat(), 'images': []}
            src_folder = menu_folder(item_id)
            dst_folder = menu_folder(new_id)
            if safe_name(item_id) and os.path.exists(src_folder):
                os.makedirs(dst_folder, exist_ok=True)
                for img in item.get('images', []):
                    src = os.path.join(src_folder, img)
                    if safe_name(img) and os.path.exists(src):
                        try:
                            shutil.copy2(src, os.path.join(dst_folder, img))
                            new_item['images'].append(img)
                        except Exception:
                            pass
            menu.append(new_item)
            save_menu(menu)
        return jsonify({'success': True, 'item': new_item})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


# ---- Categories ----
@app.route('/admin/api/categories', methods=['GET'])
@admin_required
def admin_categories_list():
    return jsonify({'success': True, 'categories': load_categories()})


@app.route('/admin/api/categories', methods=['POST'])
@admin_required
def admin_categories_add():
    try:
        name = str((request.get_json(silent=True) or {}).get('name') or '').strip()[:40]
        if not name:
            return jsonify({'success': False, 'message': 'نام الزامی است'}), 400
        with data_lock:
            cats = load_categories()
            if name in cats:
                return jsonify({'success': False, 'message': 'این دسته تکراری است'}), 400
            cats.append(name)
            save_categories(cats)
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/categories/<int:idx>', methods=['DELETE'])
@admin_required
def admin_categories_del(idx):
    try:
        with data_lock:
            cats = load_categories()
            if 0 <= idx < len(cats):
                cats.pop(idx)
                save_categories(cats)
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


# ---- Tables ----
@app.route('/admin/api/tables', methods=['GET'])
@admin_required
def admin_tables_list():
    return jsonify({'success': True, 'tables': load_tables()})


@app.route('/admin/api/tables', methods=['POST'])
@admin_required
def admin_table_create():
    try:
        name = str((request.get_json(silent=True) or {}).get('name', '')).strip()[:40]
        if not name:
            return jsonify({'success': False, 'message': 'نام الزامی است'}), 400
        table_id = f"tbl_{uuid.uuid4().hex[:8]}"
        with data_lock:
            tables = load_tables()
            tables.append({'id': table_id, 'name': name, 'created_at': now_local().isoformat()})
            save_tables(tables)
        return jsonify({'success': True, 'table': {'id': table_id, 'name': name}})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/tables/<table_id>', methods=['PUT'])
@admin_required
def admin_table_update(table_id):
    try:
        name = str((request.get_json(silent=True) or {}).get('name', '')).strip()[:40]
        if not name:
            return jsonify({'success': False, 'message': 'نام الزامی است'}), 400
        with data_lock:
            tables = load_tables()
            t = next((x for x in tables if x['id'] == table_id), None)
            if not t:
                return jsonify({'success': False, 'message': 'یافت نشد'}), 404
            t['name'] = name
            save_tables(tables)
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/tables/<table_id>', methods=['DELETE'])
@admin_required
def admin_table_delete(table_id):
    with data_lock:
        save_tables([t for t in load_tables() if t['id'] != table_id])
    return jsonify({'success': True})


# ---- Staff ----
@app.route('/admin/api/staff', methods=['GET'])
@admin_required
def admin_staff_list():
    safe = [{k: v for k, v in s.items() if k != 'password_hash'} for s in load_staff()]
    return jsonify({'success': True, 'staff': safe})


@app.route('/admin/api/staff', methods=['POST'])
@admin_required
def admin_staff_create():
    try:
        data = request.get_json(silent=True) or {}
        username = str(data.get('username', '')).strip()[:40]
        password = str(data.get('password', '')).strip()
        if not username or not password:
            return jsonify({'success': False, 'message': 'نام کاربری و رمز الزامی است'}), 400
        with data_lock:
            staff = load_staff()
            if any(s['username'] == username for s in staff):
                return jsonify({'success': False, 'message': 'نام کاربری تکراری است'}), 400
            staff.append({
                'id': f"stf_{uuid.uuid4().hex[:8]}", 'username': username,
                'name': str(data.get('name', '')).strip()[:40] or username,
                'role': str(data.get('role', 'گارسون')).strip()[:30] or 'گارسون',
                'password_hash': hash_password(password),
                'created_at': now_local().isoformat(),
            })
            save_staff(staff)
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/staff/<staff_id>', methods=['PUT'])
@admin_required
def admin_staff_update(staff_id):
    try:
        data = request.get_json(silent=True) or {}
        with data_lock:
            staff = load_staff()
            s = next((x for x in staff if x['id'] == staff_id), None)
            if not s:
                return jsonify({'success': False, 'message': 'یافت نشد'}), 404
            new_user = str(data.get('username') or '').strip()[:40]
            if new_user:
                if any(x['username'] == new_user and x['id'] != staff_id for x in staff):
                    return jsonify({'success': False, 'message': 'نام کاربری تکراری است'}), 400
                s['username'] = new_user
            s['name'] = str(data.get('name', s.get('name', ''))).strip()[:40]
            s['role'] = str(data.get('role', s.get('role', ''))).strip()[:30]
            if data.get('password'):
                s['password_hash'] = hash_password(str(data['password']))
            save_staff(staff)
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/staff/<staff_id>', methods=['DELETE'])
@admin_required
def admin_staff_delete(staff_id):
    with data_lock:
        save_staff([s for s in load_staff() if s['id'] != staff_id])
    return jsonify({'success': True})


# ---- Settings ----
@app.route('/admin/api/settings', methods=['POST'])
@admin_required
def admin_settings():
    try:
        data = request.get_json(silent=True) or {}
        cfg = load_config()
        if 'site_title' in data: cfg['site_title'] = str(data['site_title']).strip()[:80]
        if 'site_description' in data: cfg['site_description'] = str(data['site_description']).strip()[:160]
        if 'currency' in data:
            cur = str(data['currency']).strip()[:20]
            if not cur:
                return jsonify({'success': False, 'message': 'واحد پول نمی‌تواند خالی باشد'}), 400
            cfg['currency'] = cur
        for key in ('tax_percent', 'service_percent'):
            if key in data:
                v = float(data[key] or 0)
                if not 0 <= v <= 100:
                    return jsonify({'success': False, 'message': 'درصد باید بین ۰ تا ۱۰۰ باشد'}), 400
                cfg[key] = v
        if 'enable_tax' in data: cfg['enable_tax'] = bool(data['enable_tax'])
        if 'enable_service' in data: cfg['enable_service'] = bool(data['enable_service'])
        if 'moments_enabled' in data: cfg['moments_enabled'] = parse_bool(data['moments_enabled'], False)
        if 'loyalty_enabled' in data: cfg['loyalty_enabled'] = parse_bool(data['loyalty_enabled'], False)
        if 'loyalty_one_per_day' in data: cfg['loyalty_one_per_day'] = parse_bool(data['loyalty_one_per_day'], True)
        if 'loyalty_percent' in data:
            try:
                v = float(data['loyalty_percent'])
            except Exception:
                return jsonify({'success': False, 'message': 'درصد تخفیف نامعتبر است'}), 400
            if not 0 < v <= 100:
                return jsonify({'success': False, 'message': 'درصد تخفیف باید بیشتر از ۰ و حداکثر ۱۰۰ باشد'}), 400
            cfg['loyalty_percent'] = int(v) if v == int(v) else round(v, 2)
        if 'loyalty_orders' in data:
            try:
                v = int(float(data['loyalty_orders']))
            except Exception:
                return jsonify({'success': False, 'message': 'تعداد سفارش نامعتبر است'}), 400
            if not 1 <= v <= 100:
                return jsonify({'success': False, 'message': 'تعداد سفارش باید بین ۱ تا ۱۰۰ باشد'}), 400
            cfg['loyalty_orders'] = v
        if 'loyalty_max_discount' in data:
            v = parse_price(data['loyalty_max_discount'])
            if v is None:
                return jsonify({'success': False, 'message': 'سقف تخفیف نامعتبر است'}), 400
            cfg['loyalty_max_discount'] = v
        save_config(cfg)
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


# ---- Theme ----
@app.route('/admin/api/theme', methods=['GET'])
@admin_required
def admin_theme_get():
    cfg = load_config()
    t = sanitize_theme(cfg.get('theme'))
    return jsonify({
        'success': True, 'theme': t, 'defaults': DEFAULT_THEME,
        'custom_font': custom_font_info(t),
        'site_title': cfg.get('site_title', ''),
        'site_description': cfg.get('site_description', ''),
        'logo': logo_url(cfg),
    })


@app.route('/admin/api/theme', methods=['POST'])
@admin_required
def admin_theme_save():
    try:
        data = request.get_json(silent=True) or {}
        cfg = load_config()
        current = sanitize_theme(cfg.get('theme'))
        incoming = data.get('theme')
        merged = dict(current)
        if isinstance(incoming, dict):
            merged.update(incoming)
        # نام فایل فونت فقط از سمت سرور تعیین می‌شود
        merged['custom_font'] = current.get('custom_font', '')
        t = sanitize_theme(merged)
        if t['font'] == 'custom' and not custom_font_ok(t['custom_font']):
            t['font'] = 'system'
        cfg['theme'] = t
        if 'site_title' in data:
            title = str(data['site_title']).strip()[:80]
            if title:
                cfg['site_title'] = title
        if 'site_description' in data:
            cfg['site_description'] = str(data['site_description']).strip()[:160]
        save_config(cfg)
        return jsonify({'success': True, 'theme': t})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/theme/font', methods=['POST'])
@admin_required
def admin_theme_font_upload():
    try:
        if not usb_connected:
            return storage_error()
        f = request.files.get('font')
        if not f or not f.filename or '.' not in f.filename:
            return jsonify({'success': False, 'message': 'فایل فونت انتخاب نشده'}), 400
        ext = f.filename.rsplit('.', 1)[1].lower()
        if ext not in ALLOWED_FONT_EXTENSIONS:
            return jsonify({'success': False, 'message': 'فقط woff2 / woff / ttf / otf مجاز است'}), 400
        folder = font_dir()
        os.makedirs(folder, exist_ok=True)
        fname = f"custom_{int(time.time())}_{uuid.uuid4().hex[:5]}.{ext}"
        path = os.path.join(folder, fname)
        f.save(path)
        if os.path.getsize(path) > MAX_FONT_BYTES or not sniff_font(path):
            os.remove(path)
            return jsonify({'success': False, 'message': 'فایل فونت معتبر نیست یا بیش از ۵ مگابایت است'}), 400
        with data_lock:
            cfg = load_config()
            t = sanitize_theme(cfg.get('theme'))
            old = t.get('custom_font')
            t['custom_font'] = fname
            cfg['theme'] = t
            save_config(cfg)
        if old and old != fname and _FONTFILE_RE.match(old):
            try:
                os.remove(os.path.join(folder, old))
            except Exception:
                pass
        return jsonify({'success': True, 'font': custom_font_info(t)})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/theme/font', methods=['DELETE'])
@admin_required
def admin_theme_font_delete():
    try:
        with data_lock:
            cfg = load_config()
            t = sanitize_theme(cfg.get('theme'))
            old = t.get('custom_font')
            t['custom_font'] = ''
            if t.get('font') == 'custom':
                t['font'] = 'system'
            cfg['theme'] = t
            save_config(cfg)
        if old and _FONTFILE_RE.match(old):
            try:
                os.remove(os.path.join(font_dir(), old))
            except Exception:
                pass
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/logo', methods=['POST'])
@admin_required
def admin_logo_upload():
    try:
        if not usb_connected:
            return storage_error()
        f = request.files.get('logo')
        if not f or not f.filename or '.' not in f.filename:
            return jsonify({'success': False, 'message': 'فایل لوگو انتخاب نشده'}), 400
        ext = f.filename.rsplit('.', 1)[1].lower()
        if ext not in ALLOWED_LOGO_EXTENSIONS:
            return jsonify({'success': False, 'message': 'فقط PNG / JPG / WebP / GIF مجاز است'}), 400
        folder = logo_dir()
        os.makedirs(folder, exist_ok=True)
        fname = f"logo_{int(time.time())}_{uuid.uuid4().hex[:5]}.{ext}"
        path = os.path.join(folder, fname)
        f.save(path)
        if os.path.getsize(path) > MAX_LOGO_BYTES or not sniff_image(path):
            os.remove(path)
            return jsonify({'success': False, 'message': 'تصویر معتبر نیست یا بیش از ۵ مگابایت است'}), 400
        with data_lock:
            cfg = load_config()
            old = cfg.get('logo')
            cfg['logo'] = fname
            save_config(cfg)
        if old and old != fname and _FONTFILE_RE.match(str(old)):
            try:
                os.remove(os.path.join(folder, old))
            except Exception:
                pass
        return jsonify({'success': True, 'url': '/media/logo/' + fname})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/admin/api/logo', methods=['DELETE'])
@admin_required
def admin_logo_delete():
    try:
        with data_lock:
            cfg = load_config()
            old = cfg.get('logo')
            cfg['logo'] = ''
            save_config(cfg)
        if old and _FONTFILE_RE.match(str(old)):
            try:
                os.remove(os.path.join(logo_dir(), old))
            except Exception:
                pass
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/media/logo/<filename>')
def serve_logo(filename):
    if not logo_ok(filename):
        return "not found", 404
    return send_from_directory(logo_dir(), filename, max_age=31536000)


@app.route('/media/font/<filename>')
def serve_font(filename):
    if not custom_font_ok(filename):
        return "not found", 404
    return send_from_directory(font_dir(), filename, max_age=31536000)


# ---- QR code ----
@app.route('/qr/<table_id>.png')
def qr_code(table_id):
    t = next((x for x in load_tables() if x['id'] == table_id), None)
    if not t:
        return "یافت نشد", 404
    url = f"http://{get_device_ip()}/t/{table_id}"
    buf = make_qr_png(url)
    if not buf:
        return "QR library not installed", 500
    if request.args.get('download'):
        return send_file(buf, mimetype='image/png', as_attachment=True,
                         download_name=f"table_{table_id}.png")
    return send_file(buf, mimetype='image/png')


# ---- Network / account ----
@app.route('/updateWiFi', methods=['POST'])
@admin_required
def update_wifi():
    data = request.get_json(silent=True) or {}
    ssid = str(data.get('ssid', '')).strip()
    pwd = str(data.get('password', '')).strip()
    if not ssid or len(ssid) > 32 or not 8 <= len(pwd) <= 63:
        return jsonify({'success': False, 'message': 'نام شبکه (حداکثر ۳۲) و رمز (۸ تا ۶۳ کاراکتر) نامعتبر است'}), 400
    cfg = load_config()
    cfg['wifi_ssid'] = ssid
    cfg['wifi_password'] = pwd
    save_config(cfg)
    create_hotspot(ssid, pwd)
    return jsonify({'success': True})


@app.route('/updateAdmin', methods=['POST'])
@admin_required
def update_admin():
    data = request.get_json(silent=True) or {}
    u = str(data.get('username', '')).strip()
    p = str(data.get('password', '')).strip()
    cur = str(data.get('current_password', ''))
    cfg = load_config()
    if not verify_password(cfg['admin_password_hash'], cur):
        return jsonify({'success': False, 'message': 'رمز فعلی اشتباه است'}), 403
    if not u or len(u) > 40 or len(p) < 4:
        return jsonify({'success': False, 'message': 'اطلاعات نامعتبر است'}), 400
    cfg['admin_username'] = u
    cfg['admin_password_hash'] = hash_password(p)
    save_config(cfg)
    session.pop('admin_logged_in', None)
    session.pop('admin_username', None)
    return jsonify({'success': True})


@app.route('/systemInfo')
def system_info_route():
    """اطلاعات کامل فقط برای مدیر لاگین‌شده؛ بقیه فقط وضعیت عمومی را می‌بینند."""
    return jsonify(get_system_info(private=bool(session.get('admin_logged_in'))))


@app.route('/media/menu/<item_id>/<filename>')
def serve_menu_image(item_id, filename):
    if not (safe_name(item_id) and safe_name(filename)):
        return "not found", 404
    folder = menu_folder(item_id)
    if not os.path.isfile(os.path.join(folder, filename)):
        return "not found", 404
    return send_from_directory(folder, filename, max_age=604800)


@app.route('/health')
def health():
    return jsonify({'system_enabled': system_enabled, 'usb_connected': usb_connected,
                    'time': now_local().isoformat(), 'ts': now_ts(), 'clock_trusted': clock_trusted()})


# ===============================
# Loyalty (باشگاه مشتریان): تخفیف بعد از چند سفارش
# ===============================
# شناسایی مشتری = «شماره موبایل + رمز ۴ رقمی» (نه کوکی/حافظه‌ی گوشی):
#  • مشتری یک‌بار ثبت‌نام می‌کند و از هر گوشی دیگری هم با همان شماره و رمز وارد می‌شود.
#  • دستگاه آفلاین است (هات‌اسپات) و پیامک تأیید ممکن نیست؛ پس رمز شخصی جایگزین کد پیامکی است.
#  • فقط سفارش‌هایی که «تحویل شده» ثبت شوند در شمارش می‌آیند (تأیید توسط پرسنل)؛ سفارش الکی امتیاز نمی‌دهد.
#  • رمز با pbkdf2 هش می‌شود، ورود ناموفق هم بر اساس IP و هم بر اساس شماره محدود/قفل می‌شود.
#  • مدیر می‌تواند رمز فراموش‌شده را ریست کند.
_DIGIT_MAP = {ord(chr(0x06F0 + i)): str(i) for i in range(10)}
_DIGIT_MAP.update({ord(chr(0x0660 + i)): str(i) for i in range(10)})
_PHONE_RE = re.compile(r'^09\d{9}$')
_PIN_RE = re.compile(r'^\d{%d}$' % LOYALTY_PIN_LEN)


def norm_digits(s):
    """ارقام فارسی/عربی را به لاتین تبدیل می‌کند."""
    return str(s if s is not None else '').translate(_DIGIT_MAP)


def normalize_phone(raw):
    """شماره‌ی موبایل ایران را به شکل استاندارد 09xxxxxxxxx برمی‌گرداند؛ نامعتبر → None."""
    s = re.sub(r'[\s\-().]', '', norm_digits(raw))
    if s.startswith('+98'):
        s = '0' + s[3:]
    elif s.startswith('0098'):
        s = '0' + s[4:]
    elif s.startswith('98') and len(s) == 12:
        s = '0' + s[2:]
    elif len(s) == 10 and s.startswith('9'):
        s = '0' + s
    return s if _PHONE_RE.match(s) else None


def normalize_pin(raw):
    s = norm_digits(raw).strip()
    return s if _PIN_RE.match(s) else None


def mask_phone(p):
    p = str(p or '')
    return (p[:4] + '***' + p[-4:]) if len(p) == 11 else ''


_pin_fails = {}
_pin_fails_lock = threading.Lock()


def pin_lock_remaining(phone):
    """اگر شماره به‌خاطر تلاش‌های ناموفق قفل است، ثانیه‌ی باقی‌مانده؛ وگرنه ۰."""
    now = time.monotonic()
    with _pin_fails_lock:
        lst = [t for t in _pin_fails.get(phone, []) if now - t < LOYALTY_LOCK_SECONDS]
        if lst:
            _pin_fails[phone] = lst
        else:
            _pin_fails.pop(phone, None)
        if len(lst) >= LOYALTY_MAX_PIN_FAILS:
            return int(LOYALTY_LOCK_SECONDS - (now - lst[0])) + 1
        return 0


def pin_record_fail(phone):
    with _pin_fails_lock:
        _pin_fails.setdefault(phone, []).append(time.monotonic())


def pin_clear(phone):
    with _pin_fails_lock:
        _pin_fails.pop(phone, None)


def loyalty_cfg(cfg=None):
    """تنظیمات باشگاه با اعتبارسنجی (مقادیر خراب در فایل config هم باعث خطا نمی‌شوند)."""
    cfg = cfg or load_config()
    try:
        pct = float(cfg.get('loyalty_percent', 10))
    except Exception:
        pct = 10.0
    pct = min(100.0, max(0.0, pct))
    try:
        need = int(cfg.get('loyalty_orders', 3))
    except Exception:
        need = 3
    need = min(100, max(1, need))
    try:
        cap = max(0, int(cfg.get('loyalty_max_discount', 0) or 0))
    except Exception:
        cap = 0
    return {
        'enabled': bool(cfg.get('loyalty_enabled', False)),
        'percent': int(pct) if pct == int(pct) else round(pct, 2),
        'orders': need,
        'max_discount': cap,
        'one_per_day': bool(cfg.get('loyalty_one_per_day', True)),
    }


def loyalty_discount(subtotal, lc):
    """مبلغ تخفیف برای جمع اقلام (گرد به نزدیک‌ترین عدد، با رعایت سقف تخفیف)."""
    d = int(subtotal * float(lc['percent']) / 100.0 + 0.5)
    if lc['max_discount'] > 0:
        d = min(d, lc['max_discount'])
    return max(0, min(d, int(subtotal)))


def _settle(c, need):
    """پیشرفت رسیده به حد نصاب را به «جایزه» تبدیل می‌کند؛ True یعنی رکورد تغییر کرد."""
    changed = False
    try:
        prog = int(c.get('progress', 0) or 0)
    except Exception:
        prog = 0
    prog = max(0, prog)
    while prog >= need:
        prog -= need
        c['rewards'] = int(c.get('rewards', 0) or 0) + 1
        changed = True
    if c.get('progress') != prog:
        c['progress'] = prog
        changed = True
    return changed


def current_customer(customers=None):
    """مشتریِ واردشده در این نشست؛ (phone, record) یا (None, None). با ریست رمز، نشست‌های قبلی باطل می‌شوند."""
    phone = session.get('cust_phone')
    if not phone:
        return None, None
    if customers is None:
        customers = load_customers()
    c = customers.get(phone)
    try:
        ver_ok = c is not None and int(c.get('pin_v', 1)) == int(session.get('cust_v', 0) or 0)
    except Exception:
        ver_ok = False
    if not ver_ok:
        session.pop('cust_phone', None)
        session.pop('cust_v', None)
        return None, None
    return phone, c


def _login_session(phone, c):
    session.permanent = True
    session['cust_phone'] = phone
    session['cust_v'] = int(c.get('pin_v', 1))


def loyalty_customer_view(phone, c, lc):
    need = lc['orders']
    prog = max(0, min(int(c.get('progress', 0) or 0), need))
    return {
        'phone_masked': mask_phone(phone), 'name': c.get('name', ''),
        'progress': prog, 'need': need, 'remaining': max(0, need - prog),
        'rewards': int(c.get('rewards', 0) or 0),
        'visits': int(c.get('visits', 0) or 0),
        'rewards_used': int(c.get('rewards_used', 0) or 0),
    }


def public_order(o):
    """سفارش برای نمایش به مشتری‌ها؛ شماره‌ی موبایل هیچ‌وقت بیرون داده نمی‌شود."""
    d = dict(o)
    d.pop('customer_phone', None)
    d.pop('customer_name', None)
    return d


def staff_order_view(o):
    """سفارش برای پرسنل؛ شماره‌ی موبایل فقط به‌صورت پوشیده (0912***4567)."""
    d = dict(o)
    ph = d.pop('customer_phone', '')
    d['customer_masked'] = mask_phone(ph)
    return d


def loyalty_on_status_change(o, new_status):
    """
    اعمال اثر تغییر وضعیت سفارش روی باشگاه. باید داخل data_lock و قبل از ذخیره‌ی سفارش‌ها صدا زده شود.
      • تحویل‌شده: ۱ امتیاز (اگر سفارش خودش با جایزه ثبت نشده باشد) و آمار مشتری
      • لغوشده: اگر جایزه‌ی مشتری مصرف شده بود، برمی‌گردد
    """
    try:
        phone = o.get('customer_phone')
        if not phone:
            return
        customers = load_customers()
        c = customers.get(phone)
        if not c:
            return
        lc = loyalty_cfg()
        changed = False
        if new_status == 'cancelled':
            if o.get('loyalty_reward_used') and not o.get('loyalty_refunded'):
                c['rewards'] = int(c.get('rewards', 0) or 0) + 1
                o['loyalty_refunded'] = True
                changed = True
        elif new_status == 'delivered':
            c['visits'] = int(c.get('visits', 0) or 0) + 1
            c['total_spent'] = int(c.get('total_spent', 0) or 0) + int(o.get('total', 0) or 0)
            c['last_visit_ts'] = now_ts()
            if o.get('loyalty_reward_used'):
                c['rewards_used'] = int(c.get('rewards_used', 0) or 0) + 1
                c['total_discount'] = int(c.get('total_discount', 0) or 0) + int(o.get('discount', 0) or 0)
                o['loyalty_counted'] = False          # خودِ سفارشِ جایزه، امتیاز جدید نمی‌دهد
            elif lc['enabled']:
                today = now_local().date().isoformat()
                if lc['one_per_day'] and c.get('last_counted_day') == today:
                    o['loyalty_counted'] = False      # در یک روز فقط یک بار شمرده می‌شود
                else:
                    c['progress'] = int(c.get('progress', 0) or 0) + 1
                    c['last_counted_day'] = today
                    o['loyalty_counted'] = True
                    _settle(c, lc['orders'])
            else:
                o['loyalty_counted'] = False
            changed = True
        if changed:
            save_customers(customers)
    except Exception as e:
        print(f"[LOYALTY] hook: {e}")


def _loyalty_gate():
    """None اگر باشگاه در دسترس است؛ وگرنه پاسخ خطا."""
    if not system_enabled:
        return jsonify({'success': False, 'message': 'سیستم غیرفعال است'}), 503
    if not loyalty_cfg()['enabled']:
        return jsonify({'success': False, 'message': 'باشگاه مشتریان فعال نیست'}), 403
    return None


@app.route('/api/loyalty/status')
def api_loyalty_status():
    lc = loyalty_cfg()
    on = bool(lc['enabled'] and system_enabled)
    out = {'success': True, 'enabled': on, 'percent': lc['percent'], 'orders': lc['orders'],
           'max_discount': lc['max_discount'], 'one_per_day': lc['one_per_day'],
           'pin_len': LOYALTY_PIN_LEN, 'logged_in': False}
    if on and session.get('cust_phone'):
        with data_lock:
            customers = load_customers()
            phone, c = current_customer(customers)
            if c:
                if _settle(c, lc['orders']):
                    save_customers(customers)
                out['logged_in'] = True
                out['customer'] = loyalty_customer_view(phone, c, lc)
    return jsonify(out)


@app.route('/api/loyalty/register', methods=['POST'])
def api_loyalty_register():
    gate = _loyalty_gate()
    if gate:
        return gate
    try:
        if too_many_attempts('loyalty_reg', limit=6, window=3600):
            return jsonify({'success': False, 'message': 'تعداد ثبت‌نام از این دستگاه زیاد شده؛ بعداً دوباره امتحان کنید'}), 429
        data = request.get_json(silent=True) or {}
        phone = normalize_phone(data.get('phone'))
        pin = normalize_pin(data.get('pin'))
        name = re.sub(r'\s+', ' ', str(data.get('name') or '')).strip()[:40]
        if not phone:
            return jsonify({'success': False, 'message': 'شماره موبایل معتبر نیست (مثال: 09123456789)'}), 400
        if not pin:
            return jsonify({'success': False, 'message': 'رمز باید دقیقاً %d رقم باشد' % LOYALTY_PIN_LEN}), 400
        pin_hash = hash_password(pin)
        with data_lock:
            customers = load_customers()
            if phone in customers:
                return jsonify({'success': False, 'message': 'این شماره قبلاً ثبت‌نام شده؛ از تب «ورود» وارد شوید'}), 409
            if len(customers) >= LOYALTY_MAX_CUSTOMERS:
                return jsonify({'success': False, 'message': 'ظرفیت ثبت‌نام تکمیل است'}), 400
            c = {'phone': phone, 'name': name, 'pin_hash': pin_hash, 'pin_v': 1,
                 'progress': 0, 'rewards': 0, 'visits': 0, 'rewards_used': 0,
                 'total_spent': 0, 'total_discount': 0, 'last_counted_day': ''}
            stamp(c, 'created')
            customers[phone] = c
            if not save_customers(customers):
                return storage_error()
        record_failure('loyalty_reg')      # هر ثبت‌نام موفق هم در سقف ساعتی هر دستگاه شمرده می‌شود
        _login_session(phone, c)
        return jsonify({'success': True, 'message': 'ثبت‌نام انجام شد'})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/api/loyalty/login', methods=['POST'])
def api_loyalty_login():
    gate = _loyalty_gate()
    if gate:
        return gate
    try:
        if too_many_attempts('loyalty', limit=15, window=300):
            return jsonify({'success': False, 'message': 'تلاش بیش از حد؛ چند دقیقه بعد دوباره امتحان کنید'}), 429
        data = request.get_json(silent=True) or {}
        phone = normalize_phone(data.get('phone'))
        pin = normalize_pin(data.get('pin'))
        bad_msg = 'شماره یا رمز اشتباه است. اگر ثبت‌نام نکرده‌اید از تب «ثبت‌نام» استفاده کنید'
        if not phone or not pin:
            record_failure('loyalty')
            return jsonify({'success': False, 'message': bad_msg}), 401
        left = pin_lock_remaining(phone)
        if left:
            return jsonify({'success': False,
                            'message': 'به‌دلیل تلاش‌های ناموفق، ورود این شماره تا %d دقیقه‌ی دیگر قفل است' % ((left + 59) // 60)}), 429
        customers = load_customers()
        c = customers.get(phone)
        if not c or not verify_password(c.get('pin_hash'), pin):
            record_failure('loyalty')
            if c:
                pin_record_fail(phone)
            return jsonify({'success': False, 'message': bad_msg}), 401
        pin_clear(phone)
        clear_failures('loyalty')
        _login_session(phone, c)
        return jsonify({'success': True})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500


@app.route('/api/loyalty/logout', methods=['POST'])
def api_loyalty_logout():
    session.pop('cust_phone', None)
    session.pop('cust_v', None)
    return jsonify({'success': True})


# ---- Admin: loyalty management ----
def _customer_admin_view(c, lc):
    lv = c.get('last_visit_ts')
    cts = ev_ts(c, 'created')
    try:
        last_j = jdate(local_dt(lv).date()) if lv else ''
        created_j = jdate(local_dt(cts).date()) if cts else ''
    except Exception:
        last_j = created_j = ''
    return {
        'phone': c.get('phone', ''), 'name': c.get('name', ''),
        'visits': int(c.get('visits', 0) or 0),
        'progress': max(0, int(c.get('progress', 0) or 0)), 'need': lc['orders'],
        'rewards': int(c.get('rewards', 0) or 0), 'rewards_used': int(c.get('rewards_used', 0) or 0),
        'total_spent': int(c.get('total_spent', 0) or 0), 'total_discount': int(c.get('total_discount', 0) or 0),
        'last_visit_j': last_j, 'created_j': created_j,
    }


@app.route('/admin/api/customers')
@admin_required
def admin_customers_list():
    cfg = load_config()
    lc = loyalty_cfg(cfg)
    q = norm_digits(request.args.get('q', '')).strip().lower()[:40]
    customers = load_customers()
    rows = []
    for phone, c in customers.items():
        if not isinstance(c, dict):
            continue
        if q and q not in phone and q not in str(c.get('name', '')).lower():
            continue
        rows.append(_customer_admin_view(dict(c, phone=phone), lc))
    rows.sort(key=lambda r: (-r['rewards'], -r['visits'], r['phone']))
    all_c = [c for c in customers.values() if isinstance(c, dict)]
    return jsonify({
        'success': True, 'currency': cfg.get('currency', 'تومان'),
        'settings': {'enabled': lc['enabled'], 'percent': lc['percent'], 'orders': lc['orders'],
                     'max_discount': lc['max_discount'], 'one_per_day': lc['one_per_day']},
        'summary': {'customers': len(all_c),
                    'pending_rewards': sum(int(c.get('rewards', 0) or 0) for c in all_c),
                    'rewards_used': sum(int(c.get('rewards_used', 0) or 0) for c in all_c),
                    'total_discount': sum(int(c.get('total_discount', 0) or 0) for c in all_c)},
        'customers': rows[:500], 'truncated': len(rows) > 500, 'matched': len(rows),
    })


def _int_field(v, lo, hi):
    try:
        n = int(float(str(v).strip()))
    except Exception:
        return None
    return n if lo <= n <= hi else None


@app.route('/admin/api/customers/<phone>', methods=['PUT'])
@admin_required
def admin_customer_update(phone):
    phone = normalize_phone(phone)
    if not phone:
        return jsonify({'success': False, 'message': 'شماره نامعتبر'}), 400
    data = request.get_json(silent=True) or {}
    lc = loyalty_cfg()
    with data_lock:
        customers = load_customers()
        c = customers.get(phone)
        if not c:
            return jsonify({'success': False, 'message': 'مشتری یافت نشد'}), 404
        if 'name' in data:
            c['name'] = re.sub(r'\s+', ' ', str(data.get('name') or '')).strip()[:40]
        if 'progress' in data:
            v = _int_field(data['progress'], 0, 100000)
            if v is None:
                return jsonify({'success': False, 'message': 'تعداد سفارش‌های شمرده‌شده نامعتبر است'}), 400
            c['progress'] = v
        if 'rewards' in data:
            v = _int_field(data['rewards'], 0, 100000)
            if v is None:
                return jsonify({'success': False, 'message': 'تعداد تخفیف آماده نامعتبر است'}), 400
            c['rewards'] = v
        _settle(c, lc['orders'])
        if not save_customers(customers):
            return storage_error()
    return jsonify({'success': True})


@app.route('/admin/api/customers/<phone>/reset-pin', methods=['POST'])
@admin_required
def admin_customer_reset_pin(phone):
    phone = normalize_phone(phone)
    if not phone:
        return jsonify({'success': False, 'message': 'شماره نامعتبر'}), 400
    data = request.get_json(silent=True) or {}
    pin = normalize_pin(data.get('pin'))
    if not pin:
        return jsonify({'success': False, 'message': 'رمز جدید باید دقیقاً %d رقم باشد' % LOYALTY_PIN_LEN}), 400
    pin_hash = hash_password(pin)
    with data_lock:
        customers = load_customers()
        c = customers.get(phone)
        if not c:
            return jsonify({'success': False, 'message': 'مشتری یافت نشد'}), 404
        c['pin_hash'] = pin_hash
        c['pin_v'] = int(c.get('pin_v', 1) or 1) + 1      # نشست‌های قبلی این مشتری باطل می‌شوند
        if not save_customers(customers):
            return storage_error()
    pin_clear(phone)
    return jsonify({'success': True})


@app.route('/admin/api/customers/<phone>', methods=['DELETE'])
@admin_required
def admin_customer_delete(phone):
    phone = normalize_phone(phone)
    if not phone:
        return jsonify({'success': False, 'message': 'شماره نامعتبر'}), 400
    with data_lock:
        customers = load_customers()
        if phone not in customers:
            return jsonify({'success': False, 'message': 'مشتری یافت نشد'}), 404
        customers.pop(phone, None)
        if not save_customers(customers):
            return storage_error()
    pin_clear(phone)
    return jsonify({'success': True})


# ===============================
# Moments (لحظه‌های مشتریان): تایم‌لاین عکس، لایک و مدیریت
# ===============================
_VID_RE = re.compile(r'^[A-Za-z0-9_-]{8,64}$')


def moments_enabled():
    return bool(load_config().get('moments_enabled', False))


def _vid_hash(vid):
    """شناسه‌ی ناشناس بازدیدکننده (ساخته‌شده در مرورگر) → هش کوتاه؛ برای جلوگیری از لایک تکراری."""
    vid = str(vid or '')
    if not _VID_RE.match(vid):
        return None
    return hashlib.sha256(('moment:' + vid).encode()).hexdigest()[:16]


def _moment_ts(rec):
    return ev_ts(rec, 'created') or 0.0


def _sorted_moments(recs):
    recs = [r for r in recs if isinstance(r, dict) and r.get('id') and safe_name(str(r.get('file', '')))]
    recs.sort(key=_moment_ts, reverse=True)
    return recs


def moment_public(rec, vh=None, now=None):
    likes = rec.get('likes') if isinstance(rec.get('likes'), list) else []
    return {
        'id': rec['id'],
        'url': '/media/moments/' + rec['file'],
        'caption': rec.get('caption', ''),
        'age': age_seconds(rec, 'created', now),
        'ts': _moment_ts(rec),
        'likes': len(likes),
        'liked': bool(vh and vh in likes),
        'w': int(rec.get('w') or 0),
        'h': int(rec.get('h') or 0),
    }


def _remove_moment_file(fn):
    try:
        if safe_name(str(fn or '')):
            p = os.path.join(moments_folder(), fn)
            if os.path.isfile(p):
                os.remove(p)
    except Exception as e:
        print(f"[MOMENT] remove file: {e}")


@app.route('/api/moments')
def api_moments():
    off = {'success': True, 'enabled': False, 'moments': [], 'has_more': False, 'next': None}
    if not system_enabled or not moments_enabled():
        return jsonify(off)
    try:
        vh = _vid_hash(request.headers.get('X-Visitor', ''))
        try:
            before = float(request.args.get('before')) if request.args.get('before') else None
        except Exception:
            before = None
        try:
            limit = max(1, min(30, int(request.args.get('limit', MOMENTS_PAGE_SIZE))))
        except Exception:
            limit = MOMENTS_PAGE_SIZE
        recs = _sorted_moments(load_moments())
        if before is not None:
            recs = [r for r in recs if _moment_ts(r) < before]
        page = recs[:limit]
        now = now_ts()
        folder = moments_folder()
        out = [moment_public(r, vh, now) for r in page if os.path.isfile(os.path.join(folder, r['file']))]
        return jsonify({'success': True, 'enabled': True, 'moments': out,
                        'has_more': len(recs) > limit,
                        'next': _moment_ts(page[-1]) if page else None})
    except Exception as e:
        print(f"[MOMENTS] list: {e}")
        return jsonify({'success': False, 'message': 'خطا در بارگذاری'}), 500


@app.route('/api/moments', methods=['POST'])
def api_moments_upload():
    if not system_enabled:
        return jsonify({'success': False, 'message': 'سیستم غیرفعال'}), 503
    if not moments_enabled():
        return jsonify({'success': False, 'message': 'این بخش فعال نیست'}), 403
    if not usb_connected:
        return storage_error()
    try:
        if too_many_attempts('moment_up', limit=6, window=600):
            return jsonify({'success': False, 'message': 'تعداد ارسال‌ها زیاد بود؛ کمی بعد دوباره تلاش کنید'}), 429
        f = request.files.get('image')
        fname = (f.filename or '') if f else ''
        ext = fname.rsplit('.', 1)[1].lower() if '.' in fname else ''
        if not f or ext not in ALLOWED_MOMENT_EXTENSIONS:
            return jsonify({'success': False, 'message': 'فایل تصویر معتبر نیست'}), 400
        table_id = str(request.form.get('table_id', '')).strip()[:80]
        table = next((t for t in load_tables() if t['id'] == table_id), None)
        if not table:
            return jsonify({'success': False, 'message': 'میز نامعتبر است؛ QR میز را دوباره اسکن کنید'}), 400
        disk = get_disk_info()
        if disk and disk['free_mb'] < MOMENT_MIN_FREE_MB:
            return jsonify({'success': False, 'message': 'فضای ذخیره‌سازی دستگاه کم است'}), 507
        caption = re.sub(r'\s+', ' ', str(request.form.get('caption', '') or '')).strip()[:120]
        vh = _vid_hash(request.form.get('vid', ''))
        try:
            w = max(0, min(10000, int(request.form.get('w', 0))))
            h = max(0, min(10000, int(request.form.get('h', 0))))
        except Exception:
            w = h = 0
        record_failure('moment_up')   # هر تلاش ارسال در محدودیت نرخ حساب می‌شود
        fn = save_image(f, moments_folder(), max_bytes=MAX_MOMENT_BYTES, exts=ALLOWED_MOMENT_EXTENSIONS)
        if not fn:
            return jsonify({'success': False, 'message': 'تصویر معتبر نیست یا حجمش زیاد است'}), 400
        rec = {'id': 'mo_' + uuid.uuid4().hex[:12], 'file': fn, 'caption': caption,
               'table_id': table['id'], 'table_name': table.get('name', ''),
               'likes': [], 'w': w, 'h': h}
        stamp(rec, 'created')
        removed = []
        with data_lock:
            ms = load_moments()
            if not isinstance(ms, list):
                ms = []
            ms.append(rec)
            if len(ms) > MAX_MOMENTS:
                ms.sort(key=_moment_ts)
                cut = len(ms) - MAX_MOMENTS
                removed, ms = ms[:cut], ms[cut:]
            if not save_moments(ms):
                _remove_moment_file(fn)
                return jsonify({'success': False, 'message': 'ذخیره‌سازی ناموفق بود'}), 500
        for r in removed:
            _remove_moment_file(r.get('file'))
        return jsonify({'success': True, 'moment': moment_public(rec, vh, now_ts())})
    except Exception as e:
        print(f"[MOMENTS] upload: {e}")
        return jsonify({'success': False, 'message': 'خطا در ثبت عکس'}), 500


@app.route('/api/moments/<moment_id>/like', methods=['POST'])
def api_moment_like(moment_id):
    if not system_enabled or not moments_enabled():
        return jsonify({'success': False, 'message': 'این بخش فعال نیست'}), 403
    if not safe_name(moment_id):
        return jsonify({'success': False, 'message': 'شناسه نامعتبر'}), 400
    data = request.get_json(silent=True) or {}
    vh = _vid_hash(data.get('vid'))
    if not vh:
        return jsonify({'success': False, 'message': 'شناسه‌ی بازدیدکننده نامعتبر است'}), 400
    if too_many_attempts('moment_like', limit=60, window=60):
        return jsonify({'success': False, 'message': 'درخواست‌ها زیاد است؛ کمی صبر کنید'}), 429
    record_failure('moment_like')
    try:
        with data_lock:
            ms = load_moments()
            rec = next((m for m in ms if isinstance(m, dict) and m.get('id') == moment_id), None)
            if not rec:
                return jsonify({'success': False, 'message': 'عکس یافت نشد'}), 404
            likes = rec.get('likes')
            if not isinstance(likes, list):
                likes = rec['likes'] = []
            want = parse_bool(data['like'], True) if 'like' in data else (vh not in likes)
            if want and vh not in likes:
                likes.append(vh)
            elif not want and vh in likes:
                likes.remove(vh)
            if not save_moments(ms):
                return storage_error()
            return jsonify({'success': True, 'liked': vh in likes, 'likes': len(likes)})
    except Exception as e:
        print(f"[MOMENTS] like: {e}")
        return jsonify({'success': False, 'message': 'خطا'}), 500


@app.route('/media/moments/<filename>')
def serve_moment_image(filename):
    if not safe_name(filename):
        return "not found", 404
    if not moments_enabled() and not session.get('admin_logged_in'):
        return "not found", 404
    folder = moments_folder()
    if not os.path.isfile(os.path.join(folder, filename)):
        return "not found", 404
    return send_from_directory(folder, filename, max_age=604800)


@app.route('/admin/api/moments')
@admin_required
def admin_moments_list():
    now = now_ts()
    out = []
    for r in _sorted_moments(load_moments()):
        d = moment_public(r, None, now)
        d['table_name'] = r.get('table_name', '')
        d['created'] = fmt_jdt(ev_ts(r, 'created'))
        out.append(d)
    return jsonify({'success': True, 'enabled': moments_enabled(), 'moments': out, 'max': MAX_MOMENTS})


@app.route('/admin/api/moments/<moment_id>', methods=['DELETE'])
@admin_required
def admin_moment_delete(moment_id):
    """حذف کامل: هم رکورد (و لایک‌ها) و هم فایل عکس از فلش پاک می‌شود."""
    if not safe_name(moment_id):
        return jsonify({'success': False, 'message': 'شناسه نامعتبر'}), 400
    if not usb_connected:
        return storage_error()
    try:
        with data_lock:
            ms = load_moments()
            rec = next((m for m in ms if isinstance(m, dict) and m.get('id') == moment_id), None)
            if not rec:
                return jsonify({'success': False, 'message': 'عکس یافت نشد'}), 404
            if not save_moments([m for m in ms if m is not rec]):
                return storage_error()
        _remove_moment_file(rec.get('file'))
        return jsonify({'success': True})
    except Exception as e:
        print(f"[MOMENTS] delete: {e}")
        return jsonify({'success': False, 'message': 'خطا در حذف'}), 500


# ===============================
# Update from GitHub
# ===============================
@app.route('/check_update', methods=['POST'])
@admin_required
def check_update():
    try:
        data = request.get_json(silent=True) or {}
        ssid = str(data.get('ssid', '')).strip()
        psk = str(data.get('psk', '')).strip()
        if not ssid:
            return jsonify({'success': False, 'message': 'نام وای‌فای الزامی است'}), 400

        def restore_hotspot():
            cfg = load_config()
            apply_hotspot_settings(cfg.get('wifi_ssid', 'CafeDevice'),
                                   cfg.get('wifi_password', '12345678'))

        bring_down_hotspot()
        wifi_ok, wifi_out = connect_to_wifi(ssid, psk)
        if not wifi_ok:
            restore_hotspot()
            return jsonify({'success': False, 'message': f'اتصال WiFi ناموفق: {wifi_out}'}), 500

        def _no_update(msg):
            try:
                for _ in range(4):
                    GPIO.output(LED_PIN, GPIO.HIGH); time.sleep(0.3)
                    GPIO.output(LED_PIN, GPIO.LOW); time.sleep(0.3)
            except Exception:
                pass
            restore_hotspot()
            return jsonify({'success': False, 'message': msg, 'no_update': True})

        try:
            with urllib.request.urlopen(UPDATE_URL, timeout=30) as resp:
                if resp.status != 200:
                    return _no_update(f'خطا در دانلود: {resp.status}')
                content = resp.read()
                if not content or len(content) < 100:
                    return _no_update('محتوای دانلودشده ناقص است')
        except Exception as e:
            return _no_update(f'خطا در دانلود: {e}')

        # قبل از جایگزینی، مطمئن می‌شویم فایل جدید از نظر syntax سالم است
        try:
            compile(content.decode('utf-8'), 'update_candidate.py', 'exec')
        except Exception as e:
            return _no_update(f'فایل بروزرسانی نامعتبر است: {e}')

        try:
            current_script = os.path.abspath(__file__)
            shutil.copy2(current_script, current_script + '.backup')
            tmp = current_script + '.new'
            with open(tmp, 'wb') as f:
                f.write(content)
            os.chmod(tmp, 0o755)
            os.replace(tmp, current_script)
        except Exception as e:
            return jsonify({'success': False, 'message': f'خطا در نوشتن فایل: {e}'}), 500

        def restart():
            time.sleep(2)
            try:
                subprocess.call(['sudo', 'reboot'])
            except Exception:
                pass
        threading.Thread(target=restart, daemon=True).start()
        return jsonify({'success': True, 'message': 'بروزرسانی اعمال شد. دستگاه در حال ری‌استارت است…'})
    except Exception as e:
        return jsonify({'success': False, 'message': str(e)}), 500



# ===============================
# Financial report: Jalali dates
# ===============================
import zipfile
from xml.sax.saxutils import escape as _xml_escape

JALALI_MONTHS = ['فروردین', 'اردیبهشت', 'خرداد', 'تیر', 'مرداد', 'شهریور',
                 'مهر', 'آبان', 'آذر', 'دی', 'بهمن', 'اسفند']
STATUS_LABELS_FA = {'new': 'جدید', 'preparing': 'در حال آماده‌سازی', 'ready': 'آماده',
                    'delivered': 'تحویل شده', 'cancelled': 'لغو شده'}
OPEN_STATUSES = ('new', 'preparing', 'ready')
VALID_STATUSES = ('new', 'preparing', 'ready', 'delivered')


def g2j(gy, gm, gd):
    g_d_m = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]
    if gy > 1600:
        jy = 979
        gy -= 1600
    else:
        jy = 0
        gy -= 621
    gy2 = gy + 1 if gm > 2 else gy
    days = (365 * gy + (gy2 + 3) // 4 - (gy2 + 99) // 100 + (gy2 + 399) // 400
            - 80 + gd + g_d_m[gm - 1])
    jy += 33 * (days // 12053)
    days %= 12053
    jy += 4 * (days // 1461)
    days %= 1461
    if days > 365:
        jy += (days - 1) // 365
        days = (days - 1) % 365
    if days < 186:
        jm = 1 + days // 31
        jd = 1 + days % 31
    else:
        jm = 7 + (days - 186) // 30
        jd = 1 + (days - 186) % 30
    return jy, jm, jd


def j2g(jy, jm, jd):
    if jy > 979:
        gy = 1600
        jy -= 979
    else:
        gy = 621
    days = (365 * jy + (jy // 33) * 8 + ((jy % 33) + 3) // 4 + 78 + jd
            + ((jm - 1) * 31 if jm < 7 else ((jm - 7) * 30 + 186)))
    gy += 400 * (days // 146097)
    days %= 146097
    if days > 36524:
        days -= 1
        gy += 100 * (days // 36524)
        days %= 36524
        if days >= 365:
            days += 1
    gy += 4 * (days // 1461)
    days %= 1461
    if days > 365:
        gy += (days - 1) // 365
        days = (days - 1) % 365
    gd = days + 1
    leap = (gy % 4 == 0 and gy % 100 != 0) or gy % 400 == 0
    sal_a = [0, 31, 29 if leap else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    gm = 0
    while gm < 13 and gd > sal_a[gm]:
        gd -= sal_a[gm]
        gm += 1
    return date(gy, gm, gd)


def jdate(d):
    """'1405/07/25'"""
    jy, jm, jd = g2j(d.year, d.month, d.day)
    return '%04d/%02d/%02d' % (jy, jm, jd)


def jdate_long(d):
    jy, jm, jd = g2j(d.year, d.month, d.day)
    return '%d %s %d' % (jd, JALALI_MONTHS[jm - 1], jy)


# ===============================
# Financial report: engine
# ===============================
def _parse_iso(s):
    try:
        return datetime.fromisoformat(str(s))
    except Exception:
        return None


def _parse_date(s, default):
    try:
        return datetime.strptime(str(s)[:10], '%Y-%m-%d').date()
    except Exception:
        return default


def _r(x):
    return int(x + 0.5)


def _alloc(total, weights):
    """تقسیم عدد صحیح total بین weights (روش بزرگ‌ترین باقی‌مانده)؛ مجموع دقیقاً برابر total می‌شود."""
    n = len(weights)
    s = sum(weights)
    if n == 0:
        return []
    if total <= 0 or s <= 0:
        return [0] * n
    raw = [total * w / s for w in weights]
    base = [int(x) for x in raw]
    rem = total - sum(base)
    order = sorted(range(n), key=lambda i: raw[i] - base[i], reverse=True)
    for i in order[:rem]:
        base[i] += 1
    return base


def parse_report_params(args, cfg):
    today = now_local().date()
    to_d = _parse_date(args.get('to'), today)
    from_d = _parse_date(args.get('from'), to_d - timedelta(days=29))
    if from_d > to_d:
        from_d, to_d = to_d, from_d
    if (to_d - from_d).days > 1830:
        from_d = to_d - timedelta(days=1830)

    def pct(name, default):
        try:
            v = float(args.get(name))
            return max(0.0, min(100.0, v))
        except Exception:
            return float(default or 0)

    def sv(name):
        return str(args.get(name, '') or '').strip()[:80]

    return {
        'from': from_d, 'to': to_d,
        'status_mode': 'valid' if args.get('status') == 'valid' else 'delivered',
        'tax_mode': 'custom' if args.get('tax_mode') == 'custom' else 'recorded',
        'tax_percent': pct('tax_percent', cfg.get('tax_percent', 0)),
        'service_percent': pct('service_percent', cfg.get('service_percent', 0)),
        'group': args.get('group') if args.get('group') in ('auto', 'day', 'week', 'month') else 'auto',
        'item': sv('item'), 'category': sv('category'), 'staff': sv('staff'), 'table': sv('table'),
    }


def _calc_order(o, P, menu_by_id, staff_by_id):
    """جزئیات مالی یک سفارش با اعمال فیلترها؛ None اگر هیچ ردیفی مطابق فیلتر نباشد."""
    all_items = o.get('items') or []
    full_sub = 0
    for it in all_items:
        try:
            full_sub += int(it.get('price', 0)) * int(it.get('qty', 0))
        except Exception:
            pass
    lines = []
    for it in all_items:
        mid = it.get('menu_item_id')
        m = menu_by_id.get(mid)
        cat = (m.get('category') if m else None) or 'نامشخص'
        if P['item'] and mid != P['item']:
            continue
        if P['category'] and cat != P['category']:
            continue
        try:
            qty = int(it.get('qty', 0))
            price = int(it.get('price', 0))
        except Exception:
            continue
        if qty <= 0:
            continue
        lines.append({'mid': mid or it.get('name', '?'), 'name': (m.get('name') if m else None) or it.get('name', '?'),
                      'category': cat, 'qty': qty, 'price': price, 'total': qty * price})
    if not lines:
        return None
    owner_id = o.get('accepted_by_id') or o.get('cancelled_by_id') or ''
    if P['staff']:
        if P['staff'] == 'none':
            if owner_id:
                return None
        elif owner_id != P['staff']:
            return None
    if P['table'] and o.get('table_id') != P['table']:
        return None

    # تخفیف باشگاه: به نسبت روی ردیف‌های واردشده در فیلتر پخش می‌شود؛ «فروش خالص» = بعد از کسر تخفیف
    list_net = sum(l['total'] for l in lines)
    try:
        disc_total = max(0, int(o.get('discount') or 0))
    except Exception:
        disc_total = 0
    disc_total = min(disc_total, full_sub)
    disc_part = _r(disc_total * list_net / full_sub) if (disc_total > 0 and full_sub > 0) else 0
    disc_a = _alloc(disc_part, [l['total'] for l in lines])
    for i, l in enumerate(lines):
        l['disc'] = disc_a[i]
        l['net'] = l['total'] - l['disc']
    net = list_net - disc_part
    base_full = full_sub - disc_total
    if P['tax_mode'] == 'custom':
        tr, sr = P['tax_percent'] / 100.0, P['service_percent'] / 100.0
    else:
        tr = (float(o.get('tax') or 0) / base_full) if base_full > 0 else 0.0
        sr = (float(o.get('service') or 0) / base_full) if base_full > 0 else 0.0
    tax, service = _r(net * tr), _r(net * sr)
    tax_a = _alloc(tax, [l['net'] for l in lines])
    svc_a = _alloc(service, [l['net'] for l in lines])
    for i, l in enumerate(lines):
        l['tax'], l['service'] = tax_a[i], svc_a[i]
        l['gross'] = l['net'] + l['tax'] + l['service']

    sname = ''
    if owner_id and owner_id in staff_by_id:
        sname = staff_by_id[owner_id].get('name') or staff_by_id[owner_id].get('username', '')
    sname = sname or o.get('accepted_by') or o.get('cancelled_by') or ''
    return {
        'id': o.get('id', ''), 'status': o.get('status', ''), 'table_id': o.get('table_id', ''),
        'table_name': o.get('table_name') or o.get('table_id', ''), 'note': o.get('note', '') or '',
        'owner_id': owner_id, 'owner_name': sname or 'بدون گارسون', 'lines': lines,
        'net': net, 'discount': disc_part, 'tax': tax, 'service': service, 'gross': net + tax + service,
        'qty': sum(l['qty'] for l in lines), 'raw': o,
    }


def _collect(P, start, end, orders, menu_by_id, staff_by_id):
    out = []
    for o in orders:
        dt = ev_local(o, 'created')
        if not dt or dt < start or dt > end:
            continue
        st = o.get('status')
        if st not in STATUS_LABELS_FA:
            continue
        c = _calc_order(o, P, menu_by_id, staff_by_id)
        if not c:
            continue
        c['dt'] = dt
        if st == 'cancelled':
            c['counted'] = False
        elif P['status_mode'] == 'delivered':
            c['counted'] = (st == 'delivered')
        else:
            c['counted'] = st in VALID_STATUSES
        out.append(c)
    return out


def _bucket_key(d, group):
    if group == 'day':
        return d
    if group == 'week':
        return d - timedelta(days=(d.weekday() - 5) % 7)  # شروع هفته: شنبه
    jy, jm, _ = g2j(d.year, d.month, d.day)
    return (jy, jm)


def _bucket_meta(key, group):
    if group == 'day':
        return jdate(key)[5:], jdate_long(key), key
    if group == 'week':
        return jdate(key)[5:], 'هفته‌ی شروع‌شده از ' + jdate_long(key), key
    jy, jm = key
    return JALALI_MONTHS[jm - 1], '%s %d' % (JALALI_MONTHS[jm - 1], jy), j2g(jy, jm, 1)


def _bucket_range(from_d, to_d, group):
    keys, seen = [], set()
    d = from_d
    while d <= to_d:
        k = _bucket_key(d, group)
        if k not in seen:
            seen.add(k)
            keys.append(k)
        d += timedelta(days=1)
    return keys


def _avg(lst):
    return (sum(lst) / len(lst)) if lst else None


def report_presets(orders):
    today = now_local().date()
    jy, jm, _ = g2j(today.year, today.month, today.day)
    ms = j2g(jy, jm, 1)
    ly, lm = (jy, jm - 1) if jm > 1 else (jy - 1, 12)
    lm_start = j2g(ly, lm, 1)
    earliest = today
    for o in orders:
        dt = ev_local(o, 'created')
        if dt and dt.date() < earliest:
            earliest = dt.date()
    iso = lambda d: d.isoformat()
    return [
        {'key': 'today', 'label': 'امروز', 'from': iso(today), 'to': iso(today)},
        {'key': 'yesterday', 'label': 'دیروز', 'from': iso(today - timedelta(days=1)), 'to': iso(today - timedelta(days=1))},
        {'key': 'last7', 'label': '۷ روز اخیر', 'from': iso(today - timedelta(days=6)), 'to': iso(today)},
        {'key': 'last30', 'label': '۳۰ روز اخیر', 'from': iso(today - timedelta(days=29)), 'to': iso(today)},
        {'key': 'this_month', 'label': 'این ماه', 'from': iso(ms), 'to': iso(today)},
        {'key': 'last_month', 'label': 'ماه قبل', 'from': iso(lm_start), 'to': iso(ms - timedelta(days=1))},
        {'key': 'this_year', 'label': 'امسال', 'from': iso(j2g(jy, 1, 1)), 'to': iso(today)},
        {'key': 'all', 'label': 'همه‌ی زمان‌ها', 'from': iso(earliest), 'to': iso(today)},
    ]


def build_report(P):
    cfg = load_config()
    orders = load_orders()
    menu = load_menu()
    staff_list = load_staff()
    tables = load_tables()
    menu_by_id = {m['id']: m for m in menu}
    staff_by_id = {s['id']: s for s in staff_list}

    start = datetime.combine(P['from'], datetime.min.time())
    end = datetime.combine(P['to'], datetime.max.time())
    days = (P['to'] - P['from']).days + 1

    allc = _collect(P, start, end, orders, menu_by_id, staff_by_id)
    sales = [c for c in allc if c['counted']]
    cancelled = [c for c in allc if c['status'] == 'cancelled']
    open_orders = [c for c in allc if c['status'] in OPEN_STATUSES]

    def tot(lst, k):
        return sum(c[k] for c in lst)

    net, tax, service, gross = tot(sales, 'net'), tot(sales, 'tax'), tot(sales, 'service'), tot(sales, 'gross')
    qty = tot(sales, 'qty')
    discount = tot(sales, 'discount')

    # ---- دوره‌ی قبل برای مقایسه ----
    pstart = start - timedelta(days=days)
    pend = start - timedelta(microseconds=1)
    prev_sales = [c for c in _collect(P, pstart, pend, orders, menu_by_id, staff_by_id) if c['counted']]
    prev_gross, prev_orders = tot(prev_sales, 'gross'), len(prev_sales)

    def change(cur, prev):
        return round((cur - prev) / prev * 100, 1) if prev > 0 else None

    # ---- روند ----
    group = P['group']
    if group == 'auto':
        group = 'day' if days <= 62 else ('week' if days <= 210 else 'month')
    if group == 'day' and days > 400:
        group = 'week'
    keys = _bucket_range(P['from'], P['to'], group)
    tb = {k: {'orders': 0, 'net': 0, 'tax': 0, 'service': 0, 'gross': 0, 'qty': 0} for k in keys}
    for c in sales:
        b = tb.get(_bucket_key(c['dt'].date(), group))
        if b is None:
            continue
        b['orders'] += 1
        for f in ('net', 'tax', 'service', 'gross', 'qty'):
            b[f] += c[f]
    trend = []
    for k in keys:
        label, full, fd = _bucket_meta(k, group)
        trend.append(dict(tb[k], key=str(k), label=label, full=full, from_date=fd.isoformat()))

    # ---- آیتم‌ها / دسته‌ها ----
    items, cats = {}, {}
    for c in sales:
        seen = set()
        for l in c['lines']:
            it = items.setdefault(l['mid'], {'id': l['mid'], 'name': l['name'], 'category': l['category'],
                                             'qty': 0, 'orders': 0, 'net': 0, 'tax': 0, 'service': 0, 'gross': 0})
            it['qty'] += l['qty']
            it['net'] += l['net']
            it['tax'] += l['tax']
            it['service'] += l['service']
            it['gross'] += l['gross']
            if l['mid'] not in seen:
                it['orders'] += 1
                seen.add(l['mid'])
            ct = cats.setdefault(l['category'], {'name': l['category'], 'qty': 0, 'net': 0, 'tax': 0, 'service': 0, 'gross': 0})
            ct['qty'] += l['qty']
            ct['net'] += l['net']
            ct['tax'] += l['tax']
            ct['service'] += l['service']
            ct['gross'] += l['gross']
    items_list = sorted(items.values(), key=lambda x: (-x['gross'], x['name']))
    for it in items_list:
        it['avg_price'] = _r(it['net'] / it['qty']) if it['qty'] else 0
        it['share'] = (it['net'] / net) if net else 0
    cats_list = sorted(cats.values(), key=lambda x: (-x['gross'], x['name']))
    for ct in cats_list:
        ct['share'] = (ct['net'] / net) if net else 0

    # ---- پرسنل ----
    st = {}

    def st_row(sid, name, role):
        return st.setdefault(sid or 'none', {
            'id': sid or 'none', 'name': name, 'role': role, 'orders': 0, 'delivered': 0, 'cancelled': 0,
            'qty': 0, 'net': 0, 'tax': 0, 'service': 0, 'gross': 0, '_acc': [], '_tot': []})
    for s in staff_list:
        st_row(s['id'], s.get('name') or s.get('username', ''), s.get('role', ''))
    for c in sales:
        r = st_row(c['owner_id'], c['owner_name'], '')
        r['orders'] += 1
        r['qty'] += c['qty']
        for f in ('net', 'tax', 'service', 'gross'):
            r[f] += c[f]
        raw = c['raw']
        cts, ats = ev_ts(raw, 'created'), ev_ts(raw, 'accepted')
        if cts is not None and ats is not None and ats >= cts:
            r['_acc'].append((ats - cts) / 60.0)
        if c['status'] == 'delivered':
            r['delivered'] += 1
            dts = ev_ts(raw, 'delivered') or ev_ts(raw, 'updated')
            if cts is not None and dts is not None and dts >= cts:
                r['_tot'].append((dts - cts) / 60.0)
    for c in cancelled:
        st_row(c['owner_id'], c['owner_name'], '')['cancelled'] += 1
    staff_rows = []
    for r in st.values():
        r['avg_order'] = _r(r['gross'] / r['orders']) if r['orders'] else 0
        r['avg_accept_min'] = _avg(r.pop('_acc'))
        r['avg_total_min'] = _avg(r.pop('_tot'))
        r['share'] = (r['net'] / net) if net else 0
        staff_rows.append(r)
    staff_rows.sort(key=lambda x: (-x['gross'], x['name']))

    # ---- میزها / ساعات ----
    tbl = {}
    for t in tables:
        tbl[t['id']] = {'id': t['id'], 'name': t['name'], 'orders': 0, 'net': 0, 'tax': 0, 'service': 0, 'gross': 0}
    for c in sales:
        r = tbl.setdefault(c['table_id'], {'id': c['table_id'], 'name': c['table_name'], 'orders': 0,
                                           'net': 0, 'tax': 0, 'service': 0, 'gross': 0})
        r['orders'] += 1
        for f in ('net', 'tax', 'service', 'gross'):
            r[f] += c[f]
    tables_rows = sorted(tbl.values(), key=lambda x: (-x['gross'], x['name']))
    for r in tables_rows:
        r['avg_order'] = _r(r['gross'] / r['orders']) if r['orders'] else 0

    hours = [{'hour': h, 'orders': 0, 'gross': 0} for h in range(24)]
    for c in sales:
        hours[c['dt'].hour]['orders'] += 1
        hours[c['dt'].hour]['gross'] += c['gross']

    # ---- بهترین‌ها ----
    daily = {}
    for c in sales:
        daily[c['dt'].date()] = daily.get(c['dt'].date(), 0) + c['gross']
    best_day = None
    if daily:
        bd = max(daily.items(), key=lambda kv: kv[1])
        best_day = {'label': jdate_long(bd[0]), 'gross': bd[1]}
    peak = max(hours, key=lambda h: h['gross']) if gross else None

    # ---- لیست سفارش‌ها و ردیف‌ها ----
    allc.sort(key=lambda c: c['dt'], reverse=True)
    order_rows, line_rows = [], []
    for c in allc:
        d = c['dt'].date()
        order_rows.append({
            'id': c['id'], 'date_j': jdate(d), 'date_g': d.isoformat(), 'time': c['dt'].strftime('%H:%M'),
            'table': c['table_name'], 'status': c['status'], 'status_label': STATUS_LABELS_FA.get(c['status'], c['status']),
            'staff': c['owner_name'], 'items': '، '.join('%s × %d' % (l['name'], l['qty']) for l in c['lines']),
            'net': c['net'], 'discount': c['discount'], 'tax': c['tax'], 'service': c['service'], 'gross': c['gross'],
            'note': c['note'], 'counted': c['counted']})
        for l in c['lines']:
            line_rows.append({
                'order_id': c['id'], 'date_j': jdate(d), 'date_g': d.isoformat(), 'name': l['name'],
                'category': l['category'], 'qty': l['qty'], 'price': l['price'], 'total': l['total'], 'discount': l['disc'],
                'tax': l['tax'], 'service': l['service'], 'gross': l['gross'], 'staff': c['owner_name'],
                'status_label': STATUS_LABELS_FA.get(c['status'], c['status']), 'counted': c['counted']})

    # ---- گزینه‌ها برای فیلترها ----
    cat_names = sorted(set([m.get('category') or 'نامشخص' for m in menu] + list(load_categories())))
    options = {
        'categories': cat_names,
        'items': sorted([{'id': m['id'], 'name': m['name']} for m in menu], key=lambda x: x['name']),
        'staff': [{'id': s['id'], 'name': s.get('name') or s.get('username', '')} for s in staff_list],
        'tables': [{'id': t['id'], 'name': t['name']} for t in tables],
        'presets': report_presets(orders),
        'config': {'tax_percent': float(cfg.get('tax_percent', 0) or 0),
                   'service_percent': float(cfg.get('service_percent', 0) or 0),
                   'enable_tax': bool(cfg.get('enable_tax')), 'enable_service': bool(cfg.get('enable_service'))},
    }

    def name_of(lst, key, val):
        return next((x['name'] for x in lst if x[key] == val), val)

    now = now_local()
    return {
        'success': True,
        'currency': cfg.get('currency', 'تومان'),
        'site_title': cfg.get('site_title', ''),
        'generated_at': now.isoformat(timespec='seconds'),
        'generated_j': jdate(now.date()) + ' ' + now.strftime('%H:%M'),
        'params': {
            'from': P['from'].isoformat(), 'to': P['to'].isoformat(),
            'from_j': jdate(P['from']), 'to_j': jdate(P['to']), 'days': days,
            'status': P['status_mode'], 'tax_mode': P['tax_mode'],
            'tax_percent': P['tax_percent'], 'service_percent': P['service_percent'],
            'group': group, 'item': P['item'], 'category': P['category'], 'staff': P['staff'], 'table': P['table'],
            'item_name': name_of(options['items'], 'id', P['item']) if P['item'] else '',
            'staff_name': ('بدون گارسون' if P['staff'] == 'none' else name_of(options['staff'], 'id', P['staff'])) if P['staff'] else '',
            'table_name': name_of(options['tables'], 'id', P['table']) if P['table'] else '',
        },
        'summary': {
            'orders': len(sales), 'qty': qty, 'net': net, 'discount': discount, 'tax': tax, 'service': service, 'gross': gross,
            'avg_order': _r(gross / len(sales)) if sales else 0,
            'avg_daily': _r(gross / days) if days else 0,
            'tax_effective': round(tax / net * 100, 2) if net else 0,
            'service_effective': round(service / net * 100, 2) if net else 0,
            'cancelled_orders': len(cancelled), 'cancelled_amount': tot(cancelled, 'gross'),
            'open_orders': len(open_orders), 'open_amount': tot(open_orders, 'gross'),
            'prev_gross': prev_gross, 'prev_orders': prev_orders,
            'gross_change': change(gross, prev_gross), 'orders_change': change(len(sales), prev_orders),
            'best_day': best_day,
            'peak_hour': {'hour': peak['hour'], 'gross': peak['gross']} if peak else None,
            'top_item': items_list[0]['name'] if items_list else None,
            'top_category': cats_list[0]['name'] if cats_list else None,
            'top_staff': next((r['name'] for r in staff_rows if r['gross'] > 0), None),
        },
        'trend': trend, 'items': items_list, 'categories': cats_list, 'staff': staff_rows,
        'tables': tables_rows, 'hours': hours, 'orders': order_rows, 'lines': line_rows, 'options': options,
    }


# ===============================
# XLSX writer (بدون وابستگی؛ دستگاه آفلاین است)
# ===============================
_XML_BAD = re.compile(r'[\x00-\x08\x0b\x0c\x0e-\x1f]')


def _xesc(s):
    return _xml_escape(_XML_BAD.sub('', str(s)), {'"': '&quot;'})


def _col_letter(i):
    s, i = '', i + 1
    while i:
        i, r = divmod(i - 1, 26)
        s = chr(65 + r) + s
    return s


# نام سبک → اندیس cellXfs
_XF = ['default', 'header', 'title', 'subtitle', 'text', 'wrap', 'int', 'dec1', 'pct',
       'total_text', 'total_int', 'total_dec1', 'total_pct', 'label', 'kpi_int', 'kpi_text', 'center', 'kpi_pct']
_XF_IDX = {n: i for i, n in enumerate(_XF)}

_STYLES_XML = (
    '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
    '<styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
    '<numFmts count="2"><numFmt numFmtId="164" formatCode="0.0%"/><numFmt numFmtId="165" formatCode="#,##0.0"/></numFmts>'
    '<fonts count="5">'
    '<font><sz val="10"/><name val="Tahoma"/></font>'
    '<font><b/><sz val="10"/><name val="Tahoma"/></font>'
    '<font><b/><sz val="10"/><color rgb="FFFFFFFF"/><name val="Tahoma"/></font>'
    '<font><b/><sz val="16"/><color rgb="FF1F2937"/><name val="Tahoma"/></font>'
    '<font><i/><sz val="9"/><color rgb="FF6B7280"/><name val="Tahoma"/></font>'
    '</fonts>'
    '<fills count="5">'
    '<fill><patternFill patternType="none"/></fill><fill><patternFill patternType="gray125"/></fill>'
    '<fill><patternFill patternType="solid"><fgColor rgb="FF1F2937"/><bgColor indexed="64"/></patternFill></fill>'
    '<fill><patternFill patternType="solid"><fgColor rgb="FFE5E7EB"/><bgColor indexed="64"/></patternFill></fill>'
    '<fill><patternFill patternType="solid"><fgColor rgb="FFFFF1E6"/><bgColor indexed="64"/></patternFill></fill>'
    '</fills>'
    '<borders count="3">'
    '<border><left/><right/><top/><bottom/><diagonal/></border>'
    '<border><left style="thin"><color rgb="FFD1D5DB"/></left><right style="thin"><color rgb="FFD1D5DB"/></right>'
    '<top style="thin"><color rgb="FFD1D5DB"/></top><bottom style="thin"><color rgb="FFD1D5DB"/></bottom><diagonal/></border>'
    '<border><left style="thin"><color rgb="FFD1D5DB"/></left><right style="thin"><color rgb="FFD1D5DB"/></right>'
    '<top style="medium"><color rgb="FF1F2937"/></top><bottom style="thin"><color rgb="FFD1D5DB"/></bottom><diagonal/></border>'
    '</borders>'
    '<cellStyleXfs count="1"><xf numFmtId="0" fontId="0" fillId="0" borderId="0"/></cellStyleXfs>'
    '<cellXfs count="18">'
    '<xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/>'
    '<xf numFmtId="0" fontId="2" fillId="2" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1"><alignment horizontal="center" vertical="center" wrapText="1"/></xf>'
    '<xf numFmtId="0" fontId="3" fillId="0" borderId="0" xfId="0" applyFont="1"/>'
    '<xf numFmtId="0" fontId="4" fillId="0" borderId="0" xfId="0" applyFont="1"/>'
    '<xf numFmtId="0" fontId="0" fillId="0" borderId="1" xfId="0" applyBorder="1" applyAlignment="1"><alignment vertical="center"/></xf>'
    '<xf numFmtId="0" fontId="0" fillId="0" borderId="1" xfId="0" applyBorder="1" applyAlignment="1"><alignment vertical="top" wrapText="1"/></xf>'
    '<xf numFmtId="3" fontId="0" fillId="0" borderId="1" xfId="0" applyNumberFormat="1" applyBorder="1"/>'
    '<xf numFmtId="165" fontId="0" fillId="0" borderId="1" xfId="0" applyNumberFormat="1" applyBorder="1"/>'
    '<xf numFmtId="164" fontId="0" fillId="0" borderId="1" xfId="0" applyNumberFormat="1" applyBorder="1"/>'
    '<xf numFmtId="0" fontId="1" fillId="3" borderId="2" xfId="0" applyFont="1" applyFill="1" applyBorder="1"/>'
    '<xf numFmtId="3" fontId="1" fillId="3" borderId="2" xfId="0" applyNumberFormat="1" applyFont="1" applyFill="1" applyBorder="1"/>'
    '<xf numFmtId="165" fontId="1" fillId="3" borderId="2" xfId="0" applyNumberFormat="1" applyFont="1" applyFill="1" applyBorder="1"/>'
    '<xf numFmtId="164" fontId="1" fillId="3" borderId="2" xfId="0" applyNumberFormat="1" applyFont="1" applyFill="1" applyBorder="1"/>'
    '<xf numFmtId="0" fontId="1" fillId="4" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1"/>'
    '<xf numFmtId="3" fontId="1" fillId="0" borderId="1" xfId="0" applyNumberFormat="1" applyFont="1" applyBorder="1"/>'
    '<xf numFmtId="0" fontId="1" fillId="0" borderId="1" xfId="0" applyFont="1" applyBorder="1"/>'
    '<xf numFmtId="0" fontId="0" fillId="0" borderId="1" xfId="0" applyBorder="1" applyAlignment="1"><alignment horizontal="center" vertical="center"/></xf>'
    '<xf numFmtId="164" fontId="1" fillId="0" borderId="1" xfId="0" applyNumberFormat="1" applyFont="1" applyBorder="1"/>'
    '</cellXfs>'
    '<cellStyles count="1"><cellStyle name="Normal" xfId="0" builtinId="0"/></cellStyles>'
    '</styleSheet>'
)


class XlsxSheet:
    def __init__(self, name, widths=None, freeze_row=0, autofilter=None, merges=None, landscape=True):
        n = re.sub(r'[\[\]:*?/\\]', ' ', str(name)).strip() or 'Sheet'
        self.name = n[:31]
        self.rows = []          # لیست ردیف‌ها؛ هر ردیف لیست سلول‌ها
        self.widths = widths or []
        self.freeze_row = freeze_row
        self.autofilter = autofilter
        self.merges = merges or []
        self.landscape = landscape

    def add(self, row):
        self.rows.append(row)
        return len(self.rows)  # شماره‌ی ردیف (۱-مبنا)

    @staticmethod
    def cell_xml(ref, cell):
        # cell: None | value | (value, style) | (value, style, formula)
        if cell is None:
            return ''
        style, formula = 'default', None
        if isinstance(cell, tuple):
            val = cell[0]
            if len(cell) > 1 and cell[1]:
                style = cell[1]
            if len(cell) > 2:
                formula = cell[2]
        else:
            val = cell
        s = _XF_IDX.get(style, 0)
        if formula is not None:
            v = '' if val is None else '<v>%s</v>' % (repr(float(val)) if isinstance(val, float) else val)
            return '<c r="%s" s="%d"><f>%s</f>%s</c>' % (ref, s, _xesc(formula), v)
        if val is None or val == '':
            return '<c r="%s" s="%d"/>' % (ref, s)
        if isinstance(val, bool):
            val = 'بله' if val else 'خیر'
        if isinstance(val, (int, float)):
            if isinstance(val, float) and (val != val or val in (float('inf'), float('-inf'))):
                val = 0
            return '<c r="%s" s="%d"><v>%s</v></c>' % (ref, s, repr(val))
        return '<c r="%s" s="%d" t="inlineStr"><is><t xml:space="preserve">%s</t></is></c>' % (ref, s, _xesc(val))

    def xml(self):
        out = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
               '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
               '<sheetPr><pageSetUpPr fitToPage="1"/></sheetPr>']
        view = '<sheetViews><sheetView workbookViewId="0" rightToLeft="1" showGridLines="0">'
        if self.freeze_row:
            view += ('<pane ySplit="%d" topLeftCell="A%d" activePane="bottomLeft" state="frozen"/>'
                     '<selection pane="bottomLeft"/>' % (self.freeze_row, self.freeze_row + 1))
        view += '</sheetView></sheetViews>'
        out.append(view)
        out.append('<sheetFormatPr defaultRowHeight="18"/>')
        if self.widths:
            out.append('<cols>' + ''.join(
                '<col min="%d" max="%d" width="%s" customWidth="1"/>' % (i + 1, i + 1, w)
                for i, w in enumerate(self.widths)) + '</cols>')
        out.append('<sheetData>')
        for ri, row in enumerate(self.rows, start=1):
            cells = ''.join(self.cell_xml('%s%d' % (_col_letter(ci), ri), c) for ci, c in enumerate(row))
            out.append('<row r="%d">%s</row>' % (ri, cells))
        out.append('</sheetData>')
        if self.autofilter:
            out.append('<autoFilter ref="%s"/>' % self.autofilter)
        if self.merges:
            out.append('<mergeCells count="%d">%s</mergeCells>' % (
                len(self.merges), ''.join('<mergeCell ref="%s"/>' % m for m in self.merges)))
        out.append('<pageMargins left="0.5" right="0.5" top="0.6" bottom="0.6" header="0.3" footer="0.3"/>')
        out.append('<pageSetup paperSize="9" orientation="%s" fitToWidth="1" fitToHeight="0"/>' %
                   ('landscape' if self.landscape else 'portrait'))
        out.append('</worksheet>')
        return ''.join(out)


def xlsx_bytes(sheets, title='Financial Report'):
    buf = BytesIO()
    with zipfile.ZipFile(buf, 'w', zipfile.ZIP_DEFLATED) as z:
        ct = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
              '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
              '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
              '<Default Extension="xml" ContentType="application/xml"/>'
              '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
              '<Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>'
              '<Override PartName="/docProps/core.xml" ContentType="application/vnd.openxmlformats-package.core-properties+xml"/>']
        for i in range(len(sheets)):
            ct.append('<Override PartName="/xl/worksheets/sheet%d.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>' % (i + 1))
        ct.append('</Types>')
        z.writestr('[Content_Types].xml', ''.join(ct))
        z.writestr('_rels/.rels',
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                   '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                   '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/>'
                   '<Relationship Id="rId2" Type="http://schemas.openxmlformats.org/package/2006/relationships/metadata/core-properties" Target="docProps/core.xml"/>'
                   '</Relationships>')
        now = datetime.utcnow().strftime('%Y-%m-%dT%H:%M:%SZ')
        z.writestr('docProps/core.xml',
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                   '<cp:coreProperties xmlns:cp="http://schemas.openxmlformats.org/package/2006/metadata/core-properties" '
                   'xmlns:dc="http://purl.org/dc/elements/1.1/" xmlns:dcterms="http://purl.org/dc/terms/" '
                   'xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance">'
                   '<dc:title>%s</dc:title><dc:creator>elexify</dc:creator>'
                   '<dcterms:created xsi:type="dcterms:W3CDTF">%s</dcterms:created></cp:coreProperties>' % (_xesc(title), now))
        wb = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
              '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
              'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><sheets>']
        rels = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">']
        used = set()
        for i, sh in enumerate(sheets):
            base, n, k = sh.name, sh.name, 2
            while n.lower() in used:
                n = (base[:28] + '_%d' % k)
                k += 1
            used.add(n.lower())
            wb.append('<sheet name="%s" sheetId="%d" r:id="rId%d"/>' % (_xesc(n), i + 1, i + 1))
            rels.append('<Relationship Id="rId%d" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet%d.xml"/>' % (i + 1, i + 1))
            z.writestr('xl/worksheets/sheet%d.xml' % (i + 1), sh.xml())
        wb.append('</sheets></workbook>')
        rels.append('<Relationship Id="rId%d" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/></Relationships>' % (len(sheets) + 1))
        z.writestr('xl/workbook.xml', ''.join(wb))
        z.writestr('xl/_rels/workbook.xml.rels', ''.join(rels))
        z.writestr('xl/styles.xml', _STYLES_XML)
    return buf.getvalue()


def _table_sheet(name, title, subtitle, headers, rows, kinds, widths, totals=None,
                 flag_col=None, landscape=True):
    """
    ساخت شیت جدولی: عنوان، زیرعنوان، هدر، ردیف‌ها و ردیف جمع با فرمول.
    kinds: 'text'|'wrap'|'int'|'dec1'|'pct'|'center' برای هر ستون
    totals: برای هر ستون None | 'label' | 'sum' | ('div', num_idx, den_idx) | ('sumif', val_idx)
    flag_col: اندیس ستون «محاسبه در فروش» برای sumif
    """
    sh = XlsxSheet(name, widths=widths, freeze_row=4, landscape=landscape)
    ncols = len(headers)
    last = _col_letter(ncols - 1)
    sh.add([(title, 'title')] + [None] * (ncols - 1))
    sh.add([(subtitle, 'subtitle')] + [None] * (ncols - 1))
    sh.add([])
    sh.add([(h, 'header') for h in headers])
    sh.merges.append('A1:%s1' % last)
    sh.merges.append('A2:%s2' % last)
    first_data = 5
    for r in rows:
        sh.add([(v, kinds[i]) if v is not None else (None, kinds[i]) for i, v in enumerate(r)])
    last_data = first_data + len(rows) - 1
    if rows:
        sh.autofilter = 'A4:%s%d' % (last, last_data)
    if totals and rows:
        trow = []
        sums = {}
        for i, t in enumerate(totals):
            if t == 'sum':
                sums[i] = sum(r[i] for r in rows if isinstance(r[i], (int, float)))
        for i, t in enumerate(totals):
            col = _col_letter(i)
            rng = '%s%d:%s%d' % (col, first_data, col, last_data)
            tk = 'total_' + ('text' if kinds[i] in ('text', 'wrap', 'center') else kinds[i])
            if t == 'label':
                trow.append(('جمع کل', 'total_text'))
            elif t == 'sum':
                trow.append((sums[i], tk, 'SUM(%s)' % rng))
            elif isinstance(t, tuple) and t[0] == 'div':
                num, den = sums.get(t[1], 0), sums.get(t[2], 0)
                nc, dc = _col_letter(t[1]), _col_letter(t[2])
                trow.append((round(num / den, 6) if den else 0, tk,
                             'IF(%s%d=0,0,%s%d/%s%d)' % (dc, last_data + 1, nc, last_data + 1, dc, last_data + 1)))
            elif isinstance(t, tuple) and t[0] == 'sumif' and flag_col is not None:
                fcol = _col_letter(flag_col)
                frng = '%s%d:%s%d' % (fcol, first_data, fcol, last_data)
                v = sum(r[i] for r in rows if r[flag_col] == 'بله' and isinstance(r[i], (int, float)))
                trow.append((v, tk, 'SUMIF(%s,"بله",%s)' % (frng, rng)))
            else:
                trow.append((None, 'total_text'))
        sh.add(trow)
    return sh


def report_to_xlsx(rep):
    p, s, cur = rep['params'], rep['summary'], rep['currency']
    sub = 'بازه‌ی گزارش: %s تا %s  |  تهیه‌شده در %s  |  واحد پول: %s' % (p['from_j'], p['to_j'], rep['generated_j'], cur)
    sheets = []

    # ---------- خلاصه ----------
    sm = XlsxSheet('خلاصه', widths=[38, 24, 52], landscape=False)
    sm.add([('گزارش مالی – %s' % rep['site_title'], 'title'), None, None])
    sm.add([(sub, 'subtitle'), None, None])
    sm.merges += ['A1:C1', 'A2:C2']
    sm.add([])
    sm.add([('فیلترها و تنظیمات گزارش', 'header'), ('مقدار', 'header'), ('توضیح', 'header')])
    sm.add([('بازه‌ی زمانی', 'label'), ('%s تا %s' % (p['from_j'], p['to_j']), 'text'),
            ('%s تا %s (میلادی) – %d روز' % (p['from'], p['to'], p['days']), 'text')])
    sm.add([('وضعیت سفارش‌های محاسبه‌شده', 'label'),
            ('فقط تحویل‌شده' if p['status'] == 'delivered' else 'همه‌ی سفارش‌های معتبر', 'text'),
            ('سفارش‌های لغوشده هیچ‌وقت در فروش محاسبه نمی‌شوند', 'text')])
    sm.add([('آیتم', 'label'), (p['item_name'] or 'همه', 'text'), None])
    sm.add([('دسته‌بندی', 'label'), (p['category'] or 'همه', 'text'), None])
    sm.add([('پرسنل', 'label'), (p['staff_name'] or 'همه', 'text'), None])
    sm.add([('میز', 'label'), (p['table_name'] or 'همه', 'text'), None])
    if p['tax_mode'] == 'custom':
        sm.add([('روش محاسبه‌ی مالیات و سرویس', 'label'), ('درصد دلخواه', 'text'),
                ('مالیات %s٪ و سرویس %s٪ روی فروش خالص همه‌ی سفارش‌ها اعمال شد' % (p['tax_percent'], p['service_percent']), 'text')])
    else:
        sm.add([('روش محاسبه‌ی مالیات و سرویس', 'label'), ('ثبت‌شده در هر سفارش', 'text'),
                ('مبالغ همان‌طور که هنگام ثبت سفارش محاسبه شده‌اند', 'text')])
    sm.add([])
    sm.add([('شاخص مالی', 'header'), ('مقدار (%s)' % cur, 'header'), ('توضیح', 'header')])
    r0 = len(sm.rows) + 1
    sm.add([('تعداد سفارش‌ها', 'label'), (s['orders'], 'kpi_int'), ('سفارش‌های محاسبه‌شده در فروش', 'text')])
    sm.add([('تعداد اقلام فروخته‌شده', 'label'), (s['qty'], 'kpi_int'), None])
    r_net = sm.add([('فروش خالص (بدون مالیات)', 'label'), (s['net'], 'kpi_int'), ('جمع قیمت اقلام پس از کسر تخفیف', 'text')])
    if s.get('discount'):
        sm.add([('تخفیف باشگاه مشتریان', 'label'), (s['discount'], 'kpi_int'), ('کسر شده از فروش خالص بالا', 'text')])
    r_tax = sm.add([('مالیات', 'label'), (s['tax'], 'kpi_int'), ('%s٪ از فروش خالص' % s['tax_effective'], 'text')])
    r_svc = sm.add([('هزینه سرویس', 'label'), (s['service'], 'kpi_int'), ('%s٪ از فروش خالص' % s['service_effective'], 'text')])
    r_gross = sm.add([('جمع کل دریافتی', 'label'),
                      (s['gross'], 'kpi_int', 'B%d+B%d+B%d' % (r_net, r_tax, r_svc)),
                      ('فروش خالص + مالیات + سرویس', 'text')])
    sm.add([('میانگین هر سفارش', 'label'),
            (s['avg_order'], 'kpi_int', 'IF(B%d=0,0,ROUND(B%d/B%d,0))' % (r0, r_gross, r0)), None])
    sm.add([('میانگین فروش روزانه', 'label'),
            (s['avg_daily'], 'kpi_int', 'ROUND(B%d/%d,0)' % (r_gross, p['days'])), ('تقسیم بر %d روز بازه' % p['days'], 'text')])
    sm.add([('سفارش‌های لغوشده', 'label'), (s['cancelled_orders'], 'kpi_int'), ('خارج از فروش', 'text')])
    sm.add([('مبلغ سفارش‌های لغوشده', 'label'), (s['cancelled_amount'], 'kpi_int'), None])
    sm.add([('سفارش‌های باز (تحویل‌نشده)', 'label'), (s['open_orders'], 'kpi_int'),
            ('در حالت «فقط تحویل‌شده» جزو فروش نیستند', 'text')])
    sm.add([('مبلغ سفارش‌های باز', 'label'), (s['open_amount'], 'kpi_int'), None])
    sm.add([('جمع کل دوره‌ی قبل (هم‌طول)', 'label'), (s['prev_gross'], 'kpi_int'), None])
    sm.add([('تغییر نسبت به دوره‌ی قبل', 'label'),
            ((s['gross_change'] / 100.0) if s['gross_change'] is not None else None, 'kpi_pct'),
            ('دوره‌ی قبلی صفر بوده است' if s['gross_change'] is None else None, 'text')])
    if s['best_day']:
        sm.add([('پرفروش‌ترین روز', 'label'), (s['best_day']['label'], 'kpi_text'), (s['best_day']['gross'], 'int')])
    if s['top_item']:
        sm.add([('پرفروش‌ترین آیتم', 'label'), (s['top_item'], 'kpi_text'), None])
    if s['top_category']:
        sm.add([('پرفروش‌ترین دسته', 'label'), (s['top_category'], 'kpi_text'), None])
    if s['top_staff']:
        sm.add([('برترین پرسنل (بر اساس فروش)', 'label'), (s['top_staff'], 'kpi_text'), None])
    if s['peak_hour']:
        sm.add([('ساعت پیک فروش', 'label'), ('%02d:00 تا %02d:59' % (s['peak_hour']['hour'], s['peak_hour']['hour']), 'kpi_text'),
                (s['peak_hour']['gross'], 'int')])
    sheets.append(sm)

    # ---------- روند ----------
    gname = {'day': 'روزانه', 'week': 'هفتگی', 'month': 'ماهانه'}[p['group']]
    tr = rep['trend']
    rows = [[t['full'], t['from_date'], t['orders'], t['net'], t['tax'], t['service'], t['gross'],
             _r(t['gross'] / t['orders']) if t['orders'] else 0,
             (t['gross'] / s['gross']) if s['gross'] else 0] for t in tr]
    sheets.append(_table_sheet(
        'روند فروش', 'روند فروش (%s)' % gname, sub,
        ['بازه', 'شروع (میلادی)', 'تعداد سفارش', 'فروش خالص', 'مالیات', 'سرویس', 'جمع کل', 'میانگین سفارش', 'سهم از کل'],
        rows, ['text', 'center', 'int', 'int', 'int', 'int', 'int', 'int', 'pct'],
        [30, 15, 13, 16, 14, 14, 16, 15, 11],
        totals=['label', None, 'sum', 'sum', 'sum', 'sum', 'sum', ('div', 6, 2), 'sum']))

    # ---------- آیتم‌ها ----------
    rows = [[i + 1, it['name'], it['category'], it['qty'], it['orders'], it['avg_price'],
             it['net'], it['tax'], it['service'], it['gross'], it['share']] for i, it in enumerate(rep['items'])]
    sheets.append(_table_sheet(
        'آیتم‌های منو', 'گزارش فروش به تفکیک آیتم منو', sub,
        ['رتبه', 'آیتم', 'دسته', 'تعداد فروش', 'در تعداد سفارش', 'میانگین قیمت واحد', 'فروش خالص', 'مالیات', 'سرویس', 'جمع کل', 'سهم از فروش خالص'],
        rows, ['int', 'text', 'text', 'int', 'int', 'int', 'int', 'int', 'int', 'int', 'pct'],
        [8, 28, 16, 12, 14, 16, 16, 13, 13, 16, 14],
        totals=[None, 'label', None, 'sum', None, ('div', 6, 3), 'sum', 'sum', 'sum', 'sum', 'sum']))

    # ---------- دسته‌ها ----------
    rows = [[c['name'], c['qty'], c['net'], c['tax'], c['service'], c['gross'], c['share']] for c in rep['categories']]
    sheets.append(_table_sheet(
        'دسته‌بندی‌ها', 'گزارش فروش به تفکیک دسته‌بندی', sub,
        ['دسته', 'تعداد فروش', 'فروش خالص', 'مالیات', 'سرویس', 'جمع کل', 'سهم از فروش خالص'],
        rows, ['text', 'int', 'int', 'int', 'int', 'int', 'pct'], [24, 13, 16, 14, 14, 16, 15],
        totals=['label', 'sum', 'sum', 'sum', 'sum', 'sum', 'sum']))

    # ---------- پرسنل ----------
    rows = [[r['name'], r['role'] or '-', r['orders'], r['delivered'], r['cancelled'], r['qty'],
             r['net'], r['tax'], r['service'], r['gross'], r['avg_order'],
             round(r['avg_accept_min'], 1) if r['avg_accept_min'] is not None else None,
             round(r['avg_total_min'], 1) if r['avg_total_min'] is not None else None,
             r['share']] for r in rep['staff']]
    sheets.append(_table_sheet(
        'عملکرد پرسنل', 'گزارش عملکرد پرسنل', sub,
        ['پرسنل', 'نقش', 'سفارش‌های مدیریت‌شده', 'تحویل‌شده', 'لغوشده', 'تعداد اقلام', 'فروش خالص', 'مالیات', 'سرویس',
         'جمع کل', 'میانگین سفارش', 'میانگین زمان پذیرش (دقیقه)', 'میانگین زمان تا تحویل (دقیقه)', 'سهم از فروش خالص'],
        rows, ['text', 'text', 'int', 'int', 'int', 'int', 'int', 'int', 'int', 'int', 'int', 'dec1', 'dec1', 'pct'],
        [20, 14, 14, 12, 11, 12, 15, 13, 13, 15, 14, 17, 19, 14],
        totals=['label', None, 'sum', 'sum', 'sum', 'sum', 'sum', 'sum', 'sum', 'sum', ('div', 9, 2), None, None, 'sum']))

    # ---------- میزها ----------
    rows = [[t['name'], t['orders'], t['net'], t['tax'], t['service'], t['gross'], t['avg_order']] for t in rep['tables']]
    sheets.append(_table_sheet(
        'میزها', 'گزارش فروش به تفکیک میز', sub,
        ['میز', 'تعداد سفارش', 'فروش خالص', 'مالیات', 'سرویس', 'جمع کل', 'میانگین سفارش'],
        rows, ['text', 'int', 'int', 'int', 'int', 'int', 'int'], [20, 13, 16, 14, 14, 16, 15],
        totals=['label', 'sum', 'sum', 'sum', 'sum', 'sum', ('div', 5, 1)]))

    # ---------- ساعات ----------
    rows = [['%02d:00 تا %02d:59' % (h['hour'], h['hour']), h['orders'], h['gross'],
             (h['gross'] / s['gross']) if s['gross'] else 0] for h in rep['hours']]
    sheets.append(_table_sheet(
        'ساعات پیک', 'فروش به تفکیک ساعت شبانه‌روز', sub,
        ['ساعت', 'تعداد سفارش', 'جمع کل', 'سهم از کل'], rows, ['center', 'int', 'int', 'pct'],
        [20, 14, 18, 12], totals=['label', 'sum', 'sum', 'sum'], landscape=False))

    # ---------- لیست سفارش‌ها ----------
    rows = [[o['id'], o['date_j'], o['date_g'], o['time'], o['table'], o['status_label'], o['staff'], o['items'],
             o['net'], o['tax'], o['service'], o['gross'], o['note'], 'بله' if o['counted'] else 'خیر', o['discount']]
            for o in rep['orders']]
    sheets.append(_table_sheet(
        'لیست سفارش‌ها', 'فهرست کامل سفارش‌ها', sub + '  |  جمع‌ها فقط سفارش‌های «محاسبه در فروش = بله» را شامل می‌شوند',
        ['شناسه', 'تاریخ شمسی', 'تاریخ میلادی', 'ساعت', 'میز', 'وضعیت', 'پرسنل', 'اقلام', 'فروش خالص', 'مالیات',
         'سرویس', 'جمع کل', 'یادداشت', 'محاسبه در فروش', 'تخفیف باشگاه'],
        rows, ['text', 'center', 'center', 'center', 'text', 'text', 'text', 'wrap', 'int', 'int', 'int', 'int', 'wrap', 'center', 'int'],
        [26, 13, 13, 8, 14, 16, 16, 44, 14, 12, 12, 14, 24, 13, 14],
        totals=['label', None, None, None, None, None, None, None, ('sumif', 8), ('sumif', 9), ('sumif', 10), ('sumif', 11), None, None, ('sumif', 14)],
        flag_col=13))

    # ---------- اقلام سفارش‌ها ----------
    rows = [[l['order_id'], l['date_j'], l['date_g'], l['name'], l['category'], l['qty'], l['price'], l['total'],
             l['tax'], l['service'], l['gross'], l['staff'], l['status_label'], 'بله' if l['counted'] else 'خیر', l['discount']]
            for l in rep['lines']]
    sheets.append(_table_sheet(
        'اقلام سفارش‌ها', 'ریز اقلام همه‌ی سفارش‌ها (مناسب Pivot Table)', sub,
        ['شناسه سفارش', 'تاریخ شمسی', 'تاریخ میلادی', 'آیتم', 'دسته', 'تعداد', 'قیمت واحد', 'جمع ردیف', 'مالیات',
         'سرویس', 'جمع کل', 'پرسنل', 'وضعیت سفارش', 'محاسبه در فروش', 'تخفیف باشگاه'],
        rows, ['text', 'center', 'center', 'text', 'text', 'int', 'int', 'int', 'int', 'int', 'int', 'text', 'text', 'center', 'int'],
        [26, 13, 13, 26, 16, 9, 13, 14, 12, 12, 14, 16, 16, 13, 14],
        totals=['label', None, None, None, None, ('sumif', 5), None, ('sumif', 7), ('sumif', 8), ('sumif', 9), ('sumif', 10), None, None, None, ('sumif', 14)],
        flag_col=13))

    return xlsx_bytes(sheets, title='گزارش مالی')


# ===============================
# Financial report: routes
# ===============================
@app.route('/admin/api/report')
@admin_required
def admin_report():
    try:
        cfg = load_config()
        P = parse_report_params(request.args, cfg)
        rep = build_report(P)
        rep['orders_total'] = len(rep['orders'])
        rep['truncated'] = len(rep['orders']) > 1000
        rep['orders'] = rep['orders'][:1000]
        rep.pop('lines', None)
        return jsonify(rep)
    except Exception as e:
        print(f"[REPORT] {e}")
        return jsonify({'success': False, 'message': 'خطا در ساخت گزارش: %s' % e}), 500


@app.route('/admin/api/report/export.xlsx')
@admin_required
def admin_report_export():
    try:
        cfg = load_config()
        P = parse_report_params(request.args, cfg)
        rep = build_report(P)
        data = report_to_xlsx(rep)
        fname = 'financial_report_%s_to_%s.xlsx' % (P['from'].isoformat(), P['to'].isoformat())
        return send_file(BytesIO(data),
                         mimetype='application/vnd.openxmlformats-officedocument.spreadsheetml.sheet',
                         as_attachment=True, download_name=fname)
    except Exception as e:
        print(f"[REPORT EXPORT] {e}")
        return jsonify({'success': False, 'message': 'خطا در ساخت فایل اکسل: %s' % e}), 500


# ===============================
# Main
# ===============================
if __name__ == "__main__":
    print("=" * 50)
    print("Starting Cafe / Restaurant System v3 (powered by elexify)...")
    print("=" * 50)
    try:
        extra.verify_serial()
    except Exception as e:
        print(f"[serial] {e}")

    try:
        os.makedirs(RASPBERRY_DATA_DIR, exist_ok=True)
    except Exception as e:
        print(f"[mkdir] {e}")

    cfg = initialize_config()
    print(f"Site title: {cfg.get('site_title')}")
    clock_init()
    threading.Thread(target=clock_watch_loop, daemon=True).start()
    print(f"[CLOCK] now={now_local().isoformat()} tz={cfg_tz_name()} trusted={clock_trusted()}")

    threading.Thread(target=usb_monitor_loop, daemon=True).start()
    start_led_blinking()
    threading.Thread(target=shutdown_button_monitor, args=(5.0,), daemon=True).start()
    print("[MAIN] button monitor started on GPIO17 (hold 5s = shutdown, 5 quick presses = reset admin + hotspot)")

    print("\nWaiting for USB...")
    for i in range(10):
        if system_enabled:
            break
        print(".", end="", flush=True)
        time.sleep(1)
    if system_enabled:
        print("\n✓ USB detected. System ENABLED.")
    else:
        print("\n⚠️ No USB. System LIMITED.")

    print(f"\nStarting Hotspot: {cfg['wifi_ssid']}")
    create_hotspot(cfg['wifi_ssid'], cfg['wifi_password'])

    ip = get_device_ip()
    print("\n" + "=" * 50)
    print(f"Admin panel:  http://{ip}/admin   (admin / admin123)")
    print(f"Staff panel:  http://{ip}/staff")
    print(f"Customer URL: http://{ip}/t/<table_id>")
    print(f"QR download:  http://{ip}/qr/<table_id>.png")
    print("=" * 50)

    app.run(host="0.0.0.0", port=80, debug=False, threaded=True)