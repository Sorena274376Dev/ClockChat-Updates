# -*- coding: utf-8 -*-
# ClockChat_Mod_OpenWeather_FIXED_v22.py - BombSquad API 9
# Creator = Sorena
# Main-menu season/date/weather widget + Clock button
# Weather backend: OpenWeather

from __future__ import annotations
from datetime import datetime
import base64
import binascii
import math
import json
import os
import re
import threading
import time
import socket
import http.client
import urllib.error
import urllib.parse
import urllib.request
import weakref

import bauiv1 as bui
import bascenev1 as bs
import babase as ba
from babase import Plugin
from bauiv1 import buttonwidget as bw, screenmessage as push
from bauiv1lib import party
from bauiv1lib import mainmenu


# ba_meta require api 9


# ---------------------------------------------------------------------------
# Original Clock button settings.
# ---------------------------------------------------------------------------

X_FROM_LEFT = -28
Y_FROM_TOP = 203
# Party Chat clock position only
PARTY_CLOCK_X_OFFSET = -6
PARTY_CLOCK_Y_OFFSET = 0
# Party Chat emoji position only
PARTY_ICON_X_OFFSET = -2
PARTY_ICON_Y_OFFSET = 0
EMOJI_BUTTONS_X_OFFSET = 25
BTN_SIZE = 33

# Clock and emoji glass panels stay fully independent.
def _glass_union_state(pos_a, size_a, pos_b, size_b,
                       separation=0.0, transition=20.0,
                       state_key='default', enabled=True):
    """Disable glass joining and keep each panel at its own geometry."""
    return None, 1.0



def _appearance_layout_deltas(appearance):
    """Return shared per-element layout deltas relative to the default layout.

    Appearance preview and Party Chat use different coordinate origins, but
    both apply these exact same unscaled deltas. Saved X/Y offsets are applied
    separately and exactly once by each renderer.
    """
    mode = str((appearance or {}).get('layout_mode', 'icon_clock_weekday'))
    layouts = {
        'icon_clock_weekday': {
            'clock': (0, 0), 'icon': (0, 0), 'weekday': (0, 0)},
        'clock_icon_weekday': {
            'clock': (-20, 0), 'icon': (20, 0), 'weekday': (26, 0)},
        'clock_weekday_icon': {
            'clock': (-20, 0), 'icon': (58, 0), 'weekday': (8, 0)},
        'vertical_icon_clock_weekday': {
            'clock': (0, -2), 'icon': (18, 26), 'weekday': (0, -8)},
        'vertical_clock_icon_weekday': {
            'clock': (0, 25), 'icon': (18, -1), 'weekday': (0, -8)},
        'icon_between': {
            'clock': (-20, 0), 'icon': (33, 0), 'weekday': (0, -18)},
    }
    return layouts.get(mode, layouts['icon_clock_weekday'])

BTN_COLOR = (0.29, 0.29, 0.29)
TEXT_COLOR = (1, 1, 1)
CLOCK_UPDATE_SECONDS = 1.0

# Manual glass adjustments (UI units). These are additive offsets: the live
# text/glyph measurements remain enabled and are recalculated every refresh.
# Main Page glass.
MAIN_GLASS_X = -36
MAIN_GLASS_Y = 0
MAIN_GLASS_EXTRA_WIDTH = 0
MAIN_GLASS_EXTRA_HEIGHT = 0
# Network marker has no glass panel; its text/icon remains unchanged.
# Party Chat clock glass.
PARTY_CLOCK_GLASS_X = -4
PARTY_CLOCK_GLASS_Y = 0
PARTY_CLOCK_GLASS_EXTRA_WIDTH = 3
PARTY_CLOCK_GLASS_EXTRA_HEIGHT = 0
# Party Chat emoji/sun/moon glass.
PARTY_ICON_GLASS_X = -1
PARTY_ICON_GLASS_Y = 0
PARTY_ICON_GLASS_EXTRA_WIDTH = 1
PARTY_ICON_GLASS_EXTRA_HEIGHT = 0
# Party Chat weekday glass (live Party Chat only).
PARTY_WEEKDAY_GLASS_X = 14
PARTY_WEEKDAY_GLASS_Y = 3
PARTY_WEEKDAY_GLASS_EXTRA_WIDTH = 0
PARTY_WEEKDAY_GLASS_EXTRA_HEIGHT = -10

# Appearance preview weekday glass (independent of Party Chat glass).
APPEARANCE_WEEKDAY_GLASS_X = 15
APPEARANCE_WEEKDAY_GLASS_Y = 4
APPEARANCE_WEEKDAY_GLASS_EXTRA_WIDTH = 0
APPEARANCE_WEEKDAY_GLASS_EXTRA_HEIGHT = -10

# Weekday TEXT-only fine adjustments (UI units).
# Shared Party Chat controls: affect the live weekday text AND its Appearance preview.
# Appearance-only controls: affect the Appearance preview only, independently.
# Neither set moves or resizes the weekday glass panel.
# Positive X = right; negative X = left. Positive Y = up; negative Y = down.
PARTY_WEEKDAY_TEXT_X_OFFSET = 0
PARTY_WEEKDAY_TEXT_Y_OFFSET = 0
APPEARANCE_WEEKDAY_TEXT_X_OFFSET = 25
APPEARANCE_WEEKDAY_TEXT_Y_OFFSET = 0
# Multiplier for the Weekday text only; glass geometry remains unchanged.
PARTY_WEEKDAY_TEXT_SCALE = 1.0

# Fragmented XOR + Base64 obfuscation. This is not cryptographic protection;
# credentials embedded in a distributed plugin can still be recovered.
_OPENWEATHER_KEY_PARTS = (
    'JGU9w53t',
    'QdvMsavZ',
    'qMLDxqb8',
    'n77sqQwX',
    '5cx+J3df',
    'FUw=',
)
_OPENWEATHER_KEY_SEED = b'ClockChat-WX-Fragment-Seed-26'


def _get_openweather_api_key():
    """Decode the embedded OpenWeather key; return empty on damaged data."""
    try:
        pieces = []
        for chunk_index, encoded_part in enumerate(_OPENWEATHER_KEY_PARTS):
            cipher = base64.b64decode(encoded_part.encode('ascii'), validate=True)
            mask = bytes(
                _OPENWEATHER_KEY_SEED[(i * 7 + chunk_index * 11) % len(_OPENWEATHER_KEY_SEED)]
                ^ ((chunk_index * 37 + i * 19 + 0x53) & 0xff)
                for i in range(len(cipher))
            )
            pieces.append(bytes(value ^ mask[i] for i, value in enumerate(cipher)))
        key = b''.join(pieces).decode('ascii').strip()
        return key if key else ''
    except (AttributeError, TypeError, ValueError, UnicodeDecodeError, binascii.Error):
        return ''


# Refresh slider range: 5 seconds to 5 minutes, in exact 5-second steps.
WEATHER_REFRESH_MIN_SECONDS = 5
WEATHER_REFRESH_MAX_SECONDS = 300
WEATHER_REFRESH_STEP_SECONDS = 5
DEFAULT_WEATHER_REFRESH_SECONDS = WEATHER_REFRESH_MIN_SECONDS
# Move every widget inside the Settings list together. Positive = up; negative = down.
SETTINGS_CONTENT_Y_OFFSET = 220
CLOCKCHAT_SETTINGS_FILE = 'clockchat_weather_settings.json'
CLOCKCHAT_CONFIG_SECTION = 'ClockChat Weather'

# ---------------------------------------------------------------------------
# Iranian city picker data.
# The built-in list covers common cities.  The same picker also has a direct
# OpenWeather search field, so locations outside this built-in list can be
# resolved from OpenWeather itself without changing the code.
# ---------------------------------------------------------------------------

IRAN_CITY_DATA = {'آذربایجان شرقی': ['تبریز',
                    'مراغه',
                    'مرند',
                    'میانه',
                    'اهر',
                    'بناب',
                    'سراب',
                    'شبستر',
                    'اسکو',
                    'آذرشهر',
                    'هشترود',
                    'جلفا',
                    'کلیبر',
                    'بستان\u200cآباد',
                    'هریس',
                    'عجب\u200cشیر',
                    'ملکان',
                    'ورزقان',
                    'خداآفرین'],
 'آذربایجان غربی': ['ارومیه',
                    'خوی',
                    'میاندوآب',
                    'مهاباد',
                    'بوکان',
                    'سلماس',
                    'پیرانشهر',
                    'سردشت',
                    'نقده',
                    'شاهین\u200cدژ',
                    'تکاب',
                    'ماکو',
                    'اشنویه',
                    'چایپاره',
                    ],
 'اردبیل': ['اردبیل',
            'مشگین\u200cشهر',
            'خلخال',
            'پارس\u200cآباد',
            'بیله\u200cسوار',
            'گرمی',
            'نمین',
            'نیر',
            'سرعین',
            'اصلاندوز'],
 'اصفهان': ['اصفهان',
            'کاشان',
            'خمینی\u200cشهر',
            'نجف\u200cآباد',
            'شاهین\u200cشهر',
            'شهرضا',
            'مبارکه',
            'فلاورجان',
            'گلپایگان',
            'خوانسار',
            'سمیرم',
            'فریدن',
            'فریدون\u200cشهر',
            'نائین',
            'نطنز',
            'آران\u200cوبیدگل',
            'زرین\u200cشهر',
            'دهاقان',
            'دولت\u200cآباد',
            'خوروبیابانک',
            'چادگان'],
 'البرز': ['کرج', 'فردیس', 'نظرآباد', 'ساوجبلاغ', 'اشتهارد', 'طالقان', 'محمدشهر', 'ماهدشت', 'هشتگرد'],
 'ایلام': ['ایلام',
           'دهلران',
           'مهران',
           'آبدانان',
           'دره\u200cشهر',
           'ایوان',
           'سرابله',
           'آسمان\u200cآباد',
           'بدره',
           'موسیان'],
 'بوشهر': ['بوشهر', 'برازجان', 'جم', 'کنگان', 'گناوه', 'دیر', 'دیلم', 'عسلویه', 'خورموج', 'اهرم', 'دلوار'],
 'تهران': ['تهران',
           'ری',
           'شمیرانات',
           'شهریار',
           'اسلامشهر',
           'قدس',
           'ملارد',
           'رباط\u200cکریم',
           'پاکدشت',
           'ورامین',
           'دماوند',
           'فیروزکوه',
           'پردیس',
           'پیشوا',
           'قرچک',
           'رودهن',
           'بومهن',
           'فشم'],
 'چهارمحال و بختیاری': ['شهرکرد',
                        'بروجن',
                        'فارسان',
                        'لردگان',
                        'اردل',
                        'سامان',
                        'فرخ\u200cشهر',
                        'بن',
                        'کوهرنگ',
                        'گندمان'],
 'خراسان جنوبی': ['بیرجند', 'قائن', 'طبس', 'نهبندان', 'فردوس', 'درمیان', 'سرایان', 'بشرویه', 'خوسف', 'سربیشه'],
 'خراسان رضوی': ['مشهد',
                 'نیشابور',
                 'سبزوار',
                 'تربت\u200cحیدریه',
                 'تربت\u200cجام',
                 'قوچان',
                 'کاشمر',
                 'تایباد',
                 'گناباد',
                 'چناران',
                 'درگز',
                 'فریمان',
                 'خواف',
                 'بردسکن',
                 'سرخس',
                 'طرقبه',
                 'شاندیز',
                 'فیروزه'],
 'خراسان شمالی': ['بجنورد', 'شیروان', 'اسفراین', 'جاجرم', 'آشخانه', 'فاروج', 'گرمه', 'راز', 'صفی\u200cآباد'],
 'خوزستان': ['اهواز',
             'دزفول',
             'آبادان',
             'خرمشهر',
             'بندر ماهشهر',
             'بهبهان',
             'اندیمشک',
             'شوشتر',
             'شوش',
             'ایذه',
             'مسجدسلیمان',
             'رامهرمز',
             'شادگان',
             'سوسنگرد',
             'هویزه',
             'امیدیه',
             'آغاجاری',
             'رامشیر',
             'هندیجان',
             'باغ\u200cملک'],
 'زنجان': ['زنجان', 'ابهر', 'خدابنده', 'خرمدره', 'طارم', 'ماهنشان', 'سلطانیه', 'آب\u200cبر', 'قیدار'],
 'سمنان': ['سمنان', 'شاهرود', 'دامغان', 'گرمسار', 'مهدی\u200cشهر', 'سرخه', 'میامی', 'آرادان', 'ایوانکی'],
 'سیستان و بلوچستان': ['زاهدان',
                       'زابل',
                       'چابهار',
                       'ایرانشهر',
                       'خاش',
                       'سراوان',
                       'کنارک',
                       'نیک\u200cشهر',
                       'میرجاوه',
                       'راسک',
                       'سرباز',
                       'فنوج',
                       'دلگان',
                       'زهک',
                       'هامون'],
 'فارس': ['شیراز',
          'مرودشت',
          'جهرم',
          'فسا',
          'لار',
          'کازرون',
          'آباده',
          'داراب',
          'فیروزآباد',
          'نورآباد',
          'لامرد',
          'نی\u200cریز',
          'استهبان',
          'اقلید',
          'ممسنی',
          'سپیدان',
          'زرین\u200cدشت',
          'گراش',
          'خنج',
          'بوانات',
          'ارسنجان',
          'سروستان',
          'کوار',
          'خرم\u200cبید',
          'رستم'],
 'قزوین': ['قزوین',
           'تاکستان',
           'آبیک',
           'الوند',
           'بوئین\u200cزهرا',
           'آوج',
           'محمدیه',
           'محمودآباد نمونه',
           'شال',
           'دانسفهان'],
 'قم': ['قم', 'کهک', 'جعفریه', 'دستجرد', 'سلفچگان', 'قنوات'],
 'کردستان': ['سنندج', 'سقز', 'بانه', 'مریوان', 'قروه', 'بیجار', 'کامیاران', 'دیواندره', 'دهگلان', 'سروآباد', 'صاحب'],
 'کرمان': ['کرمان',
           'رفسنجان',
           'سیرجان',
           'جیرفت',
           'بم',
           'زرند',
           'شهربابک',
           'کهنوج',
           'بافت',
           'راور',
           'بردسیر',
           'کوهبنان',
           'عنبرآباد',
           'رودبار جنوب',
           'فهرج',
           'منوجان',
           'رابر',
           'ارزوئیه',
           'قلعه\u200cگنج'],
 'کرمانشاه': ['کرمانشاه',
              'اسلام\u200cآباد غرب',
              'کنگاور',
              'سنقر',
              'هرسین',
              'پاوه',
              'جوانرود',
              'سرپل\u200cذهاب',
              'صحنه',
              'روانسر',
              'ثلاث باباجانی',
              'گیلانغرب',
              'قصرشیرین',
              'دالاهو'],
 'کهگیلویه و بویراحمد': ['یاسوج', 'دهدشت', 'دوگنبدان', 'لیکک', 'سی\u200cسخت', 'چرام', 'لنده', 'باشت', 'گچساران'],
 'گلستان': ['گرگان',
            'گنبد کاووس',
            'علی\u200cآباد کتول',
            'آق\u200cقلا',
            'بندر ترکمن',
            'کردکوی',
            'مینودشت',
            'آزادشهر',
            'رامیان',
            'کلاله',
            'گالیکش',
            'گمیشان',
            'مراوه\u200cتپه',
            'فاضل\u200cآباد'],
 'گیلان': ['رشت',
           'بندر انزلی',
           'لاهیجان',
           'لنگرود',
           'رودسر',
           'آستارا',
           'فومن',
           'صومعه\u200cسرا',
           'رودبار',
           'تالش',
           'ماسال',
           'شفت',
           'املش',
           'سیاهکل',
           'رضوانشهر',
           'آستانه اشرفیه',
           'خمام',
           'منجیل',
           'ماسوله',
           'کلاچای',
           'چابکسر',
           'حویق',
           'اسالم',
           'دیلمان'],
 'لرستان': ['خرم\u200cآباد',
            'بروجرد',
            'دورود',
            'الیگودرز',
            'کوهدشت',
            'نورآباد',
            'الشتر',
            'ازنا',
            'پلدختر',
            'رومشکان',
            'چگنی',
            'سپیددشت'],
 'مازندران': ['ساری',
              'آمل',
              'بابل',
              'قائم\u200cشهر',
              'بهشهر',
              'تنکابن',
              'نوشهر',
              'چالوس',
              'رامسر',
              'بابلسر',
              'محمودآباد',
              'فریدونکنار',
              'نکا',
              'جویبار',
              'نور',
              'کلاردشت',
              'سوادکوه',
              'گلوگاه',
              'عباس\u200cآباد',
              'رویان',
              'ایزدشهر',
              'بلده',
              'کیاسر'],
 'مرکزی': ['اراک', 'ساوه', 'خمین', 'محلات', 'دلیجان', 'شازند', 'تفرش', 'آشتیان', 'کمیجان', 'خنداب', 'فراهان', 'زرندیه'],
 'هرمزگان': ['بندرعباس',
             'قشم',
             'بندر لنگه',
             'میناب',
             'کیش',
             'حاجی\u200cآباد',
             'رودان',
             'پارسیان',
             'بستک',
             'جاسک',
             'سیریک',
             'بندر خمیر',
             'ابوموسی',
             'بندر کنگ',
             'دهبارز'],
 'همدان': ['همدان', 'ملایر', 'نهاوند', 'اسدآباد', 'تویسرکان', 'کبودرآهنگ', 'رزن', 'بهار', 'فامنین', 'لالجین'],
 'یزد': ['یزد', 'میبد', 'اردکان', 'بافق', 'مهریز', 'اشکذر', 'ابرکوه', 'تفت', 'خاتم', 'بهاباد', 'هرات', 'مروست']}


def _province_for_city(city):
    city = _normalize_location_text(city)
    matches = [
        province for province, cities in IRAN_CITY_DATA.items()
        if any(_normalize_location_text(item) == city for item in cities)
    ]
    # Some real cities share a name (for example, نورآباد in Fars and
    # Lorestan). Never guess a province when the name is ambiguous.
    return matches[0] if len(matches) == 1 else None


# ---------------------------------------------------------------------------
# Persistent settings.
# ---------------------------------------------------------------------------

_settings_lock = threading.Lock()
_settings_persist_lock = threading.RLock()
_settings = {
    'fullscreen_mode': False,
    'city_name': 'رشت',
    'city_province': 'گیلان',
    'city_display_name': 'Rasht',
    'city_query': 'Rasht, Gilan, Iran',
    'refresh_seconds': DEFAULT_WEATHER_REFRESH_SECONDS,
    'network_status': {
        'enabled': True,
        'show_connecting': True,
        'show_no_internet': True,
        'show_server_unavailable': True,
        'show_high_latency': True,
        'show_connection_error': True,
        'latency_threshold_ms': 1200,
    },
    'date_mode': 'jalali',
    'clock_format': '24h',
    'clock_enabled': True,
    'clock_show_seconds': True,
    # Appearance settings: all offsets are relative to the existing Party layout.
    'appearance': {
        'clock_x': 0,
        'clock_y': 0,
        'icon_x': 0,
        'icon_y': 0,
        'weekday_x': 0,
        'weekday_y': 0,
        'main_x': 0,
        'main_y': 0,
        'clock_scale': 0.60,
        'main_scale': 0.60,
        'icon_scale': 0.55,
        'weekday_scale': 0.43,
        'clock_align': 'right',
        'weekday_align': 'right',
        'clock_color': (1.0, 1.0, 1.0),
        # Digits have their own colors; clock_color is reserved for ':' only.
        'clock_hours_color': (1.0, 1.0, 1.0),
        'clock_minutes_color': (1.0, 1.0, 1.0),
        'clock_seconds_color': (1.0, 1.0, 1.0),
        'icon_color': (1.0, 1.0, 1.0),
        'sun_icon_color': (1.0, 1.0, 1.0),
        'moon_icon_color': (1.0, 1.0, 1.0),
        'weekday_color': (1.0, 1.0, 1.0),
        'main_color': (1.0, 1.0, 1.0),
        'weather_icon_color': (1.0, 1.0, 1.0),
        'settings_button_color': (0.05, 0.40, 0.50),
        'guide_text_color': (0.84, 0.86, 0.91),
        'separator_color': (1.0, 1.0, 1.0),
        'clock_color_brightness': 0.0,
        'icon_color_brightness': 0.0,
        'weekday_color_brightness': 0.0,
        'main_color_brightness': 0.0,
        'sun_color_brightness': 0.0,
        'moon_color_brightness': 0.0,
        'weather_icon_color_brightness': 0.0,
        'settings_button_color_brightness': 0.0,
        'guide_text_color_brightness': 0.0,
        'separator_color_brightness': 0.0,
        'clock_opacity': 1.0,
        'icon_opacity': 1.0,
        'weekday_opacity': 1.0,
        'main_opacity': 1.0,
        'settings_button_opacity': 1.0,
        'guide_text_opacity': 1.0,
        'separator_opacity': 1.0,
        'separator_length': 136,
        'separator_thickness': 0.35,
        'weather_icon_opacity': 1.0,
        'sun_icon_opacity': 1.0,
        'moon_icon_opacity': 1.0,
        'glass_enabled': False,
        'clock_glass': False,
        'icon_glass': False,
        'weekday_glass': False,
        'main_glass': False,
        'glass_opacity': 0.28,
        'glass_color': (0.18, 0.24, 0.34),
        'clock_shadow': False,
        'icon_shadow': False,
        'weekday_shadow': False,
        'main_shadow': False,
        'clock_shadow_color': (0.0, 0.0, 0.0), 'icon_shadow_color': (0.0, 0.0, 0.0),
        'weekday_shadow_color': (0.0, 0.0, 0.0), 'main_shadow_color': (0.0, 0.0, 0.0),
        'clock_shadow_opacity': 0.70, 'icon_shadow_opacity': 0.70,
        'weekday_shadow_opacity': 0.70, 'main_shadow_opacity': 0.70,
        'clock_shadow_blur': 2.0, 'icon_shadow_blur': 2.0,
        'weekday_shadow_blur': 2.0, 'main_shadow_blur': 2.0,
        'clock_shadow_distance': 2.0, 'icon_shadow_distance': 2.0,
        'weekday_shadow_distance': 2.0, 'main_shadow_distance': 2.0,
        'rainbow_enabled': False,
        'main_button_depth': 0.0,
        'rainbow_start_color': (0.20, 0.65, 1.0),
        'rainbow_middle_color': (0.65, 0.35, 1.0),
        'rainbow_end_color': (1.0, 0.25, 0.55),
        'rainbow_direction': 'top_down',
            'rainbow_speed': 1.0,
    },
    'weekday_format': 'full',
    'location_lat': None,
    'location_lon': None,
    'sun_icons_enabled': True,
    'sunrise_icon_time': '06:00',
    'sunset_icon_time': '18:00',
    'sun_day_icon_time': '09:00',
    'sunrise_icon_until': '06:30',
    'sunset_icon_until': '19:00',
    'sun_day_icon_until': '20:20',
    'moon_enabled': True,
    'moon_show_phase': True,
    'moon_show_illumination': True,
    'moon_phase_emojis': ['🌑','🌒','🌓','🌔','🌕','🌖','🌗','🌘'],
    'moon_phase_time': '20:20',
    'moon_phase_until': '06:00',
    'smart_display_enabled': True,
    'combined_rules': [],
    'smart_rules': {
        'night': True, 'rain': True, 'snow': True, 'thunderstorm': True,
        'hot': False, 'cold': False,
    },
    'smart_hot_threshold': 30,
    'smart_cold_threshold': 5,
    'smart_emojis': {
        'night': '🌙', 'rain': '🌧️', 'snow': '❄️', 'thunderstorm': '⛈️',
        'hot': '🔥', 'cold': '🥶',
    },
    'weather_icons': {
        'clear_day': '☀️',
        'clear_night': '🌙',
        'thunderstorm': '⛈️',
        'drizzle': '🌦️',
        'rain': '🌧️',
        'snow': '🌨️',
        'mist': '🌫️',
        'few_clouds': '🌤️',
        'cloudy': '☁️',
    },
}


def _valid_clock_time(value):
    try:
        hour, minute = str(value).strip().split(':', 1)
        hour = int(hour)
        minute = int(minute)
        return 0 <= hour <= 23 and 0 <= minute <= 59
    except (TypeError, ValueError):
        return False


def _clock_minutes(value, fallback):
    if not _valid_clock_time(value):
        value = fallback
    hour, minute = str(value).split(':', 1)
    return int(hour) * 60 + int(minute)


def _format_clock_input(value):
    if not _valid_clock_time(value):
        return '06:00'
    hour, minute = str(value).split(':', 1)
    return f'{int(hour):02d}:{int(minute):02d}'


def _settings_path():
    try:
        user_dir = ba.app.python_directory_user
        if user_dir:
            return os.path.join(user_dir, CLOCKCHAT_SETTINGS_FILE)
    except Exception:
        pass
    return os.path.join(os.getcwd(), CLOCKCHAT_SETTINGS_FILE)


def _config_settings_data():
    """Read this mod's settings from BombSquad's persistent AppConfig."""
    try:
        section = ba.app.config.get(CLOCKCHAT_CONFIG_SECTION, {})
        if isinstance(section, dict):
            return dict(section)
    except Exception as exc:
        print(f'ClockChat config read error: {exc}')
    return {}


def _coerce_bool(value, fallback=False):
    """Parse persisted booleans without treating the string 'false' as true."""
    if isinstance(value, bool):
        return value
    if isinstance(value, int) and value in (0, 1):
        return bool(value)
    if isinstance(value, str):
        normalized = value.strip().casefold()
        if normalized in ('true', '1', 'yes', 'on', 'enabled'):
            return True
        if normalized in ('false', '0', 'no', 'off', 'disabled', ''):
            return False
    return bool(fallback)


def _apply_loaded_settings(data):
    if not isinstance(data, dict):
        return False

    with _settings_lock:
        city_name = str(data.get('city_name') or '').strip()
        city_province = str(data.get('city_province') or '').strip()
        city_display_name = str(data.get('city_display_name') or '').strip()
        city_query = str(data.get('city_query') or '').strip()
        try:
            refresh = int(data.get('refresh_seconds', DEFAULT_WEATHER_REFRESH_SECONDS))
        except Exception:
            refresh = DEFAULT_WEATHER_REFRESH_SECONDS

        date_mode = str(data.get('date_mode') or 'jalali').strip().lower()
        if date_mode not in ('jalali', 'gregorian', 'hijri'):
            date_mode = 'jalali'

        clock_format = str(data.get('clock_format') or '24h').strip().lower()
        if clock_format not in ('12h', '24h'):
            clock_format = '24h'

        clock_enabled = _coerce_bool(data.get('clock_enabled', True), True)
        clock_show_seconds = _coerce_bool(data.get('clock_show_seconds', True), True)
        network_status = dict(_settings.get('network_status', {}))
        loaded_network_status = data.get('network_status')
        if isinstance(loaded_network_status, dict):
            for _network_key in ('enabled', 'show_connecting', 'show_no_internet',
                                 'show_server_unavailable', 'show_high_latency',
                                 'show_connection_error'):
                network_status[_network_key] = _coerce_bool(
                    loaded_network_status.get(_network_key, network_status.get(_network_key, True)),
                    bool(network_status.get(_network_key, True)))
        try:
            network_status['latency_threshold_ms'] = max(300, min(5000, int(
                network_status.get('latency_threshold_ms', 1200))))
        except (TypeError, ValueError, OverflowError):
            network_status['latency_threshold_ms'] = 1200

        default_appearance = dict(_settings.get('appearance', {}))
        loaded_appearance = data.get('appearance')
        if isinstance(loaded_appearance, dict):
            # Preserve dynamic per-icon settings too (for example
            # sun_item_sunrise_color and sun_item_sunrise_brightness).
            # These keys are created by the individual-icon editor and are
            # intentionally not part of the static defaults dictionary.
            default_appearance.update(loaded_appearance)
            # One-time split: preserve each existing brightness value for Color
        # Studio, then keep subsequent edits independent from Appearance-panel
        # controls. On a fresh install the legacy values are already 0% above.
        _studio_split_marker = 'color_studio_brightness_separated_v1'
        if not (isinstance(loaded_appearance, dict)
                and loaded_appearance.get(_studio_split_marker) is True):
            _studio_legacy_keys = (
                'clock_color_brightness', 'icon_color_brightness',
                'weekday_color_brightness', 'main_color_brightness',
                'sun_color_brightness', 'moon_color_brightness',
                'weather_icon_color_brightness',
                'settings_button_color_brightness',
                'guide_text_color_brightness', 'separator_color_brightness')
            for _legacy_key in _studio_legacy_keys:
                _new_key = 'color_studio_' + _legacy_key
                if _new_key not in default_appearance:
                    default_appearance[_new_key] = default_appearance.get(_legacy_key, 0.0)
            for _dynamic_key, _dynamic_value in tuple(default_appearance.items()):
                if (_dynamic_key.startswith(('sun_item_', 'moon_item_', 'weather_item_'))
                        and _dynamic_key.endswith('_brightness')):
                    _new_key = 'color_studio_' + _dynamic_key
                    if _new_key not in default_appearance:
                        default_appearance[_new_key] = _dynamic_value
            default_appearance[_studio_split_marker] = True
        # One-time migration for the Color Studio brightness baseline.
            # Existing installations start with every Color Studio brightness
            # at 0% (original selected color).  The migration flag is saved
            # with Appearance, so later launches preserve the user's choices
            # instead of forcing the values back to zero on every load.
        _studio_brightness_migration_key = 'color_studio_zero_baseline_v1'
        _studio_migration_already_done = (
            isinstance(loaded_appearance, dict)
            and loaded_appearance.get(_studio_brightness_migration_key) is True)
        if not _studio_migration_already_done:
            for _studio_brightness_key in (
                'clock_color_brightness', 'icon_color_brightness',
                'weekday_color_brightness', 'main_color_brightness',
                'sun_color_brightness', 'moon_color_brightness',
                'weather_icon_color_brightness',
                'settings_button_color_brightness',
                'guide_text_color_brightness', 'separator_color_brightness'):
                default_appearance[_studio_brightness_key] = 0.0
            # Per-icon Color Studio sliders also start at 0% on the one-time
            # baseline migration. Do not repeat this after the marker is saved.
            for _dynamic_key in tuple(default_appearance):
                if (_dynamic_key.startswith(('sun_item_', 'moon_item_', 'weather_item_'))
                        and _dynamic_key.endswith('_brightness')):
                    default_appearance[_dynamic_key] = 0.0
            default_appearance[_studio_brightness_migration_key] = True
        for key in ('clock_x', 'clock_y', 'icon_x', 'icon_y', 'weekday_x', 'weekday_y', 'main_x', 'main_y'):
            try:
                default_appearance[key] = max(-120, min(120, int(default_appearance.get(key, 0))))
            except (TypeError, ValueError):
                default_appearance[key] = 0
        for key, fallback in (('clock_scale', 0.60), ('icon_scale', 0.55), ('weekday_scale', 0.43), ('main_scale', 0.60)):
            try:
                default_appearance[key] = max(0.25, min(1.20, float(default_appearance.get(key, fallback))))
            except (TypeError, ValueError):
                default_appearance[key] = fallback
        for key in ('clock_align', 'weekday_align'):
            value = str(default_appearance.get(key, 'right')).lower()
            default_appearance[key] = value if value in ('left', 'center', 'right') else 'right'

        def _appearance_color(value, fallback=(1.0, 1.0, 1.0)):
            try:
                if isinstance(value, (list, tuple)) and len(value) == 3:
                    rgb = tuple(max(0.0, min(1.0, float(v))) for v in value)
                    return rgb
            except (TypeError, ValueError):
                pass
            return tuple(fallback)

        # New per-sun/per-moon colors inherit the existing icon color when
        # loading a config created before these controls existed.
        if not isinstance(loaded_appearance, dict) or 'sun_icon_color' not in loaded_appearance:
            default_appearance['sun_icon_color'] = default_appearance.get('icon_color', (1.0, 1.0, 1.0))
        if not isinstance(loaded_appearance, dict) or 'moon_icon_color' not in loaded_appearance:
            default_appearance['moon_icon_color'] = default_appearance.get('icon_color', (1.0, 1.0, 1.0))
        if not isinstance(loaded_appearance, dict) or 'weather_icon_color' not in loaded_appearance:
            default_appearance['weather_icon_color'] = default_appearance.get('main_color', (1.0, 1.0, 1.0))
        for key in ('clock_color', 'icon_color', 'sun_icon_color', 'moon_icon_color', 'weekday_color', 'main_color', 'weather_icon_color', 'settings_button_color', 'guide_text_color', 'separator_color'):
            default_appearance[key] = _appearance_color(default_appearance.get(key))
        # Independent time-segment colors; colons intentionally follow clock_color.
        for _segment_key in ('clock_hours_color', 'clock_minutes_color', 'clock_seconds_color'):
            # Never fall back to clock_color here: that key is only for colons.
            # Legacy configs without segment colors get neutral white instead.
            default_appearance[_segment_key] = _appearance_color(
                default_appearance.get(_segment_key, (1.0, 1.0, 1.0)))
        # Gradient stops may intentionally be Empty (None); keep that state
        # rather than silently replacing it with a fallback color.
        for key, fallback in (('rainbow_start_color', (0.20, 0.65, 1.0)),
                              ('rainbow_middle_color', (0.65, 0.35, 1.0)),
                              ('rainbow_end_color', (1.0, 0.25, 0.55))):
            value = default_appearance.get(key, fallback)
            default_appearance[key] = None if value is None else _appearance_color(value, fallback)
        default_appearance['rainbow_enabled'] = _coerce_bool(default_appearance.get('rainbow_enabled', False), False)
        try:
            default_appearance['main_button_depth'] = max(0.0, min(0.5, float(default_appearance.get('main_button_depth', 0.0))))
        except (TypeError, ValueError):
            default_appearance['main_button_depth'] = 0.0
        direction = str(default_appearance.get('rainbow_direction', 'top_down')).lower()
        default_appearance['rainbow_direction'] = direction if direction in ('top_down', 'bottom_up') else 'top_down'
        try:
            speed = float(default_appearance.get('rainbow_speed', 1.0))
            default_appearance['rainbow_speed'] = min((0.0, 0.5, 1.0, 1.5, 2.0), key=lambda v: abs(v - speed))
        except (TypeError, ValueError):
            default_appearance['rainbow_speed'] = 1.0
        for key in ('clock_opacity', 'icon_opacity', 'weekday_opacity', 'main_opacity',
                    'settings_button_opacity', 'guide_text_opacity', 'separator_opacity',
                    'weather_icon_opacity', 'sun_icon_opacity', 'moon_icon_opacity'):
            try:
                default_appearance[key] = max(0.0, min(1.0, float(default_appearance.get(key, 1.0))))
            except (TypeError, ValueError):
                default_appearance[key] = 1.0
        try:
            default_appearance['separator_length'] = max(60, min(160, int(default_appearance.get('separator_length', 136))))
        except (TypeError, ValueError, OverflowError):
            default_appearance['separator_length'] = 136
        try:
            default_appearance['separator_thickness'] = round(max(0.20, min(0.65, float(default_appearance.get('separator_thickness', 0.35)))), 2)
        except (TypeError, ValueError, OverflowError):
            default_appearance['separator_thickness'] = 0.35
        for key in ('clock_color_brightness', 'icon_color_brightness', 'weekday_color_brightness',
                    'main_color_brightness', 'sun_color_brightness', 'moon_color_brightness',
                    'weather_icon_color_brightness', 'settings_button_color_brightness',
                    'guide_text_color_brightness', 'separator_color_brightness'):
            try:
                default_appearance[key] = max(0.0, min(1.0, float(default_appearance.get(key, 0.0))))
            except (TypeError, ValueError):
                default_appearance[key] = 0.0
        default_appearance['glass_enabled'] = _coerce_bool(default_appearance.get('glass_enabled', False), False)
        for key in ('clock_glass', 'icon_glass', 'weekday_glass', 'main_glass'):
            default_appearance[key] = _coerce_bool(default_appearance.get(key, False), False)
        try:
            default_appearance['glass_opacity'] = max(0.0, min(1.0, float(default_appearance.get('glass_opacity', 0.28))))
        except (TypeError, ValueError):
            default_appearance['glass_opacity'] = 0.28
        default_appearance['glass_color'] = _appearance_color(default_appearance.get('glass_color', (0.18, 0.24, 0.34)), (0.18, 0.24, 0.34))
        for key in ('clock_shadow', 'icon_shadow', 'weekday_shadow', 'main_shadow'):
            default_appearance[key] = _coerce_bool(default_appearance.get(key, False), False)
        for target in ('clock', 'icon', 'weekday', 'main'):
            color_key = target + '_shadow_color'
            default_appearance[color_key] = _appearance_color(default_appearance.get(color_key, (0.0, 0.0, 0.0)), (0.0, 0.0, 0.0))
            for suffix, fallback, low, high in (('opacity', 0.70, 0.0, 1.0), ('blur', 2.0, 0.0, 8.0), ('distance', 2.0, 0.0, 12.0)):
                key = target + '_shadow_' + suffix
                try:
                    default_appearance[key] = max(low, min(high, float(default_appearance.get(key, fallback))))
                except (TypeError, ValueError):
                    default_appearance[key] = fallback

        weekday_format = str(data.get('weekday_format') or 'full').strip().lower()
        if weekday_format not in ('full', 'short'):
            weekday_format = 'full'

        sun_icons_enabled = _coerce_bool(data.get('sun_icons_enabled', True), True)
        sunrise_icon_time = str(data.get('sunrise_icon_time') or '06:00').strip()
        sunset_icon_time = str(data.get('sunset_icon_time') or '18:00').strip()
        sun_day_icon_time = str(data.get('sun_day_icon_time') or '09:00').strip()
        sunrise_icon_until = str(data.get('sunrise_icon_until') or '06:30').strip()
        sunset_icon_until = str(data.get('sunset_icon_until') or '19:00').strip()
        sun_day_icon_until = str(data.get('sun_day_icon_until') or '20:20').strip()
        if not _valid_clock_time(sunrise_icon_time):
            sunrise_icon_time = '06:00'
        if not _valid_clock_time(sunset_icon_time):
            sunset_icon_time = '18:00'
        if not _valid_clock_time(sun_day_icon_time):
            sun_day_icon_time = '09:00'
        if not _valid_clock_time(sunrise_icon_until): sunrise_icon_until = '06:30'
        if not _valid_clock_time(sunset_icon_until): sunset_icon_until = '19:00'
        if not _valid_clock_time(sun_day_icon_until): sun_day_icon_until = '20:20'

        moon_enabled = _coerce_bool(data.get('moon_enabled', True), True)
        moon_show_phase = _coerce_bool(data.get('moon_show_phase', True), True)
        moon_show_illumination = _coerce_bool(data.get('moon_show_illumination', True), True)
        moon_phase_time = str(data.get('moon_phase_time') or data.get('moon_phase_from') or '20:20').strip()
        moon_phase_until = str(data.get('moon_phase_until') or '06:00').strip()
        if not _valid_clock_time(moon_phase_time):
            moon_phase_time = '20:20'
        if not _valid_clock_time(moon_phase_until):
            moon_phase_until = '06:00'
        loaded_moon_emojis = data.get('moon_phase_emojis')
        default_moon_emojis = list(_settings.get('moon_phase_emojis', ['🌑','🌒','🌓','🌔','🌕','🌖','🌗','🌘']))
        if isinstance(loaded_moon_emojis, (list, tuple)) and len(loaded_moon_emojis) == 8:
            cleaned = [str(v).strip() for v in loaded_moon_emojis]
            if all(cleaned):
                default_moon_emojis = cleaned
        smart_display_enabled = _coerce_bool(data.get('smart_display_enabled', True), True)
        default_smart_rules = dict(_settings.get('smart_rules', {}))
        loaded_smart_rules = data.get('smart_rules')
        if isinstance(loaded_smart_rules, dict):
            for key in default_smart_rules:
                default_smart_rules[key] = _coerce_bool(loaded_smart_rules.get(key, default_smart_rules[key]), default_smart_rules[key])
        default_smart_emojis = dict(_settings.get('smart_emojis', {}))
        loaded_smart_emojis = data.get('smart_emojis')
        if isinstance(loaded_smart_emojis, dict):
            for key in default_smart_emojis:
                value = str(loaded_smart_emojis.get(key) or '').strip()
                if value:
                    default_smart_emojis[key] = value
        try:
            smart_hot_threshold = float(data.get('smart_hot_threshold', 30))
            if not math.isfinite(smart_hot_threshold) or not -80 <= smart_hot_threshold <= 80:
                raise ValueError('invalid hot threshold')
        except (TypeError, ValueError, OverflowError):
            smart_hot_threshold = 30.0
        try:
            smart_cold_threshold = float(data.get('smart_cold_threshold', 5))
            if not math.isfinite(smart_cold_threshold) or not -80 <= smart_cold_threshold <= 80:
                raise ValueError('invalid cold threshold')
        except (TypeError, ValueError, OverflowError):
            smart_cold_threshold = 5.0
        if smart_hot_threshold <= smart_cold_threshold:
            smart_hot_threshold, smart_cold_threshold = 30.0, 5.0

        default_weather_icons = dict(_settings.get('weather_icons', {}))
        loaded_weather_icons = data.get('weather_icons')
        if isinstance(loaded_weather_icons, dict):
            for key in default_weather_icons:
                value = str(loaded_weather_icons.get(key) or '').strip()
                if value:
                    default_weather_icons[key] = value
        weather_icons = default_weather_icons

        try:
            location_lat = float(data.get('location_lat')) if data.get('location_lat') is not None else None
        except (TypeError, ValueError):
            location_lat = None
        try:
            location_lon = float(data.get('location_lon')) if data.get('location_lon') is not None else None
        except (TypeError, ValueError):
            location_lon = None

        # Built-in cities are identified by their picker province. Custom
        # OpenWeather results are identified by their validated Iranian
        # coordinates, which are persisted with the selected city. Keep those
        # custom locations across restarts instead of forcing them back to Rasht.
        is_builtin_city = bool(city_name and _province_for_city(city_name))
        if is_builtin_city:
            # Built-in picker identity is authoritative; never reuse coordinates
            # left behind by a previously selected custom location.
            location_lat = None
            location_lon = None
        valid_custom_coordinates = (
            location_lat is not None
            and location_lon is not None
            and 24.0 <= location_lat <= 40.5
            and 43.5 <= location_lon <= 64.5
        )
        if city_name and not is_builtin_city and not valid_custom_coordinates:
            city_name = 'رشت'
            city_province = 'گیلان'
            city_display_name = 'Rasht'
            city_query = 'رشت, گیلان, ایران'
            location_lat = None
            location_lon = None

        if city_name:
            _settings['city_name'] = city_name
        # Clear an old built-in province when restoring a custom city whose
        # geocoder result has no state/region value.
        _settings['city_province'] = city_province

        # For built-in cities, reconstruct the query from the saved city/province
        # when possible.  This prevents an old/stale OpenWeather id from forcing
        # the wrong location after a restart.
        province = (
            city_province
            if city_province and city_name in IRAN_CITY_DATA.get(city_province, [])
            else (_province_for_city(city_name) if city_name else None)
        )
        if province:
            _settings['city_province'] = province
            # Restore the original all-city query structure.  English is only
            # a display choice; it must not replace the selected city's identity.
            english_city = _city_search_alias(city_name) or _english_city_fallback(city_name)
            _settings['city_query'] = f'{city_name}, {province}, Iran'
            # Display name is always English for built-in cities.
            # Never trust a stale API/legacy display value such as Iran Khvah.
            _settings['city_display_name'] = english_city
        else:
            if city_display_name:
                _settings['city_display_name'] = city_display_name
            if city_query:
                _settings['city_query'] = city_query

        _settings['refresh_seconds'] = max(
            WEATHER_REFRESH_MIN_SECONDS,
            min(WEATHER_REFRESH_MAX_SECONDS,
                round(refresh / WEATHER_REFRESH_STEP_SECONDS) * WEATHER_REFRESH_STEP_SECONDS),
        )
        _settings['date_mode'] = date_mode
        _settings['clock_format'] = clock_format
        _settings['clock_enabled'] = clock_enabled
        _settings['clock_show_seconds'] = clock_show_seconds
        _settings['network_status'] = network_status
        _settings['appearance'] = default_appearance
        _settings['weekday_format'] = weekday_format
        _settings['location_lat'] = location_lat
        _settings['location_lon'] = location_lon
        _settings['sun_icons_enabled'] = sun_icons_enabled
        _settings['sunrise_icon_time'] = sunrise_icon_time
        _settings['sunset_icon_time'] = sunset_icon_time
        _settings['sun_day_icon_time'] = sun_day_icon_time
        _settings['sunrise_icon_until'] = sunrise_icon_until
        _settings['sunset_icon_until'] = sunset_icon_until
        _settings['sun_day_icon_until'] = sun_day_icon_until
        _settings['weather_icons'] = weather_icons
        _settings['moon_enabled'] = moon_enabled
        _settings['moon_show_phase'] = moon_show_phase
        _settings['moon_show_illumination'] = moon_show_illumination
        _settings['moon_phase_emojis'] = default_moon_emojis
        _settings['moon_phase_time'] = moon_phase_time
        _settings['moon_phase_until'] = moon_phase_until
        _settings['smart_display_enabled'] = smart_display_enabled
        _settings['smart_rules'] = default_smart_rules
        _settings['smart_hot_threshold'] = smart_hot_threshold
        _settings['smart_cold_threshold'] = smart_cold_threshold
        _settings['smart_emojis'] = default_smart_emojis
        _settings['fullscreen_mode'] = _coerce_bool(data.get('fullscreen_mode', _settings.get('fullscreen_mode', False)), False)
    return bool(city_name or city_display_name or city_query)


def _load_settings():
    # Keep the per-mod JSON file as the primary source.  Earlier builds could
    # leave an old/default AppConfig section behind; preferring that section
    # on restart could silently restore Rasht even after the user had selected
    # another city.  AppConfig remains a secondary persistent backup.
    file_loaded = False
    try:
        path = _settings_path()
        if os.path.exists(path):
            with open(path, 'r', encoding='utf-8') as f:
                file_data = json.load(f)
            file_loaded = _apply_loaded_settings(file_data)
    except Exception as exc:
        print(f'ClockChat settings file load error: {exc}')

    config_data = _config_settings_data()
    if not file_loaded:
        _apply_loaded_settings(config_data)

    # Keep both stores synchronized once a valid saved state is available.
    try:
        with _settings_lock:
            data = dict(_settings)
        if file_loaded:
            ba.app.config[CLOCKCHAT_CONFIG_SECTION] = dict(data)
            ba.app.config.commit()
        # Keep the one-time Color Studio baseline migration durable in the
        # mod-owned JSON file as well as AppConfig, including config-only
        # first launches.
        if file_loaded or config_data:
            _write_settings_json(data)
    except Exception as exc:
        print(f'ClockChat settings sync error: {exc}')


def _write_settings_json(data):
    """Atomically write a complete settings snapshot without overlapping writers."""
    with _settings_persist_lock:
        path = _settings_path()
        temp_path = path + '.clockchat-save-tmp'
        try:
            parent_dir = os.path.dirname(path)
            if parent_dir:
                os.makedirs(parent_dir, exist_ok=True)
            serialized = json.dumps(data, ensure_ascii=False, indent=2)
            with open(temp_path, 'w', encoding='utf-8') as f:
                f.write(serialized)
                f.flush()
                os.fsync(f.fileno())
            os.replace(temp_path, path)
            return True
        except Exception as exc:
            print(f'ClockChat settings JSON save error: {exc}')
            try:
                if os.path.exists(temp_path):
                    os.remove(temp_path)
            except Exception:
                pass
            return False


def _save_settings():
    with _settings_persist_lock:
        with _settings_lock:
            data = json.loads(json.dumps(_settings, ensure_ascii=False))

        # Central audit point: captures saved changes from every settings panel,
        # including nested Appearance fields and edits made before pressing Save.
        try:
            _cc_record_settings_changes(data)
        except Exception:
            pass

        # Write the mod-owned file immediately. AppConfig.commit() is asynchronous,
        # so relying on it alone can leave a freshly changed city/refresh behind
        # during a fast app restart.
        _write_settings_json(data)

        def commit_settings():
            try:
                ba.app.config[CLOCKCHAT_CONFIG_SECTION] = dict(data)
                ba.app.config.commit()
            except Exception as exc:
                print(f'ClockChat AppConfig save error: {exc}')

        try:
            if ba.in_logic_thread():
                commit_settings()
            else:
                # Weather fetches happen on a worker thread; move the AppConfig
                # mutation/commit onto BombSquad's logic thread.
                ba.pushcall(commit_settings, from_other_thread=True)
        except Exception as exc:
            print(f'ClockChat settings save dispatch error: {exc}')
            _write_settings_json(data)


def _save_settings_transactionally(data):
    """Persist a complete settings snapshot or restore both saved stores.

    Used by the main Appearance Save button. The JSON file is written through
    a temporary file and atomically replaced; if AppConfig persistence raises,
    the previous JSON bytes and AppConfig section are restored best-effort.
    Raises on failure so callers never mistake a failed save for success.
    """
    with _settings_persist_lock:
        path = _settings_path()
        temp_path = path + '.appearance-save-tmp'
        had_file = os.path.isfile(path)
        old_file_bytes = None
        if had_file:
            with open(path, 'rb') as old_file:
                old_file_bytes = old_file.read()

        config = ba.app.config
        try:
            had_config_section = CLOCKCHAT_CONFIG_SECTION in config
        except Exception:
            had_config_section = True
        try:
            old_config_section = json.loads(json.dumps(
                config.get(CLOCKCHAT_CONFIG_SECTION, {}), ensure_ascii=False))
        except Exception:
            old_config_section = {}

        serialized = json.dumps(data, ensure_ascii=False, indent=2)
        try:
            parent_dir = os.path.dirname(path)
            if parent_dir:
                os.makedirs(parent_dir, exist_ok=True)
            with open(temp_path, 'w', encoding='utf-8') as temp_file:
                temp_file.write(serialized)
                temp_file.flush()
                os.fsync(temp_file.fileno())
            os.replace(temp_path, path)

            try:
                config[CLOCKCHAT_CONFIG_SECTION] = dict(data)
                config.commit()
            except Exception:
                # Revert the file first, using the same atomic-replace pattern.
                try:
                    if had_file and old_file_bytes is not None:
                        rollback_path = path + '.appearance-rollback-tmp'
                        with open(rollback_path, 'wb') as rollback_file:
                            rollback_file.write(old_file_bytes)
                            rollback_file.flush()
                            os.fsync(rollback_file.fileno())
                        os.replace(rollback_path, path)
                    else:
                        try:
                            os.remove(path)
                        except FileNotFoundError:
                            pass
                except Exception as rollback_exc:
                    print(f'ClockChat Appearance JSON rollback error: {rollback_exc}')

                # Restore the previous in-memory AppConfig section and try to persist it.
                try:
                    if had_config_section:
                        config[CLOCKCHAT_CONFIG_SECTION] = old_config_section
                    else:
                        try:
                            del config[CLOCKCHAT_CONFIG_SECTION]
                        except Exception:
                            config[CLOCKCHAT_CONFIG_SECTION] = old_config_section
                    config.commit()
                except Exception as rollback_exc:
                    print(f'ClockChat Appearance AppConfig rollback error: {rollback_exc}')
                raise

            try:
                _cc_record_settings_changes(data)
            except Exception:
                pass
            return True
        except Exception:
            try:
                if os.path.exists(temp_path):
                    os.remove(temp_path)
            except Exception:
                pass
            raise


# NOTE: _load_settings() must run only after _city_search_alias() is defined.
# Earlier builds invoked it during module import too early, causing: 
# NameError: name '_city_search_alias' is not defined


# ---------------------------------------------------------------------------
# Live weather state.
# ---------------------------------------------------------------------------

_weather_lock = threading.Lock()
_network_status_lock = threading.Lock()
_network_status = {
    'state': 'connecting',
    'latency_ms': None,
    'checked_at': None,
    'detail': '',
}
_network_probe_lock = threading.Lock()
_network_probe_inflight = False
_NETWORK_STATUS_GLYPHS = {
    'connecting': '◌',
    'no_internet': '⊗',
    'server_unavailable': '⊘',
    'high_latency': '⏱',
    'connection_error': '⚠',
}


def _network_status_snapshot():
    with _network_status_lock:
        return dict(_network_status)


def _set_network_status(state, latency_ms=None, detail=''):
    if state not in ('connecting', 'online', 'no_internet', 'server_unavailable',
                     'high_latency', 'connection_error'):
        state = 'connection_error'
    try:
        latency_ms = None if latency_ms is None else max(0.0, float(latency_ms))
    except (TypeError, ValueError, OverflowError):
        latency_ms = None
    with _network_status_lock:
        _network_status.update({
            'state': state,
            'latency_ms': latency_ms,
            'checked_at': time.time(),
            'detail': str(detail or '')[:240],
        })


def _network_status_glyph():
    settings = _current_settings().get('network_status', {}) or {}
    if not _coerce_bool(settings.get('enabled', True), True):
        return ''
    state = _network_status_snapshot().get('state', 'connecting')
    flag = {
        'connecting': 'show_connecting',
        'no_internet': 'show_no_internet',
        'server_unavailable': 'show_server_unavailable',
        'high_latency': 'show_high_latency',
        'connection_error': 'show_connection_error',
    }.get(state)
    if flag is None or not _coerce_bool(settings.get(flag, True), True):
        return ''
    return _NETWORK_STATUS_GLYPHS.get(state, '')


def _probe_public_internet():
    """Check TCP reachability to independent public endpoints.

    This is a connectivity test, not an ICMP ping. Multiple endpoints reduce
    false offline results when one resolver or route is filtered.
    """
    endpoints = (('1.1.1.1', 443), ('8.8.8.8', 443), ('example.com', 443))
    errors = []
    for host, port in endpoints:
        started = time.monotonic()
        try:
            with socket.create_connection((host, port), timeout=1.5):
                return True, (time.monotonic() - started) * 1000.0, ''
        except (OSError, socket.timeout) as exc:
            errors.append(f'{host}: {exc}')
        except Exception as exc:
            errors.append(f'{host}: {exc}')
    return False, None, '; '.join(errors)[:240]


def _network_probe_worker():
    global _network_probe_inflight
    try:
        settings = _current_settings().get('network_status', {}) or {}
        if not _coerce_bool(settings.get('enabled', True), True):
            return
        online, latency_ms, detail = _probe_public_internet()
        if not online:
            # Keep an online/high-latency state only when OpenWeather itself
            # succeeded recently. Otherwise the failed public TCP checks mean
            # connectivity is currently unavailable.
            current_state = _network_status_snapshot().get('state')
            with _weather_lock:
                last_weather_update = _weather_data.get('last_updated')
            try:
                weather_is_recent = (
                    last_weather_update is not None
                    and abs(time.time() - float(last_weather_update)) <= 600.0
                )
            except (TypeError, ValueError, OverflowError):
                weather_is_recent = False
            if not (current_state in ('online', 'high_latency') and weather_is_recent):
                _set_network_status('no_internet', None, detail)
            return
        threshold = int(settings.get('latency_threshold_ms', 1200) or 1200)
        current = _network_status_snapshot().get('state')
        # Do not erase an application-server failure with a generic internet pass.
        if current in ('connecting', 'no_internet', 'online'):
            state = 'high_latency' if latency_ms is not None and latency_ms >= threshold else 'online'
            _set_network_status(state, latency_ms, 'Public TCP connectivity check')
        else:
            with _network_status_lock:
                _network_status['latency_ms'] = latency_ms
                _network_status['checked_at'] = time.time()
    except Exception as exc:
        _set_network_status('connection_error', None, str(exc))
    finally:
        with _network_probe_lock:
            _network_probe_inflight = False


def _start_network_probe():
    global _network_probe_inflight
    settings = _current_settings().get('network_status', {}) or {}
    if not _coerce_bool(settings.get('enabled', True), True):
        return
    with _network_probe_lock:
        if _network_probe_inflight:
            return
        _network_probe_inflight = True
    try:
        threading.Thread(target=_network_probe_worker, name='ClockChatNetworkProbe',
                         daemon=True).start()
    except Exception:
        with _network_probe_lock:
            _network_probe_inflight = False
        raise


_weather_data = {
    'temperature': None,
    'weather_code': None,
    'condition_text': '',
    'is_day': None,
    'location_name': 'Rasht',
    'last_updated': None,
    'error': None,
    'offline': False,
}
_weather_request_token = 0
_weather_next_due = 0.0
_weather_due_lock = threading.Lock()
_city_search_request_token = 0
_city_search_token_lock = threading.Lock()


def _bump_city_search_token():
    global _city_search_request_token
    with _city_search_token_lock:
        _city_search_request_token += 1
        return _city_search_request_token


def _is_current_city_search(token):
    with _city_search_token_lock:
        return token == _city_search_request_token


def _current_settings():
    with _settings_lock:
        return dict(_settings)


def _set_weather_timer_due(delay_seconds=None):
    global _weather_next_due
    if delay_seconds is None:
        delay_seconds = _current_settings()['refresh_seconds']
    with _weather_due_lock:
        _weather_next_due = time.monotonic() + max(
            WEATHER_REFRESH_MIN_SECONDS, float(delay_seconds)
        )


def _set_weather_timer_due_if_current(request_token):
    """Advance the refresh timer only if this request is still authoritative."""
    global _weather_next_due
    refresh_seconds = _current_settings()['refresh_seconds']
    with _weather_due_lock:
        if request_token is not None and request_token != _weather_request_token:
            return False
        _weather_next_due = time.monotonic() + max(
            WEATHER_REFRESH_MIN_SECONDS, float(refresh_seconds)
        )
        return True


def _bump_weather_token():
    global _weather_request_token
    with _weather_due_lock:
        _weather_request_token += 1
        return _weather_request_token


def _openweather_request(path, params):
    api_key = _get_openweather_api_key()
    if not api_key:
        raise RuntimeError(
            'OpenWeather API key is missing or unreadable. Check the embedded key data in ClockChat Mod.'
        )
    query = urllib.parse.urlencode(dict(params, appid=api_key))
    url = 'https://api.openweathermap.org/' + path + '?' + query
    req = urllib.request.Request(
        url,
        headers={'User-Agent': 'BombSquad-ClockChat-Mod/2.0'},
    )
    # urllib uses the platform's trusted CA store by default. Do not retry with
    # certificate verification disabled; surface the original network/TLS error.
    with urllib.request.urlopen(req, timeout=12) as response:
        return json.loads(response.read().decode('utf-8'))


def _normalize_location_text(value):
    value = str(value or '').strip().lower()
    value = value.replace('ي', 'ی').replace('ك', 'ک')
    value = value.replace('\u200c', ' ')
    value = ' '.join(value.split())
    return value


def _province_english_name(province):
    return {
        'آذربایجان شرقی': 'East Azerbaijan',
        'آذربایجان غربی': 'West Azerbaijan',
        'اردبیل': 'Ardabil',
        'اصفهان': 'Isfahan',
        'البرز': 'Alborz',
        'ایلام': 'Ilam',
        'بوشهر': 'Bushehr',
        'تهران': 'Tehran',
        'چهارمحال و بختیاری': 'Chaharmahal and Bakhtiari',
        'خراسان جنوبی': 'South Khorasan',
        'خراسان رضوی': 'Razavi Khorasan',
        'خراسان شمالی': 'North Khorasan',
        'خوزستان': 'Khuzestan',
        'زنجان': 'Zanjan',
        'سمنان': 'Semnan',
        'سیستان و بلوچستان': 'Sistan and Baluchestan',
        'فارس': 'Fars',
        'قزوین': 'Qazvin',
        'قم': 'Qom',
        'کردستان': 'Kurdistan',
        'کرمان': 'Kerman',
        'کرمانشاه': 'Kermanshah',
        'کهگیلویه و بویراحمد': 'Kohgiluyeh and Boyer-Ahmad',
        'گلستان': 'Golestan',
        'گیلان': 'Gilan',
        'لرستان': 'Lorestan',
        'مازندران': 'Mazandaran',
        'مرکزی': 'Markazi',
        'هرمزگان': 'Hormozgan',
        'همدان': 'Hamadan',
        'یزد': 'Yazd',
    }.get(province, '')


def _english_city_fallback(city_name):
    """Return an ASCII/English-letter display name for any picker city.

    This is display-only.  It never changes the stored Persian city identity
    or the OpenWeather query.  Known/common city names are handled by the alias
    table below; the fallback guarantees that even an unmapped city cannot
    appear in Persian on the main screen.
    """
    text = str(city_name or '').strip()
    if not text:
        return 'Rasht'

    # Persian/Arabic letter transliteration for the less common cities.
    replacements = {
        'آ': 'A', 'ا': 'a', 'ب': 'b', 'پ': 'p', 'ت': 't', 'ث': 's',
        'ج': 'j', 'چ': 'ch', 'ح': 'h', 'خ': 'kh', 'د': 'd', 'ذ': 'z',
        'ر': 'r', 'ز': 'z', 'ژ': 'zh', 'س': 's', 'ش': 'sh', 'ص': 's',
        'ض': 'z', 'ط': 't', 'ظ': 'z', 'ع': '', 'غ': 'gh', 'ف': 'f',
        'ق': 'q', 'ک': 'k', 'گ': 'g', 'ل': 'l', 'م': 'm', 'ن': 'n',
        'و': 'v', 'ه': 'h', 'ی': 'y', 'ي': 'y', 'ئ': 'y', 'ء': '',
        'ة': 'h', 'ۀ': 'h', 'ك': 'k', 'ى': 'a', '‌': ' ',
    }
    out = ''.join(replacements.get(ch, ch) for ch in text)
    out = ' '.join(out.split())
    # Keep only Latin letters, numbers, spaces and the normal hyphen.
    out = ''.join(ch for ch in out if ch.isascii() and (ch.isalnum() or ch in ' -'))
    out = ' '.join(out.split()).strip(' -')
    return out or 'City'


def _city_search_alias(city_name):
    # OpenWeather understands many Persian names directly. These aliases cover
    # common names where its search index is prone to returning an unrelated
    # Iranian locality instead.
    return {
        'ایلام': 'Ilam',
        'رشت': 'Rasht',
        'بندر انزلی': 'Bandar Anzali',
        'تبریز': 'Tabriz',
        'ارومیه': 'Urmia',
        'اردبیل': 'Ardabil',
        'اصفهان': 'Isfahan',
        'کرج': 'Karaj',
        'تهران': 'Tehran',
        'مشهد': 'Mashhad',
        'اهواز': 'Ahvaz',
        'شیراز': 'Shiraz',
        'قم': 'Qom',
        'قزوین': 'Qazvin',
        'زنجان': 'Zanjan',
        'ساری': 'Sari',
        'بابل': 'Babol',
        'آمل': 'Amol',
        'نوشهر': 'Nowshahr',
        'چالوس': 'Chalus',
        'لاهیجان': 'Lahijan',
        'انزلی': 'Bandar Anzali',
        'سنندج': 'Sanandaj',
        'کرمانشاه': 'Kermanshah',
        'همدان': 'Hamedan',
        'یزد': 'Yazd',
        'کرمان': 'Kerman',
        'بندرعباس': 'Bandar Abbas',
        'رشتخوار': 'Roshtkhar',
        'بیرجند': 'Birjand',
        'زاهدان': 'Zahedan',
        'چابهار': 'Chabahar',
        'خرم‌آباد': 'Khorramabad',
        'خرم آباد': 'Khorramabad',
        'بروجرد': 'Borujerd',
        'دزفول': 'Dezful',
        'آبادان': 'Abadan',
        'بندر ماهشهر': 'Bandar Mahshahr',
        'بوشهر': 'Bushehr',
        'کاشان': 'Kashan',
        'نجف‌آباد': 'Najafabad',
        'نجف آباد': 'Najafabad',
        'شاهین‌شهر': 'Shahin Shahr',
        'شاهین شهر': 'Shahin Shahr',
        'مرند': 'Marand',
        'مراغه': 'Maragheh',
        'میانه': 'Mianeh',
        'اهر': 'Ahar',
        'خوی': 'Khoy',
        'مهاباد': 'Mahabad',
        'بوکان': 'Bukan',
        'سلماس': 'Salmas',
        'ماکو': 'Maku',
        'مریوان': 'Marivan',
        'سقز': 'Saqqez',
        'بانه': 'Baneh',
        'گرگان': 'Gorgan',
        'گنبد کاووس': 'Gonbad-e Kavus',
        'رودسر': 'Rudsar',
        'آستارا': 'Astara',
        'فومن': 'Fuman',
        'لنگرود': 'Langarud',
        'تالش': 'Talesh',
        'ماسال': 'Masal',
        'شفت': 'Shaft',
        'صومعه‌سرا': 'Sowmeeh Sara',
        'صومعه سرا': 'Sowmeeh Sara',
        'لاهیجان': 'Lahijan',
        'رودبار': 'Rudbar',
        'قائم‌شهر': 'Qaem Shahr',
        'قائم شهر': 'Qaem Shahr',
        'رامسر': 'Ramsar',
        'تنکابن': 'Tonekabon',
        'بهشهر': 'Behshahr',
        'نکا': 'Neka',
        'نور': 'Nur',
        'بجنورد': 'Bojnurd',
        'شیروان': 'Shirvan',
        'اسفراین': 'Esfarayen',
        'طبس': 'Tabas',
        'نیشابور': 'Neyshabur',
        'سبزوار': 'Sabzevar',
        'تربت حیدریه': 'Torbat-e Heydarieh',
        'تربت‌حیدریه': 'Torbat-e Heydarieh',
        'قوچان': 'Quchan',
        'کاشمر': 'Kashmar',
        'تایباد': 'Taybad',
        'گناباد': 'Gonabad',
        'شهرکرد': 'Shahrekord',
        'بروجن': 'Borujen',
        'فارسان': 'Farsan',
        'لردگان': 'Lordegan',
        'یاسوج': 'Yasuj',
        'دهدشت': 'Dehdasht',
        'دوگنبدان': 'Dogonbadan',
        'ایذه': 'Izeh',
        'مسجدسلیمان': 'Masjed Soleyman',
        'مسجد سلیمان': 'Masjed Soleyman',
        'شوشتر': 'Shushtar',
        'شوش': 'Shush',
        'رامهرمز': 'Ramhormoz',
        'بهبهان': 'Behbahan',
        'اندیمشک': 'Andimeshk',
        'دزفول': 'Dezful',
        'شوشتر': 'Shushtar',
        'زنجان': 'Zanjan',
        'ابهر': 'Abhar',
        'خرمدره': 'Khodabandeh',
        'سمنان': 'Semnan',
        'شاهرود': 'Shahroud',
        'دامغان': 'Damghan',
        'گرمسار': 'Garmsar',
        'شاهرود': 'Shahroud',
        'زاهدان': 'Zahedan',
        'زابل': 'Zabol',
        'ایرانشهر': 'Iranshahr',
        'خاش': 'Khash',
        'سراوان': 'Saravan',
        'شیراز': 'Shiraz',
        'مرودشت': 'Marvdasht',
        'جهرم': 'Jahrom',
        'فسا': 'Fasa',
        'لار': 'Lar',
        'کازرون': 'Kazerun',
        'داراب': 'Darab',
        'فیروزآباد': 'Firuzabad',
        'لامرد': 'Lamerd',
        'قزوین': 'Qazvin',
        'تاکستان': 'Takestan',
        'آبیک': 'Abyek',
        'قم': 'Qom',
        'سنندج': 'Sanandaj',
        'بیجار': 'Bijar',
        'قروه': 'Qorveh',
        'کرمان': 'Kerman',
        'رفسنجان': 'Rafsanjan',
        'سیرجان': 'Sirjan',
        'جیرفت': 'Jiroft',
        'بم': 'Bam',
        'زرند': 'Zarand',
        'شهربابک': 'Shahr-e Babak',
        'بافت': 'Baft',
        'کرمانشاه': 'Kermanshah',
        'اسلام‌آباد غرب': 'Islamabad-e Gharb',
        'اسلام آباد غرب': 'Islamabad-e Gharb',
        'پاوه': 'Paveh',
        'جوانرود': 'Javanrud',
        'صحنه': 'Sahneh',
        'قصرشیرین': 'Qasr-e Shirin',
        'گرگان': 'Gorgan',
        'آزادشهر': 'Azadshahr',
        'مینودشت': 'Minudasht',
        'گالیکش': 'Galikesh',
        'یزد': 'Yazd',
        'میبد': 'Meybod',
        'اردکان': 'Ardakan',
        'بافق': 'Bafq',
        'مهریز': 'Mehriz',
        'تفت': 'Taft',
    }.get(city_name)


# Load persisted settings only after all helpers used by _apply_loaded_settings
# (including _city_search_alias) have been defined.
_load_settings()
with _settings_lock:
    if not _settings.get('city_display_name'):
        _settings['city_display_name'] = _settings.get('city_name') or 'Rasht'



def _resolve_openweather_location(city_name, province):
    """Resolve only an exact city match inside Iran; otherwise fail closed."""
    city_name = str(city_name or '').strip()
    province = str(province or '').strip()
    if not city_name:
        return None

    alias = _city_search_alias(city_name)
    expected_names = {
        _normalize_location_text(city_name),
        _normalize_location_text(alias),
    }
    expected_names.discard('')
    province_en = _province_english_name(province)
    queries = []
    if alias and province_en:
        queries.append(f'{alias}, {province_en}, IR')
    if alias:
        queries.append(f'{alias}, IR')
    if province:
        queries.append(f'{city_name}, {province}, IR')
    queries.append(city_name)

    seen = set()
    for qvalue in queries:
        qnorm = _normalize_location_text(qvalue)
        if not qnorm or qnorm in seen:
            continue
        seen.add(qnorm)
        try:
            results = _openweather_request('geo/1.0/direct', {
                'q': qvalue,
                'limit': 5,
            }) or []
        except Exception:
            continue
        if not isinstance(results, list):
            continue
        for loc in results:
            if not isinstance(loc, dict):
                continue
            # Missing country is not proof that a result is in Iran.
            if str(loc.get('country') or '').upper() != 'IR':
                continue
            if _normalize_location_text(loc.get('name')) not in expected_names:
                continue
            try:
                lat = float(loc.get('lat'))
                lon = float(loc.get('lon'))
            except (TypeError, ValueError):
                continue
            if not (math.isfinite(lat) and math.isfinite(lon)):
                continue
            # Geographic guard for Iran, including its southern islands.
            if not (24.0 <= lat <= 40.5 and 44.0 <= lon <= 64.5):
                continue
            return loc
    return None


def _parse_openweather_coordinates(value):
    """Return a validated (lat, lon) pair, or None for ordinary city text."""
    if not isinstance(value, str):
        return None
    parts = value.split(',')
    if len(parts) != 2:
        return None
    try:
        lat = float(parts[0].strip())
        lon = float(parts[1].strip())
    except (TypeError, ValueError, OverflowError):
        return None
    if not (math.isfinite(lat) and math.isfinite(lon)):
        return None
    if not (-90.0 <= lat <= 90.0 and -180.0 <= lon <= 180.0):
        return None
    return lat, lon


def _weather_query_for_cached_location(location):
    """Build a stable OpenWeather coordinate query from a cached location."""
    if not isinstance(location, dict):
        return None, None, None
    try:
        lat = float(location.get('lat'))
        lon = float(location.get('lon'))
    except (TypeError, ValueError, OverflowError):
        return None, None, None
    if not (math.isfinite(lat) and math.isfinite(lon)):
        return None, None, None
    if not (-90.0 <= lat <= 90.0 and -180.0 <= lon <= 180.0):
        return None, None, None
    return f'{lat:.6f},{lon:.6f}', lat, lon


def _openweather_condition_text(weather):
    if not isinstance(weather, dict):
        return ''
    return str(weather.get('description') or weather.get('main') or '').strip()


def _is_current_weather_request(request_token):
    with _weather_due_lock:
        return request_token is None or request_token == _weather_request_token


def _fetch_weather(location_query=None, request_token=None):
    """Fetch current weather for the selected built-in city via OpenWeather."""
    settings = _current_settings()
    city_name = str(settings.get('city_name') or 'رشت').strip()
    if request_token is not None:
        with _weather_due_lock:
            if request_token != _weather_request_token:
                return
    province_saved = str(settings.get('city_province') or '').strip()
    province = (
        province_saved
        if province_saved and city_name in IRAN_CITY_DATA.get(province_saved, [])
        else _province_for_city(city_name)
    )
    alias = _city_search_alias(city_name)

    query_value = None
    cached_lat = settings.get('location_lat')
    cached_lon = settings.get('location_lon')
    if cached_lat is not None and cached_lon is not None:
        try:
            cached_pair = _parse_openweather_coordinates(
                f'{cached_lat},{cached_lon}')
            if cached_pair is not None:
                query_value = f'{cached_pair[0]:.6f},{cached_pair[1]:.6f}'
        except (TypeError, ValueError, OverflowError):
            query_value = None

    if query_value is None and province:
        resolved = _resolve_openweather_location(city_name, province)
        if resolved is not None:
            query_value, resolved_lat, resolved_lon = _weather_query_for_cached_location(resolved)
            if query_value is not None:
                with _weather_due_lock:
                    token_is_current = (request_token is None or request_token == _weather_request_token)
                    with _settings_lock:
                        city_is_current = str(_settings.get('city_name') or '').strip() == city_name
                        if token_is_current and city_is_current:
                            _settings['location_lat'] = resolved_lat
                            _settings['location_lon'] = resolved_lon
                            _settings['city_province'] = province
                if not token_is_current or not city_is_current:
                    return
                _save_settings()

    if query_value is None:
        query_value = (location_query or settings.get('city_query') or city_name).strip()
    if not query_value:
        query_value = '37.2808,49.5832'

    try:
        coordinates = _parse_openweather_coordinates(query_value)
        if coordinates is not None:
            params = {
                'lat': f'{coordinates[0]:.6f}',
                'lon': f'{coordinates[1]:.6f}',
                'units': 'metric',
            }
        else:
            # City/province/country strings contain commas too; they must be
            # sent as a city query, never split into latitude/longitude.
            params = {'q': query_value, 'units': 'metric'}
        _api_request_started = time.monotonic()
        data = _openweather_request('data/2.5/weather', params) or {}
        _api_latency_ms = (time.monotonic() - _api_request_started) * 1000.0
        _network_settings = _current_settings().get('network_status', {}) or {}
        _latency_limit = int(_network_settings.get('latency_threshold_ms', 1200) or 1200)
        if _is_current_weather_request(request_token):
            _set_network_status(
                'high_latency' if _api_latency_ms >= _latency_limit else 'online',
                _api_latency_ms, 'OpenWeather response time')

        if int(data.get('cod', 200)) != 200:
            raise RuntimeError(str(data.get('message') or f'OpenWeather HTTP {data.get("cod")}'))

        weather_items = data.get('weather') or []
        weather_item = weather_items[0] if weather_items else {}
        main = data.get('main') or {}
        system = data.get('sys') or {}
        api_name = str(data.get('name') or '').strip()
        country = str(system.get('country') or '').upper()
        if country and country != 'IR':
            raise RuntimeError(f'OpenWeather returned a non-Iran location: {country}')

        temp_c = main.get('temp')
        if temp_c is None:
            raise RuntimeError('OpenWeather returned no current temperature.')

        icon = str(weather_item.get('icon') or '')
        is_day = 1 if icon.endswith('d') else 0 if icon.endswith('n') else None
        condition_id = weather_item.get('id')
        condition_text = _openweather_condition_text(weather_item)

        # Never use OpenWeather's returned `name` as the main city label.
        # Its response can contain a localized/alternate name (including
        # Turkish, Japanese, etc.), which may not match the city selected in
        # ClockChat.  The picker city is authoritative; use our canonical
        # English alias or our English-letter fallback only.
        display_name = alias or _english_city_fallback(city_name)
        with _weather_due_lock:
            token_is_current = (request_token is None or request_token == _weather_request_token)
            with _settings_lock:
                city_is_current = str(_settings.get('city_name') or '').strip() == city_name
                if not token_is_current or not city_is_current:
                    return
                with _weather_lock:
                    _weather_data['temperature'] = temp_c
                    _weather_data['weather_code'] = condition_id
                    _weather_data['condition_text'] = condition_text
                    _weather_data['is_day'] = is_day
                    _weather_data['location_name'] = display_name
                    _weather_data['last_updated'] = data.get('dt')
                    _weather_data['sunrise'] = system.get('sunrise')
                    _weather_data['sunset'] = system.get('sunset')
                    _weather_data['timezone_offset'] = system.get('timezone', 0)
                    _weather_data['error'] = None
                    _weather_data['offline'] = False
                _settings['city_display_name'] = display_name
                if province:
                    _settings['city_province'] = province
                    _settings['city_query'] = f'{city_name}, {province}, Iran'

        _save_settings()
        # _fetch_weather runs on ClockChatWeather (a worker thread). Dispatch
        # every UI mutation explicitly to BombSquad's logic/UI thread.
        def _update_location_button_if_current(name=display_name, token=request_token, city=city_name):
            with _weather_due_lock:
                token_is_current = (token is None or token == _weather_request_token)
                with _settings_lock:
                    city_is_current = str(_settings.get('city_name') or '').strip() == city
            if token_is_current and city_is_current:
                _update_settings_location_button(name)

        bui.pushcall(_update_location_button_if_current, from_other_thread=True)
        _set_weather_timer_due_if_current(request_token)

    except Exception as exc:
        # Classify the app's service request separately from general internet access.
        try:
            if not _is_current_weather_request(request_token):
                pass
            elif isinstance(exc, urllib.error.HTTPError):
                _api_status = 'server_unavailable' if exc.code >= 500 or exc.code == 429 else 'connection_error'
                _set_network_status(_api_status, None, f'OpenWeather HTTP {exc.code}')
            elif isinstance(exc, (urllib.error.URLError, OSError, TimeoutError, ConnectionError, socket.timeout)):
                _net_state = _network_status_snapshot().get('state')
                if _net_state == 'connecting':
                    _online_now, _probe_ms, _probe_detail = _probe_public_internet()
                else:
                    _online_now = _net_state not in ('no_internet',)
                    _probe_ms = None
                    _probe_detail = ''
                _set_network_status(
                    'server_unavailable' if _online_now else 'no_internet',
                    _probe_ms, str(exc) or _probe_detail)
            else:
                _set_network_status('connection_error', None, str(exc))
        except Exception as _status_exc:
            _set_network_status('connection_error', None, str(_status_exc))
        # An obsolete request must never overwrite the current city's error state.
        with _weather_due_lock:
            token_is_current = (request_token is None or request_token == _weather_request_token)
            with _settings_lock:
                city_is_current = str(_settings.get('city_name') or '').strip() == city_name
                if token_is_current and city_is_current:
                    with _weather_lock:
                        _weather_data['error'] = str(exc)
                        _weather_data['offline'] = (
                            not isinstance(exc, urllib.error.HTTPError)
                            and isinstance(exc, (urllib.error.URLError, OSError, TimeoutError, ConnectionError))
                        )
        if token_is_current and city_is_current:
            print(f'ClockChat OpenWeather error: {exc}')
            _set_weather_timer_due_if_current(request_token)

_weather_fetch_lock = threading.Lock()
_weather_fetch_inflight = False
_weather_fetch_pending = None


def _weather_fetch_worker(location_query=None, request_token=None):
    global _weather_fetch_inflight, _weather_fetch_pending
    current_query = location_query
    current_token = request_token
    while True:
        try:
            _fetch_weather(current_query, current_token)
        except Exception as exc:
            print(f'ClockChat weather worker error: {exc}')
        with _weather_fetch_lock:
            pending = _weather_fetch_pending
            _weather_fetch_pending = None
            if pending is None:
                _weather_fetch_inflight = False
                return
        current_query, current_token = pending


def _start_weather_fetch(location_query=None, request_token=None):
    global _weather_fetch_inflight, _weather_fetch_pending
    with _weather_fetch_lock:
        if _weather_fetch_inflight:
            # Replace any queued request with the newest city/settings request.
            _weather_fetch_pending = (location_query, request_token)
            return
        _weather_fetch_inflight = True
    try:
        threading.Thread(
            target=_weather_fetch_worker,
            args=(location_query, request_token),
            name='ClockChatWeather',
            daemon=True,
        ).start()
    except Exception:
        with _weather_fetch_lock:
            _weather_fetch_inflight = False
        raise


def _weather_refresh_tick():
    with _weather_due_lock:
        due = time.monotonic() >= _weather_next_due
    if not due:
        return

    settings = _current_settings()
    token = _bump_weather_token()
    # Reserve the next slot immediately so a slow network request cannot cause
    # multiple overlapping OpenWeather requests while the scheduler is polling.
    _set_weather_timer_due(settings['refresh_seconds'])
    _start_weather_fetch(settings['city_query'], token)


# ---------------------------------------------------------------------------
# Date/time helpers.
# ---------------------------------------------------------------------------


def _gregorian_to_jalali(gy, gm, gd):
    g_days = (31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)
    j_days = (31, 31, 31, 31, 31, 31, 30, 30, 30, 30, 30, 29)

    gy2 = gy - 1600
    gm2 = gm - 1
    gd2 = gd - 1

    g_day_no = (
        365 * gy2 + (gy2 + 3) // 4 - (gy2 + 99) // 100
        + (gy2 + 399) // 400
    )
    for i in range(gm2):
        g_day_no += g_days[i]

    if gm2 > 1 and (
        (gy % 4 == 0 and gy % 100 != 0) or gy % 400 == 0
    ):
        g_day_no += 1

    g_day_no += gd2
    j_day_no = g_day_no - 79
    j_np = j_day_no // 12053
    j_day_no %= 12053

    jy = 979 + 33 * j_np + 4 * (j_day_no // 1461)
    j_day_no %= 1461

    if j_day_no >= 366:
        jy += (j_day_no - 1) // 365
        j_day_no = (j_day_no - 1) % 365

    i = 0
    while i < 11 and j_day_no >= j_days[i]:
        j_day_no -= j_days[i]
        i += 1

    return jy, i + 1, j_day_no + 1


def _jalali_date_text(now=None):
    now = now or datetime.now()
    jy, jm, jd = _gregorian_to_jalali(now.year, now.month, now.day)
    return f'{jy:04d}/{jm:02d}/{jd:02d}'


def _gregorian_date_text(now=None):
    now = now or datetime.now()
    return f'{now.year:04d}/{now.month:02d}/{now.day:02d}'


def _gregorian_to_hijri(gy, gm, gd):
    # Tabular Islamic (civil) calendar conversion.  This keeps the format
    # deterministic and requires no external package or network request.
    ordinal = datetime(gy, gm, gd).toordinal()
    jd = int(ordinal + 1721424.5 + 0.5)

    l = jd - 1948440 + 10632
    n = (l - 1) // 10631
    l = l - 10631 * n + 354
    j = (
        ((10985 - l) // 5316) * ((50 * l) // 17719)
        + (l // 5670) * ((43 * l) // 15238)
    )
    l = (
        l
        - ((30 - j) // 15) * ((17719 * j) // 50)
        - (j // 16) * ((15238 * j) // 43)
        + 29
    )
    m = (24 * l) // 709
    d = l - (709 * m) // 24
    y = 30 * n + j - 30
    return y, m, d


def _hijri_date_text(now=None):
    now = now or datetime.now()
    hy, hm, hd = _gregorian_to_hijri(now.year, now.month, now.day)
    return f'{hy:04d}/{hm:02d}/{hd:02d}'


def _date_mode_label(mode=None):
    mode = mode or _current_settings().get('date_mode', 'jalali')
    return {
        'jalali': 'شمسی',
        'gregorian': 'میلادی',
        'hijri': 'قمری',
    }.get(mode, 'شمسی')


def _date_text(now=None, mode=None):
    mode = mode or _current_settings().get('date_mode', 'jalali')
    if mode == 'gregorian':
        return _gregorian_date_text(now)
    if mode == 'hijri':
        return _hijri_date_text(now)
    return _jalali_date_text(now)


def _weekday_text(now=None):
    # Keep the Party Chat/Main Menu weekday exactly like the original
    # ClockChat_Mod.py: English weekday names, with the existing Full/Short
    # setting controlling whether the abbreviated form is used.
    now = now or datetime.now()
    if _current_settings().get('weekday_format', 'full') == 'short':
        return now.strftime('%a')
    return now.strftime('%A')


def _day_night_icon(now=None):
    return '☀️' if _is_day(now) else '🌙'


def _season_text(now=None):
    now = now or datetime.now()
    md = (now.month, now.day)

    if (3, 20) <= md < (6, 21):
        return 'Spring🌺'
    if (6, 21) <= md < (9, 22):
        return 'Summer🌼'
    if (9, 22) <= md < (12, 21):
        return 'Autumn🍂'
    return 'Winter❄️'


def _moon_phase_index(now=None):
    now = now or datetime.now()
    reference = datetime(2000, 1, 6, 18, 14)
    synodic_month = 29.530588853
    age = ((now - reference).total_seconds() / 86400.0) % synodic_month
    return int(age / synodic_month * 8.0 + 0.5) % 8, age


def _moon_phase_emoji(now=None):
    index, _age = _moon_phase_index(now)
    emojis = _current_settings().get('moon_phase_emojis') or ['🌑','🌒','🌓','🌔','🌕','🌖','🌗','🌘']
    if len(emojis) != 8:
        emojis = ['🌑','🌒','🌓','🌔','🌕','🌖','🌗','🌘']
    return str(emojis[index])


def _moon_illumination(now=None):
    _index, age = _moon_phase_index(now)
    return (1.0 - math.cos(2.0 * math.pi * age / 29.530588853)) * 50.0


def _moon_phase_name(now=None):
    names = ('New Moon','Waxing Crescent','First Quarter','Waxing Gibbous',
             'Full Moon','Waning Gibbous','Last Quarter','Waning Crescent')
    index, _age = _moon_phase_index(now)
    return names[index]


def _moon_info_text(now=None):
    settings = _current_settings()
    if not settings.get('moon_enabled', True):
        return ''
    parts = []
    if settings.get('moon_show_phase', True):
        parts.append(f'{_moon_phase_emoji(now)} {_moon_phase_name(now)}')
    if settings.get('moon_show_illumination', True):
        parts.append(f'{_moon_illumination(now):.0f}%')
    return ' '.join(parts)


# ClockChat Lab / Replay / selective recovery helpers. These are deliberately
# isolated from live weather state unless the user explicitly saves settings.
_CC_REPLAY_MAX = 120
_CC_REPLAY_LOCK = threading.Lock()
_CC_REPLAY = []
_CC_TOOLS_WINDOW = None
_CC_LAST_SETTINGS_SNAPSHOT = None
_CC_REPLAY_LOADED = False


def _cc_replay_path():
    try:
        return _settings_path() + '.replay.json'
    except Exception:
        return None


def _cc_load_replay_once():
    global _CC_REPLAY_LOADED, _CC_REPLAY
    with _CC_REPLAY_LOCK:
        if _CC_REPLAY_LOADED:
            return
        _CC_REPLAY_LOADED = True
        path = _cc_replay_path()
        if not path:
            return
        try:
            with open(path, 'r', encoding='utf-8') as f:
                items = json.load(f)
            if isinstance(items, list):
                _CC_REPLAY = [x for x in items[-_CC_REPLAY_MAX:] if isinstance(x, dict)]
        except Exception:
            pass


def _cc_record_event(kind, detail):
    """Record an event with serialized, atomic replay-file persistence."""
    try:
        _cc_load_replay_once()
        item = {'time': datetime.now().strftime('%Y-%m-%d %H:%M:%S'),
                'kind': str(kind)[:24], 'detail': str(detail)[:220]}
        path = _cc_replay_path()
        if not path:
            return False

        # Keep append + snapshot + replacement under one lock. Otherwise two
        # worker threads could write snapshots out of order and lose an event.
        with _CC_REPLAY_LOCK:
            _CC_REPLAY.append(item)
            del _CC_REPLAY[:-_CC_REPLAY_MAX]
            snapshot = list(_CC_REPLAY)
            temp_path = path + '.tmp'
            try:
                parent_dir = os.path.dirname(path)
                if parent_dir:
                    os.makedirs(parent_dir, exist_ok=True)
                with open(temp_path, 'w', encoding='utf-8') as f:
                    json.dump(snapshot, f, ensure_ascii=False, indent=2)
                    f.flush()
                    os.fsync(f.fileno())
                os.replace(temp_path, path)
                return True
            except Exception as exc:
                try:
                    if os.path.exists(temp_path):
                        os.remove(temp_path)
                except Exception:
                    pass
                _CC_REPLAY.append({
                    'time': datetime.now().strftime('%Y-%m-%d %H:%M:%S'),
                    'kind': 'save-error',
                    'detail': f'Replay file write failed: {type(exc).__name__}: {str(exc)[:140]}'
                })
                del _CC_REPLAY[:-_CC_REPLAY_MAX]
                return False
    except Exception:
        return False


def _cc_flatten(value, prefix=''):
    out = {}
    if isinstance(value, dict):
        for key, item in value.items():
            name = f'{prefix}.{key}' if prefix else str(key)
            out.update(_cc_flatten(item, name))
    elif isinstance(value, list):
        out[prefix] = json.dumps(value, ensure_ascii=False, sort_keys=True)
    else:
        out[prefix] = value
    return out


def _cc_record_settings_changes(data):
    # Record changed setting paths on every save, including nested Appearance edits.
    global _CC_LAST_SETTINGS_SNAPSHOT
    try:
        current = _cc_flatten(data)
        previous = _CC_LAST_SETTINGS_SNAPSHOT
        _CC_LAST_SETTINGS_SNAPSHOT = current
        if previous is None:
            # Baseline is not a user edit; avoid logging every default at startup.
            return
        changed = []
        for key in sorted(set(previous) | set(current)):
            old, new = previous.get(key, '<missing>'), current.get(key, '<missing>')
            if old != new:
                old_s = str(old).replace('\n', ' ')[:38]
                new_s = str(new).replace('\n', ' ')[:38]
                changed.append(f'{key}: {old_s} → {new_s}')
        # Keep event details readable while indicating if more paths changed.
        for start in range(0, len(changed), 4):
            chunk = changed[start:start+4]
            suffix = f' (part {start//4+1})' if len(changed) > 4 else ''
            _cc_record_event('setting-edit', '; '.join(chunk) + suffix)
    except Exception:
        pass

_cc_load_replay_once()
try:
    _CC_LAST_SETTINGS_SNAPSHOT = _cc_flatten(_settings)
except Exception:
    _CC_LAST_SETTINGS_SNAPSHOT = None
_cc_record_event('startup', 'ClockChat diagnostics initialized; persistent replay enabled')

def _cc_replay_snapshot():
    with _CC_REPLAY_LOCK:
        return list(reversed(_CC_REPLAY))

def _cc_validate_repair_settings():
    """Repair only malformed known settings; preserve every valid setting."""
    repairs = []
    bool_keys = ('smart_display_enabled', 'sun_icons_enabled', 'moon_enabled', 'moon_show_phase', 'moon_show_illumination')
    with _settings_lock:
        for key in bool_keys:
            if not isinstance(_settings.get(key), bool):
                fallback = _DEFAULT_SETTINGS.get(key, True) if '_DEFAULT_SETTINGS' in globals() else True
                _settings[key] = _coerce_bool(_settings.get(key), fallback)
                repairs.append(key)
        for key, fallback in (('smart_hot_threshold', 30), ('smart_cold_threshold', 5)):
            value = _settings.get(key)
            try:
                num = float(value)
                if not math.isfinite(num) or not -80 <= num <= 80:
                    raise ValueError()
                _settings[key] = num
            except Exception:
                _settings[key] = fallback
                repairs.append(key)
        if _settings['smart_hot_threshold'] <= _settings['smart_cold_threshold']:
            _settings['smart_hot_threshold'], _settings['smart_cold_threshold'] = 30, 5
            repairs.extend(['smart_hot_threshold', 'smart_cold_threshold'])
        for key, fallback in (('smart_rules', {'night':True,'rain':True,'snow':True,'thunderstorm':True,'hot':False,'cold':False}),
                              ('smart_emojis', {'night':'🌙','rain':'🌧️','snow':'❄️','thunderstorm':'⛈️','hot':'🔥','cold':'🥶'})):
            val = _settings.get(key)
            if not isinstance(val, dict):
                _settings[key] = dict(fallback); repairs.append(key); continue
            for subkey, default in fallback.items():
                good = isinstance(val.get(subkey), bool) if key == 'smart_rules' else isinstance(val.get(subkey), str) and bool(val.get(subkey).strip())
                if not good:
                    val[subkey] = default; repairs.append(key + '.' + subkey)
        if not isinstance(_settings.get('combined_rules'), list):
            _settings['combined_rules'] = []; repairs.append('combined_rules')
    if repairs:
        _save_settings()
        _cc_record_event('repair', 'Repaired: ' + ', '.join(dict.fromkeys(repairs)))
    else:
        _cc_record_event('repair', 'Validation passed; no settings changed')
    return repairs


# Run the validator once after its dependencies and implementation exist.
# It changes only malformed known values and leaves valid user settings intact.
_CC_STARTUP_REPAIRS = _cc_validate_repair_settings()

def _cc_rule_matches(rule, state):
    conditions = rule.get('conditions', [])
    if not isinstance(conditions, list) or not conditions:
        return False
    checks = []
    for condition in conditions:
        if condition == 'night': checks.append(not state.get('is_day', True))
        elif condition == 'rain': checks.append(state.get('weather_code') is not None and (300 <= state['weather_code'] <= 321 or 500 <= state['weather_code'] <= 531))
        elif condition == 'snow': checks.append(state.get('weather_code') is not None and 600 <= state['weather_code'] <= 622)
        elif condition == 'thunderstorm': checks.append(state.get('weather_code') is not None and 200 <= state['weather_code'] <= 232)
        elif condition == 'hot': checks.append(state.get('temperature') is not None and state['temperature'] >= state.get('hot_threshold', 30))
        elif condition == 'cold': checks.append(state.get('temperature') is not None and state['temperature'] <= state.get('cold_threshold', 5))
        else: checks.append(False)
    return all(checks) if rule.get('operator', 'AND') == 'AND' else any(checks)

def _smart_display_emoji(now=None):
    settings = _current_settings()
    if not settings.get('smart_display_enabled', True):
        return None
    rules = settings.get('smart_rules') or {}
    emojis = settings.get('smart_emojis') or {}
    with _weather_lock:
        code = _weather_data.get('weather_code')
        temperature = _weather_data.get('temperature')
        is_day_value = _weather_data.get('is_day')
    if is_day_value is None:
        is_day_value = _is_day(now)
    else:
        is_day_value = bool(int(is_day_value))
    try:
        code = int(code) if code is not None else None
    except (TypeError, ValueError):
        code = None
    try:
        temp_value = float(temperature) if temperature is not None else None
    except (TypeError, ValueError):
        temp_value = None
    state = {'weather_code': code, 'temperature': temp_value, 'is_day': is_day_value,
             'hot_threshold': float(settings.get('smart_hot_threshold', 30)),
             'cold_threshold': float(settings.get('smart_cold_threshold', 5))}
    combined = settings.get('combined_rules') or []
    if isinstance(combined, list):
        valid = [r for r in combined if isinstance(r, dict) and r.get('enabled', True) and _cc_rule_matches(r, state)]
        valid.sort(key=lambda r: int(r.get('priority', 100)) if str(r.get('priority', 100)).lstrip('-').isdigit() else 100)
        if valid:
            chosen = valid[0]
            emoji = str(chosen.get('emoji', '')).strip()
            if emoji:
                _cc_record_event('rule', f"Combined rule '{chosen.get('name','unnamed')}' matched (priority {chosen.get('priority',100)})")
                return emoji
    if rules.get('thunderstorm') and code is not None and 200 <= code <= 232:
        _cc_record_event('smart', 'Matched thunderstorm rule'); return str(emojis.get('thunderstorm') or '⛈️')
    if rules.get('rain') and code is not None and 300 <= code <= 321 or rules.get('rain') and code is not None and 500 <= code <= 531:
        _cc_record_event('smart', 'Matched rain rule'); return str(emojis.get('rain') or '🌧️')
    if rules.get('snow') and code is not None and 600 <= code <= 622:
        _cc_record_event('smart', 'Matched snow rule'); return str(emojis.get('snow') or '❄️')
    if rules.get('hot') and temperature is not None and float(temperature) >= float(settings.get('smart_hot_threshold', 30)):
        _cc_record_event('smart', 'Matched hot rule'); return str(emojis.get('hot') or '🔥')
    if rules.get('cold') and temperature is not None and float(temperature) <= float(settings.get('smart_cold_threshold', 5)):
        _cc_record_event('smart', 'Matched cold rule'); return str(emojis.get('cold') or '🥶')
    if rules.get('night') and not is_day_value:
        _cc_record_event('smart', 'Matched night rule'); return str(emojis.get('night') or '🌙')
    return None


def _weather_icon_style_key(code):
    """Return the stable weather_icons key used for this live condition."""
    try:
        code = int(code) if code is not None else None
    except (TypeError, ValueError):
        code = None
    if code is None:
        return 'cloudy'
    if 200 <= code <= 232: return 'thunderstorm'
    if 300 <= code <= 321: return 'drizzle'
    if 500 <= code <= 531: return 'rain'
    if 600 <= code <= 622: return 'snow'
    if 701 <= code <= 781: return 'mist'
    if code == 800: return 'clear_day' if _is_day() else 'clear_night'
    if code == 801: return 'few_clouds'
    return 'cloudy'


def _weather_item_appearance(code, appearance=None):
    """Return the configured RGBA color for the currently displayed weather glyph.

    This helper deliberately resolves by the same stable condition key used by
    _weather_emoji and the per-condition editor, so changing the selected glyph
    does not detach its style from the real weather condition.
    """
    a = appearance if isinstance(appearance, dict) else (_current_settings().get('appearance', {}) or {})
    key = _weather_icon_style_key(code)
    base_color = a.get('weather_icon_color', (1.0, 1.0, 1.0))
    base_opacity = a.get('weather_icon_opacity', 1.0)
    color, opacity = _individual_icon_style(a, 'weather', key, base_color, base_opacity)
    brightness = _appearance_brightness_level(
        _appearance_brightness_for(a, 'icon_color_brightness', 0.0),
        _appearance_brightness_for(a, 'weather_icon_color_brightness', 0.0),
        _appearance_brightness_for(a, f'weather_item_{key}_brightness', 0.0))
    return _appearance_rgba(_appearance_brightened(color, brightness), opacity), key


def _weather_emoji(code, condition_text=''):
    """Map OpenWeather condition IDs to the user's selected weather icons."""
    settings = _current_settings()
    icons = settings.get('weather_icons') or {}
    defaults = {
        'clear_day': '☀️', 'clear_night': '🌙', 'thunderstorm': '⛈️',
        'drizzle': '🌦️', 'rain': '🌧️', 'snow': '🌨️', 'mist': '🌫️',
        'few_clouds': '🌤️', 'cloudy': '☁️',
    }
    def icon(key):
        return str(icons.get(key) or defaults[key])
    if code is None:
        return icon('cloudy')
    try:
        code = int(code)
    except (TypeError, ValueError):
        return icon('cloudy')
    if 200 <= code <= 232:
        return icon('thunderstorm')
    if 300 <= code <= 321:
        return icon('drizzle')
    if 500 <= code <= 531:
        return icon('rain')
    if 600 <= code <= 622:
        return icon('snow')
    if 701 <= code <= 781:
        return icon('mist')
    if code == 800:
        return icon('clear_day') if _is_day() else icon('clear_night')
    if code == 801:
        return icon('few_clouds')
    if 802 <= code <= 804:
        return icon('cloudy')
    return icon('cloudy')


def _is_day(now=None):
    with _weather_lock:
        is_day = _weather_data.get('is_day')
    if is_day is not None:
        return bool(int(is_day))
    now = now or datetime.now()
    return 6 <= now.hour < 18


def _sun_event_icon(now=None):
    """Return the live Party icon using per-icon time ranges and shared moon phase."""
    now = now or datetime.now()
    settings = _current_settings()
    current = now.hour * 60 + now.minute

    def tm(value, fallback):
        try:
            h, m = str(value or fallback).split(':', 1)
            return int(h) * 60 + int(m)
        except (TypeError, ValueError):
            h, m = fallback.split(':', 1)
            return int(h) * 60 + int(m)

    sunrise = tm(settings.get('sunrise_icon_time'), '06:00')
    sunrise_until = tm(settings.get('sunrise_icon_until'), '06:30')
    sunset = tm(settings.get('sunset_icon_time'), '18:00')
    sunset_until = tm(settings.get('sunset_icon_until'), '19:00')
    day = tm(settings.get('sun_day_icon_time'), '09:00')
    day_until = tm(settings.get('sun_day_icon_until'), '20:20')

    if bool(settings.get('sun_icons_enabled', True)):
        if sunrise <= current < sunrise_until:
            return '🌅'
        if sunset <= current < sunset_until:
            return '🌇'
        if day <= current < day_until:
            return '☀️'

    # Moon phase uses the same phase calculator as Party Chat, inside its
    # configured From/Until range. The range may cross midnight.
    moon_from = tm(settings.get('moon_phase_time'), '20:20')
    moon_until = tm(settings.get('moon_phase_until'), '06:00')
    in_moon_range = (moon_from <= current < moon_until) if moon_from <= moon_until else (current >= moon_from or current < moon_until)
    if in_moon_range and bool(settings.get('moon_enabled', True)) and bool(settings.get('moon_show_phase', True)):
        return _moon_phase_emoji(now)

    # The Show Sunrise / Sunset / Day Icons toggle controls whether a sun icon
    # is shown at all. The configured sunrise/sunset/day windows take priority;
    # in gaps between those windows, keep the icon visible with the day symbol.
    # Turning the toggle off leaves these gaps blank (moon settings remain separate).
    if bool(settings.get('sun_icons_enabled', True)):
        return '☀️'
    return ''

def _sun_info_text():
    """Return the selected city's sunrise/sunset times in its local time."""
    with _weather_lock:
        sunrise = _weather_data.get('sunrise')
        sunset = _weather_data.get('sunset')
        timezone_offset = _weather_data.get('timezone_offset', 0)

    if sunrise is None or sunset is None:
        return ''

    try:
        offset = int(timezone_offset or 0)
        sunrise_dt = datetime.utcfromtimestamp(float(sunrise) + offset)
        sunset_dt = datetime.utcfromtimestamp(float(sunset) + offset)
        return f'🌅 Sunrise {sunrise_dt:%H:%M}   🌇 Sunset {sunset_dt:%H:%M}'
    except (TypeError, ValueError, OverflowError, OSError):
        return ''


def _moon_icon_for_main_menu(now=None):
    # Return a Moon icon only when its settings and time window allow it.
    now = now or datetime.now()
    settings = _current_settings()
    if not settings.get('moon_enabled', True) or not settings.get('moon_show_phase', True):
        return ''

    def _minutes(value, fallback):
        try:
            hour, minute = str(value or fallback).split(':', 1)
            hour, minute = int(hour), int(minute)
            if 0 <= hour <= 23 and 0 <= minute <= 59:
                return hour * 60 + minute
        except (TypeError, ValueError):
            pass
        hour, minute = fallback.split(':', 1)
        return int(hour) * 60 + int(minute)

    current = now.hour * 60 + now.minute
    start = _minutes(settings.get('moon_phase_time'), '20:20')
    end = _minutes(settings.get('moon_phase_until'), '06:00')
    in_range = (start <= current < end) if start <= end else (current >= start or current < end)
    return _moon_phase_emoji(now) if in_range else ''


def _weather_text():
    settings = _current_settings()
    with _weather_lock:
        temperature = _weather_data['temperature']
        code = _weather_data['weather_code']
        condition_text = _weather_data.get('condition_text') or ''
        is_day_value = _weather_data.get('is_day')
        weather_location_name = _weather_data.get('location_name')

    city_name_for_display = settings.get('city_name') or 'رشت'
    location_name = (
        _city_search_alias(city_name_for_display)
        or settings.get('city_display_name')
        or weather_location_name
        or _english_city_fallback(city_name_for_display)
    )
    temp = '...°' if temperature is None else f'{round(float(temperature))}°'

    if is_day_value is not None:
        is_day_value = bool(int(is_day_value))
    else:
        is_day_value = _is_day()

    # Always show the weather icon selected in Weather settings.
    # The Moon phase is added only while its configured From/Until window is active.
    glyph = _main_weather_glyph()
    moon_icon = _moon_icon_for_main_menu()
    if moon_icon:
        icons_text = f'{moon_icon} - {glyph}' if glyph else moon_icon
    else:
        icons_text = glyph
    weather_display = (
        f'{location_name} {temp} ({icons_text})' if icons_text
        else f'{location_name} {temp}'
    )

    # Network status is rendered in its own HUD-safe widget. Keeping it out
    # of this line prevents transient status glyphs from extending underneath
    # the game's Ticket button when the connection state changes.
    return weather_display


def _main_weather_glyph():
    '''Return the actual weather icon selected in Weather settings.'''
    with _weather_lock:
        code = _weather_data.get('weather_code')
        condition_text = _weather_data.get('condition_text') or ''
    return _weather_emoji(code, condition_text)


def _main_text(now=None):
    now = now or datetime.now()
    return (
        f'{_season_text(now)} | '
        f'{_weekday_text(now)} - {_date_text(now)} | '
        f'{_weather_text()}'
    )


def _main_text_scale():
    """Return a smaller scale for long English weather location names."""
    with _weather_lock:
        name = str(_weather_data.get('location_name') or '')
    length = len(name)
    if length >= 24:
        return 0.47
    if length >= 19:
        return 0.51
    if length >= 15:
        return 0.55
    return 0.60


def _clock_time_text(now=None):
    now = now or datetime.now()
    settings = _current_settings()
    show_seconds = bool(settings.get('clock_show_seconds', True))
    if settings.get('clock_format', '24h') == '12h':
        return now.strftime('%I:%M:%S' if show_seconds else '%I:%M').lstrip('0')
    return now.strftime('%H:%M:%S' if show_seconds else '%H:%M')


def _on_clock_press():
    try:
        now = datetime.now()
        moon_text = _moon_info_text(now)
        daynight = _day_night_icon(now)
        weekday = _weekday_text(now)
        message = f'⏳Clock {_clock_time_text(now)} - ({_date_text(now)})'
        bs.chatmessage(message)
    except Exception as exc:
        try:
            push(f'ClockChat_Mod error: {exc}', color=(1, 0.3, 0.3))
        except Exception:
            pass


# ---------------------------------------------------------------------------
# Settings / city-picker UI.
# ---------------------------------------------------------------------------


# Keep ClockChat settings on the main-window stack instead of the modal
# overlay stack. Ballistica's overlay StackWidget consumes pointer events
# while it has children, which prevents the native Party button from getting
# its press. The main-window stack sits below the native toolbar, while the
# game's PartyWindow still opens on overlay_stack above these settings.
def _overlay_parent():
    try:
        ui = getattr(bui.app, 'ui_v1', None)
        main_window = ui.get_main_window() if ui is not None else None
        if main_window is not None:
            root = main_window.get_root_widget()
            if root is not None and root.exists():
                parent = root.parent
                if parent is not None and parent.exists():
                    return parent
    except Exception:
        pass
    try:
        return bui.get_special_widget('overlay_stack')
    except Exception:
        return None


def _screen_center(panel_w, panel_h):
    try:
        sw, sh = bui.get_virtual_screen_size()
        return (sw - panel_w) / 2.0, (sh - panel_h) / 2.0
    except Exception:
        return 0.0, 0.0


_settings_window = None
_appearance_window = None
_appearance_color_window = None
_moon_settings_window = None
_clock_settings_window = None
_smart_display_window = None
_city_picker_window = None
_date_picker_window = None
_weather_icon_picker_window = None
_weather_icon_reset_confirm_window = None
_sun_icon_picker_window = None


def _update_settings_date_controls():
    window = _settings_window
    if window is None:
        return
    try:
        settings = _current_settings()
        mode = settings.get('date_mode', 'jalali')
        button = getattr(window, '_date_mode_btn', None)
        value = getattr(window, '_date_value_widget', None)
        if button is not None and button.exists():
            bui.buttonwidget(edit=button, label=_date_mode_label(mode))
        if value is not None and value.exists():
            bui.textwidget(edit=value, text=_date_text(datetime.now(), mode))
    except Exception:
        pass


def _update_settings_format_controls():
    window = _settings_window
    if window is None:
        return
    try:
        settings = _current_settings()
        clock_button = getattr(window, '_clock_format_btn', None)
        weekday_button = getattr(window, '_weekday_format_btn', None)
        if clock_button is not None and clock_button.exists():
            bui.buttonwidget(edit=clock_button, label=settings.get('clock_format', '24h'))
        if weekday_button is not None and weekday_button.exists():
            label = 'Full' if settings.get('weekday_format', 'full') == 'full' else 'Short'
            bui.buttonwidget(edit=weekday_button, label=label)
    except Exception:
        pass


def _update_settings_location_button(name):
    window = _settings_window
    if window is None:
        return
    try:
        button = getattr(window, '_location_btn', None)
        if button is not None and button.exists():
            bui.buttonwidget(edit=button, label=str(name))
    except Exception:
        pass


class _CityPickerWindow:
    def __init__(self):
        global _city_picker_window
        _city_picker_window = self

        self._w = 740.0
        self._h = 520.0
        x, y = _screen_center(self._w, self._h)
        # Use a true top-level modal parent. The Settings panel is closed
        # before opening this window and restored after it closes, so the two
        # panels never overlap.
        parent = _overlay_parent()
        self._root = bui.containerwidget(
            parent=parent,
            position=(x, y),
            size=(self._w, self._h),
            transition='in_scale',
            scale=1.0,
            color=(0.17, 0.16, 0.20),
            claim_outside_clicks=False,
        )

        bui.textwidget(
            parent=self._root,
            position=(20, self._h - 45),
            size=(self._w - 90, 30),
            text='Iran Weather Locations',
            h_align='center',
            v_align='center',
            scale=1.15,
            color=(1, 1, 1),
        )

        self._back_btn = bw(
            parent=self._root,
            position=(12, self._h - 47),
            size=(34, 34),
            button_type='square',
            label='‹‹‹',
            text_scale=0.72,
            color=(0.25, 0.32, 0.43),
            textcolor=(1, 1, 1),
            autoselect=True,
            on_activate_call=bui.WeakCall(self._back_to_settings),
        )

        self._close_btn = bw(
            parent=self._root,
            position=(self._w - 52, self._h - 47),
            size=(34, 34),
            button_type='square',
            label='✕',
            text_scale=0.9,
            color=(0.55, 0.12, 0.12),
            textcolor=(1, 1, 1),
            autoselect=True,
            on_activate_call=bui.WeakCall(self._close),
        )

        bui.textwidget(
            parent=self._root,
            position=(22, self._h - 82),
            size=(self._w - 44, 24),
            text='Select from the list, or search OpenWeather for another Iranian city.',
            scale=0.65,
            h_align='center',
            v_align='center',
            color=(0.78, 0.78, 0.82),
        )

        # Search field.
        self._search_text = bui.textwidget(
            parent=self._root,
            position=(22, self._h - 130),
            size=(self._w - 158, 36),
            text='',
            editable=True,
            selectable=True,
            max_chars=40,
            description='Search for City',
            color=(1, 1, 1),
            h_align='left',
            v_align='center',
            scale=0.75,
        )
        self._search_btn = bw(
            parent=self._root,
            position=(self._w - 124, self._h - 130),
            size=(102, 36),
            button_type='square',
            label='Search',
            text_scale=0.78,
            color=(0.18, 0.38, 0.55),
            textcolor=(1, 1, 1),
            autoselect=True,
            on_activate_call=bui.WeakCall(self._search),
        )
        # The reset button is created only after a search actually returns results.
        # This avoids relying on opacity/enable edits for a button that starts hidden.
        self._reset_search_btn = None

        scroll_y = 56.0
        scroll_h = self._h - 196.0
        self._scroll = bui.scrollwidget(
            parent=self._root,
            position=(20, scroll_y),
            size=(self._w - 40, scroll_h),
            highlight=False,
            capture_arrows=True,
            claims_left_right=True,
            claims_up_down=True,
        )

        self._content = bui.containerwidget(
            parent=self._scroll,
            size=(self._w - 40, 2200),
            background=False,
        )
        self._button_refs = []
        self._render_builtin()

        bui.containerwidget(edit=self._root, cancel_button=self._close_btn)
        _cc_install_fullscreen_toggle(self)
    def _toggle_panel_fullscreen(self):
        _cc_toggle_panel_fullscreen(self)


    def _clear_content(self, height=500):
        try:
            self._content.delete()
        except Exception:
            pass
        self._content = bui.containerwidget(
            parent=self._scroll,
            size=(self._w - 40, height),
            background=False,
        )
        self._button_refs = []

    def _render_builtin(self):
        total = sum(len(v) for v in IRAN_CITY_DATA.values())
        row_h = 38.0
        header_h = 28.0
        # Extra bottom padding prevents the scroll range from ending while
        # the final province's buttons are still partly below the viewport.
        bottom_padding = 180.0
        # Match the actual vertical layout exactly. Each province has the
        # header, the 10px gap before its first city, and the 6px gap after
        # its final city. Include all of that in the scrollable content height
        # so the scroll range cannot end before the last province/cities.
        base_content_h = (
            len(IRAN_CITY_DATA) * (header_h + 10.0 + 6.0)
            + total * row_h
            + 30.0
        )
        content_h = max(500.0, base_content_h + bottom_padding)
        self._clear_content(content_h)
        # Keep the first row at the same visual position; the extra height is
        # reserved at the bottom for reliable scrolling to the final rows.
        y = content_h - 32.0

        settings = _current_settings()
        for province, cities in IRAN_CITY_DATA.items():
            bui.textwidget(
                parent=self._content,
                position=(18, y),
                size=(self._w - 76, 24),
                text=province,
                scale=0.82,
                color=(0.95, 0.80, 0.38),
                h_align='left',
                v_align='center',
            )
            # Add a clear gap so the province header never overlaps the first city button.
            y -= header_h + 10.0
            for city in cities:
                selected = city == settings['city_name']
                btn = bw(
                    parent=self._content,
                    position=(26, y),
                    size=(self._w - 90, 32),
                    button_type='square',
                    label=('✓ ' if selected else '') + city,
                    text_scale=0.72,
                    color=(0.25, 0.33, 0.25) if selected else (0.24, 0.24, 0.28),
                    textcolor=(1, 1, 1),
                    autoselect=True,
                    on_activate_call=bui.WeakCall(self._select_builtin, province, city),
                )
                self._button_refs.append(btn)
                y -= row_h
            y -= 6.0

        bui.containerwidget(edit=self._scroll, selected_child=(self._button_refs[0] if self._button_refs else None))

    def _set_search_reset_visible(self, visible):
        # Create/delete the button instead of hiding it with opacity.  This
        # guarantees that it appears only after a real result and disappears
        # completely when returning to the built-in city list.
        try:
            if visible:
                if self._reset_search_btn is not None and self._reset_search_btn.exists():
                    return
                self._reset_search_btn = bw(
                    parent=self._root,
                    position=(self._w - 124 + 51 - 18, self._h - 174),
                    size=(36, 28),
                    button_type='square',
                    label='↻',
                    text_scale=0.72,
                    color=(0.18, 0.38, 0.55),
                    textcolor=(1, 1, 1),
                    autoselect=True,
                    on_activate_call=bui.WeakCall(self._reset_search),
                )
            else:
                if self._reset_search_btn is not None and self._reset_search_btn.exists():
                    self._reset_search_btn.delete()
                self._reset_search_btn = None
        except Exception:
            self._reset_search_btn = None

    def _reset_search(self):
        # Do not allow a pending network response for the previous query to
        # overwrite the built-in list after the user presses Reset.
        _bump_city_search_token()
        try:
            bui.textwidget(edit=self._search_text, text='')
        except Exception:
            pass
        self._set_search_reset_visible(False)
        self._render_builtin()
        try:
            bui.containerwidget(edit=self._scroll, selected_child=(self._button_refs[0] if self._button_refs else None))
        except Exception:
            pass

    def _search(self):
        # A new query (including a local-only query) invalidates any older
        # network search still running in the background.
        search_token = _bump_city_search_token()
        try:
            text = bui.textwidget(query=self._search_text).strip()
        except Exception:
            text = ''
        if not text:
            push('Enter a city name.', color=(1, 0.8, 0.3))
            return

        # Local city list handles Persian/English prefixes immediately.
        # This is important for searches such as a single Persian letter.
        query_cf = text.casefold()
        local_matches = []
        for province, cities in IRAN_CITY_DATA.items():
            for city in cities:
                en = _city_search_alias(city) or _english_city_fallback(city)
                city_cf = str(city).casefold()
                en_cf = str(en).casefold()
                if city_cf.startswith(query_cf) or en_cf.startswith(query_cf):
                    local_matches.append({
                        'name': city,
                        'region': province,
                        'country': 'Iran',
                        'lat': None,
                        'lon': None,
                        'builtin': True,
                    })

        # For a complete city name, prefer the exact built-in city immediately.
        exact = [
            x for x in local_matches
            if str(x['name']).casefold() == query_cf
            or str(_city_search_alias(x['name']) or _english_city_fallback(x['name'])).casefold() == query_cf
        ]
        if exact:
            self._render_search_results(text, exact)
            self._set_search_reset_visible(True)
            return

        # A prefix (including one character) should not wait for the network.
        if local_matches:
            self._render_search_results(text, local_matches[:60])
            self._set_search_reset_visible(True)
            return

        # No built-in prefix match: ask OpenWeather so a full Persian/English
        # city name outside our built-in list can still be found.
        threading.Thread(
            target=self._search_worker,
            args=(text, search_token),
            name='ClockChatCitySearch',
            daemon=True,
        ).start()


    def _search_worker(self, text, token):
        try:
            results = _openweather_request('geo/1.0/direct', {
                'q': f'{text}, IR',
                'limit': 10,
            }) or []

            iran_results = []
            seen = set()
            for item in results:
                # OpenWeather can return fuzzy matches even when `IR` is in
                # the query. Accept ONLY an explicitly Iranian result.
                country = str(item.get('country') or '').strip().upper()
                if country != 'IR':
                    continue
                city = str(item.get('name') or '').strip()
                state = str(item.get('state') or '').strip()
                lat = item.get('lat')
                lon = item.get('lon')
                if not city or lat is None or lon is None:
                    continue
                try:
                    lat_f = float(lat)
                    lon_f = float(lon)
                except (TypeError, ValueError):
                    continue
                # Final geographic guard: Iranian mainland/islands only.
                if not (24.0 <= lat_f <= 40.5 and 43.5 <= lon_f <= 64.5):
                    continue
                key = (city, state, round(lat_f, 5), round(lon_f, 5))
                if key in seen:
                    continue
                seen.add(key)
                iran_results.append({
                    'name': city,
                    'region': state,
                    'country': 'Iran',
                    'lat': lat_f,
                    'lon': lon_f,
                })

            def show():
                if not _is_current_city_search(token):
                    return
                if _city_picker_window is not self:
                    return
                if iran_results:
                    self._set_search_reset_visible(True)
                self._render_search_results(text, iran_results)

            bui.pushcall(show, from_other_thread=True)
        except Exception as exc:
            print(f'ClockChat city search error: {exc}')
            def show_error():
                if _is_current_city_search(token) and _city_picker_window is self:
                    push(f'Could not search for \"{text}\".', color=(1, 0.3, 0.3), log=True)
            bui.pushcall(show_error, from_other_thread=True)

    def _render_search_results(self, query, results):
        if not results:
            push(f'No city found for "{query}".', color=(1, 0.7, 0.3), log=True)
            return

        row_h = 42.0
        content_h = max(220.0, 24.0 + len(results) * row_h + 20.0)
        self._clear_content(content_h)
        y = content_h - 34.0
        bui.textwidget(
            parent=self._content,
            position=(18, y),
            size=(self._w - 56, 24),
            text=f'Search results for: {query}',
            scale=0.82,
            color=(0.95, 0.80, 0.38),
            h_align='left',
            v_align='center',
        )
        y -= 34.0
        for item in results:
            city = str(item.get('name') or '').strip()
            region = str(item.get('region') or '').strip()
            label = city if not region else f'{city} — {region}'
            # OpenWeather's location id is the most stable query for the next
            # current-weather request.
            # Use the resolved English city + region directly. This avoids
            # old/stale location ids producing an unrelated place name.
            query_value = f'{city}, {region}, Iran' if region else f'{city}, Iran'
            btn = bw(
                parent=self._content,
                position=(26, y),
                size=(self._w - 90, 36),
                button_type='square',
                label=label,
                text_scale=0.72,
                color=(0.24, 0.24, 0.28),
                textcolor=(1, 1, 1),
                autoselect=True,
                on_activate_call=bui.WeakCall(
                    self._select_city_result, city, query_value, city, region,
                    item.get('lat'), item.get('lon'),
                ),
            )
            self._button_refs.append(btn)
            y -= row_h
        bui.containerwidget(edit=self._scroll, selected_child=self._button_refs[0])

    def _select_builtin(self, province, city):
        # Immediate selection: update the active city before any network
        # operation. This makes the checkmark/settings state deterministic.
        english_city = _city_search_alias(city)
        english_province = _province_english_name(province)
        self._select_city_result(
            city,
            f'{city}, {province}, Iran',
            english_city or city,
            province,
        )


    def _select_city_result(
        self, city, query_value, english_name=None, selected_province=None,
        selected_lat=None, selected_lon=None,
    ):
        global _city_picker_window
        city = str(city).strip()
        query_value = str(query_value).strip()

        # Use the exact province from the built-in picker when supplied; some
        # city names occur in more than one province.
        province = (
            str(selected_province).strip()
            if selected_province else _province_for_city(city)
        )
        temporary_english = _city_search_alias(city) or _english_city_fallback(city)

        with _settings_lock:
            _settings['city_name'] = city
            _settings['city_province'] = province or ''
            _settings['city_display_name'] = temporary_english
            _settings['city_query'] = query_value
            # OpenWeather search results carry exact coordinates. Persist
            # those coordinates so custom cities survive restart and weather
            # requests do not have to resolve an ambiguous city name again.
            try:
                lat_value = float(selected_lat) if selected_lat is not None else None
                lon_value = float(selected_lon) if selected_lon is not None else None
                if (
                    lat_value is not None and lon_value is not None
                    and 24.0 <= lat_value <= 40.5
                    and 43.5 <= lon_value <= 64.5
                ):
                    _settings['location_lat'] = lat_value
                    _settings['location_lon'] = lon_value
                else:
                    _settings['location_lat'] = None
                    _settings['location_lon'] = None
            except (TypeError, ValueError):
                _settings['location_lat'] = None
                _settings['location_lon'] = None
        _bump_city_search_token()
        _save_settings()

        token = _bump_weather_token()
        with _weather_lock:
            _weather_data['temperature'] = None
            _weather_data['weather_code'] = None
            _weather_data['condition_text'] = ''
            _weather_data['is_day'] = None
            _weather_data['location_name'] = temporary_english
            _weather_data['last_updated'] = None
            _weather_data['sunrise'] = None
            _weather_data['sunset'] = None
            _weather_data['timezone_offset'] = 0
            _weather_data['error'] = None
            _weather_data['offline'] = False

        _set_weather_timer_due(WEATHER_REFRESH_MIN_SECONDS)
        _start_weather_fetch(query_value, token)
        push('Weather location updated.', color=(0.4, 1.0, 0.5))
        self._close()


    def _back_to_settings(self):
        global _city_picker_window, _settings_window
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _city_picker_window = None
        _settings_window = None
        _SettingsWindow()

    def _close(self):
        global _city_picker_window
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        _city_picker_window = None
        try: bui.AppTimer(0.12, _open_settings)
        except Exception: _open_settings()


class _DatePickerWindow:
    def __init__(self):
        global _date_picker_window
        _date_picker_window = self

        self._w = 520.0
        self._h = 340.0
        x, y = _screen_center(self._w, self._h)
        parent = _overlay_parent()
        self._root = bui.containerwidget(
            parent=parent,
            position=(x, y),
            size=(self._w, self._h),
            transition='in_scale',
            scale=1.0,
            color=(0.17, 0.16, 0.20),
            claim_outside_clicks=False,
        )

        bui.textwidget(
            parent=self._root,
            position=(20, self._h - 48),
            size=(self._w - 78, 30),
            text='Date Format',
            h_align='center',
            v_align='center',
            scale=1.15,
            color=(1, 1, 1),
        )

        self._back_btn = bw(
            parent=self._root,
            position=(12, self._h - 49),
            size=(34, 34),
            button_type='square',
            label='‹‹‹',
            text_scale=0.72,
            color=(0.25, 0.32, 0.43),
            textcolor=(1, 1, 1),
            autoselect=True,
            on_activate_call=bui.WeakCall(self._back_to_settings),
        )
        self._close_btn = bw(
            parent=self._root,
            position=(self._w - 52, self._h - 49),
            size=(34, 34),
            button_type='square',
            label='✕',
            text_scale=0.9,
            color=(0.55, 0.12, 0.12),
            textcolor=(1, 1, 1),
            autoselect=True,
            on_activate_call=bui.WeakCall(self._close),
        )

        bui.textwidget(
            parent=self._root,
            position=(28, self._h - 88),
            size=(self._w - 56, 24),
            text='Select the date format used on the main screen and in chat.',
            scale=0.68,
            h_align='center',
            v_align='center',
            color=(0.78, 0.78, 0.82),
        )

        settings = _current_settings()
        now = datetime.now()
        modes = (
            ('jalali', 'شمسی'),
            ('gregorian', 'میلادی'),
            ('hijri', 'قمری'),
        )
        y = self._h - 145.0
        for mode, label in modes:
            selected = mode == settings.get('date_mode', 'jalali')
            example = _date_text(now, mode)
            btn = bw(
                parent=self._root,
                position=(60, y),
                size=(410, 48),
                button_type='square',
                label=f'{label}    —    {example}',
                text_scale=0.78,
                color=(0.25, 0.33, 0.25) if selected else (0.24, 0.24, 0.28),
                textcolor=(1, 1, 1),
                autoselect=True,
                on_activate_call=bui.WeakCall(self._select_mode, mode),
            )
            y -= 58.0

        bui.containerwidget(edit=self._root, cancel_button=self._close_btn)
        _cc_install_fullscreen_toggle(self)
    def _toggle_panel_fullscreen(self):
        _cc_toggle_panel_fullscreen(self)


    def _select_mode(self, mode):
        global _date_picker_window
        if mode not in ('jalali', 'gregorian', 'hijri'):
            return
        with _settings_lock:
            _settings['date_mode'] = mode
        _save_settings()
        date_mode_names = {'jalali': 'Shamsi', 'gregorian': 'Miladi', 'hijri': 'Ghamari'}
        push(f'Date format {date_mode_names.get(mode, mode)} saved.', color=(1.0, 0.55, 0.1))
        _date_picker_window = None
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        # Restore the settings panel after the temporary selector closes.
        try:
            bui.AppTimer(0.12, _open_settings)
        except Exception:
            _open_settings()

    def _back_to_settings(self):
        global _date_picker_window, _settings_window
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _date_picker_window = None
        _settings_window = None
        _SettingsWindow()

    def _close(self):
        global _date_picker_window
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _date_picker_window = None
        try: bui.AppTimer(0.12, _open_settings)
        except Exception: _open_settings()


class _WeatherIconPickerWindow:
    # Keep the original compact weather-icon settings: one editable emoji
    # for each main weather condition, rather than one row for every API code.
    # Day/Night is shown where the emoji itself clearly indicates it.
    _ITEMS = (
        ('clear_day', 'Clear (Day)', '☀️'),
        ('clear_night', 'Clear (Night)', '🌙'),
        ('few_clouds', 'Few Clouds (Day)', '🌤️'),
        ('cloudy', 'Cloudy', '☁️'),
        ('drizzle', 'Drizzle (Day)', '🌦️'),
        ('rain', 'Rain', '🌧️'),
        ('thunderstorm', 'Thunderstorm', '⛈️'),
        ('snow', 'Snow', '🌨️'),
        ('mist', 'Mist / Fog', '🌫️'),
    )
    _CHOICES = ('☀️','🌞','🌤️','⛅','☁️','🌥️','🌦️','🌧️','⛈️','🌨️','❄️','🌫️','🌙','🌛','⭐')
    _CHOICE_NAMES = {'☀️':'Sun','🌞':'Sun with Face','🌤️':'Sun Behind Small Cloud','⛅':'Sun Behind Cloud','☁️':'Cloud','🌥️':'Sun Behind Large Cloud','🌦️':'Sun Behind Rain Cloud','🌧️':'Cloud with Rain','⛈️':'Cloud with Lightning and Rain','🌨️':'Cloud with Snow','❄️':'Snowflake','🌫️':'Fog','🌙':'Crescent Moon','🌛':'First Quarter Moon with Face','⭐':'Star'}

    def __init__(self):
        global _weather_icon_picker_window
        _weather_icon_picker_window = self
        self._w = 560.0
        self._h = 560.0
        x, y = _screen_center(self._w, self._h)
        parent = _overlay_parent()
        self._root = bui.containerwidget(parent=parent, position=(x,y), size=(self._w,self._h),
                                         transition='in_scale', scale=1.0, color=(0.17,0.16,0.20), claim_outside_clicks=False)
        bui.textwidget(parent=self._root, position=(20,self._h-48), size=(self._w-82,30),
                       text='Weather Icons', h_align='center', v_align='center', scale=1.15, color=(1,1,1))
        self._back_btn = bw(parent=self._root, position=(12,self._h-49), size=(34,34),
                             button_type='square', label='‹‹‹', text_scale=0.72,
                             color=(0.25,0.32,0.43), textcolor=(1,1,1), autoselect=True,
                             on_activate_call=bui.WeakCall(self._back_to_settings))
        self._close_btn = bw(parent=self._root, position=(self._w-52,self._h-49), size=(34,34),
                             button_type='square', label='✕', text_scale=0.9,
                             color=(0.55,0.12,0.12), textcolor=(1,1,1), autoselect=True,
                             on_activate_call=bui.WeakCall(self._close))
        bui.textwidget(parent=self._root, position=(25,self._h-88), size=(self._w-50,24),
                       text='Select the emoji used for each weather condition.', scale=0.68,
                       h_align='center', v_align='center', color=(0.78,0.78,0.82))
        self._scroll = bui.scrollwidget(parent=self._root, position=(22,58), size=(self._w-44,self._h-160),
                                        highlight=False, capture_arrows=True,
                                        claims_left_right=True, claims_up_down=True)
        self._content = bui.containerwidget(parent=self._scroll, size=(self._w-44,650), background=False)
        self._buttons = {}
        settings = _current_settings()
        icons = settings.get('weather_icons') or {}
        y0 = 580
        for i,(key,name,default) in enumerate(self._ITEMS):
            y = y0 - i*62
            bui.textwidget(parent=self._content, position=(20,y+5), size=(285,34), text=name,
                           scale=0.82, color=(1,1,1), h_align='left', v_align='center')
            btn = bw(parent=self._content, position=(320,y), size=(145,40), button_type='square',
                     label=str(icons.get(key) or default), text_scale=1.0,
                     color=(0.05,0.40,0.50), textcolor=(1,1,1), autoselect=True,
                     on_activate_call=bui.WeakCall(self._cycle_icon,key))
            name_widget = bui.textwidget(parent=self._content, position=(320,y-19), size=(145,17),
                           text=self._CHOICE_NAMES.get(str(icons.get(key) or default), 'Weather Icon'), scale=.42, color=(.76,.79,.84),
                           h_align='center', v_align='center')
            self._choice_name_widgets = getattr(self, '_choice_name_widgets', {})
            self._choice_name_widgets[key] = name_widget
            self._buttons[key] = btn
        self._reset_btn = bw(parent=self._root, position=(18,15), size=(120,40),
                             button_type='square', label='Reset', text_scale=0.82,
                             color=(0.28,0.30,0.34), textcolor=(1,1,1), autoselect=True,
                             on_activate_call=bui.WeakCall(self._open_reset_confirm))
        self._save_btn = bw(parent=self._root, position=(self._w/2-90,15), size=(180,40),
                            button_type='square', label='Save', text_scale=0.85,
                            color=(0.05,0.40,0.50), textcolor=(1,1,1), autoselect=True,
                            on_activate_call=bui.WeakCall(self._save))
        bui.containerwidget(edit=self._root, cancel_button=self._close_btn)
        _cc_install_fullscreen_toggle(self)
    def _toggle_panel_fullscreen(self):
        _cc_toggle_panel_fullscreen(self)


    def _cycle_icon(self, key):
        icons = dict(getattr(self, '_pending_icons', _current_settings().get('weather_icons') or {}))
        current = icons.get(key) or next((d for k,n,d in self._ITEMS if k == key), '☁️')
        try:
            index = self._CHOICES.index(current)
        except ValueError:
            index = -1
        icons[key] = self._CHOICES[(index + 1) % len(self._CHOICES)]
        self._pending_icons = icons
        try:
            bui.buttonwidget(edit=self._buttons[key], label=icons[key])
        except Exception:
            pass

    def _save(self):
        global _weather_icon_picker_window
        icons = dict(getattr(self, '_pending_icons', _current_settings().get('weather_icons') or {}))
        with _settings_lock:
            _settings['weather_icons'] = icons
        _save_settings()
        push('Weather icons saved.', color=(1.0,0.55,0.1))
        self._close(reopen=True)

    def _open_reset_confirm(self):
        _WeatherIconResetConfirm(self)

    def _back_to_settings(self):
        global _weather_icon_picker_window, _settings_window
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _weather_icon_picker_window = None
        _settings_window = None
        _SettingsWindow()

    def _close(self, reopen=True):
        global _weather_icon_picker_window
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _weather_icon_picker_window = None
        if reopen:
            try: bui.AppTimer(0.12, _open_settings)
            except Exception: _open_settings()


class _WeatherIconResetConfirm:
    def __init__(self, owner):
        global _weather_icon_reset_confirm_window
        _weather_icon_reset_confirm_window = self
        self._owner = owner
        self._w = 430.0
        self._h = 220.0
        x, y = _screen_center(self._w, self._h)
        self._root = bui.containerwidget(parent=_overlay_parent(), position=(x,y), size=(self._w,self._h),
                                         transition='in_scale', scale=1.0, color=(0.17,0.16,0.20), claim_outside_clicks=False)
        bui.textwidget(parent=self._root, position=(22,self._h-62), size=(self._w-44,35),
                       text='Reset Weather Icons?', scale=1.05, h_align='center', v_align='center', color=(1,1,1))
        bui.textwidget(parent=self._root, position=(30,103), size=(self._w-60,50),
                       text='Reset all weather emojis to their original defaults?', scale=0.78,
                       h_align='center', v_align='center', color=(0.82,0.82,0.86))
        self._yes_btn = bw(parent=self._root, position=(35,28), size=(150,42), button_type='square', label='Yes',
                           text_scale=0.82, color=(0.05,0.40,0.50), textcolor=(1,1,1), autoselect=True,
                           on_activate_call=bui.WeakCall(self._yes))
        self._no_btn = bw(parent=self._root, position=(245,28), size=(150,42), button_type='square', label='No',
                          text_scale=0.82, color=(0.28,0.30,0.34), textcolor=(1,1,1), autoselect=True,
                          on_activate_call=bui.WeakCall(self._no))
        bui.containerwidget(edit=self._root, cancel_button=self._no_btn)
        _cc_install_fullscreen_toggle(self)

    def _dismiss(self):
        global _weather_icon_reset_confirm_window
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        _weather_icon_reset_confirm_window = None

    def _yes(self):
        defaults = {key: default for key, name, default in self._owner._ITEMS}
        self._owner._pending_icons = dict(defaults)
        with _settings_lock:
            _settings['weather_icons'] = dict(defaults)
        _save_settings()
        for key, value in defaults.items():
            try:
                bui.buttonwidget(edit=self._owner._buttons[key], label=value)
            except Exception:
                pass
        self._dismiss()
        push('Weather icons reset to defaults.', color=(1.0,0.55,0.1))

    def _no(self):
        self._dismiss()


class _SunIconTimePicker:
    def __init__(self, mode='settings'):
        global _sun_icon_picker_window
        _sun_icon_picker_window=self
        self._mode=mode
        self._w,self._h=540.0,420.0
        x,y=_screen_center(self._w,self._h)
        self._root=bui.containerwidget(parent=_overlay_parent(),position=(x,y),size=(self._w,self._h),transition='in_scale',scale=1.0,color=(.17,.16,.20), claim_outside_clicks=False)
        bui.textwidget(parent=self._root,position=(30,self._h-30),size=(self._w-82,30),text='Sun Icons',h_align='center',v_align='center',scale=1.15,color=(1,1,1))
        self._back_btn=bw(parent=self._root,position=(12,self._h-69),size=(34,34),button_type='square',label='‹‹‹',text_scale=.72,color=(.25,.32,.43),textcolor=(1,1,1),autoselect=True,on_activate_call=bui.WeakCall(self._back_to_settings))
        self._close_btn=bw(parent=self._root,position=(self._w-52,self._h-69),size=(34,34),button_type='square',label='✕',text_scale=.9,color=(.62,.16,.34),textcolor=(1,1,1),autoselect=True,on_activate_call=bui.WeakCall(self._close))
        self._draw_settings()
        bui.containerwidget(edit=self._root,cancel_button=self._close_btn)
        _cc_install_fullscreen_toggle(self)
    def _toggle_panel_fullscreen(self):
        _cc_toggle_panel_fullscreen(self)


    def _draw_settings(self):
        settings=_current_settings()
        bui.textwidget(parent=self._root,position=(28,self._h-108),size=(self._w-56,26),text='Choose when the sunrise and sunset icons appear beside Clock.',scale=.67,h_align='center',v_align='center',color=(.78,.78,.82))
        self._enabled=bui.checkboxwidget(parent=self._root,position=(28,self._h-160),size=(500,38),text='Show Sunrise / Sunset / Day Icons',value=bool(settings.get('sun_icons_enabled',True)),autoselect=True,on_value_change_call=bui.WeakCall(self._toggle))
        self._make_time_range_row('🌅 Sunrise icon','sunrise_icon_time',settings.get('sunrise_icon_time','06:00'),'sunrise_icon_until',settings.get('sunrise_icon_until','06:30'),self._h-205)
        self._make_time_range_row('🌇 Sunset icon','sunset_icon_time',settings.get('sunset_icon_time','18:00'),'sunset_icon_until',settings.get('sunset_icon_until','19:00'),self._h-265)
        self._make_time_range_row('☀️ Day icon','sun_day_icon_time',settings.get('sun_day_icon_time','09:00'),'sun_day_icon_until',settings.get('sun_day_icon_until','20:20'),self._h-325)
        self._save_btn=bw(parent=self._root,position=(self._w/2-90,24),size=(180,42),button_type='square',label='Save',text_scale=.85,color=(.20,.34,.48),textcolor=(1,1,1),autoselect=True,on_activate_call=bui.WeakCall(self._save))
        
    def _make_time_range_row(self,label,from_key,from_value,until_key,until_value,y):
        bui.textwidget(parent=self._root,position=(22,y+5),size=(150,30),text=label,scale=.72,color=(1,1,1),h_align='left',v_align='center')
        bui.textwidget(parent=self._root,position=(174,y+5),size=(36,24),text='From',scale=.55,color=(.70,.70,.75),h_align='left',v_align='center')
        from_field=bui.textwidget(parent=self._root,position=(207,y),size=(72,34),text=str(from_value or ''),editable=True,selectable=True,max_chars=5,description='HH:MM',color=(1,1,1),h_align='center',v_align='center',scale=.72)
        bui.textwidget(parent=self._root,position=(285,y+5),size=(36,24),text='Until',scale=.55,color=(.70,.70,.75),h_align='left',v_align='center')
        until_field=bui.textwidget(parent=self._root,position=(322,y),size=(72,34),text=str(until_value or ''),editable=True,selectable=True,max_chars=5,description='HH:MM',color=(1,1,1),h_align='center',v_align='center',scale=.72)
        setattr(self,'_'+from_key,from_field); setattr(self,'_'+until_key,until_field)
    def _toggle(self,value):
        with _settings_lock:_settings['sun_icons_enabled']=bool(value)
        _save_settings()
    def _validate_time(self,value,name):
        value=str(value or '').strip()
        if len(value)!=5 or value[2]!=':' or not value[:2].isdigit() or not value[3:].isdigit():
            push(f'Error: {name} must use HH:MM format.',color=(1,.25,.25)); return None
        hour=int(value[:2]); minute=int(value[3:])
        if not 0<=hour<=23:
            push(f'Error: {name} hour must be between 00 and 23.',color=(1,.25,.25)); return None
        if not 0<=minute<=59:
            push(f'Error: {name} minute must be between 00 and 59.',color=(1,.25,.25)); return None
        return f'{hour:02d}:{minute:02d}'
    def _save(self):
        vals=[]
        for attr,name in [('_sunrise_icon_time','Sunrise icon From'),('_sunrise_icon_until','Sunrise icon Until'),('_sunset_icon_time','Sunset icon From'),('_sunset_icon_until','Sunset icon Until'),('_sun_day_icon_time','Day icon From'),('_sun_day_icon_until','Day icon Until')]:
            value=self._validate_time(bui.textwidget(query=getattr(self,attr)),name)
            if value is None:return
            vals.append(value)
        with _settings_lock:
            _settings['sunrise_icon_time'],_settings['sunrise_icon_until'],_settings['sunset_icon_time'],_settings['sunset_icon_until'],_settings['sun_day_icon_time'],_settings['sun_day_icon_until']=vals
        _save_settings(); push('☀️ Sun icon times saved.',color=(1,.55,.1)); self._close(True)
    def _back_to_settings(self):
        global _sun_icon_picker_window, _settings_window
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _sun_icon_picker_window = None
        _settings_window = None
        _SettingsWindow()

    def _close(self,reopen=True):
        global _sun_icon_picker_window,_settings_window
        try:bui.containerwidget(edit=self._root,transition='out_scale')
        except Exception:pass
        _sun_icon_picker_window=None
        if reopen:
            try:bui.AppTimer(.01,_open_settings)
            except Exception:_open_settings()


class _ClockSettingsWindow:
    def __init__(self):
        global _clock_settings_window
        _clock_settings_window = self
        self._w = 600.0
        self._h = 500.0
        x, y = _screen_center(self._w, self._h)
        parent = _overlay_parent()
        self._root = bui.containerwidget(parent=parent, position=(x, y), size=(self._w, self._h),
                                         transition='in_scale', scale=1.0, color=(0.17, 0.16, 0.20), claim_outside_clicks=False)
        bui.textwidget(parent=self._root, position=(20, self._h-48), size=(self._w-82, 30),
                       text='Clock / Time', h_align='center', v_align='center', scale=1.15, color=(1,1,1))
        self._close_btn = bw(parent=self._root, position=(self._w-52, self._h-49), size=(34,34),
                             button_type='square', label='✕', text_scale=.9, color=(.62,.16,.34),
                             textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._close))
        self._back_btn = bw(parent=self._root, position=(27, self._h-49), size=(42,34),
                            button_type='square', label='‹‹‹', text_scale=.72, color=(.25,.32,.43),
                            textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._back_to_settings))
        settings = _current_settings()
        self._preview_format = settings.get('clock_format', '24h')
        self._enabled_value = bool(settings.get('clock_enabled', True))
        self._seconds_value = bool(settings.get('clock_show_seconds', True))

        bui.textwidget(parent=self._root, position=(30, 390), size=(190, 28), text='Clock Enabled',
                       scale=.88, color=(1,1,1), h_align='left', v_align='center')
        self._enabled = bui.checkboxwidget(parent=self._root, position=(400, 382), size=(150, 40), text='',
                                           value=self._enabled_value, autoselect=True,
                                           on_value_change_call=bui.WeakCall(self._on_enabled_changed))

        bui.textwidget(parent=self._root, position=(30, 320), size=(190, 28), text='Clock Format',
                       scale=.88, color=(1,1,1), h_align='left', v_align='center')
        self._format_btn = bw(parent=self._root, position=(250, 315), size=(125,36), button_type='square',
                              label=settings.get('clock_format','24h'), text_scale=.80, color=(.20,.34,.48),
                              textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._toggle_format))
        bui.textwidget(parent=self._root, position=(390, 320), size=(175,28), text='24h / 12h', scale=.72,
                       color=(.85,.85,.9), h_align='center', v_align='center')

        bui.textwidget(parent=self._root, position=(30, 250), size=(190, 28), text='Show Seconds',
                       scale=.88, color=(1,1,1), h_align='left', v_align='center')
        self._seconds = bui.checkboxwidget(parent=self._root, position=(400, 242), size=(150,40), text='',
                                           value=self._seconds_value, autoselect=True,
                                           on_value_change_call=bui.WeakCall(self._on_seconds_changed))

        bui.textwidget(parent=self._root, position=(30, 165), size=(540, 30),
                       text='Preview', scale=.82, color=(.78,.78,.82), h_align='center', v_align='center')
        self._preview = bui.textwidget(parent=self._root, position=(30, 120), size=(540, 45),
                                       text=_clock_time_text(datetime.now()), scale=1.25, color=(1,1,1),
                                       h_align='center', v_align='center')
        self._preview_timer = bui.AppTimer(1.0, bui.WeakCall(self._update_preview), repeat=True)

        self._save_btn = bw(parent=self._root, position=(205, 45), size=(190, 42), button_type='square',
                            label='Save', text_scale=.85, color=(.05,.40,.50), textcolor=(1,1,1),
                            autoselect=True, on_activate_call=bui.WeakCall(self._save))
        bui.containerwidget(edit=self._root, cancel_button=self._close_btn)
        _cc_install_fullscreen_toggle(self)
    def _toggle_panel_fullscreen(self):
        _cc_toggle_panel_fullscreen(self)


    def _toggle_format(self):
        current = self._preview_format
        new_value = '12h' if current == '24h' else '24h'
        self._preview_format = new_value
        bui.buttonwidget(edit=self._format_btn, label=new_value)
        self._update_preview()

    def _on_enabled_changed(self, value):
        self._enabled_value = bool(value)

    def _on_seconds_changed(self, value):
        self._seconds_value = bool(value)
        self._update_preview()

    def _update_preview(self):
        try:
            now = datetime.now()
            show_seconds = self._seconds_value
            if self._preview_format == '12h':
                value = now.strftime('%I:%M:%S' if show_seconds else '%I:%M').lstrip('0')
            else:
                value = now.strftime('%H:%M:%S' if show_seconds else '%H:%M')
            bui.textwidget(edit=self._preview, text=value)
        except Exception:
            pass

    def _save(self):
        try:
            enabled = self._enabled_value
            show_seconds = self._seconds_value
        except Exception as exc:
            push(f'Clock / Time save failed: {exc}', color=(1.0,.25,.25))
            return
        with _settings_lock:
            _settings['clock_enabled'] = enabled
            _settings['clock_show_seconds'] = show_seconds
            _settings['clock_format'] = self._preview_format
        _save_settings()
        _update_settings_format_controls()
        push('Clock / Time settings saved.', color=(1.0,.55,.1))
        self._close(True)

    def _back_to_settings(self):
        global _clock_settings_window, _settings_window
        try:
            if self._preview_timer is not None:
                self._preview_timer.cancel()
        except Exception:
            pass
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _clock_settings_window = None
        _settings_window = None
        _SettingsWindow()

    def _close(self, from_button=False):
        global _clock_settings_window
        try:
            self._preview_timer.cancel()
        except Exception:
            pass
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _clock_settings_window = None
        try: bui.AppTimer(.01, _open_settings)
        except Exception: pass


class _MoonSettingsWindow:
    def __init__(self):
        global _moon_settings_window
        _moon_settings_window = self
        self._w, self._h = 540.0, 440.0
        x, y = _screen_center(self._w, self._h)
        self._root = bui.containerwidget(parent=_overlay_parent(), position=(x,y), size=(self._w,self._h), transition='in_scale', color=(0.17,0.16,0.20), claim_outside_clicks=False)
        bui.textwidget(parent=self._root, position=(20,self._h-30), size=(self._w-82,30), text='Moon Icons', scale=1.15, h_align='center', v_align='center', color=(1,1,1))
        self._close_btn=bw(parent=self._root, position=(self._w-52,self._h-69), size=(34,34), button_type='square', label='✕', text_scale=.9, color=(.62,.16,.34), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._close))
        self._back_btn=bw(parent=self._root, position=(22,self._h-69), size=(42,34), button_type='square', label='‹‹‹', text_scale=.72, color=(.25,.32,.43), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._back_to_settings))
        self._settings_tab=bw(parent=self._root, position=(125,330), size=(130,38), button_type='square', label='Settings', text_scale=.78, color=(.25,.48,.30), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._open_settings_tab))
        self._set_tab=bw(parent=self._root, position=(285,330), size=(130,38), button_type='square', label='Set', text_scale=.78, color=(.05,.40,.50), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._open_set_tab))
        s=_current_settings()
        self._enabled_value=bool(s.get('moon_enabled',True))
        self._phase_value=bool(s.get('moon_show_phase',True))
        self._illum_value=bool(s.get('moon_show_illumination',True))
        self._enabled=bui.checkboxwidget(parent=self._root, position=(28,270), size=(480,38), text='Enable Moon System', value=self._enabled_value, autoselect=True, on_value_change_call=bui.WeakCall(self._moon_enabled_changed))
        self._phase=bui.checkboxwidget(parent=self._root, position=(28,218), size=(480,38), text='Show moon phase', value=self._phase_value, autoselect=True, on_value_change_call=bui.WeakCall(self._moon_phase_changed))
        self._illum=bui.checkboxwidget(parent=self._root, position=(28,166), size=(480,38), text='Show illumination percentage', value=self._illum_value, autoselect=True, on_value_change_call=bui.WeakCall(self._moon_illum_changed))
        bui.textwidget(parent=self._root, position=(28,122), size=(480,22), text='Moon phase emoji set (8 phases)', scale=.70, color=(.78,.78,.82), h_align='center', v_align='center')
        self._emoji_fields=[]
        emojis=s.get('moon_phase_emojis') or ['🌑','🌒','🌓','🌔','🌕','🌖','🌗','🌘']
        for i,e in enumerate(emojis):
            col=i%4; row=i//4
            f=bui.textwidget(parent=self._root, position=(70+col*105,84-row*42), size=(72,34), text=str(e), editable=True, selectable=True, max_chars=8, description='Choose Emoji', h_align='center', v_align='center', scale=.9)
            self._emoji_fields.append(f)
        self._save_btn=bw(parent=self._root, position=(self._w/2-90,2), size=(180,36), button_type='square', label='Save', text_scale=.85, color=(.05,.40,.50), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._save))
        bui.containerwidget(edit=self._root,cancel_button=self._close_btn)
        _cc_install_fullscreen_toggle(self)
    def _toggle_panel_fullscreen(self):
        _cc_toggle_panel_fullscreen(self)

    def _set_tab_colors(self, settings_active):
        bui.buttonwidget(edit=self._settings_tab, color=(.25,.48,.30) if settings_active else (.20,.34,.48))
        bui.buttonwidget(edit=self._set_tab, color=(.20,.34,.48) if settings_active else (.25,.48,.30))
    def _open_settings_tab(self):
        self._set_tab_colors(True)
    def _open_set_tab(self):
        global _moon_settings_window, _settings_window
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _moon_settings_window=None
        _MoonSetWindow()
    def _moon_enabled_changed(self,value): self._enabled_value=bool(value)
    def _moon_phase_changed(self,value): self._phase_value=bool(value)
    def _moon_illum_changed(self,value): self._illum_value=bool(value)
    def _save(self):
        vals=[str(bui.textwidget(query=f)).strip() for f in self._emoji_fields]
        if not all(vals): push('Moon phase emojis cannot be empty.', color=(1,.25,.25)); return
        def _is_emoji_value(value):
            # Allow common emoji sequences (including variation selectors and
            # ZWJ/skin-tone modifiers), but reject ordinary words/numbers.
            value = str(value).strip()
            if not (1 <= len(value) <= 8):
                return False
            base_found = False
            for ch in value:
                cp = ord(ch)
                if (0x1F000 <= cp <= 0x1FAFF or 0x2600 <= cp <= 0x27BF or
                        0x2300 <= cp <= 0x23FF or 0x2B00 <= cp <= 0x2BFF):
                    base_found = True
                elif cp in (0xFE0E, 0xFE0F, 0x200D) or 0x1F3FB <= cp <= 0x1F3FF:
                    continue
                else:
                    return False
            return base_found
        for index,value in enumerate(vals,1):
            if not _is_emoji_value(value):
                push(f'Moon emoji {index} must be an emoji (up to 8 characters).',color=(1,.25,.25)); return
        with _settings_lock:
            _settings['moon_enabled']=self._enabled_value; _settings['moon_show_phase']=self._phase_value; _settings['moon_show_illumination']=self._illum_value; _settings['moon_phase_emojis']=vals
        _save_settings(); push('Moon settings saved.',color=(1,.55,.1)); self._close(True)
    def _back_to_settings(self):
        global _moon_settings_window, _settings_window
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _moon_settings_window = None
        _settings_window = None
        _SettingsWindow()

    def _close(self,reopen=True):
        global _moon_settings_window,_settings_window
        try:bui.containerwidget(edit=self._root,transition='out_scale')
        except Exception:pass
        _moon_settings_window=None
        if reopen:
            try:bui.AppTimer(.01,_open_settings)
            except Exception:_open_settings()


class _MoonSetWindow:
    def __init__(self):
        global _moon_settings_window
        _moon_settings_window=self
        self._w,self._h=540.0,440.0
        x,y=_screen_center(self._w,self._h)
        self._root=bui.containerwidget(parent=_overlay_parent(),position=(x,y),size=(self._w,self._h),transition='in_scale',color=(.17,.16,.20), claim_outside_clicks=False)
        bui.textwidget(parent=self._root,position=(20,self._h-30),size=(self._w-82,30),text='Moon Icons',scale=1.15,h_align='center',v_align='center',color=(1,1,1))
        self._close_btn=bw(parent=self._root,position=(self._w-52,self._h-69),size=(34,34),button_type='square',label='✕',text_scale=.9,color=(.62,.16,.34),textcolor=(1,1,1),autoselect=True,on_activate_call=bui.WeakCall(self._close))
        self._settings_tab=bw(parent=self._root,position=(125,330),size=(130,38),button_type='square',label='Settings',text_scale=.78,color=(.20,.34,.48),textcolor=(1,1,1),autoselect=True,on_activate_call=bui.WeakCall(self._open_settings))
        self._set_tab=bw(parent=self._root,position=(285,330),size=(130,38),button_type='square',label='Set',text_scale=.78,color=(.25,.48,.30),textcolor=(1,1,1),autoselect=True,on_activate_call=bui.WeakCall(self._save_dummy))
        bui.textwidget(parent=self._root,position=(28,292),size=(480,26),text='Set the time range for the moon phase icon.',scale=.70,color=(.78,.78,.82),h_align='center',v_align='center')
        s=_current_settings()
        from_time=str(s.get('moon_phase_time') or '20:20')
        until_time=str(s.get('moon_phase_until') or '06:00')
        bui.textwidget(parent=self._root,position=(28,246),size=(130,30),text='Moon phase',scale=.78,color=(1,1,1),h_align='left',v_align='center')
        emojis=s.get('moon_phase_emojis') or ['🌑','🌒','🌓','🌔','🌕','🌖','🌗','🌘']
        # Display the phases in the same order as the original Set row, but
        # source each symbol from the user's editable 8-phase set.
        order=(7,6,5,4,3,2,1,0)
        self._phase_widgets=[]
        for col,index in enumerate(order):
            w=bui.textwidget(parent=self._root,position=(145+col*43,246),size=(43,30),text=str(emojis[index]),scale=.72,color=(1,1,1),h_align='center',v_align='center')
            self._phase_widgets.append(w)
        bui.textwidget(parent=self._root,position=(28,195),size=(48,30),text='From',scale=.70,color=(.78,.78,.82),h_align='left',v_align='center')
        self._from_field=bui.textwidget(parent=self._root,position=(72,195),size=(105,30),text=from_time,editable=True,selectable=True,max_chars=5,description='HH:MM',scale=.78,h_align='center',v_align='center')
        bui.textwidget(parent=self._root,position=(195,195),size=(55,30),text='Until',scale=.70,color=(.78,.78,.82),h_align='left',v_align='center')
        self._until_field=bui.textwidget(parent=self._root,position=(248,195),size=(105,30),text=until_time,editable=True,selectable=True,max_chars=5,description='HH:MM',scale=.78,h_align='center',v_align='center')
        self._save_btn=bw(parent=self._root,position=(self._w/2-90,28),size=(180,38),button_type='square',label='Save',text_scale=.85,color=(.20,.34,.48),textcolor=(1,1,1),autoselect=True,on_activate_call=bui.WeakCall(self._save))
        bui.containerwidget(edit=self._root,cancel_button=self._close_btn)
        _cc_install_fullscreen_toggle(self)
    def _open_settings(self):
        global _moon_settings_window
        try:bui.containerwidget(edit=self._root,transition='out_scale')
        except Exception:pass
        _moon_settings_window=None; _MoonSettingsWindow()
    def _save_dummy(self): pass
    def _save(self):
        from_value=str(bui.textwidget(query=self._from_field)).strip()
        until_value=str(bui.textwidget(query=self._until_field)).strip()
        if not _valid_clock_time(from_value):
            push('Moon phase From must use HH:MM format.',color=(1,.25,.25)); return
        if not _valid_clock_time(until_value):
            push('Moon phase Until must use HH:MM format.',color=(1,.25,.25)); return
        with _settings_lock:
            _settings['moon_phase_time']=from_value
            _settings['moon_phase_until']=until_value
        _save_settings()
        push(f'🌙 Moon phase: From {from_value} Until {until_value} saved.',color=(1,.55,.1))
        self._close(True)
    def _close(self,reopen=True):
        global _moon_settings_window,_settings_window
        try:bui.containerwidget(edit=self._root,transition='out_scale')
        except Exception:pass
        _moon_settings_window=None
        if reopen:
            try:bui.AppTimer(.01,_open_settings)
            except Exception:_open_settings()


class _SmartDisplayWindow:
    def __init__(self):
        global _smart_display_window
        _smart_display_window=self
        self._w,self._h=570.0,540.0
        x,y=_screen_center(self._w,self._h)
        self._root=bui.containerwidget(parent=_overlay_parent(),position=(x,y),size=(self._w,self._h),transition='in_scale',color=(.17,.16,.20), claim_outside_clicks=False)
        bui.textwidget(parent=self._root,position=(20,self._h-68),size=(self._w-82,30),text='Smart Display',scale=1.15,h_align='center',v_align='center',color=(1,1,1))
        self._close_btn=bw(parent=self._root,position=(self._w-52,self._h-69),size=(34,34),button_type='square',label='✕',text_scale=.9,color=(.62,.16,.34),textcolor=(1,1,1),autoselect=True,on_activate_call=bui.WeakCall(self._close))
        self._back_btn=bw(parent=self._root,position=(22,self._h-69),size=(42,34),button_type='square',label='‹‹‹',text_scale=.72,color=(.25,.32,.43),textcolor=(1,1,1),autoselect=True,on_activate_call=bui.WeakCall(self._back_to_settings))
        s=_current_settings(); rules=s.get('smart_rules') or {}; emojis=s.get('smart_emojis') or {}
        self._enabled_value=bool(s.get('smart_display_enabled',True))
        self._enabled=bui.checkboxwidget(parent=self._root,position=(28,420),size=(510,38),text='Enable Smart Display',value=self._enabled_value,autoselect=True,on_value_change_call=bui.WeakCall(self._enabled_changed))
        self._fields={}; rows=[('night','Night','🌙'),('rain','Rain','🌧️'),('snow','Snow','❄️'),('thunderstorm','Thunderstorm','⛈️'),('hot','Hot temperature','🔥'),('cold','Cold temperature','🥶')]
        for i,(key,label,default) in enumerate(rows):
            y=365-i*48
            self._fields[key]=bui.textwidget(parent=self._root,position=(395,y),size=(80,34),text=str(emojis.get(key) or default),editable=True,selectable=True,max_chars=4,h_align='center',v_align='center',scale=.82)
            bui.checkboxwidget(parent=self._root,position=(28,y),size=(340,36),text=label,value=bool(rules.get(key,False)),autoselect=True,on_value_change_call=bui.WeakCall(self._rule_changed,key))
        self._hot=bui.textwidget(parent=self._root,position=(120,76),size=(90,34),text=str(s.get('smart_hot_threshold',30)),editable=True,selectable=True,max_chars=8,h_align='center',v_align='center')
        self._cold=bui.textwidget(parent=self._root,position=(370,76),size=(90,34),text=str(s.get('smart_cold_threshold',5)),editable=True,selectable=True,max_chars=8,h_align='center',v_align='center')
        bui.textwidget(parent=self._root,position=(28,81),size=(88,25),text='Hot ≥ °C',scale=.68,color=(.78,.78,.82),h_align='left',v_align='center')
        bui.textwidget(parent=self._root,position=(278,81),size=(88,25),text='Cold ≤ °C',scale=.68,color=(.78,.78,.82),h_align='left',v_align='center')
        self._rule_values=dict(rules)
        self._save_btn=bw(parent=self._root,position=(self._w/2-90,22),size=(180,42),button_type='square',label='Save',text_scale=.85,color=(.20,.34,.48),textcolor=(1,1,1),autoselect=True,on_activate_call=bui.WeakCall(self._save))
        bui.containerwidget(edit=self._root,cancel_button=self._close_btn)
        _cc_install_fullscreen_toggle(self)
    def _toggle_panel_fullscreen(self):
        _cc_toggle_panel_fullscreen(self)

    def _enabled_changed(self,value): self._enabled_value=bool(value)
    def _rule_changed(self,key,value): self._rule_values[key]=bool(value)
    def _save(self):
        try:
            hot=float(bui.textwidget(query=self._hot))
            cold=float(bui.textwidget(query=self._cold))
            if not math.isfinite(hot) or not math.isfinite(cold):
                raise ValueError('Temperature thresholds must be finite numbers.')
        except Exception:
            push('Temperature thresholds must be valid numbers (not NaN or infinity).',color=(1,.25,.25)); return
        if not (-80 <= hot <= 80) or not (-80 <= cold <= 80):
            push('Temperature thresholds must be between -80 and 80 °C.',color=(1,.25,.25)); return
        if hot<=cold: push('Hot threshold must be higher than Cold threshold.',color=(1,.25,.25)); return
        emojis={k:str(bui.textwidget(query=v)).strip() for k,v in self._fields.items()}
        if not all(emojis.values()): push('Smart Display emojis cannot be empty.',color=(1,.25,.25)); return
        with _settings_lock:
            _settings['smart_display_enabled']=self._enabled_value
            _settings['smart_rules']=dict(self._rule_values)
            _settings['smart_hot_threshold']=hot; _settings['smart_cold_threshold']=cold; _settings['smart_emojis']=emojis
        _save_settings(); push('Smart Display settings saved.',color=(1,.55,.1)); self._close(True)
    def _back_to_settings(self):
        global _smart_display_window, _settings_window
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _smart_display_window = None
        _settings_window = None
        _SettingsWindow()

    def _close(self,reopen=True):
        global _smart_display_window,_settings_window
        try:bui.containerwidget(edit=self._root,transition='out_scale')
        except Exception:pass
        _smart_display_window=None
        if reopen:
            try:bui.AppTimer(.01,_open_settings)
            except Exception:_open_settings()


_network_status_window = None


class _NetworkStatusWindow:
    """Controls for the live network-state indicator shown on the Main Page."""
    _OPTIONS = (
        ('show_connecting', 'Connecting (◌)',
         'Shown while the first connectivity check is running.'),
        ('show_no_internet', 'No Internet (⊗)',
         'Shown when TCP checks to multiple public endpoints fail.'),
        ('show_server_unavailable', 'Server Unavailable (⊘)',
         'Shown when Internet works but OpenWeather is unavailable.'),
        ('show_high_latency', 'High Latency (⏱)',
         'Shown when connection or API response reaches the limit.'),
        ('show_connection_error', 'Connection Error (⚠)',
         'Shown for API/HTTP errors, not Internet outages or server downtime.'),
    )

    def __init__(self):
        global _network_status_window
        _network_status_window = self
        self._w, self._h = 570.0, 520.0
        x, y = _screen_center(self._w, self._h)
        self._root = bui.containerwidget(
            parent=_overlay_parent(), position=(x, y), size=(self._w, self._h),
            transition='in_scale', color=(0.17, 0.16, 0.20),
            claim_outside_clicks=False)
        bui.textwidget(parent=self._root, position=(65, self._h-54),
                       size=(self._w-130, 28), text='Network Status',
                       scale=1.08, h_align='center', v_align='center', color=(1,1,1))
        self._back_btn = bw(parent=self._root, position=(18,self._h-57), size=(40,32),
                            button_type='square', label='‹‹‹', text_scale=.72,
                            color=(.25,.32,.43), textcolor=(1,1,1), autoselect=True,
                            on_activate_call=bui.WeakCall(self._back_to_settings))
        self._close_btn = bw(parent=self._root, position=(self._w-52,self._h-57), size=(34,32),
                             button_type='square', label='✕', text_scale=.86,
                             color=(.62,.16,.34), textcolor=(1,1,1), autoselect=True,
                             on_activate_call=bui.WeakCall(self._close))

        # All options live in one scrollable content area. The title, save,
        # back, close and shared fullscreen controls remain fixed in place.
        self._scroll = bui.scrollwidget(
            parent=self._root, position=(20,62), size=(self._w-40,382),
            highlight=False, capture_arrows=True,
            claims_left_right=True, claims_up_down=True)
        self._content = bui.containerwidget(
            parent=self._scroll, size=(self._w-40,650), background=False)

        self._enabled_value = _coerce_bool(
            (_current_settings().get('network_status') or {}).get('enabled', True), True)
        self._values = dict(_current_settings().get('network_status') or {})
        self._master = bui.checkboxwidget(
            parent=self._content, position=(18,590), size=(490,34),
            text='Enable Network Status', value=self._enabled_value,
            autoselect=True, on_value_change_call=bui.WeakCall(self._master_changed))
        bui.textwidget(parent=self._content, position=(-60,562), size=(470,20),
                       text='Show the connection state beside the weather line.',
                       scale=.65, color=(.80,.82,.87), h_align='left', v_align='center')
        self._status_text = bui.textwidget(
            parent=self._content, position=(20,520), size=(490,24),
            text=self._status_summary(), scale=.78, color=(.45,.88,.65),
            h_align='left', v_align='center')
        self._checkboxes = {}
        for index, (key, label, description) in enumerate(self._OPTIONS):
            y_pos = 466 - index * 78
            self._checkboxes[key] = bui.checkboxwidget(
                parent=self._content, position=(18,y_pos), size=(490,34),
                text=label, value=_coerce_bool(self._values.get(key, True), True),
                autoselect=True,
                on_value_change_call=bui.WeakCall(self._option_changed, key))
            bui.textwidget(parent=self._content, position=(-60,y_pos-27), size=(470,20),
                           text=description, scale=.65, color=(.76,.78,.83),
                           h_align='left', v_align='center')
        bui.textwidget(parent=self._content, position=(18,78), size=(300,28),
                       text='High latency threshold (300–5000 ms)',
                       scale=.72, color=(.88,.89,.93), h_align='left', v_align='center')
        self._latency_field = bui.textwidget(
            parent=self._content, position=(365,74), size=(110,34),
            text=str(self._values.get('latency_threshold_ms', 1200)),
            editable=True, selectable=True, max_chars=5,
            h_align='center', v_align='center')
        try:
            bui.scrollwidget(edit=self._scroll, scroll_position=(0,268))
        except Exception:
            pass
        self._status_timer = bui.AppTimer(
            0.5, bui.WeakCall(self._refresh_status), repeat=True)
        self._save_btn = bw(parent=self._root, position=(self._w/2-88,14), size=(176,38),
                            button_type='square', label='Save', text_scale=.84,
                            color=(.20,.34,.48), textcolor=(1,1,1), autoselect=True,
                            on_activate_call=bui.WeakCall(self._save))
        bui.containerwidget(edit=self._root, cancel_button=self._close_btn)
        # Follow the same shared fullscreen preference and toggle as the
        # other settings panels; it scales this panel and its scroll viewport.
        _cc_install_fullscreen_toggle(self)

    def _toggle_panel_fullscreen(self):
        _cc_toggle_panel_fullscreen(self)

    def _status_summary(self):
        snapshot = _network_status_snapshot()
        state = snapshot.get('state', 'connecting')
        names = {
            'connecting': 'Connecting…', 'online': 'Online',
            'no_internet': 'No Internet', 'server_unavailable': 'Server Unavailable',
            'high_latency': 'High Latency', 'connection_error': 'Connection Error',
        }
        latency = snapshot.get('latency_ms')
        latency_text = f' | {latency:.0f} ms' if latency is not None else ''
        return f"Current status: {names.get(state, state)}{latency_text}"

    def _refresh_status(self):
        try:
            if _network_status_window is not self or not self._root.exists():
                timer = getattr(self, '_status_timer', None)
                if timer is not None:
                    timer.cancel()
                return
            bui.textwidget(edit=self._status_text, text=self._status_summary())
        except Exception:
            pass

    def _master_changed(self, value):
        self._enabled_value = bool(value)

    def _option_changed(self, key, value):
        self._values[key] = bool(value)

    def _save(self):
        updated = dict(_current_settings().get('network_status') or {})
        updated['enabled'] = bool(self._enabled_value)
        for key, _, _ in self._OPTIONS:
            updated[key] = bool(self._values.get(key, True))
        try:
            latency_threshold = int(str(bui.textwidget(query=self._latency_field)).strip())
        except (TypeError, ValueError, OverflowError):
            push('Latency threshold must be a whole number (300–5000 ms).',
                 color=(1.0,.25,.25)); return
        if not 300 <= latency_threshold <= 5000:
            push('Latency threshold must be between 300 and 5000 ms.',
                 color=(1.0,.25,.25)); return
        updated['latency_threshold_ms'] = latency_threshold
        with _settings_lock:
            _settings['network_status'] = updated
        _save_settings()
        if updated['enabled']:
            current = _network_status_snapshot().get('state')
            if current in ('no_internet', 'connecting'):
                _set_network_status('connecting', None, 'Network checks enabled')
            _start_network_probe()
        push('Network Status settings saved.', color=(1.0,.55,.1))
        self._close(True)

    def _back_to_settings(self):
        global _network_status_window, _settings_window
        self._stop_timer()
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        _network_status_window = None
        _settings_window = None
        _SettingsWindow()

    def _stop_timer(self):
        try:
            timer = getattr(self, '_status_timer', None)
            if timer is not None:
                timer.cancel()
        except Exception:
            pass

    def _close(self, reopen=True):
        global _network_status_window, _settings_window
        self._stop_timer()
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        _network_status_window = None
        if reopen:
            try:
                bui.AppTimer(.01, _open_settings)
            except Exception:
                _open_settings()


def _separator_line_text(appearance, width_factor=1.0, scale_factor=1.0):
    """Build a divider whose visual length stays independent of its thickness."""
    try:
        length = max(60, min(160, int(appearance.get('separator_length', 136))))
    except (TypeError, ValueError, OverflowError):
        length = 136
    try:
        thickness = max(0.20, min(0.65, float(appearance.get('separator_thickness', 0.35))))
    except (TypeError, ValueError, OverflowError):
        thickness = 0.35
    count = int(round(length * float(width_factor) * 0.35 / (thickness * float(scale_factor))))
    return '_' * max(12, min(300, count))


def _settings_content_pos(x, y):
    """Return a main Settings-list position with its normal row spacing."""
    return (x, y + SETTINGS_CONTENT_Y_OFFSET)


def _settings_separator(parent, y, content_offset=True):
    _sep_a = (_current_settings().get('appearance', {}) or {})
    _sep_rgb = _appearance_brightened(_sep_a.get('separator_color', (1, 1, 1)), _appearance_brightness_for(_sep_a, 'separator_color_brightness', 0.0))
    separator_position = _settings_content_pos(-155, y) if content_offset else (-155, y)
    return bui.textwidget(
        parent=parent,
        position=separator_position,
        size=(480, 14),
        text=_separator_line_text(_sep_a),
        scale=max(0.20, min(0.65, float(_sep_a.get('separator_thickness', 0.35)))),
        color=(_sep_rgb[0], _sep_rgb[1], _sep_rgb[2],
              0.24 * max(0.0, min(1.0, float(_sep_a.get('separator_opacity', 1.0))))),
        h_align='left',
        v_align='center',
    )


_APPEARANCE_COLOR_CHOICES = (
    ('White', (1.0, 1.0, 1.0)),
    ('Red', (1.0, 0.25, 0.25)),
    ('Orange', (1.0, 0.60, 0.18)),
    ('Yellow', (1.0, 0.90, 0.25)),
    ('Green', (0.35, 1.0, 0.45)),
    ('Cyan', (0.25, 0.95, 1.0)),
    ('Blue', (0.35, 0.60, 1.0)),
    ('Purple', (0.75, 0.45, 1.0)),
    ('Pink', (1.0, 0.45, 0.75)),
    ('Gray', (0.70, 0.70, 0.74)),
)

def _appearance_color_name(value):
    try:
        rgb = tuple(round(float(v), 2) for v in value)
        for name, color in _APPEARANCE_COLOR_CHOICES:
            if rgb == tuple(round(v, 2) for v in color):
                return name
    except (TypeError, ValueError):
        pass
    return 'Custom'


def _color_studio_brightness_key_for_color(key):
    mapping = {
        'clock_color': 'clock_color_brightness',
        'clock_hours_color': 'clock_color_brightness',
        'clock_minutes_color': 'clock_color_brightness',
        'clock_seconds_color': 'clock_color_brightness',
        'icon_color': 'icon_color_brightness',
        'weekday_color': 'weekday_color_brightness',
        'main_color': 'main_color_brightness',
        'sun_icon_color': 'sun_color_brightness',
        'moon_icon_color': 'moon_color_brightness',
        'weather_icon_color': 'weather_icon_color_brightness',
        'settings_button_color': 'settings_button_color_brightness',
        'guide_text_color': 'guide_text_color_brightness',
        'separator_color': 'separator_color_brightness',
    }
    base_key = mapping.get(key)
    if base_key:
        return 'color_studio_' + base_key
    for group in ('sun', 'moon', 'weather'):
        prefix = group + '_item_'
        # Visual Effects colors use the same Color Studio brightness model,
        # but each icon/effect pair needs its own independent brightness key.
        if key.startswith(prefix) and '_fx_' in key and key.endswith('_color'):
            return 'color_studio_' + key[:-len('_color')] + '_brightness'
        if key.startswith(prefix) and key.endswith('_color'):
            item = key[len(prefix):-len('_color')]
            if item:
                return f'color_studio_{group}_item_{item}_brightness'
    return None


def _color_button_text_color(rgb):
    """Choose readable text for the single native color button."""
    channels = []
    for value in rgb[:3]:
        value = max(0.0, min(1.0, float(value)))
        channels.append(value / 12.92 if value <= 0.04045
                        else ((value + 0.055) / 1.055) ** 2.4)
    luminance = (0.2126 * channels[0] + 0.7152 * channels[1]
                 + 0.0722 * channels[2])
    return (0.0, 0.0, 0.0) if luminance > 0.42 else (1.0, 1.0, 1.0)


def _color_button_preview_color(studio_color, panel_color):
    """Resolve independent Color Studio/panel brightness into one button tint.

    Both inputs represent the same selected base color with their own
    brightness setting applied. The button uses the stronger resulting
    channel value, never a left/right blend or an average of two colors.
    """
    studio_rgb = tuple(max(0.0, float(v)) for v in studio_color[:3])
    panel_rgb = tuple(max(0.0, float(v)) for v in panel_color[:3])
    if len(studio_rgb) != 3 or len(panel_rgb) != 3:
        return (1.0, 1.0, 1.0), (0.0, 0.0, 0.0)
    # Preserve the boosted channel values above 1.0 for BombSquad's
    # native button tint. Clamping here destroys the original hue: e.g. a
    # yellow/orange swatch with a red channel already at 1.0 gets its green
    # channel pushed toward 1.0, making the button look pale instead of
    # brighter. Keep the full gain so the channel ratios remain intact.
    result = tuple(max(0.0, max(a, b))
                   for a, b in zip(studio_rgb, panel_rgb))
    return result, _color_button_text_color(result)


def _color_button_preview(parent, position, size, label, studio_color,
                          panel_color, callback):
    """Create one native BombSquad button showing the resolved color."""
    preview_rgb, text_rgb = _color_button_preview_color(
        studio_color, panel_color)
    return bw(parent=parent, position=position, size=size,
              button_type='square', label=str(label), text_scale=.58,
              color=preview_rgb, textcolor=text_rgb, autoselect=True,
              on_activate_call=callback)


def _update_color_button_preview(control, studio_color, panel_color):
    """Update the face tint of the existing native button."""
    if control is None:
        return
    try:
        preview_rgb, text_rgb = _color_button_preview_color(
            studio_color, panel_color)
        bui.buttonwidget(edit=control, color=preview_rgb, textcolor=text_rgb)
    except Exception:
        pass

class _AppearanceColorWindow:
    def __init__(self, owner, key, label):
        self._owner = owner
        self._key = key
        self._label = label
        global _appearance_color_window
        _appearance_color_window = self
        self._w, self._h = 520.0, 430.0
        x, y = _screen_center(self._w, self._h)
        self._root = bui.containerwidget(parent=_overlay_parent(), position=(x, y),
                                         size=(self._w, self._h), transition='in_scale',
                                         scale=1.0, color=(0.17, 0.16, 0.20), claim_outside_clicks=False)
        bui.textwidget(parent=self._root, position=(20,self._h-50), size=(self._w-80,30),
                       text=f'{label} Color', scale=1.08, color=(1,1,1),
                       h_align='center', v_align='center')
        self._close_btn = bw(parent=self._root, position=(self._w-52,self._h-51), size=(34,34),
                             button_type='square', label='✕', text_scale=.9, color=(.62,.16,.34),
                             textcolor=(1,1,1), autoselect=True,
                             on_activate_call=bui.WeakCall(self._close))
        current = _current_settings().get('appearance', {}).get(key, (1,1,1))
        self._original_color = None if current is None else tuple(current)
        self._selection_saved = False
        self._is_gradient_stop = key in ('rainbow_start_color', 'rainbow_middle_color', 'rainbow_end_color')
        self._current = None if current is None and self._is_gradient_stop else tuple(current or (1,1,1))
        self._studio_brightness_key = _color_studio_brightness_key_for_color(key)
        _picker_appearance = _current_settings().get('appearance', {}) or {}
        try:
            self._studio_brightness_value = max(0.0, min(1.0, float(
                _picker_appearance.get(self._studio_brightness_key, 0.0)))) if self._studio_brightness_key else 0.0
        except (TypeError, ValueError, OverflowError):
            self._studio_brightness_value = 0.0
        self._studio_base_color = tuple(self._current or (1,1,1))
        self._studio_used = False
        bui.textwidget(parent=self._root, position=(30,self._h-89), size=(self._w-60,22),
                       text='Choose a color for this element. Changes apply immediately.',
                       scale=.63, color=(.72,.72,.78), h_align='center', v_align='center')
        self._buttons = []
        for i,(name,color) in enumerate(_APPEARANCE_COLOR_CHOICES):
            col=i%2; row=i//2
            bx=34+col*232; by=self._h-132-row*46
            selected=self._current is not None and tuple(round(v,2) for v in self._current)==tuple(round(v,2) for v in color)
            btn=bw(parent=self._root, position=(bx,by), size=(214,38), button_type='square',
                   label=('✓ ' if selected else '')+name, text_scale=.72,
                   color=color, textcolor=(0.05,0.05,0.07) if sum(color)>1.75 else (1,1,1),
                   autoselect=True, on_activate_call=bui.WeakCall(self._choose,color))
            self._buttons.append(btn)

        # RGB button reflects the currently selected color. The separate
        # BombSquad settings-icon picker is intentionally omitted.
        _studio_selected_marker = 'color_studio_selected_' + str(key)
        _studio_was_selected = bool((_current_settings().get('appearance', {}) or {}).get(_studio_selected_marker, False))
        self._rgb_btn = bw(
            parent=self._root, position=(204, 58), size=(112, 36),
            button_type='square', label='RGB ✓' if _studio_was_selected else 'RGB', text_scale=.78,
            color=self._rgb_swatch_color(), textcolor=(1, 1, 1), autoselect=True,
            on_activate_call=bui.WeakCall(self._open_rgb_entry))
        self._empty_btn = None
        if self._is_gradient_stop:
            self._empty_btn = bw(parent=self._root, position=(34, 60), size=(140, 32),
                button_type='square', label=('✓ Empty (no color)' if self._current is None else 'Empty (no color)'),
                text_scale=.70, color=(.24, .25, .29), textcolor=(.93, .93, .96),
                autoselect=True, on_activate_call=bui.WeakCall(self._choose_empty))
        self._gear_btn = None
        self._exact_picker_open = False

        self._close_btn2=bw(parent=self._root, position=(170,12), size=(180,34), button_type='square',
                             label='Save', text_scale=.78, color=(.05,.40,.50), textcolor=(1,1,1),
                             autoselect=True, on_activate_call=bui.WeakCall(self._save_and_close))
        bui.containerwidget(edit=self._root, cancel_button=self._close_btn2)
        _cc_install_fullscreen_toggle(self)

    @staticmethod
    def _color_to_hex(color):
        try:
            rgb = tuple(max(0, min(255, int(round(float(v) * 255)))) for v in color[:3])
            return '#%02X%02X%02X' % rgb
        except Exception:
            return '#FFFFFF'

    @staticmethod
    def _hex_to_rgb(value):
        value = str(value).strip().lstrip('#')
        if len(value) == 3:
            value = ''.join(ch * 2 for ch in value)
        if len(value) != 6:
            raise ValueError('Enter a 3- or 6-digit HEX color.')
        try:
            return tuple(int(value[i:i + 2], 16) / 255.0 for i in (0, 2, 4))
        except ValueError as exc:
            raise ValueError('HEX color can contain only 0-9 and A-F.') from exc

    def _rgb_swatch_color(self):
        """Return the actual displayed RGB for this picker, including its own Studio brightness."""
        base = getattr(self, '_current', None)
        if base is None:
            return (.28, .29, .32)
        brightness = getattr(self, '_studio_brightness_value', None)
        if brightness is None:
            key = getattr(self, '_studio_brightness_key', None)
            if key:
                try:
                    appearance = _current_settings().get('appearance', {}) or {}
                    brightness = float(appearance.get(key, 0.0))
                except (TypeError, ValueError, OverflowError):
                    brightness = 0.0
            else:
                brightness = 0.0
        # For dedicated-brightness colors _current is the unmodified base RGB.
        # For colors without a dedicated key it already contains the effective RGB.
        if getattr(self, '_studio_brightness_key', None):
            return _color_studio_brightened(base, brightness)
        return tuple(base[:3])

    def _apply_hex_color(self):
        try:
            color = self._hex_to_rgb(bui.textwidget(query=self._hex_field))
        except Exception as exc:
            push(str(exc), color=(1.0, .35, .30))
            return
        self._current = color
        try:
            bui.buttonwidget(edit=self._rgb_btn, color=self._rgb_swatch_color())
            for i, btn in enumerate(self._buttons):
                name, candidate = _APPEARANCE_COLOR_CHOICES[i]
                selected = tuple(round(v, 2) for v in self._current) == tuple(round(v, 2) for v in candidate)
                bui.buttonwidget(edit=btn, label=('✓ ' if selected else '') + name)
        except Exception:
            pass
        push('Custom color selected. Press Save to apply it.', color=(.45, 1.0, .55))

    def _open_rgb_entry(self):
        """Open the integrated advanced color editor (HEX/RGB/HSL/HSB)."""
        if self._current is None:
            self._current = (1.0, 1.0, 1.0)
        if getattr(self, '_advanced_root', None) is not None:
            return
        w, h = 500.0, 410.0
        x, y = _screen_center(w, h)
        root = bui.containerwidget(parent=_overlay_parent(), position=(x, y), size=(w, h),
                                   transition='in_scale', scale=1.0, color=(0.17, 0.16, 0.20), claim_outside_clicks=False)
        self._advanced_root = root
        bui.textwidget(parent=root, position=(25,h-43), size=(w-80,27),
                       text='Custom Color Studio', scale=.95, color=(1,1,1),
                       h_align='center', v_align='center')
        close = bw(parent=root, position=(w-47,h-46), size=(30,30), button_type='square',
                   label='✕', text_scale=.8, color=(.65,.18,.25), textcolor=(1,1,1),
                   autoselect=True, on_activate_call=bui.WeakCall(self._close_advanced, True))
        # Color preview and a 10x10 saturation/value palette, similar in purpose
        # to the supplied picker but implemented with API-9-safe button widgets.
        _initial_preview_color = _color_studio_brightened(self._current, getattr(self, '_studio_brightness_value', 0.0))
        self._adv_preview = bui.buttonwidget(parent=root, position=(24, h-105), size=(70,43),
                         label='', color=_initial_preview_color, button_type='square')
        bui.textwidget(parent=root, position=(108,h-100), size=(148,24), text='Choose a shade',
                       scale=.68, color=(.85,.92,.96), h_align='left', v_align='center')
        import colorsys
        self._adv_palette=[]
        self._adv_palette_colors=[]
        for row in range(5):
            for col in range(12):
                hue=col/12.0
                sat=1.0
                val=1.0-row*.17
                shade=colorsys.hsv_to_rgb(hue,sat,val)
                bx=24+col*37
                by=h-155-row*37
                selected=sum((shade[j]-self._current[j])**2 for j in range(3)) < 0.0001
                b=bw(parent=root, position=(bx,by), size=(33,31), button_type='square',
                     label='✓' if selected else '', color=shade, autoselect=True,
                     on_activate_call=bui.WeakCall(self._advanced_choose_palette, len(self._adv_palette)))
                self._adv_palette.append(b)
                self._adv_palette_colors.append(tuple(shade))
        self._adv_mode='HEX'
        self._adv_mode_buttons=[]
        for i,mode in enumerate(('HEX','RGB','HSL','HSB')):
            b=bw(parent=root, position=(24+i*82,17), size=(74,29), button_type='square',
                 label=mode, text_scale=.65, color=(.16,.48,.22) if mode==self._adv_mode else (.12,.23,.31),
                 textcolor=(1,1,1), autoselect=True,
                 on_activate_call=bui.WeakCall(self._set_advanced_mode,mode))
            self._adv_mode_buttons.append((mode,b))
        self._adv_entry=bui.textwidget(parent=root, position=(347,14), size=(125,35),
                 text=self._format_advanced(self._current,'HEX'), editable=True, selectable=True,
                 max_chars=32, description='Color value', color=(1,1,1),
                 h_align='center', v_align='center', scale=.65)
        self._adv_entry_last = str(bui.textwidget(query=self._adv_entry))
        self._adv_code_check = bui.textwidget(
            parent=root, position=(474, 17), size=(22, 29), text='',
            scale=1.0, color=(0.02, 0.02, 0.02),
            h_align='center', v_align='center')
        self._adv_entry_timer = bui.AppTimer(.12, bui.WeakCall(self._poll_advanced_entry), repeat=True)
        # Apply is explicit; the upper X cancels without saving.
        bw(parent=root, position=(360,53), size=(112,30), button_type='square',
           label='Apply', text_scale=.7, color=(.05,.48,.58), textcolor=(1,1,1),
           autoselect=True, on_activate_call=bui.WeakCall(self._apply_advanced_entry))

        # Brightness controls are present in every Custom Color Studio.
        # Every color opened from Appearance maps to its real brightness
        # setting, so brightness never gets baked into the stored base RGB.
        self._studio_brightness_keys = {
            'clock_color': 'clock_color_brightness',
            # The three clock segments share the same brightness control in
            # Appearance Details and in the actual clock renderer.  Mapping
            # them here keeps Studio brightness separate from their base RGB;
            # otherwise the already-brightened RGB was saved as the base and
            # was brightened again every time the Studio reopened.
            'clock_hours_color': 'clock_color_brightness',
            'clock_minutes_color': 'clock_color_brightness',
            'clock_seconds_color': 'clock_color_brightness',
            'icon_color': 'icon_color_brightness',
            'weekday_color': 'weekday_color_brightness',
            'main_color': 'main_color_brightness',
            'sun_icon_color': 'sun_color_brightness',
            'moon_icon_color': 'moon_color_brightness',
            'weather_icon_color': 'weather_icon_color_brightness',
            'settings_button_color': 'settings_button_color_brightness',
            'guide_text_color': 'guide_text_color_brightness',
            'separator_color': 'separator_color_brightness',
        }
        self._studio_brightness_key = ('color_studio_' + self._studio_brightness_keys[self._key]) if self._key in self._studio_brightness_keys else None
        # Individual Sun/Moon/Weather colors have their own brightness key.
        # Without this mapping the Studio treated them as colors with no
        # separate brightness control, baked the brightened RGB into the saved
        # base color, then reopened at 0% and brightened that base a second time.
        if self._studio_brightness_key is None:
            # Effect swatches (sun_item_..._fx_glow_color, etc.) each retain
            # a separate Color Studio brightness value instead of baking a
            # dimmed/brightened RGB into the stored base color.
            if self._key.startswith(('sun_item_', 'moon_item_', 'weather_item_')) and '_fx_' in self._key and self._key.endswith('_color'):
                self._studio_brightness_key = 'color_studio_' + self._key[:-len('_color')] + '_brightness'
            else:
                for _icon_group in ('sun', 'moon', 'weather'):
                    _icon_color_prefix = f'{_icon_group}_item_'
                    if self._key.startswith(_icon_color_prefix) and self._key.endswith('_color'):
                        _icon_item_key = self._key[len(_icon_color_prefix):-len('_color')]
                        if _icon_item_key:
                            self._studio_brightness_key = (
                                f'color_studio_{_icon_group}_item_{_icon_item_key}_brightness')
                        break
        # Read the live Appearance draft (not a stale UI snapshot) whenever
        # the Studio is opened again.
        with _settings_lock:
            _studio_a = dict(_settings.get('appearance', {}) or {})
        self._studio_original_color = tuple(self._current)
        self._studio_original_setting_color = (tuple(_studio_a[self._key]) if self._key in _studio_a and _studio_a[self._key] is not None else _studio_a.get(self._key, self._current))
        self._studio_original_brightness = (float(_studio_a.get(self._studio_brightness_key, 0.0)) if self._studio_brightness_key else None)
        # Keep the Appearance-panel brightness value as an immutable snapshot
        # for this modal Studio session. Studio edits must never write through
        # to the panel's legacy key, even if a preview callback refreshes UI.
        self._studio_panel_brightness_key = (
            self._studio_brightness_keys.get(self._key)
            if self._key in self._studio_brightness_keys else None)
        if self._studio_panel_brightness_key is None and self._studio_brightness_key:
            _candidate_panel_key = self._studio_brightness_key[len('color_studio_'):]
            if _candidate_panel_key.endswith('_brightness'):
                self._studio_panel_brightness_key = _candidate_panel_key
        self._studio_panel_brightness_original = (
            _studio_a.get(self._studio_panel_brightness_key, 0.0)
            if self._studio_panel_brightness_key else None)
        try:
            self._studio_brightness_value = max(0.0, min(1.0, float(_studio_a.get(self._studio_brightness_key, 0.0)))) if self._studio_brightness_key else 0.0
        except (TypeError, ValueError, OverflowError):
            self._studio_brightness_value = 0.0
        self._studio_base_color = tuple(self._current)
        # RGB selector background must represent the effective Studio color from
        # the first frame, not wait for the first brightness click.
        try:
            bui.buttonwidget(edit=self._rgb_btn, color=self._rgb_swatch_color())
        except Exception:
            pass
        # Start with the actual effective brightness, not the unadjusted base RGB.
        try:
            bui.buttonwidget(edit=self._adv_preview,
                             color=_color_studio_brightened(self._current, self._studio_brightness_value))
        except Exception:
            pass
        # Brightness percentage remains visible; omit the redundant 'Brightness' label.
        bw(parent=root, position=(327,h-100-3), size=(32,30), button_type='square',
           label='−', text_scale=.72, color=(.28,.30,.34), textcolor=(1,1,1),
           autoselect=True, repeat=True,
           on_activate_call=bui.WeakCall(self._studio_brightness_step, -0.05))
        self._studio_brightness_text = bui.textwidget(
            parent=root, position=(362,h-100-3), size=(52,30),
            text=f'{self._studio_brightness_value*100:.0f}%', scale=.54,
            color=(.9,.9,.94), h_align='center', v_align='center')
        bw(parent=root, position=(418,h-100-3), size=(32,30), button_type='square',
           label='+', text_scale=.72, color=(.28,.30,.34), textcolor=(1,1,1),
           autoselect=True, repeat=True,
           on_activate_call=bui.WeakCall(self._studio_brightness_step, 0.05))

        # Compact tint strip placed BESIDE Apply (not above it). The strip
        # blends black -> the currently selected color -> white, so brightness
        # can be adjusted without losing the selected hue.
        self._adv_gray_buttons=[]
        self._adv_gray_colors=[]
        # This is a true neutral grayscale ramp. It must never be regenerated
        # from the current color, otherwise typed colors tint/mix the strip.
        for i in range(12):
            v = i / 11.0
            shade = (v, v, v)
            self._adv_gray_colors.append(shade)
            gb=bw(parent=root, position=(24+i*27.0, 55), size=(24,26),
                  button_type='square', label='', color=shade, textcolor=(0,0,0) if v >= .58 else (1,1,1), autoselect=True,
                  on_activate_call=bui.WeakCall(self._advanced_choose_gray,i))
            self._adv_gray_buttons.append(gb)
        bui.containerwidget(edit=root, cancel_button=close)
        _cc_install_fullscreen_toggle_for_root(self, root, w, h, 'advanced_rgb', position=(12, h-49))

    def _activate_studio_brightness_source(self):
        """Make this target use its independent Studio brightness in the draft."""
        key = getattr(self, '_studio_brightness_key', None)
        if not key:
            return
        try:
            with _settings_lock:
                appearance = _settings.setdefault('appearance', {})
                appearance[key] = float(self._studio_brightness_value)
                appearance['color_studio_override_' + key[len('color_studio_'):]] = True
        except Exception:
            pass

    def _restore_studio_panel_brightness(self):
        """Protect the main Appearance brightness from Studio writes."""
        panel_key = getattr(self, '_studio_panel_brightness_key', None)
        if not panel_key:
            return
        original = getattr(self, '_studio_panel_brightness_original', None)
        if original is None:
            return
        with _settings_lock:
            _settings.setdefault('appearance', {})[panel_key] = original

    def _studio_brightness_step(self, delta):
        self._studio_used = True
        try: bui.buttonwidget(edit=self._rgb_btn, label='RGB ✓')
        except Exception: pass
        value = max(0.0, min(1.0, self._studio_brightness_value + float(delta)))
        self._studio_brightness_value = round(value, 2)
        try:
            bui.textwidget(edit=self._studio_brightness_text,
                           text=f'{self._studio_brightness_value*100:.0f}%')
        except Exception:
            pass
        if self._studio_brightness_key:
            # Color Studio owns a separate key-space.  Do NOT route this
            # through the Appearance panel's _set(): that method synchronizes
            # every main-panel control and was the source of cross-panel UI
            # changes.  Update only the Studio draft and refresh rendered
            # targets without touching the panel's brightness widgets.
            with _settings_lock:
                _studio_appearance = _settings.setdefault('appearance', {})
                _studio_appearance[self._studio_brightness_key] = self._studio_brightness_value
                _studio_appearance['color_studio_override_' + self._studio_brightness_key[len('color_studio_'):]] = True
            # Explicitly retain the main panel's own brightness value.
            self._restore_studio_panel_brightness()
            self._owner._appearance_saved = False
            self._current = tuple(self._studio_base_color)
            effective = _color_studio_brightened(self._studio_base_color, self._studio_brightness_value)
            try:
                bui.buttonwidget(edit=self._adv_preview, color=effective)
                bui.buttonwidget(edit=self._rgb_btn, color=self._rgb_swatch_color())
            except Exception:
                pass
            # Refresh the main Appearance preview and live chat renderers, but
            # never call _sync_controls() from the Studio brightness handler.
            try:
                self._owner._update_preview()
            except Exception:
                pass
            _refresh_all_party_windows()
            _refresh_all_main_windows()
            # Keep the nested Visual Effects color swatches in sync with the
            # exact Color Studio brightness value while the picker is open.
            try:
                refresh_effects = getattr(
                    self._owner, '_refresh_visual_effect_controls', None)
                if refresh_effects is not None:
                    refresh_effects('all')
            except Exception:
                pass
            return
        self._current = _color_studio_brightened(self._studio_base_color, self._studio_brightness_value)
        try:
            bui.buttonwidget(edit=self._adv_preview, color=self._current)
            bui.buttonwidget(edit=self._rgb_btn, color=self._rgb_swatch_color())
            bui.textwidget(edit=self._adv_entry,
                           text=self._format_advanced(self._current, self._adv_mode))
            self._adv_entry_last = self._format_advanced(self._current, self._adv_mode)
        except Exception:
            pass
        # Brightness is a live edit too: propagate it to every preview using this color.
        try:
            self._owner._set_color(self._key, self._current)
        except Exception:
            pass

    @staticmethod
    def _format_advanced(color, mode):
        import colorsys
        r,g,b=[max(0,min(1,float(v))) for v in color[:3]]
        if mode=='HEX': return '#%02X%02X%02X'%tuple(round(v*255) for v in (r,g,b))
        if mode=='RGB': return '%d, %d, %d'%tuple(round(v*255) for v in (r,g,b))
        if mode=='HSL':
            h,l,s=colorsys.rgb_to_hls(r,g,b)
            return '%d, %d%%, %d%%'%(round(h*360),round(s*100),round(l*100))
        h,s,v=colorsys.rgb_to_hsv(r,g,b)
        return '%d, %d%%, %d%%'%(round(h*360),round(s*100),round(v*100))

    def _set_advanced_mode(self, mode):
        self._adv_mode=mode
        for name,button in self._adv_mode_buttons:
            bui.buttonwidget(edit=button, color=(.16,.48,.22) if name==mode else (.12,.23,.31))
        formatted = self._format_advanced(self._current,mode)
        bui.textwidget(edit=self._adv_entry, text=formatted)
        self._adv_entry_last = formatted
        self._refresh_advanced_checks(getattr(self, '_advanced_selected_kind', None),
                                      getattr(self, '_advanced_selected_index', None))

    @staticmethod
    def _tick_color(color):
        # Keep the check readable: white on dark shades, black on light shades.
        r, g, b = [float(v) for v in color[:3]]
        luminance = 0.2126*r + 0.7152*g + 0.0722*b
        return (0.02, 0.02, 0.02) if luminance >= 0.58 else (1.0, 1.0, 1.0)

    def _refresh_advanced_checks(self, selected_kind=None, selected_index=None):
        # Exactly one check in each palette/strip, independent of the current
        # RGB value. The grayscale strip stays black-to-white and never shifts.
        for i, button in enumerate(self._adv_palette):
            shade = self._adv_palette_colors[i]
            chosen = selected_kind == 'palette' and i == selected_index
            bui.buttonwidget(edit=button, label='✓' if chosen else '',
                             textcolor=self._tick_color(shade))
        for i, button in enumerate(self._adv_gray_buttons):
            shade = self._adv_gray_colors[i]
            chosen = selected_kind == 'gray' and i == selected_index
            bui.buttonwidget(edit=button, label='✓' if chosen else '',
                             textcolor=self._tick_color(shade))
        if selected_kind != 'code':
            try: bui.textwidget(edit=self._adv_code_check, text='')
            except Exception: pass

    def _advanced_choose_gray(self, index):
        try:
            self._advanced_selected_kind = 'gray'
            self._advanced_selected_index = int(index)
            self._advanced_choose(self._adv_gray_colors[int(index)], refresh_checks=False)
            self._refresh_advanced_checks('gray', int(index))
        except Exception:
            pass

    def _advanced_choose_palette(self, index):
        try:
            self._advanced_selected_kind = 'palette'
            self._advanced_selected_index = int(index)
            self._advanced_choose(self._adv_palette_colors[int(index)], refresh_checks=False)
            self._refresh_advanced_checks('palette', int(index))
        except Exception:
            pass

    def _advanced_choose(self, color, refresh_checks=True):
        self._studio_used = True
        self._activate_studio_brightness_source()
        try: bui.buttonwidget(edit=self._rgb_btn, label='RGB ✓')
        except Exception: pass
        base = tuple(max(0.0, min(1.0, float(v))) for v in color[:3])
        # Keep the latest selected Studio color as the brightness baseline.
        # Without this assignment, pressing +/- after changing the color
        # could brighten the picker’s original color (often white) instead.
        self._studio_base_color = base
        if not self._studio_brightness_key:
            self._current = _color_studio_brightened(base, self._studio_brightness_value)
        else:
            self._current = base
        # _current already contains the effective brightness for colors without
        # a dedicated Appearance brightness setting. Applying the multiplier a
        # second time here made the live preview too dark (brightness squared).
        # Dedicated Appearance colors keep their base RGB and apply brightness
        # only to the preview swatch.
        _studio_preview_color = (
            _color_studio_brightened(self._current, self._studio_brightness_value)
            if self._studio_brightness_key else self._current
        )
        bui.buttonwidget(edit=self._adv_preview, color=_studio_preview_color)
        try: bui.buttonwidget(edit=self._rgb_btn, color=self._rgb_swatch_color())
        except Exception: pass
        # Only update the text field when the user is not actively typing.
        try:
            typed = str(bui.textwidget(query=self._adv_entry)).strip()
            if typed == getattr(self, '_adv_entry_last', typed):
                formatted = self._format_advanced(self._current, self._adv_mode)
                bui.textwidget(edit=self._adv_entry, text=formatted)
                self._adv_entry_last = formatted
        except Exception:
            pass
        # Reflect the currently selected color in every open Appearance/Party
        # preview immediately; this is a draft only and is not written to disk.
        try:
            self._owner._set_color(self._key, self._current)
        except Exception:
            pass
        if refresh_checks:
            self._refresh_advanced_checks(getattr(self, '_advanced_selected_kind', None),
                                          getattr(self, '_advanced_selected_index', None))

    def _detect_advanced_mode(self, value):
        # Infer the format from the actual typed text where the syntax allows it.
        # Percent signs identify HSL/HSB; keep the currently selected one because
        # those two formats have identical textual syntax.
        import re
        raw = str(value).strip()
        if raw.startswith('#'):
            return 'HEX'
        compact = raw.replace(' ', '').replace(',', '').replace(';', '')
        if len(compact) in (3, 6) and all(ch in '0123456789abcdefABCDEF' for ch in compact):
            return 'HEX'
        parts = [v.strip() for v in raw.replace(';', ',').split(',')]
        if len(parts) == 3:
            if any('%' in part for part in parts):
                return self._adv_mode if self._adv_mode in ('HSL', 'HSB') else 'HSL'
            try:
                nums = [float(v) for v in parts]
            except Exception:
                return self._adv_mode
            if any(abs(v) > 1.0 for v in nums):
                return 'RGB'
            # 0..1 triplets are ambiguous; RGB is the least surprising default
            # unless the user already selected an HSL/HSB mode.
            return self._adv_mode if self._adv_mode in ('HSL', 'HSB') else 'RGB'
        return self._adv_mode

    def _parse_advanced_entry(self, value, mode=None):
        import colorsys
        value = str(value).strip()
        mode = mode or self._adv_mode
        if mode == 'HEX':
            return self._hex_to_rgb(value)
        nums = [float(v.strip().rstrip('%')) for v in value.replace(';', ',').split(',')]
        if len(nums) != 3:
            raise ValueError('Enter three values separated by commas.')
        if mode == 'RGB':
            return tuple(max(0.0, min(255.0, v))/255.0 for v in nums)
        if mode == 'HSL':
            hue=(nums[0]%360)/360.0; sat=max(0,min(100,nums[1]))/100.0; light=max(0,min(100,nums[2]))/100.0
            return colorsys.hls_to_rgb(hue, light, sat)
        hue=(nums[0]%360)/360.0; sat=max(0,min(100,nums[1]))/100.0; val=max(0,min(100,nums[2]))/100.0
        return colorsys.hsv_to_rgb(hue, sat, val)

    def _sync_detected_mode(self, mode):
        if mode not in ('HEX', 'RGB', 'HSL', 'HSB') or mode == self._adv_mode:
            return
        self._adv_mode = mode
        for name, button in self._adv_mode_buttons:
            bui.buttonwidget(edit=button, color=(.16,.48,.22) if name == mode else (.12,.23,.31))

    def _select_code_entry(self, color):
        # A manually entered/edited code becomes the active selection; remove
        # stale checks from both visual grids and place the check beside the field.
        self._advanced_selected_kind = 'code'
        self._advanced_selected_index = None
        self._refresh_advanced_checks('code', None)
        try:
            bui.textwidget(edit=self._adv_code_check, text='✓',
                           color=self._tick_color(color))
        except Exception:
            pass

    def _poll_advanced_entry(self):
        # Preview valid edits while the editor remains open, without overwriting
        # partially typed values. Invalid/incomplete values are simply skipped.
        try:
            value = str(bui.textwidget(query=self._adv_entry)).strip()
            if value == getattr(self, '_adv_entry_last', None):
                return
            self._adv_entry_last = value
            # As soon as the field changes (including deletion or a temporarily
            # incomplete value), the entry becomes the active selection. Do not
            # leave a stale checkmark on a previous swatch while the user types.
            self._advanced_selected_kind = 'code'
            self._advanced_selected_index = None
            self._refresh_advanced_checks('code', None)
            try:
                bui.textwidget(edit=self._adv_code_check, text='✓',
                               color=self._tick_color(self._current))
            except Exception:
                pass
            detected_mode = self._detect_advanced_mode(value)
            color = self._parse_advanced_entry(value, detected_mode)
            self._sync_detected_mode(detected_mode)
            parsed_color = tuple(max(0.0, min(1.0, float(v))) for v in color[:3])
            self._studio_base_color = parsed_color
            self._studio_used = True
            self._activate_studio_brightness_source()
            try: bui.buttonwidget(edit=self._rgb_btn, label='RGB ✓')
            except Exception: pass
            if not self._studio_brightness_key:
                self._studio_base_color = parsed_color
                self._current = _color_studio_brightened(parsed_color, self._studio_brightness_value)
            else:
                self._current = parsed_color
            _studio_live_preview = (
                _color_studio_brightened(self._current, self._studio_brightness_value)
                if self._studio_brightness_key else self._current)
            bui.buttonwidget(edit=self._adv_preview, color=_studio_live_preview)
            try: bui.buttonwidget(edit=self._rgb_btn, color=self._rgb_swatch_color())
            except Exception: pass
            try: self._owner._set_color(self._key, self._current)
            except Exception: pass
            # Refresh tick contrast after a valid code changes the preview.
            self._select_code_entry(self._current)
        except Exception:
            # Keep the code-entry tick visible even while the value is partial
            # or invalid; preview remains the last valid color until parse works.
            return

    def _apply_advanced_entry(self):
        self._studio_used = True
        self._activate_studio_brightness_source()
        try: bui.buttonwidget(edit=self._rgb_btn, label='RGB ✓')
        except Exception: pass
        value = str(bui.textwidget(query=self._adv_entry)).strip()
        try:
            detected_mode = self._detect_advanced_mode(value)
            color = self._parse_advanced_entry(value, detected_mode)
            self._sync_detected_mode(detected_mode)
        except Exception as exc:
            push('Invalid color value: '+str(exc), color=(1.0,.35,.30)); return
        parsed_color = tuple(max(0.0, min(1.0, float(v))) for v in color[:3])
        self._studio_base_color = parsed_color
        if not self._studio_brightness_key:
            self._current = _color_studio_brightened(parsed_color, self._studio_brightness_value)
        else:
            self._current = parsed_color
        # Apply transfers the chosen color back to the color dialog only. The
        # color dialog's Save button stages it; only main Appearance Save persists it.
        self._close_advanced(False)
        try:
            bui.buttonwidget(edit=self._rgb_btn, color=self._rgb_swatch_color())
            for i, btn in enumerate(self._buttons):
                name, candidate = _APPEARANCE_COLOR_CHOICES[i]
                selected = tuple(round(v, 2) for v in self._current) == tuple(round(v, 2) for v in candidate)
                bui.buttonwidget(edit=btn, label=('✓ ' if selected else '') + name)
        except Exception:
            pass

    def _close_advanced(self, cancel=True):
        timer = getattr(self, '_adv_entry_timer', None)
        if timer is not None:
            try: timer.cancel()
            except Exception: pass
            self._adv_entry_timer = None
        if cancel:
            # Discard un-applied Studio edits, including color and brightness,
            # when the Studio X is pressed.
            self._current = tuple(getattr(self, '_studio_original_color', self._current))
            if hasattr(self, '_studio_original_setting_color'):
                try:
                    self._owner._set_color(
                        self._key, self._studio_original_setting_color)
                except Exception:
                    pass
            key = getattr(self, '_studio_brightness_key', None)
            old_brightness = getattr(self, '_studio_original_brightness', None)
            if key and old_brightness is not None:
                with _settings_lock:
                    _settings.setdefault('appearance', {})[key] = old_brightness
                self._owner._appearance_saved = False
                self._owner._sync_controls()
                self._owner._update_preview()
                _refresh_all_party_windows(); _refresh_all_main_windows()
            try: bui.buttonwidget(edit=self._rgb_btn, color=self._rgb_swatch_color())
            except Exception: pass
        root=getattr(self,'_advanced_root',None)
        if root is not None:
            try: bui.containerwidget(edit=root, transition='out_scale')
            except Exception: pass
        self._advanced_root=None

    def _save_and_close(self):
        """Stage base color and its separate brightness in Appearance draft."""
        try:
            # Commit the unmodified base color, and explicitly stage the
            # brightness value under the exact key used by the renderer.
            if getattr(self, '_studio_brightness_key', None):
                _brightness_key = self._studio_brightness_key
                _brightness_value = float(self._studio_brightness_value)
                with _settings_lock:
                    _appearance = _settings.setdefault('appearance', {})
                    _appearance[_brightness_key] = _brightness_value
                    # Once Color Studio has been used for this target, its
                    # brightness remains the active source after app reload.
                    if getattr(self, '_studio_used', False):
                        _appearance['color_studio_override_' + _brightness_key[len('color_studio_'):]] = True
                self._owner._appearance_saved = False
            self._owner._set_color(self._key, self._current)
            if getattr(self, '_studio_used', False):
                with _settings_lock:
                    _settings.setdefault('appearance', {})['color_studio_selected_' + str(self._key)] = True
            if getattr(self, '_studio_brightness_key', None):
                with _settings_lock:
                    _settings.setdefault('appearance', {})[self._studio_brightness_key] = float(self._studio_brightness_value)
                self._restore_studio_panel_brightness()
            self._selection_saved = True
            labels = {
                'clock_color': "Colon ':'", 'clock_hours_color': 'HH',
                'clock_minutes_color': 'MM', 'clock_seconds_color': 'SS',
                'icon_color': 'Emoji', 'weekday_color': 'Weekday',
                'main_color': 'Main Page', 'settings_button_color': 'Settings button',
                'guide_text_color': 'Guide text', 'separator_color': 'Separator',
                'sun_icon_color': 'Sun icon', 'moon_icon_color': 'Moon icon',
                'weather_icon_color': 'Weather icon',
            }
            label = labels.get(self._key, self._label if hasattr(self, '_label') else self._key.replace('_', ' ').title())
            push(f'{label} color staged. Press Appearance Save to keep it.',
                 color=tuple(self._current or (1.0, 1.0, 1.0)), log=True)
        except Exception as exc:
            push('Color could not be staged: ' + str(exc), color=(1.0, .35, .30), log=True)
        self._close()

    def _open_exact_picker(self):
        if self._exact_picker_open:
            return
        try:
            from bauiv1lib.colorpicker import ColorPickerExact
            self._exact_picker_open = True
            # Neon green indicates that the native exact color picker is active.
            if self._gear_btn is not None:
                bui.buttonwidget(edit=self._gear_btn, color=(.12, 1.0, .22), textcolor=(.12, 1.0, .22))
            ColorPickerExact(
                parent=self._root,
                position=(self._w * .5, self._h * .5),
                initial_color=tuple(self._current),
                delegate=self,
                scale=1.0,
                tag='clockchat_appearance_rgb')
        except Exception as exc:
            self._exact_picker_open = False
            self._restore_gear()
            push('Could not open the native color picker.', color=(1.0, .35, .30))

    def color_picker_selected_color(self, picker, color):
        del picker
        self._current = tuple(float(v) for v in color[:3])
        self._restore_gear()
        try:
            bui.buttonwidget(edit=self._rgb_btn, color=self._rgb_swatch_color())
            for i, btn in enumerate(self._buttons):
                name, candidate = _APPEARANCE_COLOR_CHOICES[i]
                selected = tuple(round(v, 2) for v in self._current) == tuple(round(v, 2) for v in candidate)
                bui.buttonwidget(edit=btn, label=('✓ ' if selected else '') + name)
        except Exception:
            pass

    def color_picker_closing(self, picker):
        del picker
        self._restore_gear()

    def _restore_gear(self):
        self._exact_picker_open = False
        try:
            if self._gear_btn is not None:
                bui.buttonwidget(edit=self._gear_btn, color=(.08, .30, .38), textcolor=(1, 1, 1))
        except Exception:
            pass

    def _choose(self, color):
        # Apply to the in-memory draft and keep this picker open. The parent
        # Appearance Save button is the only action that persists the change.
        self._current = tuple(color)
        try:
            bui.buttonwidget(edit=self._rgb_btn, color=self._rgb_swatch_color())
            for i, btn in enumerate(self._buttons):
                name, candidate = _APPEARANCE_COLOR_CHOICES[i]
                selected = tuple(round(v, 2) for v in self._current) == tuple(round(v, 2) for v in candidate)
                bui.buttonwidget(edit=btn, label=('✓ ' if selected else '') + name)
        except Exception:
            pass

    def _choose_empty(self):
        if not self._is_gradient_stop:
            return
        self._current = None
        try:
            if self._empty_btn is not None:
                bui.buttonwidget(edit=self._empty_btn, label='✓ Empty (no color)')
        except Exception:
            pass

    def _close(self):
        global _appearance_color_window
        # Cancel Studio only while its window is still open. Once Apply has
        # returned to this color picker, do not accidentally undo its accepted edits.
        if getattr(self, '_advanced_root', None) is not None:
            try: self._close_advanced(True)
            except Exception: pass
        if not getattr(self, '_selection_saved', False):
            try:
                self._owner._set_color(self._key, self._original_color)
                # Studio brightness is a separate Appearance setting; cancel it
                # too if the color picker itself is dismissed with X.
                _brightness_key = getattr(self, '_studio_brightness_key', None)
                _old_brightness = getattr(self, '_studio_original_brightness', None)
                if _brightness_key and _old_brightness is not None:
                    with _settings_lock:
                        _settings.setdefault('appearance', {})[_brightness_key] = _old_brightness
                    self._owner._sync_controls(); self._owner._update_preview()
                    _refresh_all_party_windows(); _refresh_all_main_windows()
            except Exception:
                pass
        self._restore_gear()
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _appearance_color_window=None
        try: bui.AppTimer(.08, self._owner._sync_controls)
        except Exception: pass


def _create_shadow_layers(parent, target, count=5):
    """Create text copies behind a target widget to provide colored shadow.

    bauiv1 textwidget exposes only a scalar native shadow amount; it has no
    public shadow color/blur/distance controls. These low-alpha text copies
    emulate those controls using supported textwidget properties.
    Create them before the foreground text so they remain behind it.
    """
    layers = []
    for _ in range(count):
        try:
            layers.append(bui.textwidget(parent=parent, position=(0, 0), size=(0, 0),
                                         text='', color=(0.0, 0.0, 0.0, 0.0),
                                         scale=0.5, shadow=0.0,
                                         h_align='left', v_align='center'))
        except Exception:
            break
    return layers


def _apply_shadow_layers(layers, target, text, position, size, scale, align, valign, appearance, x_offset=0, shadow_scale=1.0):
    """Update the custom shadow copies for one visible text element."""
    if not layers:
        return
    enabled = bool(appearance.get(target + '_shadow', False))
    try:
        rgb = tuple(float(v) for v in appearance.get(target + '_shadow_color', (0.0, 0.0, 0.0))[:3])
    except Exception:
        rgb = (0.0, 0.0, 0.0)
    try:
        opacity = max(0.0, min(1.0, float(appearance.get(target + '_shadow_opacity', 0.70))))
        # Preview text is enlarged, so enlarge its shadow spread by the same
        # factor. Live Party Chat keeps shadow_scale=1.0.
        shadow_scale = max(0.0, float(shadow_scale))
        blur = max(0.0, min(8.0, float(appearance.get(target + '_shadow_blur', 2.0)))) * shadow_scale
        distance = max(0.0, min(12.0, float(appearance.get(target + '_shadow_distance', 2.0)))) * shadow_scale
    except Exception:
        opacity, blur, distance = 0.70, 2.0, 2.0
    # A central down-right offset plus a small ring around it approximates blur.
    offsets = [(distance, -distance),
               (distance-blur, -distance), (distance+blur, -distance),
               (distance, -distance-blur), (distance, -distance+blur)]
    for index, layer in enumerate(layers):
        try:
            if not layer.exists():
                continue
            if not enabled or not text or opacity <= 0.0:
                bui.textwidget(edit=layer, text='', color=(rgb[0], rgb[1], rgb[2], 0.0))
                continue
            dx, dy = offsets[min(index, len(offsets)-1)]
            # One layer for a crisp shadow; spread alpha over layers for blur.
            alpha = (opacity if index == 0 else 0.0) if blur <= 0.01 else opacity / len(layers)
            bui.textwidget(edit=layer, text=text,
                           position=(float(position[0])+dx+x_offset, float(position[1])+dy),
                           size=size, scale=scale,
                           color=(rgb[0], rgb[1], rgb[2], alpha),
                           shadow=0.0, h_align=align, v_align=valign)
        except Exception:
            pass


def _create_icon_effect_layers(parent):
    """Create editable text layers used by the per-icon visual effects."""
    layers = {'glow': [], 'reflection': None, 'highlight': None}
    try:
        for _ in range(8):
            layers['glow'].append(bui.textwidget(
                parent=parent, position=(0, 0), size=(1, 1), text='',
                color=(1.0, 1.0, 1.0, 0.0), scale=0.5, shadow=0.0,
                h_align='center', v_align='center'))
        layers['reflection'] = bui.textwidget(
            parent=parent, position=(0, 0), size=(1, 1), text='',
            color=(1.0, 1.0, 1.0, 0.0), scale=0.5, shadow=0.0,
            h_align='center', v_align='center')
        layers['highlight'] = bui.textwidget(
            parent=parent, position=(0, 0), size=(1, 1), text='',
            color=(1.0, 1.0, 1.0, 0.0), scale=0.5, shadow=0.0,
            h_align='center', v_align='center')
    except Exception:
        # A partially available layer set is still safe; the renderer skips
        # widgets which could not be created on this game build.
        pass
    return layers


def _apply_icon_effect_layers(layers, text, position, size, scale, appearance,
                              prefix):
    """Render glow, reflection-echo and highlight behind one icon widget.

    BombSquad's public text-widget API has no blur or vertical-flip property.
    Glow is therefore built from low-alpha glyph copies, and Reflection is a
    subdued offset echo below the source glyph rather than a pixel-perfect
    mirrored texture. All controls still affect the live layers independently.
    """
    if not layers:
        return
    a = appearance if isinstance(appearance, dict) else {}
    try:
        overall = max(0.0, min(1.0, float(a.get(prefix + 'overall', 1.0))))
    except (TypeError, ValueError, OverflowError):
        overall = 1.0
    try:
        x, y = float(position[0]), float(position[1])
        width, height = float(size[0]), float(size[1])
        base_scale = float(scale)
    except (TypeError, ValueError, IndexError):
        return

    def read_number(key, fallback, low=0.0, high=1.0):
        try:
            return max(low, min(high, float(a.get(prefix + key, fallback))))
        except (TypeError, ValueError, OverflowError):
            return fallback

    def read_effect_color(effect_name, fallback):
        color_key = prefix + effect_name + '_color'
        try:
            color = tuple(a.get(color_key, fallback))[:3]
            brightness_key = _color_studio_brightness_key_for_color(color_key)
            brightness = (max(0.0, min(1.0, float(a.get(brightness_key, 0.0))))
                          if brightness_key else 0.0)
            # Keep RGB gain for renderers that support values above 1.0.
            # The companion alpha gain below also makes the brightness
            # visible on BombSquad builds that clamp text-widget RGB.
            return _color_studio_brightened(color, brightness), brightness
        except (TypeError, ValueError, OverflowError):
            return tuple(fallback[:3]), 0.0

    def studio_alpha_gain(brightness):
        # 0% = unchanged effect alpha; 100% = up to 3x, capped at 1.0
        # by edit_layer. This prevents a clamped RGB channel from hiding
        # Color Studio brightness in the actual Reflection/Glow/Highlight.
        return 1.0 + 2.0 * max(0.0, min(1.0, float(brightness)))

    def edit_layer(widget, glyph, px, py, w, h, layer_scale, color, alpha):
        if widget is None:
            return
        try:
            if not widget.exists():
                return
            if not glyph or alpha <= 0.001:
                bui.textwidget(edit=widget, text='', color=(color[0], color[1], color[2], 0.0))
                return
            bui.textwidget(edit=widget, text=glyph, position=(px, py), size=(w, h),
                           scale=layer_scale,
                           color=(color[0], color[1], color[2], max(0.0, min(1.0, alpha))),
                           shadow=0.0, h_align='center', v_align='center')
        except Exception:
            pass

    # Glow: eight subdued copies form a ring around the source icon.
    glow_layers = layers.get('glow') or []
    glow_enabled = bool(a.get(prefix + 'glow_enabled', False)) and bool(text) and overall > 0.0
    glow_color, glow_studio_brightness = read_effect_color('glow', (0.35, 0.72, 1.0))
    glow_intensity = read_number('glow_intensity', 0.5)
    glow_opacity = read_number('glow_opacity', 0.65)
    glow_radius = read_number('glow_radius', 0.5)
    glow_x = read_number('glow_x', 0.0, -120.0, 120.0)
    glow_y = read_number('glow_y', 0.0, -120.0, 120.0)
    glow_rgb = _appearance_brightened(glow_color, glow_intensity)
    # Use one canonical glyph frame for every icon surface. The old renderer
    # used each caller's raw widget width/height (110x36 in the icon editor,
    # 40x42 in Appearance, and 25x26/32x30 in Party Chat); this stretched the
    # glow ring and shifted reflection/highlight differently for each surface.
    # Anchor the canonical frame at the source widget center, then scale its
    # geometry by the actual text scale relative to the live Party icon scale.
    # This keeps effect proportions identical while allowing enlarged previews
    # to remain proportionally enlarged. The source icon widget is untouched.
    reference_scale = 0.55
    geometry_factor = max(0.25, min(3.0, abs(base_scale) / reference_scale))
    effect_width = 40.0 * geometry_factor
    effect_height = 42.0 * geometry_factor
    sx = sy = geometry_factor
    cx, cy = x + width * 0.5, y + height * 0.5
    glow_spread = (2.0 + glow_radius * 6.0) * geometry_factor
    glow_factor = 1.0 + glow_radius * 0.30
    glow_offsets = ((-1, 0), (1, 0), (0, -1), (0, 1),
                    (-.72, -.72), (.72, -.72), (-.72, .72), (.72, .72))
    for index, layer in enumerate(glow_layers):
        if glow_enabled and index < len(glow_offsets):
            dx, dy = glow_offsets[index]
            expanded_w, expanded_h = effect_width * glow_factor, effect_height * glow_factor
            px = cx - expanded_w * 0.5 + glow_x * sx + dx * glow_spread
            py = cy - expanded_h * 0.5 + glow_y * sy + dy * glow_spread
            edit_layer(layer, text, px, py, expanded_w, expanded_h,
                       base_scale * glow_factor, glow_rgb,
                       glow_opacity * glow_intensity * overall * 0.13 * studio_alpha_gain(glow_studio_brightness))
        else:
            edit_layer(layer, '', cx - effect_width * 0.5,
                       cy - effect_height * 0.5, effect_width, effect_height, base_scale,
                       glow_rgb, 0.0)

    # Reflection is an intentionally soft secondary glyph below the original.
    reflection = layers.get('reflection')
    reflection_enabled = bool(a.get(prefix + 'reflection_enabled', False)) and bool(text) and overall > 0.0
    reflection_color, reflection_studio_brightness = read_effect_color('reflection', (0.55, 0.78, 1.0))
    reflection_intensity = read_number('reflection_intensity', 0.5)
    reflection_opacity = read_number('reflection_opacity', 0.65)
    reflection_size = read_number('reflection_size', 0.5)
    reflection_x = read_number('reflection_x', 0.0, -120.0, 120.0)
    reflection_y = read_number('reflection_y', 0.0, -120.0, 120.0)
    reflection_angle = math.radians(read_number('reflection_angle', 45.0, 0.0, 360.0))
    reflection_distance = (3.0 + reflection_size * 8.0) * geometry_factor
    reflection_px = (cx - effect_width * 0.5
                     + reflection_x * geometry_factor
                     + math.cos(reflection_angle) * reflection_distance)
    reflection_py = (cy - effect_height * 0.5 - reflection_distance
                     + reflection_y * geometry_factor)
    reflection_rgb = _appearance_brightened(reflection_color, reflection_intensity)
    reflection_scale = base_scale * (0.42 + reflection_size * 0.30)
    edit_layer(reflection, text if reflection_enabled else '', reflection_px, reflection_py,
               effect_width, effect_height, reflection_scale, reflection_rgb,
               reflection_opacity * reflection_intensity * overall * 0.34 * studio_alpha_gain(reflection_studio_brightness))

    # Highlight: a small sparkle is placed around the edge at the chosen angle.
    highlight = layers.get('highlight')
    highlight_enabled = bool(a.get(prefix + 'highlight_enabled', False)) and bool(text) and overall > 0.0
    highlight_color, highlight_studio_brightness = read_effect_color('highlight', (1.0, 1.0, 1.0))
    highlight_intensity = read_number('highlight_intensity', 0.5)
    highlight_opacity = read_number('highlight_opacity', 0.65)
    highlight_size = read_number('highlight_size', 0.5)
    highlight_x = read_number('highlight_x', 0.0, -120.0, 120.0)
    highlight_y = read_number('highlight_y', 0.0, -120.0, 120.0)
    highlight_angle = math.radians(read_number('highlight_angle', 45.0, 0.0, 360.0))
    highlight_distance = (3.0 + 40.0 * highlight_size * 0.28) * geometry_factor
    highlight_w = (12.0 + highlight_size * 8.0) * geometry_factor
    highlight_h = (12.0 + highlight_size * 10.0) * geometry_factor
    highlight_cx = (cx + math.cos(highlight_angle) * highlight_distance
                    + highlight_x * geometry_factor)
    highlight_cy = (cy + math.sin(highlight_angle) * highlight_distance
                    + highlight_y * geometry_factor)
    highlight_rgb = _appearance_brightened(highlight_color, highlight_intensity)
    edit_layer(highlight, '✦' if highlight_enabled else '',
               highlight_cx - highlight_w * 0.5, highlight_cy - highlight_h * 0.5,
               highlight_w, highlight_h,
               base_scale * (0.75 + highlight_size * 0.35), highlight_rgb,
               highlight_opacity * highlight_intensity * overall * studio_alpha_gain(highlight_studio_brightness))



def _apply_main_weather_effect_layers(layers, text, main_position,
                                      main_size, scale, prefix_width,
                                      glyph_advance, appearance, prefix):
    """Draw weather effects in the exact text-layout frame of the Main Page.

    Every effect textwidget uses the same position, size, scale and alignment
    rules as the original Main Page textwidget. Only its text is the weather
    glyph. This lets Ballistica lay out the glyph itself instead of trying to
    reconstruct its visual bounds with a centered rectangle.
    """
    if not layers:
        return

    a = appearance if isinstance(appearance, dict) else {}
    try:
        overall = max(0.0, min(1.0, float(a.get(prefix + 'overall', 1.0))))
        main_x, main_y = float(main_position[0]), float(main_position[1])
        base_scale = float(scale)
        prefix_width = max(0.0, float(prefix_width))
        glyph_advance = max(0.0, float(glyph_advance))
        widget_size = (float(main_size[0]), float(main_size[1]))
    except (TypeError, ValueError, IndexError, OverflowError):
        return

    # Use Ballistica's own measured prefix advance, scaled once exactly as
    # the original Main Page textwidget scales the same string.
    glyph_x = main_x + prefix_width * base_scale
    glyph_y = main_y

    def number(key, fallback, low=0.0, high=1.0):
        try:
            return max(low, min(high, float(a.get(prefix + key, fallback))))
        except (TypeError, ValueError, OverflowError):
            return fallback

    def effect_color(name, fallback):
        key = prefix + name + '_color'
        try:
            color = tuple(a.get(key, fallback))[:3]
            brightness_key = _color_studio_brightness_key_for_color(key)
            brightness = (max(0.0, min(1.0, float(a.get(brightness_key, 0.0))))
                          if brightness_key else 0.0)
            return _color_studio_brightened(color, brightness), brightness
        except (TypeError, ValueError, OverflowError):
            return tuple(fallback[:3]), 0.0

    def alpha_gain(brightness):
        return 1.0 + 2.0 * max(0.0, min(1.0, float(brightness)))

    def draw(widget, glyph, dx, dy, layer_scale, color, alpha):
        if widget is None:
            return
        try:
            if not widget.exists():
                return
            if not glyph or alpha <= 0.001:
                bui.textwidget(
                    edit=widget, text='',
                    color=(color[0], color[1], color[2], 0.0))
                return
            # Same complete layout frame and alignments as the source widget:
            # same baseline, font fallback, line height and text scale.
            bui.textwidget(
                edit=widget, text=glyph,
                position=(glyph_x + dx, glyph_y + dy),
                size=widget_size, scale=layer_scale,
                color=(color[0], color[1], color[2],
                       max(0.0, min(1.0, alpha))),
                shadow=0.0, h_align='left', v_align='center')
        except Exception:
            pass

    # Glow copies share the original glyph's exact baseline and layout frame.
    glow_layers = layers.get('glow') or []
    glow_enabled = (bool(a.get(prefix + 'glow_enabled', False))
                    and bool(text) and overall > 0.0)
    glow_color, glow_brightness = effect_color('glow', (0.35, 0.72, 1.0))
    glow_intensity = number('glow_intensity', 0.5)
    glow_opacity = number('glow_opacity', 0.65)
    glow_radius = number('glow_radius', 0.5)
    glow_x = number('glow_x', 0.0, -120.0, 120.0)
    glow_y = number('glow_y', 0.0, -120.0, 120.0)
    glow_rgb = _appearance_brightened(glow_color, glow_intensity)
    spread = 2.0 + glow_radius * 6.0
    glow_offsets = ((-1, 0), (1, 0), (0, -1), (0, 1),
                    (-.72, -.72), (.72, -.72), (-.72, .72), (.72, .72))
    for index, layer in enumerate(glow_layers):
        if glow_enabled and index < len(glow_offsets):
            dx, dy = glow_offsets[index]
            draw(layer, text, glow_x + dx * spread,
                 glow_y + dy * spread, base_scale, glow_rgb,
                 glow_opacity * glow_intensity * overall * 0.13
                 * alpha_gain(glow_brightness))
        else:
            draw(layer, '', 0.0, 0.0, base_scale, glow_rgb, 0.0)

    # Reflection uses the same glyph origin; only its configured echo offset
    # and scale vary, never the location of the original emoji.
    reflection = layers.get('reflection')
    reflection_enabled = (bool(a.get(prefix + 'reflection_enabled', False))
                          and bool(text) and overall > 0.0)
    reflection_color, reflection_brightness = effect_color(
        'reflection', (0.55, 0.78, 1.0))
    reflection_intensity = number('reflection_intensity', 0.5)
    reflection_opacity = number('reflection_opacity', 0.65)
    reflection_size = number('reflection_size', 0.5)
    reflection_x = number('reflection_x', 0.0, -120.0, 120.0)
    reflection_y = number('reflection_y', 0.0, -120.0, 120.0)
    reflection_angle = math.radians(
        number('reflection_angle', 45.0, 0.0, 360.0))
    reflection_distance = 3.0 + reflection_size * 8.0
    reflection_dx = (reflection_x
                     + math.cos(reflection_angle) * reflection_distance)
    reflection_dy = reflection_y - reflection_distance
    reflection_rgb = _appearance_brightened(
        reflection_color, reflection_intensity)
    reflection_scale = base_scale * (0.42 + reflection_size * 0.30)
    draw(reflection, text if reflection_enabled else '',
         reflection_dx, reflection_dy, reflection_scale, reflection_rgb,
         reflection_opacity * reflection_intensity * overall * 0.34
         * alpha_gain(reflection_brightness))

    # Place the sparkle from the measured glyph advance, still using the
    # source textwidget's baseline and vertical alignment.
    highlight = layers.get('highlight')
    highlight_enabled = (bool(a.get(prefix + 'highlight_enabled', False))
                         and bool(text) and overall > 0.0)
    highlight_color, highlight_brightness = effect_color(
        'highlight', (1.0, 1.0, 1.0))
    highlight_intensity = number('highlight_intensity', 0.5)
    highlight_opacity = number('highlight_opacity', 0.65)
    highlight_size = number('highlight_size', 0.5)
    highlight_x = number('highlight_x', 0.0, -120.0, 120.0)
    highlight_y = number('highlight_y', 0.0, -120.0, 120.0)
    highlight_angle = math.radians(
        number('highlight_angle', 45.0, 0.0, 360.0))
    highlight_distance = 3.0 + 40.0 * highlight_size * 0.28
    highlight_dx = (glyph_advance * base_scale
                    + math.cos(highlight_angle) * highlight_distance
                    + highlight_x - 7.0)
    highlight_dy = (math.sin(highlight_angle) * highlight_distance
                    + highlight_y)
    highlight_rgb = _appearance_brightened(
        highlight_color, highlight_intensity)
    highlight_scale = base_scale * (0.75 + highlight_size * 0.35)
    draw(highlight, '✦' if highlight_enabled else '',
         highlight_dx, highlight_dy, highlight_scale, highlight_rgb,
         highlight_opacity * highlight_intensity * overall
         * alpha_gain(highlight_brightness))


def _individual_icon_style(a, group, item_key, base_color, base_opacity):
    """Return per-icon color/opacity with backward-compatible group defaults."""
    color = a.get(f'{group}_item_{item_key}_color', base_color)
    opacity = a.get(f'{group}_item_{item_key}_opacity', base_opacity)
    try: opacity = max(0.0, min(1.0, float(opacity)))
    except (TypeError, ValueError): opacity = 1.0
    return tuple(color), opacity


def _appearance_brightened(color, brightness=1.0):
    """Apply Color Studio brightness as linear RGB gain.

    0% means the selected RGB unchanged; 100% requests 3x channel intensity.
    Values above 1.0 are intentionally preserved for an HDR/emissive-style
    rendering test instead of being clipped in Python before reaching UI.
    """
    try:
        percent = max(0.0, min(1.0, float(brightness)))
        gain = 1.0 + (2.0 * percent)
        rgb = tuple(max(0.0, float(v)) for v in color[:3])
        if len(rgb) != 3:
            return (1.0, 1.0, 1.0)
        return tuple(v * gain for v in rgb)
    except (TypeError, ValueError, OverflowError):
        return tuple(color[:3]) if color is not None else (1.0, 1.0, 1.0)


def _appearance_brightness_level(*values):
    """Resolve one effective brightness level from overlapping settings.

    These are alternate scopes for the same rendered element (global, group,
    and per-item), not separate effects to stack. Use the highest configured
    level: 0% remains neutral, and repeating 20% in multiple scopes still
    produces 20%, never 40% or 60%. The RGB gain formula stays unchanged.
    """
    levels = []
    for value in values:
        try:
            levels.append(max(0.0, min(1.0, float(value))))
        except (TypeError, ValueError, OverflowError):
            continue
    return max(levels, default=0.0)


def _appearance_brightness_for(appearance, key, default=0.0):
    """Return ONLY the Appearance-panel brightness for a rendered target.

    Color Studio has its own independent brightness namespace. Its override
    marker is retained for Studio state/migration, but must never replace the
    value controlled by the main panel's +/- buttons.
    """
    a = appearance if isinstance(appearance, dict) else {}
    try:
        return max(0.0, min(1.0, float(a.get(key, default))))
    except (TypeError, ValueError, OverflowError):
        try:
            return max(0.0, min(1.0, float(default)))
        except (TypeError, ValueError, OverflowError):
            return 0.0


def _color_studio_brightness_for(appearance, key, default=0.0):
    """Return a Color Studio brightness only after that control was edited."""
    a = appearance if isinstance(appearance, dict) else {}
    marker = 'color_studio_override_' + str(key).removeprefix('color_studio_')
    if not bool(a.get(marker, False)):
        return 0.0
    try:
        return max(0.0, min(1.0, float(a.get(key, default))))
    except (TypeError, ValueError, OverflowError):
        return 0.0


def _color_studio_brightened(color, brightness=1.0):
    """Return selected RGB with progressive unclipped channel gain.

    The control remains 0..100%: 0% = 1x (original), 50% = 2x,
    100% = 3x. RGB channels are deliberately not clamped to 1.0 here;
    this lets the BombSquad UI/render path determine whether values above
    its normal color range produce additional visible intensity.
    """
    try:
        percent = max(0.0, min(1.0, float(brightness)))
        gain = 1.0 + (2.0 * percent)
        rgb = tuple(max(0.0, float(v)) for v in color[:3])
        if len(rgb) != 3:
            return (1.0, 1.0, 1.0)
        return tuple(v * gain for v in rgb)
    except (TypeError, ValueError, OverflowError):
        return tuple(color[:3]) if color is not None else (1.0, 1.0, 1.0)


def _appearance_rgba(color, opacity=1.0):
    """Apply Appearance opacity as text alpha without changing layout."""
    try:
        o=max(0.0,min(1.0,float(opacity)))
    except Exception:
        o=1.0
    try:
        c=tuple(float(v) for v in color)
        if len(c)<3:
            c=(1.0,1.0,1.0)
        return (c[0],c[1],c[2],o)
    except Exception:
        return (1.0,1.0,1.0,o)


def _set_widget_opacity(widget, opacity):
    # Text widgets have no separate opacity API; their alpha is supplied
    # through _appearance_rgba() in each textwidget call.
    return None


_main_live_windows = weakref.WeakSet()

def _refresh_all_main_windows():
    try:
        for obj in list(_main_live_windows):
            try:
                root = getattr(obj, '_root_widget', None)
                if root is not None and root.exists():
                    _update_main_widget(weakref.ref(obj))
            except Exception:
                pass
    except Exception:
        pass


class _AppearanceWindow:
    """Large live editor for the exact Party Chat clock/icon/weekday widgets."""
    def __init__(self):
        global _appearance_window
        _appearance_window = self
        self._w, self._h = 620.0, 560.0
        x, y = _screen_center(self._w, self._h)
        self._root = bui.containerwidget(parent=_overlay_parent(), position=(x, y),
                                          size=(self._w, self._h), transition='in_scale',
                                          scale=1.0, color=(0.17, 0.16, 0.20), claim_outside_clicks=False)
        self._appearance_title_widget = bui.textwidget(
            parent=self._root, position=(20, self._h-48), size=(self._w-82,30),
            text='Appearance', h_align='center', v_align='center', scale=1.15,
            color=(1,1,1))
        self._appearance_title_timer = None
        self._appearance_title_step = 0
        self._close_btn = bw(parent=self._root, position=(self._w-52,self._h-49), size=(34,34),
                             button_type='square', label='✕', text_scale=.9, color=(.62,.16,.34),
                             textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._close))
        self._back_btn = bw(parent=self._root, position=(22,self._h-49), size=(42,34),
                            button_type='square', label='‹‹‹', text_scale=.72, color=(.25,.32,.43),
                            textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._back_to_settings))

        self._scroll = bui.scrollwidget(parent=self._root, position=(20,55),
                                         size=(self._w-40,420), highlight=False,
                                         capture_arrows=True, claims_left_right=True,
                                         claims_up_down=True)
        # Keep the original compact panel structure. The content remains tall
        # enough for all Appearance sections, while the visible scroll area
        # stays within the panel instead of filling almost the entire window.
        self._content = bui.containerwidget(parent=self._scroll, size=(self._w-40,3100), background=False)
        self._widgets = {}
        # Independent vertical adjustment for each Appearance section only.
        # Negative values move that section down; positive values move it up.
        # These settings do NOT affect the main Settings window.
        self._section_y_offsets = {
            'preview': 1261,
            'position': 1271,
            'size': 1201,
            'style': 1131,
            'color': 1101,
            'opacity': 859,
            # Keep the expanded Gradient controls above the Text Shadow divider.
            # The +47 offset restores the original stop/speed/direction rows
            # while leaving the new Button Depth slider its own full row.
            'gradient': 890,
            'shadow': 795,
            'glass': 581,
            'advanced_colors': 1710,
            'presets': 235,
        }
        self._preview_timer = None
        self._appearance_separator_widgets = []
        # Keep a draft snapshot: edits are temporary until the user presses Save.
        self._appearance_original = json.loads(json.dumps(_current_settings().get('appearance', {}) or {}))
        self._appearance_saved = False
        a = _current_settings().get('appearance', {}) or {}

        # ------------------------------------------------------------------
        # Live Preview: mirror the real Party Chat geometry relative to the
        # Clock button. Real layout: icon at X-88, time at X-68, weekday at
        # X-68 below the time; the button itself starts at X.
        # ------------------------------------------------------------------
        # Preview heading with a matching Info button immediately before it.
        # Keep the pair centered as one group inside the panel edges.
        preview_heading_y = self._section_y('preview', 1260)
        bw(parent=self._content, position=(205, preview_heading_y-1), size=(25,25),
           button_type='square', label='ⓘ', text_scale=.68, color=(.18,.28,.55),
           textcolor=(.9,.95,1), autoselect=True,
           on_activate_call=bui.WeakCall(self._show_option_info, 'Preview',
               'Live preview of the emoji, clock and weekday. Changes appear here and in Party Chat immediately, but remain a draft until Save. Closing without Save restores the previous settings.'))
        bui.textwidget(
            parent=self._content,
            position=(234, preview_heading_y),
            size=(105, 24),
            text='Preview',
            scale=.90,
            color=(.78, .78, .82),
            h_align='left',
            v_align='center'
        )
        
        self._preview_stage = bui.containerwidget(parent=self._content, position=(12,self._section_y('preview',1110)),
                                                   size=(556,145), background=False)
        # Glass preview panels must be created before foreground text so they
        # render behind the matching preview element and update live.
        try:
            self._preview_glass_widgets = {
                'clock': bui.imagewidget(parent=self._preview_stage, position=(0, 0), size=(1, 1),
                    texture=bui.gettexture('softRect'), color=tuple(a.get('glass_color', (0.18,0.24,0.34))), opacity=0.0),
                'icon': bui.imagewidget(parent=self._preview_stage, position=(0, 0), size=(1, 1),
                    texture=bui.gettexture('softRect'), color=tuple(a.get('glass_color', (0.18,0.24,0.34))), opacity=0.0),
                'weekday': bui.imagewidget(parent=self._preview_stage, position=(0, 0), size=(1, 1),
                    texture=bui.gettexture('softRect'), color=tuple(a.get('glass_color', (0.18,0.24,0.34))), opacity=0.0),
            }
        except Exception:
            self._preview_glass_widgets = {}
        # Create effect and shadow copies before the foreground preview text.
        self._preview_icon_effect_layers = _create_icon_effect_layers(self._preview_stage)
        self._preview_shadow_layers = {
            'clock': [_create_shadow_layers(self._preview_stage, 'clock') for _ in range(5)],
            'icon': _create_shadow_layers(self._preview_stage, 'icon'),
            'weekday': _create_shadow_layers(self._preview_stage, 'weekday'),
        }
        # Preview mirrors the Party Chat arrangement: emoji before the time,
        # with weekday centered directly underneath the time.
        self._preview_icon = bui.textwidget(
            parent=self._preview_stage, position=(150,65), size=(25,26),
            text='', scale=.500, color=(1,1,1), h_align='center', v_align='center')
        # Keep a hidden compatibility clock widget, but render the preview as
        # five independently-colored text widgets just like Party Chat.
        self._preview_clock = bui.textwidget(
            parent=self._preview_stage, position=(175,66), size=(150,24),
            text='', scale=.500, color=(0,0,0,0), h_align='left', v_align='center')
        self._preview_clock_segments = []
        for _part, _offset, _width, _text in (
                ('hours', 6, 18, '00'), ('colon1', 24, 5, ':'),
                ('minutes', 29, 18, '00'), ('colon2', 47, 5, ':'),
                ('seconds', 52, 18, '00')):
            _key = {'hours':'clock_hours_color', 'minutes':'clock_minutes_color',
                    'seconds':'clock_seconds_color'}.get(_part, 'clock_color')
            _seg_widget = bui.textwidget(parent=self._preview_stage,
                position=(175 + _offset,66), size=(_width,24), text=_text,
                scale=.500, color=(1,1,1), h_align='center', v_align='center')
            self._preview_clock_segments.append((_seg_widget, _part, _key, _offset, _width))
        self._preview_weekday = bui.textwidget(
            parent=self._preview_stage, position=(190,36), size=(120,24),
            text='', scale=.500, color=(1,1,1), h_align='center', v_align='center')

        # Appearance sections. Each section has its own Y offset and separator.
        # Keep all controls attached to self._content so the scroll moves them together.
        self._title('Position — X / Y offset', 930, 'position')
        self._section_info('position', 'Position', 'Adjust X and Y offsets. X moves the element horizontally; Y moves it vertically. Changes appear in the preview and Party Chat immediately; main Appearance Save commits them.')
        self._offset('Clock / Time', 'clock_x', 'clock_y', self._section_y('position', 888), a)
        self._offset('Emoji', 'icon_x', 'icon_y', self._section_y('position', 838), a)
        self._offset('Weekday', 'weekday_x', 'weekday_y', self._section_y('position', 788), a)
        self._offset('Main Page', 'main_x', 'main_y', self._section_y('position', 738), a)
        self._separator(self._section_y('position', 715))

        self._title('Size — real scale', 750, 'size')
        self._section_info('size', 'Size', 'Use minus and plus to change the element scale. The value is the real scale used by Party Chat; the preview enlarges it for visibility. Save commits the setting.')
        self._scale('Clock / Time', 'clock_scale', self._section_y('size', 708), a, .60)
        self._scale('Emoji', 'icon_scale', self._section_y('size', 664), a, .55)
        self._scale('Weekday', 'weekday_scale', self._section_y('size', 620), a, .43)
        self._scale('Main Page', 'main_scale', self._section_y('size', 576), a, .60)
        self._separator(self._section_y('size', 553))

        self._title('Style — alignment', 590, 'style')
        self._section_info('style', 'Style', 'Change the text alignment for the clock or weekday. The preview updates live; main Appearance Save commits the setting.')
        self._style_row('Clock / Time', 'clock_align', self._section_y('style', 548), a)
        self._style_row('Weekday', 'weekday_align', self._section_y('style', 504), a)
        self._separator(self._section_y('style', 481))

        # The standalone Color section is intentionally removed; use Advanced Colors.

        self._title('Opacity / Transparency', 266, 'opacity')
        self._opacity_row('Clock / Time', 'clock_opacity', self._section_y('opacity', 224), a)
        self._opacity_row('Emoji', 'icon_opacity', self._section_y('opacity', 180), a)
        self._opacity_row('Weekday', 'weekday_opacity', self._section_y('opacity', 136), a)
        self._opacity_row('Main Page', 'main_opacity', self._section_y('opacity', 92), a)
        self._separator(self._section_y('opacity', 69))

        # Main Settings Button Colors / Color Gradient section.
        # Keep the original control order: toggle + brightness, color stops,
        # speed, then direction. This section sits above its own divider.
        bui.textwidget(parent=self._content, position=(18, self._section_local_y('gradient', 510)), size=(544, 26),
                       text='Main Settings Button Colors', scale=.88, color=(1,1,1),
                       h_align='left', v_align='center')
        self._rainbow_enabled_widget = bui.checkboxwidget(
            parent=self._content, position=(18, self._section_local_y('gradient', 467)), size=(150, 30),
            text=('Gradient On' if bool(a.get('rainbow_enabled', False)) else 'Gradient Off'), value=bool(a.get('rainbow_enabled', False)),
            autoselect=True, on_value_change_call=bui.WeakCall(self._rainbow_enabled_changed))
        self._main_button_depth = max(0.0, min(0.5, float(a.get('main_button_depth', 0.0))))
        bui.textwidget(parent=self._content, position=(200, self._section_local_y('gradient', 467)), size=(88, 30),
                       text='Button Depth', scale=.70, color=(.9,.9,.93),
                       h_align='left', v_align='center')
        self._main_button_depth_slider = bui.sliderwidget(
            parent=self._content, position=(320, self._section_local_y('gradient', 467)), size=(178, 24),
            value=self._main_button_depth, min_value=0.0, max_value=0.5, increment=0.01,
            autoselect=True, on_drag_call=bui.WeakCall(self._set_main_button_depth))
        self._main_button_depth_text = bui.textwidget(
            parent=self._content, position=(503, self._section_local_y('gradient', 467)), size=(62, 24),
            text=f'{self._main_button_depth * 100:.0f}%', scale=.68,
            color=(.85,.85,.9), h_align='center', v_align='center')
        # Three gradient stops share one aligned row. Empty stops remain supported.
        self._rainbow_start_btn = bw(parent=self._content, position=(205, self._section_local_y('gradient', 420)), size=(96, 32),
            button_type='square', label='Start' if a.get('rainbow_start_color') is not None else 'Empty', text_scale=.62,
            color=tuple(a.get('rainbow_start_color') or (.28,.29,.32)), textcolor=(1,1,1),
            autoselect=True, on_activate_call=bui.WeakCall(self._open_color_picker, 'rainbow_start_color', 'Gradient Start'))
        self._rainbow_middle_btn = bw(parent=self._content, position=(309, self._section_local_y('gradient', 420)), size=(96, 32),
            button_type='square', label='Middle' if a.get('rainbow_middle_color') is not None else 'Empty', text_scale=.62,
            color=tuple(a.get('rainbow_middle_color') or (.28,.29,.32)), textcolor=(1,1,1),
            autoselect=True, on_activate_call=bui.WeakCall(self._open_color_picker, 'rainbow_middle_color', 'Gradient Middle'))
        self._rainbow_end_btn = bw(parent=self._content, position=(413, self._section_local_y('gradient', 420)), size=(96, 32),
            button_type='square', label='End' if a.get('rainbow_end_color') is not None else 'Empty', text_scale=.62,
            color=tuple(a.get('rainbow_end_color') or (.28,.29,.32)), textcolor=(1,1,1),
            autoselect=True, on_activate_call=bui.WeakCall(self._open_color_picker, 'rainbow_end_color', 'Gradient End'))
        self._rainbow_speed_btn = bw(parent=self._content, position=(205, self._section_local_y('gradient', 368)), size=(299, 32),
            button_type='square', label='Gradient Speed: ' + self._gradient_speed_label(a.get('rainbow_speed', 1.0)),
            text_scale=.70, color=(.25,.32,.43), textcolor=(1,1,1), autoselect=True,
            on_activate_call=bui.WeakCall(self._cycle_rainbow_speed))
        self._rainbow_direction_btn = bw(
            parent=self._content, position=(205, self._section_local_y('gradient', 316)), size=(299, 32),
            button_type='square',
            label='Gradient Direction: ' + self._gradient_direction_label(a.get('rainbow_direction', 'top_down')),
            text_scale=.68, color=(.25,.32,.43), textcolor=(1,1,1), autoselect=True,
            on_activate_call=bui.WeakCall(self._cycle_rainbow_direction))
        self._section_separator('gradient', 293)

        # Text Shadow is now a distinct section directly below Color Gradient.
        bui.textwidget(parent=self._content, position=(18, self._section_local_y('shadow', 351)), size=(544, 26),
                       text='Text Shadow', scale=.88, color=(1,1,1),
                       h_align='left', v_align='center')
        self._section_info('shadow', 'Text Shadow',
            'Enable or disable the shadow for each element. Use the gear button to adjust its color, opacity, blur and distance. These changes remain temporary until the main Appearance Save is pressed.')
        self._shadow_buttons = {}
        self._shadow_gear_buttons = {}
        # Wider shadow toggles with extra vertical breathing room; the gear
        # controls stay 10 px to the right of each toggle.
        for shadow_key, shadow_label, shadow_y in (
                ('weekday_shadow', 'Weekday', 302),
                ('clock_shadow', 'Clock / Time', 252),
                ('icon_shadow', 'Emoji', 202),
                ('main_shadow', 'Main Page (Top)', 152)):
            self._shadow_buttons[shadow_key] = bw(
                parent=self._content, position=(18, self._section_local_y('shadow', shadow_y)), size=(320, 30),
                button_type='square',
                label=shadow_label + (': On' if bool(a.get(shadow_key, False)) else ': Off'),
                text_scale=.70, color=(.20,.42,.34) if bool(a.get(shadow_key, False)) else (.28,.30,.34),
                textcolor=(1,1,1), autoselect=True,
                on_activate_call=bui.WeakCall(self._toggle_shadow, shadow_key))
            self._shadow_gear_buttons[shadow_key] = bw(
                parent=self._content, position=(356, self._section_local_y('shadow', shadow_y)), size=(40,30),
                button_type='square', label='⚙', text_scale=.78,
                color=(.20,.30,.40), textcolor=(1,1,1), autoselect=True,
                on_activate_call=bui.WeakCall(self._open_shadow_settings, shadow_key, shadow_label))
        self._section_separator('shadow', 132)

        # Glass Effect: independent section placed between Shadow and Presets.
        bui.textwidget(parent=self._content, position=(18, self._section_local_y('glass', 310)), size=(544, 26),
                       text='Glass Effect', scale=.88, color=(1,1,1), h_align='left', v_align='center')
        self._section_info('glass', 'Glass Effect',
            'Toggle the glass background for the clock, emoji, weekday or main page. Glass opacity and tint update the live preview; all edits remain temporary until the main Appearance Save is pressed.')
        self._glass_buttons = {}
        for glass_key, glass_label, glass_y in (
                ('clock_glass', 'Clock / Time', 263),
                ('icon_glass', 'Emoji', 213),
                ('weekday_glass', 'Weekday', 163),
                ('main_glass', 'Main Page (Top)', 113)):
            glass_on = bool(a.get(glass_key, False))
            self._glass_buttons[glass_key] = bw(
                parent=self._content, position=(18, self._section_local_y('glass', glass_y)), size=(320, 30),
                button_type='square', label=glass_label + (': On' if glass_on else ': Off'),
                text_scale=.70, color=(.20,.42,.34) if glass_on else (.28,.30,.34),
                textcolor=(1,1,1), autoselect=True,
                on_activate_call=bui.WeakCall(self._toggle_glass, glass_key))
        self._glass_opacity = max(0.0, min(1.0, float(a.get('glass_opacity', 0.28))))
        bui.textwidget(parent=self._content, position=(362, self._section_local_y('glass', 240)), size=(180, 24),
                       text='Glass Opacity', scale=.70, color=(.9,.9,.93), h_align='left', v_align='center')
        self._glass_opacity_slider = bui.sliderwidget(
            parent=self._content, position=(335, self._section_local_y('glass', 208)), size=(174, 24),
            value=self._glass_opacity, min_value=0.0, max_value=1.0, increment=0.01,
            autoselect=True, on_drag_call=bui.WeakCall(self._set_glass_opacity))
        self._glass_opacity_text = bui.textwidget(parent=self._content, position=(511, self._section_local_y('glass', 208)),
                                                  size=(52,24), text=f'{self._glass_opacity*100:.0f}%',
                                                  scale=.68, color=(.85,.85,.9), h_align='center', v_align='center')
        self._glass_color_btn = bw(
            parent=self._content, position=(335, self._section_local_y('glass', 168)), size=(218, 32),
            button_type='square', label='Glass Tint', text_scale=.70,
            color=tuple(a.get('glass_color', (0.18,0.24,0.34))), textcolor=(1,1,1), autoselect=True,
            on_activate_call=bui.WeakCall(self._open_color_picker, 'glass_color', 'Glass Tint'))
        self._section_separator('glass', 93)

        # Advanced Colors: clean vertical list. Detailed controls live only in each option panel.
        bui.textwidget(parent=self._content,
                       position=(18, self._section_local_y('advanced_colors', 375)),
                       size=(544, 26), text='Advanced Colors', scale=.88,
                       color=(1,1,1), h_align='left', v_align='center')
        self._advanced_brightness_texts = {}
        self._advanced_color_buttons = {}
        advanced_color_rows = (
            ('clock_color', 'clock_color_brightness', 'Clock / Time'),
            ('weekday_color', 'weekday_color_brightness', 'Weekday'),
            ('main_color', 'main_color_brightness', 'Main Page'),
            ('sun_icon_color', 'sun_color_brightness', 'Sun Icons'),
            ('moon_icon_color', 'moon_color_brightness', 'Moon Icons'),
            ('weather_icon_color', 'weather_icon_color_brightness', 'Weather Icon'),
            ('guide_text_color', 'guide_text_color_brightness', 'Guide Text'),
            ('separator_color', 'separator_color_brightness', 'Separators'),
        )
        self._advanced_gear_buttons = {}
        for index, (color_key, brightness_key, label) in enumerate(advanced_color_rows):
            # Five pixels left, with a clear 10 px gap between the 22 px rows.
            row_y = self._section_local_y('advanced_colors', 340 - index * 50)
            color = tuple(a.get(color_key, (1.0, 1.0, 1.0)))
            bui.textwidget(parent=self._content, position=(-18, row_y+1), size=(395,27),
                           text=label, scale=.77, color=(.9,.9,.93),
                           h_align='left', v_align='center')
            # Icon groups have one entry point only; don't expose a misleading
            # shared-color swatch for icons whose members need independent settings.
            grouped_icon_keys = ('sun_icon_color', 'moon_icon_color', 'weather_icon_color')
            if color_key not in ('clock_color',) + grouped_icon_keys:
                self._advanced_color_buttons[color_key] = bw(
                    parent=self._content, position=(400,row_y-1), size=(47,37), button_type='square',
                    # Set the color-name label immediately; refresh_settings() also
                    # updates it later, but the initial widget must not be blank.
                    label=_appearance_color_name(color), text_scale=.45, color=color,
                    textcolor=(.05,.05,.07) if sum(color)>1.75 else (1,1,1), autoselect=True,
                    on_activate_call=bui.WeakCall(self._open_color_picker, color_key, label))
            if color_key in grouped_icon_keys:
                group_openers = {
                    'sun_icon_color': bui.WeakCall(self._open_individual_icon_editor, 'sun'),
                    'moon_icon_color': bui.WeakCall(self._open_individual_icon_editor, 'moon'),
                    'weather_icon_color': bui.WeakCall(self._open_individual_icon_editor, 'weather'),
                }
                button_label = '⚙'
                callback = group_openers[color_key]
            else:
                button_label = '⚙'
                callback = bui.WeakCall(self._open_color_details, color_key, brightness_key, label)
            self._advanced_gear_buttons[color_key] = bw(
                parent=self._content, position=(482,row_y-1), size=(47,37), button_type='square',
                label=button_label, text_scale=.67,
                color=(.12,.32,.40), textcolor=(1,1,1), autoselect=True,
                on_activate_call=callback)
        # Divider sits just below the last remaining row (Separators),
        # keeping the compacted list visually grouped without a large blank gap.
        self._section_separator('advanced_colors', -35)

        self._title('Presets', self._section_local_y('presets', 104))
        for i,(label,name) in enumerate((('Default','default'),('Compact','compact'),('Minimal','minimal'),('Full','full'))):
            bw(parent=self._content, position=(18+i*138, self._section_local_y('presets', 68)), size=(128,32), button_type='square',
               label=label, text_scale=.72, color=(.05,.40,.50), textcolor=(1,1,1), autoselect=True,
               on_activate_call=bui.WeakCall(self._preset,name))
        self._section_separator('presets', 49)
        self._save_btn = bw(parent=self._content, position=(130, self._section_local_y('presets', 18)), size=(320,30), button_type='square',
                            label='Save', text_scale=.86, color=(.20,.48,.28), textcolor=(1,1,1), autoselect=True,
                            on_activate_call=bui.WeakCall(self._save))
        self._reset_btn = bw(parent=self._content, position=(130, self._section_local_y('presets', -20)), size=(320,30), button_type='square',
                             label='Reset to Default', text_scale=.86, color=(.48,.25,.22), textcolor=(1,1,1), autoselect=True,
                             on_activate_call=bui.WeakCall(self._reset_to_default))

        try: bui.scrollwidget(edit=self._scroll, scroll_position=(0,1000))
        except Exception: pass
        self._preview_timer = bui.AppTimer(.25, bui.WeakCall(self._update_preview), repeat=True)
        self._update_preview()
        bui.containerwidget(edit=self._root, cancel_button=self._close_btn)
        _cc_install_fullscreen_toggle(self)
    def _animate_appearance_title(self, rounds=1):
        # Start with one dot; subsequent rounds resume at two dots.
        timer = getattr(self, '_appearance_title_timer', None)
        try:
            if timer is not None:
                timer.cancel()
        except Exception:
            pass
        self._appearance_title_step = 1
        self._appearance_title_round = 0
        self._appearance_title_rounds = max(1, min(3, int(rounds)))
        try:
            bui.textwidget(edit=self._appearance_title_widget,
                           text='Appearance.')
        except Exception:
            return
        self._appearance_title_timer = bui.AppTimer(
            0.35, bui.WeakCall(self._appearance_title_tick), repeat=True)

    def _appearance_title_tick(self):
        timer = getattr(self, '_appearance_title_timer', None)
        if _appearance_window is not self:
            try:
                if timer is not None:
                    timer.cancel()
            except Exception:
                pass
            self._appearance_title_timer = None
            return

        if self._appearance_title_step < 3:
            self._appearance_title_step += 1
        else:
            # The three-dot state completes one round. Every new round
            # starts again at one dot: . -> .. -> ...
            self._appearance_title_round += 1
            if self._appearance_title_round >= self._appearance_title_rounds:
                try:
                    bui.textwidget(edit=self._appearance_title_widget,
                                   text='Appearance')
                except Exception:
                    pass
                try:
                    if timer is not None:
                        timer.cancel()
                except Exception:
                    pass
                self._appearance_title_timer = None
                self._appearance_title_step = 0
                return
            self._appearance_title_step = 1

        try:
            bui.textwidget(
                edit=self._appearance_title_widget,
                text='Appearance' + ('.' * self._appearance_title_step))
        except Exception:
            pass

    def _toggle_panel_fullscreen(self):
        _cc_toggle_panel_fullscreen(self)


    def _section_y(self, section, y):
        return int(y + self._section_y_offsets.get(section, 0) + 510)

    def _section_local_y(self, section, y):
        """Return a lower-section Y coordinate with its shared section offset."""
        return int(y + self._section_y_offsets.get(section, 0))

    def _separator(self, y):
        _sep_a = (_current_settings().get('appearance', {}) or {})
        _sep_rgb = _appearance_brightened(_sep_a.get('separator_color', (1, 1, 1)), _appearance_brightness_for(_sep_a, 'separator_color_brightness', 0.0))
        _separator_widget = bui.textwidget(
            parent=self._content,
            position=(18, y),
            size=(544, 14),
            text=_separator_line_text(_sep_a),
            scale=max(0.20, min(0.65, float(_sep_a.get('separator_thickness', 0.35)))),
            color=(_sep_rgb[0], _sep_rgb[1], _sep_rgb[2],
                  0.24 * max(0.0, min(1.0, float(_sep_a.get('separator_opacity', 1.0))))),
            h_align='center',
            v_align='center',
        )
        try:
            self._appearance_separator_widgets.append(_separator_widget)
        except Exception:
            pass

    def _section_separator(self, section, y):
        # Use the exact same shared section offset as the title and controls.
        self._separator(self._section_local_y(section, y))

    def _section_info(self, section, title, description):
        # Place each Info button just after the visible title, not at the far
        # right edge of the panel. The title and Info button share one Y value.
        # X positions are independent per title so buttons sit after the
        # rendered heading text instead of overlapping the heading itself.
        title_layout = {
            'position': ('absolute', 930, 285),
            'size': ('absolute', 750, 230),
            'style': ('absolute', 590, 236),
            'shadow': ('local', 351, 205),
            'glass': ('local', 310, 190),
        }
        mode, base_y, x = title_layout.get(section, ('absolute', 0, 200))
        y = self._section_local_y(section, base_y) if mode == 'local' else self._section_y(section, base_y)
        bw(parent=self._content, position=(x, y+1), size=(25,25), button_type='square',
           label='ⓘ', text_scale=.68, color=(.18,.28,.55), textcolor=(.9,.95,1),
           autoselect=True, on_activate_call=bui.WeakCall(self._show_option_info, title, description))

    def _title(self, text, y, section=None):
        if section is not None:
            y = self._section_y(section, y)
        bui.textwidget(parent=self._content, position=(18,y), size=(544,28), text=text,
                       scale=.88, color=(1,1,1), h_align='left', v_align='center')

    def _check(self, label, y, value):
        return bui.checkboxwidget(parent=self._content, position=(28,y), size=(520,34), text=label,
                                  value=bool(value), autoselect=True,
                                  on_value_change_call=bui.WeakCall(self._visibility_changed,label))

    def _behavior_check(self, key, label, description, y, value):
        widget = bui.checkboxwidget(parent=self._content, position=(28,y), size=(520,34), text=label,
                                     value=bool(value), autoselect=True,
                                     on_value_change_call=bui.WeakCall(self._behavior_changed,key))
        bui.textwidget(parent=self._content, position=(48,y-23), size=(500,20), text=description,
                       scale=.50, color=(.62,.64,.70), h_align='left', v_align='center')
        return widget

    def _set_layout_mode(self, mode):
        if mode not in {v for _, v in self._layout_names}:
            return
        self._set('layout_mode', mode)
        for name, button in self._layout_buttons.items():
            try:
                bui.buttonwidget(edit=button, color=(.20,.42,.34) if name == mode else (.25,.27,.32))
            except Exception:
                pass
        self._update_preview()

    def _position_base(self, key):
        # Show the real Party-widget coordinates, not the internal offset.
        # Offsets are still stored internally so the existing layout stays intact.
        bases = {
            'clock_x': -96, 'clock_y': 6,
            'icon_x': -116, 'icon_y': 5,
            'weekday_x': -96, 'weekday_y': -17,
            'main_x': 35, 'main_y': 20,
        }
        return bases.get(key, 0)

    def _offset(self, label, xkey, ykey, y, a):
        bui.textwidget(parent=self._content, position=(18,y+4), size=(155,24), text=label,
                       scale=.72, color=(.9,.9,.93), h_align='left', v_align='center')
        for idx,(key,title) in enumerate(((xkey,'X'),(ykey,'Y'))):
            xx=205+idx*170
            bw(parent=self._content, position=(xx,y), size=(42,32), button_type='square', label='−',
               text_scale=.9, color=(.28,.30,.34), textcolor=(1,1,1), autoselect=True, repeat=True,
               on_activate_call=bui.WeakCall(self._change_position,key,-1))
            effective = self._position_base(key) + int(a.get(key,0))
            val=bui.textwidget(parent=self._content, position=(xx+44,y), size=(70,32),
                               text=f'{title}: {effective}', scale=.68, color=(.85,.85,.9),
                               h_align='center', v_align='center')
            self._widgets[key]=val
            bw(parent=self._content, position=(xx+116,y), size=(42,32), button_type='square', label='+',
               text_scale=.85, color=(.28,.30,.34), textcolor=(1,1,1), autoselect=True, repeat=True,
               on_activate_call=bui.WeakCall(self._change_position,key,1))

    def _change_position(self, key, delta):
        a=_current_settings().get('appearance',{}) or {}
        base=self._position_base(key)
        current=base + int(a.get(key,0))
        new=max(-300,min(300,current+int(delta)))
        offset=new-base
        self._set(key,offset)
        try:bui.textwidget(edit=self._widgets[key],text=f"{'X' if key.endswith('_x') else 'Y'}: {new}")
        except Exception:pass
        self._update_preview()

    def _scale(self, label, key, y, a, default):
        bui.textwidget(parent=self._content, position=(18,y+4), size=(155,24), text=label,
                       scale=.72, color=(.9,.9,.93), h_align='left', v_align='center')
        bw(parent=self._content, position=(205,y), size=(42,32), button_type='square', label='−',
           text_scale=.9, color=(.28,.30,.34), textcolor=(1,1,1), autoselect=True, repeat=True,
           on_activate_call=bui.WeakCall(self._change,key,-.05))
        val=bui.textwidget(parent=self._content, position=(249,y), size=(130,32),
                           text=f"{float(a.get(key,default)):.2f}x", scale=.68, color=(.85,.85,.9),
                           h_align='center', v_align='center')
        self._widgets[key]=val
        bw(parent=self._content, position=(381,y), size=(42,32), button_type='square', label='+',
           text_scale=.85, color=(.28,.30,.34), textcolor=(1,1,1), autoselect=True, repeat=True,
           on_activate_call=bui.WeakCall(self._change,key,.05))

    def _style_row(self, label, key, y, a):
        bui.textwidget(parent=self._content, position=(18,y+4), size=(155,24), text=label,
                       scale=.72, color=(.9,.9,.93), h_align='left', v_align='center')
        current=str(a.get(key,'right'))
        self._widgets[key]=bw(parent=self._content, position=(205,y), size=(175,32), button_type='square',
                              label=current.title(), text_scale=.72, color=(.20,.34,.48),
                              textcolor=(1,1,1), autoselect=True,
                              on_activate_call=bui.WeakCall(self._cycle_align,key))

    def _color_row(self, label, key, y, a):
        color = tuple(a.get(key, (1.0,1.0,1.0)))
        bui.textwidget(parent=self._content, position=(18,y+4), size=(155,24), text=label,
                       scale=.72, color=(.9,.9,.93), h_align='left', v_align='center')
        self._widgets[key]=bw(parent=self._content, position=(205,y), size=(150,32), button_type='square',
                              label=_appearance_color_name(color), text_scale=.70, color=color,
                              textcolor=(0.05,0.05,0.07) if sum(color)>1.75 else (1,1,1),
                              autoselect=True, on_activate_call=bui.WeakCall(self._open_color_picker,key,label))
        bw(parent=self._content, position=(359,y), size=(32,32), button_type='square',
           label='ⓘ', text_scale=.72, color=(.18,.28,.55), textcolor=(.9,.95,1),
           autoselect=True, on_activate_call=bui.WeakCall(self._show_option_info, label,
               'Choose a preset, tap RGB to enter a HEX color, or tap the gear for precise color adjustment.'))

    def _show_option_info(self, title, description):
        # Wrap info copy explicitly so it never runs past the popup's side edges.
        # Explicit newlines are more reliable across BombSquad UI versions than
        # relying on textwidget to automatically wrap long strings.
        import textwrap
        wrapped = '\n'.join(textwrap.wrap(str(description), width=43,
                                            break_long_words=True, break_on_hyphens=True))
        line_count = max(1, wrapped.count('\n') + 1)
        w = 430.0
        h = min(300.0, max(190.0, 112.0 + line_count * 22.0))
        x, y = _screen_center(w, h)
        root = bui.containerwidget(parent=_overlay_parent(), position=(x, y), size=(w, h),
                                   transition='in_scale', scale=1.0, color=(0.17, 0.16, 0.20), claim_outside_clicks=False)
        self._info_popup_root = root
        bui.textwidget(parent=root, position=(18, h-43), size=(w-36, 28), text=str(title),
                       scale=.92, color=(1,1,1), h_align='center', v_align='center')
        _guide_a = (_current_settings().get('appearance', {}) or {})
        _guide_color = _appearance_brightened(_guide_a.get('guide_text_color', (.84,.86,.91)), _appearance_brightness_for(_guide_a, 'guide_text_color_brightness', 0.0))
        bui.textwidget(parent=root, position=(24, 58), size=(w-48, h-112), text=wrapped,
                       scale=.60, color=_guide_color, h_align='center', v_align='center')
        close = bw(parent=root, position=((w-130)/2, 15), size=(130, 34), button_type='square',
                   label='OK', text_scale=.75, color=(.05,.40,.50), textcolor=(1,1,1),
                   autoselect=True, on_activate_call=bui.Call(bui.containerwidget, edit=root, transition='out_scale'))
        bui.containerwidget(edit=root, cancel_button=close)
        _cc_install_fullscreen_toggle_for_root(self, root, w, h, 'info_popup', position=(w-50, 15))

    def _open_color_picker(self, key, label):
        global _appearance_color_window
        if _appearance_color_window is not None:
            return
        _AppearanceColorWindow(self, key, label)

    def _rainbow_enabled_changed(self, value):
        enabled = bool(value)
        self._set('rainbow_enabled', enabled)
        try:
            bui.checkboxwidget(edit=self._rainbow_enabled_widget,
                               text='Gradient On' if enabled else 'Gradient Off')
        except Exception:
            pass
        _apply_main_settings_gradient()

    def _change_main_button_depth(self, delta):
        # Button Depth is independent from Color Studio brightness controls.
        # Update the shared draft atomically so repeated +/- presses cannot
        # read a stale 0% value and appear locked there.
        try:
            current = float(getattr(
                self, '_main_button_depth',
                (_current_settings().get('appearance', {}) or {}).get('main_button_depth', 0.0)))
        except (TypeError, ValueError, OverflowError):
            current = 0.0
        value = round(max(0.0, min(0.5, current + float(delta))), 2)
        with _settings_lock:
            _settings.setdefault('appearance', {})['main_button_depth'] = value
        self._main_button_depth = value
        self._appearance_saved = False
        try:
            bui.textwidget(edit=self._main_button_depth_text,
                           text=f'{value * 100:.0f}%')
        except Exception:
            pass
        _apply_main_settings_gradient()

    def _set_main_button_depth(self, value):
        value = round(max(0.0, min(0.5, float(value))), 2)
        with _settings_lock:
            _settings.setdefault('appearance', {})['main_button_depth'] = value
        self._main_button_depth = value
        self._appearance_saved = False
        try:
            bui.textwidget(edit=self._main_button_depth_text, text=f'{value * 100:.0f}%')
        except Exception:
            pass
        _apply_main_settings_gradient()

    @staticmethod
    def _gradient_speed_label(value):
        try:
            speed = float(value)
        except (TypeError, ValueError):
            speed = 1.0
        return 'Off' if speed <= 0 else f'{speed:g}x'

    def _cycle_rainbow_speed(self):
        a = _current_settings().get('appearance', {}) or {}
        values = (0.0, 0.5, 1.0, 1.5, 2.0)
        current = float(a.get('rainbow_speed', 1.0))
        index = min(range(len(values)), key=lambda i: abs(values[i] - current))
        speed = values[(index + 1) % len(values)]
        self._set('rainbow_speed', speed)
        try:
            bui.buttonwidget(edit=self._rainbow_speed_btn,
                             label='Gradient Speed: ' + self._gradient_speed_label(speed))
        except Exception:
            pass
        _apply_main_settings_gradient()

    @staticmethod
    def _gradient_direction_label(value):
        return 'Top → Bottom' if value != 'bottom_up' else 'Bottom → Top'

    def _cycle_rainbow_direction(self):
        a = _current_settings().get('appearance', {}) or {}
        direction = 'bottom_up' if a.get('rainbow_direction', 'top_down') == 'top_down' else 'top_down'
        self._set('rainbow_direction', direction)
        try:
            bui.buttonwidget(
                edit=self._rainbow_direction_btn,
                label='Gradient Direction: ' + self._gradient_direction_label(direction))
        except Exception:
            pass
        _apply_main_settings_gradient()

    def _set_color(self, key, color):
        gradient_keys = ('rainbow_start_color', 'rainbow_middle_color', 'rainbow_end_color')
        stored_color = None if color is None and key in gradient_keys else tuple(float(v) for v in color)
        with _settings_lock:
            _settings.setdefault('appearance', {})[key] = stored_color
        self._appearance_saved = False
        # Update the draft and every live preview; main Appearance Save persists it.
        self._sync_controls(); self._update_preview()
        self._refresh_color_details_preview(key)
        if key == 'glass_color':
            try:
                glass_button = getattr(self, '_glass_color_btn', None)
                if glass_button is not None:
                    bui.buttonwidget(edit=glass_button, color=stored_color or (0.18, 0.24, 0.34),
                                     textcolor=(.05, .05, .07) if sum(stored_color or (0,0,0)) > 1.75 else (1,1,1))
            except Exception:
                pass
        try:
            if getattr(self, '_individual_icon_preview', None) is not None:
                self._select_individual_icon(getattr(self, '_individual_icon_selected', None))
        except Exception:
            pass
        try:
            fx_prefix = self._icon_effect_prefix()
            if key.startswith(fx_prefix):
                remainder = key[len(fx_prefix):]
                effect_name = remainder.split('_', 1)[0]
                if effect_name in ('reflection', 'glow', 'highlight'):
                    self._refresh_visual_effect_controls(effect_name)
        except Exception:
            pass
        # No screen message for live edits; report only on explicit Apply/Done/Save.
        _refresh_all_party_windows(); _refresh_all_main_windows()
        if key == 'settings_button_color':
            _apply_main_settings_gradient()
        if key.endswith('_shadow_color'):
            _refresh_all_party_windows(); _refresh_all_main_windows()
        if key in ('rainbow_start_color', 'rainbow_middle_color', 'rainbow_end_color'):
            try:
                btn = {'rainbow_start_color': self._rainbow_start_btn,
                       'rainbow_middle_color': self._rainbow_middle_btn,
                       'rainbow_end_color': self._rainbow_end_btn}[key]
                color_for_button = stored_color or (.28, .29, .32)
                bui.buttonwidget(edit=btn, color=color_for_button,
                    label=key.replace('rainbow_', '').replace('_color', '').title() if stored_color is not None else 'Empty')
            except Exception:
                pass
            _apply_main_settings_gradient()

    def _refresh_color_details_preview(self, changed_key=None):
        # Refresh every visible sample immediately after a color/opacity edit.
        root = getattr(self, '_color_details_root', None)
        if root is None:
            return
        a = _current_settings().get('appearance', {}) or {}
        target = getattr(self, '_color_detail_color_key', '')
        opacity_key = getattr(self, '_color_detail_opacity_key', 'clock_opacity')
        brightness_key = getattr(self, '_color_detail_brightness_key', None)
        brightness = float(a.get(brightness_key, 0.0)) if brightness_key else 0.0
        opacity = float(a.get(opacity_key, 1.0))
        for widget, part, key in getattr(self, '_color_detail_preview_parts', []):
            try:
                rgb = tuple(a.get(key, (1,1,1))) if key in ('clock_hours_color','clock_minutes_color','clock_seconds_color') else tuple(a.get(key, a.get(target, (1,1,1))))
                bui.textwidget(edit=widget, color=_appearance_rgba(_appearance_brightened(rgb, brightness), opacity))
            except Exception:
                pass
        # Some advanced options (Main Page, Weekday, Guide Text, Separators,
        # Settings Button) use one sample widget instead of a parts list.
        try:
            sample = getattr(self, '_color_detail_preview', None)
            if sample is not None and not getattr(self, '_color_detail_preview_parts', None):
                base = tuple(a.get(target, (1, 1, 1)))
                bui.textwidget(edit=sample, color=_appearance_rgba(
                    _appearance_brightened(base, brightness), opacity))
        except Exception:
            pass
        # The Change/Choose Color button in whichever Advanced panel is open
        # always follows that panel's currently selected color.
        try:
            change_button = getattr(self, '_color_detail_change_button', None)
            if change_button is not None and getattr(self, '_color_detail_change_button_key', None) == target:
                selected_base = tuple(a.get(target, (1, 1, 1)))
                selected_color = _appearance_brightened(selected_base, brightness)
                studio_key = getattr(self, '_color_detail_studio_brightness_key', None)
                studio_brightness = max(0.0, min(1.0, float(a.get(studio_key, 0.0)))) if studio_key else 0.0
                _update_color_button_preview(change_button,
                    _color_studio_brightened(selected_base, studio_brightness), selected_color)
        except Exception:
            pass
        # The Change/Choose Color button background follows the selected color for every option.
        try:
            change_button = getattr(self, '_clock_colon_change_button', None)
            if change_button is not None:
                selected_base = tuple(a.get(target, (1,1,1)))
                selected_color = _appearance_brightened(selected_base, brightness)
                studio_key = getattr(self, '_color_detail_studio_brightness_key', None)
                studio_brightness = max(0.0, min(1.0, float(a.get(studio_key, 0.0)))) if studio_key else 0.0
                _update_color_button_preview(change_button,
                    _color_studio_brightened(selected_base, studio_brightness), selected_color)
        except Exception:
            pass
        # The clock colon Change Color control is the same native color-button preview.
        if target == 'clock_color' or changed_key == 'clock_color':
            try:
                buttons = getattr(self, '_clock_colon_change_button', None)
                if buttons is not None:
                    col = tuple(a.get('clock_color', (1,1,1)))
                    studio_key = getattr(self, '_color_detail_studio_brightness_key', None)
                    studio_brightness = max(0.0, min(1.0, float(a.get(studio_key, 0.0)))) if studio_key else 0.0
                    panel_brightness = float(a.get(getattr(self, '_color_detail_brightness_key', ''), 0.0))
                    _update_color_button_preview(buttons,
                        _color_studio_brightened(col, studio_brightness),
                        _appearance_brightened(col, panel_brightness))
            except Exception:
                pass
        # Keep the three HH/MM/SS selector buttons synchronized with their own colors.
        for key, widget in getattr(self, '_clock_segment_color_buttons', {}).items():
            try:
                col = tuple(a.get(key, (1,1,1)))
                bui.buttonwidget(edit=widget, color=col,
                    textcolor=(.05,.05,.07) if sum(col)>1.75 else (1,1,1))
            except Exception:
                pass

    def _open_shadow_settings(self, key, label):
        """Open detailed settings for one of the four independent text shadows."""
        if getattr(self, '_shadow_settings_root', None) is not None:
            try:
                if self._shadow_settings_root.exists():
                    return
            except Exception:
                pass
        w, h = 430.0, 330.0
        x, y = _screen_center(w, h)
        root = bui.containerwidget(parent=_overlay_parent(), position=(x, y), size=(w, h),
                                   transition='in_scale', scale=1.0, color=(.17,.16,.20), claim_outside_clicks=False)
        self._shadow_settings_root = root
        self._shadow_settings_key = key
        bui.textwidget(parent=root, position=(18,h-48), size=(w-36,28), text=label + ' Shadow',
                       scale=.95, color=(1,1,1), h_align='center', v_align='center')
        close = bw(parent=root, position=(w-48,h-48), size=(32,32), button_type='square',
                   label='✕', text_scale=.8, color=(.62,.16,.34), textcolor=(1,1,1),
                   autoselect=True, on_activate_call=bui.WeakCall(self._close_shadow_settings))
        color_key = key + '_color'
        color = tuple((_current_settings().get('appearance', {}) or {}).get(color_key, (0,0,0)))
        self._shadow_color_btns = getattr(self, '_shadow_color_btns', {})
        self._shadow_color_btns[key] = bw(parent=root, position=(24,h-98), size=(180,34), button_type='square',
                   label='Shadow Color: ' + _appearance_color_name(color), text_scale=.62,
                   color=color, textcolor=(1,1,1), autoselect=True,
                   on_activate_call=bui.WeakCall(self._open_color_picker, color_key, label + ' Shadow'))
        self._shadow_setting_values = getattr(self, '_shadow_setting_values', {})
        for index, (suffix, title, step, low, high, default) in enumerate((
                ('opacity','Opacity',.05,0.0,1.0,.70),
                ('blur','Blur',.5,0.0,8.0,2.0),
                ('distance','Distance',1.0,0.0,12.0,2.0))):
            yy = h-148-index*48
            setting_key = key.replace('_shadow','_shadow_' + suffix)
            current = float((_current_settings().get('appearance', {}) or {}).get(setting_key, default))
            bui.textwidget(parent=root, position=(24,yy+4), size=(110,28), text=title,
                           scale=.72, color=(.9,.9,.93), h_align='left', v_align='center')
            bw(parent=root, position=(145,yy), size=(38,32), button_type='square', label='−',
               text_scale=.85, color=(.28,.30,.34), textcolor=(1,1,1), autoselect=True, repeat=True,
               on_activate_call=bui.WeakCall(self._change_shadow_setting,key,suffix,-step,low,high))
            val = bui.textwidget(parent=root, position=(187,yy), size=(72,32),
                                 text=(f'{current*100:.0f}%' if suffix=='opacity' else f'{current:g}'),
                                 scale=.70, color=(.85,.85,.9), h_align='center', v_align='center')
            self._shadow_setting_values[(key,suffix)] = val
            bw(parent=root, position=(263,yy), size=(38,32), button_type='square', label='+',
               text_scale=.85, color=(.28,.30,.34), textcolor=(1,1,1), autoselect=True, repeat=True,
               on_activate_call=bui.WeakCall(self._change_shadow_setting,key,suffix,step,low,high))
        bw(parent=root, position=(142,16), size=(146,34), button_type='square', label='Done', text_scale=.76,
           color=(.05,.40,.50), textcolor=(1,1,1), autoselect=True,
           on_activate_call=bui.WeakCall(self._close_shadow_settings))
        bui.containerwidget(edit=root, cancel_button=close)
        _cc_install_fullscreen_toggle_for_root(self, root, w, h, 'shadow_settings', position=(12, h-49))

    def _change_shadow_setting(self, key, suffix, delta, low, high):
        setting_key = key.replace('_shadow','_shadow_' + suffix)
        a = _current_settings().get('appearance', {}) or {}
        defaults = {'opacity': .70, 'blur': 2.0, 'distance': 2.0}
        value = max(low, min(high, float(a.get(setting_key, defaults[suffix])) + float(delta)))
        value = round(value, 2)
        self._set(setting_key, value)
        widget = getattr(self, '_shadow_setting_values', {}).get((key, suffix))
        if widget is not None:
            try: bui.textwidget(edit=widget, text=(f'{value*100:.0f}%' if suffix=='opacity' else f'{value:g}'))
            except Exception: pass
        _refresh_all_party_windows(); _refresh_all_main_windows()

    def _close_shadow_settings(self):
        root = getattr(self, '_shadow_settings_root', None)
        if root is not None:
            try: bui.containerwidget(edit=root, transition='out_scale')
            except Exception: pass
        self._shadow_settings_root = None

    def _toggle_glass(self, key):
        a = _current_settings().get('appearance', {}) or {}
        enabled = not bool(a.get(key, False))
        self._set(key, enabled)
        labels = {'clock_glass': 'Clock / Time', 'icon_glass': 'Emoji',
                  'weekday_glass': 'Weekday', 'main_glass': 'Main Page (Top)'}
        try:
            bui.buttonwidget(edit=self._glass_buttons[key],
                label=labels[key] + (': On' if enabled else ': Off'),
                color=(.20,.42,.34) if enabled else (.28,.30,.34))
        except Exception:
            pass
        self._update_preview()
        _refresh_all_party_windows()

    def _set_glass_opacity(self, value):
        value = round(max(0.0, min(1.0, float(value))), 2)
        self._set('glass_opacity', value)
        try:
            bui.textwidget(edit=self._glass_opacity_text, text=f'{value*100:.0f}%')
        except Exception:
            pass
        self._update_preview()
        _refresh_all_party_windows()

    def _change_glass_opacity(self, delta):
        a = _current_settings().get('appearance', {}) or {}
        value = round(max(0.0, min(1.0, float(a.get('glass_opacity', 0.28)) + float(delta))), 2)
        self._set('glass_opacity', value)
        try:
            bui.textwidget(edit=self._glass_opacity_text, text=f'{value*100:.0f}%')
        except Exception:
            pass
        self._update_preview()
        _refresh_all_party_windows()

    def _toggle_shadow(self, key):
        a = _current_settings().get('appearance', {}) or {}
        self._set(key, not bool(a.get(key, False)))
        # Refresh existing widgets immediately for the live draft; the edit is
        # still temporary until Save, just like the other Appearance controls.
        _refresh_all_party_windows()
        _refresh_all_main_windows()

    def _opacity_row(self, label, key, y, a):
        value = max(0.0, min(1.0, float(a.get(key, 1.0))))
        bui.textwidget(parent=self._content, position=(18, y+4), size=(155,24), text=label,
                       scale=.72, color=(.9,.9,.93), h_align='left', v_align='center')
        # Keep every opacity control on one aligned track; the percentage sits
        # outside the slider so it never collides with the thumb or label.
        slider = bui.sliderwidget(
            parent=self._content, position=(205, y+3), size=(235, 24),
            value=value, min_value=0.0, max_value=1.0, increment=0.01,
            on_drag_call=bui.WeakCall(self._set_opacity_from_slider, key),
            autoselect=True)
        self._opacity_sliders = getattr(self, '_opacity_sliders', {})
        self._opacity_sliders[key] = slider
        self._widgets[key] = bui.textwidget(
            parent=self._content, position=(447, y), size=(76,32),
            text=f'{value*100:.0f}%', scale=.68, color=(.85,.85,.9),
            h_align='center', v_align='center')

    def _set_opacity_from_slider(self, key, value):
        value = round(max(0.0, min(1.0, float(value))), 2)
        self._set(key, value)
        try:
            bui.textwidget(edit=self._widgets[key], text=f'{value*100:.0f}%')
        except Exception:
            pass
        self._update_preview()

    def _behavior_changed(self, key, value):
        self._set(key, bool(value))

    def _change(self, key, delta):
        a=_current_settings().get('appearance',{}) or {}
        if key.endswith('_scale'):
            new=max(.25,min(1.20,float(a.get(key,.60))+float(delta)))
            shown=f'{new:.2f}x'
        else:
            new=max(-120,min(120,int(a.get(key,0))+int(delta)))
            shown=f"{'X' if key.endswith('_x') else 'Y'}: {int(new)}"
        self._set(key,new)
        try: bui.textwidget(edit=self._widgets[key], text=shown)
        except Exception: pass
        self._update_preview()

    def _cycle_align(self, key):
        a=_current_settings().get('appearance',{}) or {}
        vals=('left','center','right'); cur=str(a.get(key,'right'))
        new=vals[(vals.index(cur)+1)%3] if cur in vals else 'right'
        self._set(key,new)
        try: bui.buttonwidget(edit=self._widgets[key], label=new.title())
        except Exception: pass
        self._update_preview()

    def _open_individual_icon_editor(self, group):
        """Edit color and opacity independently for each icon in a group."""
        self._close_color_details()
        if group == 'sun':
            items = [('sunrise', '🌅', 'Sunrise'), ('sunset', '🌇', 'Sunset'), ('day', '☀️', 'Day')]
            title = 'Sun Icons'
        elif group == 'moon':
            emojis = _current_settings().get('moon_phase_emojis') or ['🌑','🌒','🌓','🌔','🌕','🌖','🌗','🌘']
            names = ['New Moon','Waxing Crescent','First Quarter','Waxing Gibbous','Full Moon','Waning Gibbous','Last Quarter','Waning Crescent']
            items = [(f'phase_{i}', str(emojis[i] if i < len(emojis) else '🌑'), names[i]) for i in range(8)]
            title = 'Moon Icons'
        else:
            # Keys here must match _weather_emoji()'s real weather_icons keys.
            # Otherwise the editor would save styles for names the renderer
            # never uses (a silent no-op).
            current_icons = _current_settings().get('weather_icons') or {}
            defaults = {
                'clear_day': ('☀️', 'Clear Day'),
                'clear_night': ('🌙', 'Clear Night'),
                'thunderstorm': ('⛈️', 'Thunderstorm'),
                'drizzle': ('🌦️', 'Drizzle'),
                'rain': ('🌧️', 'Rain'),
                'snow': ('🌨️', 'Snow'),
                'mist': ('🌫️', 'Mist / Fog'),
                'few_clouds': ('🌤️', 'Few Clouds'),
                'cloudy': ('☁️', 'Cloudy'),
            }
            items = [(key, str(current_icons.get(key) or emoji), name)
                     for key, (emoji, name) in defaults.items()]
            title = 'Weather Icons'
        # Independent layout configuration for each icon group. Adjust any group's
        # coordinates/sizes here without changing the other editors.
        layouts = {
            'sun': {
                'window': (430.0, 570.0), 'grid_cols': 2, 'grid_cellw': 180,
                'grid_top_offset': 90, 'grid_row_step': 43, 'grid_start_x': 12,
                'grid_button_h': 36, 'selected_text': (20, 310),
                'selected_text_size': (390, 24), 'preview': (160, 270),
                'preview_size': (110, 36), 'opacity_text': (168, 211),
                'opacity_text_size': (90, 28), 'brightness_text': (168, 169),
                'brightness_text_size': (90, 24), 'brightness_minus': (24, 169),
                'brightness_plus': (326, 169), 'brightness_button_size': (52, 26),
                'opacity_minus': (24, 212), 'opacity_plus': (326, 212),
                'opacity_button_size': (52, 30), 'choose_color': (30, 120),
                'choose_color_size': (176, 32), 'reset': (222, 120),
                'reset_size': (176, 32), 'hint': (22, 22), 'hint_size': (260, 22),
                'done': (126, 75), 'done_size': (176, 32),
            },
            'moon': {
                'window': (430.0, 570.0), 'grid_cols': 2, 'grid_cellw': 180,
                'grid_top_offset': 90, 'grid_row_step': 43, 'grid_start_x': 12,
                'grid_button_h': 36, 'selected_text': (20, 310),
                'selected_text_size': (390, 24), 'preview': (160, 270),
                'preview_size': (110, 36), 'opacity_text': (168, 211),
                'opacity_text_size': (90, 28), 'brightness_text': (168, 169),
                'brightness_text_size': (90, 24), 'brightness_minus': (24, 169),
                'brightness_plus': (326, 169), 'brightness_button_size': (52, 26),
                'opacity_minus': (24, 212), 'opacity_plus': (326, 212),
                'opacity_button_size': (52, 30), 'choose_color': (30, 120),
                'choose_color_size': (176, 32), 'reset': (222, 120),
                'reset_size': (176, 32), 'hint': (22, 22), 'hint_size': (260, 22),
                'done': (126, 75), 'done_size': (176, 32),
            },
            'weather': {
                'window': (430.0, 570.0), 'grid_cols': 3, 'grid_cellw': 124,
                'grid_top_offset': 90, 'grid_row_step': 43, 'grid_start_x': 12,
                'grid_button_h': 36, 'selected_text': (20, 310),
                'selected_text_size': (390, 24), 'preview': (160, 270),
                'preview_size': (110, 36), 'opacity_text': (168, 211),
                'opacity_text_size': (90, 28), 'brightness_text': (168, 169),
                'brightness_text_size': (90, 24), 'brightness_minus': (24, 169),
                'brightness_plus': (326, 169), 'brightness_button_size': (52, 26),
                'opacity_minus': (24, 212), 'opacity_plus': (326, 212),
                'opacity_button_size': (52, 30), 'choose_color': (30, 120),
                'choose_color_size': (176, 32), 'reset': (222, 120),
                'reset_size': (176, 32), 'hint': (22, 22), 'hint_size': (260, 22),
                'done': (126, 75), 'done_size': (176, 32),
            },
        }
        layout = layouts.get(group, layouts['sun'])
        w, h = layout['window']
        x, y = _screen_center(w,h)
        root = bui.containerwidget(parent=_overlay_parent(), position=(x,y), size=(w,h), transition='in_scale', scale=1.0, color=(.17,.16,.20), claim_outside_clicks=False)
        self._color_details_root = root
        bui.textwidget(parent=root, position=(16,h-44), size=(w-70,26), text=title+' — Individual Style', scale=.82, color=(1,1,1), h_align='center', v_align='center')
        close = bw(parent=root, position=(w-46,h-45), size=(30,30), button_type='square', label='✕', text_scale=.75, color=(.62,.16,.34), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._close_color_details))
        self._individual_icon_group = group
        self._individual_icon_items = items
        self._individual_icon_selected = items[0][0]
        self._individual_icon_buttons = {}
        cols = layout['grid_cols']
        cellw = layout['grid_cellw']
        top = h-layout['grid_top_offset']
        for i,(key,emoji,name) in enumerate(items):
            row, col = divmod(i, cols)
            xx = layout['grid_start_x'] + col*cellw + EMOJI_BUTTONS_X_OFFSET
            yy = top - row*layout['grid_row_step']
            btn = bw(parent=root, position=(xx,yy), size=(cellw-8,layout['grid_button_h']), button_type='square', label=f'{emoji} {name}', text_scale=.48 if cols==3 else .58, color=(.12,.32,.40), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._select_individual_icon,key))
            self._individual_icon_buttons[key] = btn
        self._individual_icon_selected_text = bui.textwidget(parent=root, position=layout['selected_text'], size=layout['selected_text_size'], text='', scale=.72, color=(1,1,1), h_align='center', v_align='center')
        self._individual_icon_effect_layers = _create_icon_effect_layers(root)
        self._individual_icon_preview = bui.textwidget(parent=root, position=layout['preview'], size=layout['preview_size'], text='', scale=1.0, color=(1,1,1), h_align='center', v_align='center')
        self._individual_icon_opacity_text = bui.textwidget(parent=root, position=layout['opacity_text'], size=layout['opacity_text_size'], text='', scale=.68, color=(.9,.9,.94), h_align='center', v_align='center')
        # The per-icon Visual Effects button occupies the exact former
        # brightness-control row in all three Advanced Color icon editors.
        # Keep its placement tied to the layout so Sun, Moon and Weather stay aligned.
        self._individual_icon_brightness_text = None
        _fx_y = layout['brightness_text'][1]
        _fx_left = layout['brightness_minus'][0] + layout['brightness_button_size'][0] + 8
        _fx_right = layout['brightness_plus'][0] - 8
        _fx_width = max(120, _fx_right - _fx_left)
        bw(parent=root, position=(_fx_left + 10, _fx_y-3), size=(max(116, _fx_width - 4), 30), button_type='square', label='Visual Effects…', text_scale=.68, color=(.30,.22,.48), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._open_icon_visual_effects))
        bw(parent=root, position=layout['opacity_minus'], size=layout['opacity_button_size'], button_type='square', label='−', text_scale=.8, color=(.28,.30,.34), textcolor=(1,1,1), autoselect=True, repeat=True, on_activate_call=bui.WeakCall(self._change_individual_icon_opacity,-.05))
        bw(parent=root, position=layout['opacity_plus'], size=layout['opacity_button_size'], button_type='square', label='+', text_scale=.8, color=(.28,.30,.34), textcolor=(1,1,1), autoselect=True, repeat=True, on_activate_call=bui.WeakCall(self._change_individual_icon_opacity,.05))
        self._individual_icon_choose_color_button = _color_button_preview(
            root, layout['choose_color'], layout['choose_color_size'], 'Choose Color…',
            (.05,.40,.50), (.05,.40,.50), bui.WeakCall(self._choose_individual_icon_color))
        bw(parent=root, position=layout['reset'], size=layout['reset_size'], button_type='square', label='Reset This Icon', text_scale=.66, color=(.36,.24,.30), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._reset_individual_icon_style))
        bui.textwidget(parent=root, position=layout['hint'], size=layout['hint_size'], text='Changes preview immediately; main Save keeps them.', scale=.54, color=(.72,.75,.8), h_align='left', v_align='center')
        done = bw(parent=root, position=layout['done'], size=layout['done_size'], button_type='square', label='Done', text_scale=.7, color=(.05,.40,.50), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._done_save_and_close_color_details))
        bui.containerwidget(edit=root, cancel_button=close)
        self._select_individual_icon(items[0][0])
        _cc_install_fullscreen_toggle_for_root(self, root, w, h, 'color_details', position=(12, h-49))

    def _icon_effect_prefix(self):
        return f"{self._individual_icon_group}_item_{self._individual_icon_selected}_fx_"

    def _open_icon_visual_effects(self, rebuild=False):
        """Open the panel, or replace only its scroll contents in-place."""
        # Keep one stable design-space size in both modes. Fullscreen is
        # applied to the complete root container (all children together),
        # never by changing the panel's logical width/height or its columns.
        _fullscreen = _cc_fullscreen_enabled()
        self._visual_effects_fullscreen = _fullscreen
        w, h = 460.0, 590.0
        if rebuild:
            # Keep the actual modal/root and scroll viewport alive. Only the
            # scroll's content container is replaced when the input mode flips.
            root = self._visual_effects_root
            scroll = self._visual_effects_scroll
            close = getattr(self, '_visual_effects_close_button', None)
            old_content = getattr(self, '_visual_effects_content', None)
            if old_content is not None:
                try:
                    old_content.delete()
                except Exception:
                    pass
        else:
            old = getattr(self, '_visual_effects_root', None)
            if old is not None:
                try:
                    bui.containerwidget(edit=old, transition='out_scale')
                except Exception:
                    pass

            # Capture this panel's starting values only on its first opening.
            _effect_prefix = self._icon_effect_prefix()
            _appearance_now = _current_settings().get('appearance', {}) or {}
            self._visual_effects_snapshot = {
                k: v for k, v in _appearance_now.items()
                if str(k).startswith(_effect_prefix)
            }
            self._visual_effects_snapshot_prefix = _effect_prefix

            x, y = _screen_center(w, h)
            root = bui.containerwidget(
                parent=_overlay_parent(), position=(x, y), size=(w, h),
                transition='in_scale', scale=1.0, color=(.17, .16, .20), claim_outside_clicks=False)
            self._visual_effects_root = root
            group = self._individual_icon_group.title()
            key = self._individual_icon_selected
            bui.textwidget(
                parent=root, position=(14, h - 42), size=(w - 66, 28),
                text=f'{group} {key.replace("_", " ").title()} — Visual Effects',
                scale=.82, color=(1, 1, 1), h_align='center')
            close = bw(
                parent=root, position=(w - 44, h - 44), size=(30, 30),
                button_type='square', label='✕', text_scale=.78,
                color=(.62, .16, .34), textcolor=(1, 1, 1), autoselect=True,
                on_activate_call=bui.WeakCall(self._close_visual_effects))
            self._visual_effects_close_button = close
            scroll = bui.scrollwidget(
                parent=root, position=(10, 58), size=(w - 20, h - 112),
                highlight=False, capture_arrows=True,
                claims_left_right=True, claims_up_down=True)
            self._visual_effects_scroll = scroll
            # Shared toggle proxy: scales the root and every child as one unit.
            _cc_install_fullscreen_toggle_for_root(
                self, root, w, h, 'visual_effects', scroll=scroll,
                position=(w - 82, h - 44))

        # Keep the same scroll viewport and replace only its contents.
        content_height = 964.0
        content = bui.containerwidget(
            parent=scroll, size=(w - 40, content_height), background=False,
            scale=1.0)
        self._visual_effects_content = content
        self._visual_effect_controls = {}
        self._visual_effect_separator_widgets = []
        # Add and validate the dynamic settings for each selected icon. This
        # keeps older/corrupt configs safe while making every divider truly
        # independent and persistent under the existing Appearance Save.
        _fx_defaults = {
            'reflection': {'enabled': False, 'color': (.75, .90, 1.0),
                           'intensity': .5, 'opacity': .65, 'size': .5,
                           'x': 0.0, 'y': 0.0, 'angle': 45.0},
            'glow': {'enabled': False, 'color': (.35, .72, 1.0),
                    'intensity': .5, 'opacity': .65, 'radius': .5,
                    'x': 0.0, 'y': 0.0},
            'highlight': {'enabled': False, 'color': (1.0, .95, .72),
                          'intensity': .5, 'opacity': .65, 'size': .5,
                          'x': 0.0, 'y': 0.0, 'angle': 45.0},
        }
        with _settings_lock:
            _fx_appearance = _settings.setdefault('appearance', {})
            for _fx_name, _fx_values in _fx_defaults.items():
                _fx_prefix = self._icon_effect_prefix() + _fx_name + '_'
                for _fx_field, _fx_default in _fx_values.items():
                    _fx_key = _fx_prefix + _fx_field
                    if _fx_key not in _fx_appearance:
                        _fx_appearance[_fx_key] = _fx_default
                    if _fx_field == 'enabled':
                        _fx_appearance[_fx_key] = bool(_fx_appearance[_fx_key])
                    elif _fx_field == 'color':
                        try:
                            _rgb = tuple(float(v) for v in _fx_appearance[_fx_key][:3])
                            if len(_rgb) != 3:
                                raise ValueError('invalid RGB')
                            _fx_appearance[_fx_key] = tuple(max(0.0, min(1.0, v)) for v in _rgb)
                        except Exception:
                            _fx_appearance[_fx_key] = _fx_default
                    else:
                        try:
                            _value = float(_fx_appearance[_fx_key])
                        except (TypeError, ValueError, OverflowError):
                            _value = float(_fx_default)
                        if _fx_field in ('x', 'y'):
                            _value = max(-120.0, min(120.0, _value))
                        elif _fx_field == 'angle':
                            _value %= 360.0
                        else:
                            _value = max(0.0, min(1.0, _value))
                        _fx_appearance[_fx_key] = round(_value, 2)
            _fx_appearance.setdefault(self._icon_effect_prefix() + 'overall', 1.0)
            try:
                _fx_appearance[self._icon_effect_prefix() + 'overall'] = max(
                    0.0, min(1.0, float(_fx_appearance[self._icon_effect_prefix() + 'overall'])))
            except (TypeError, ValueError, OverflowError):
                _fx_appearance[self._icon_effect_prefix() + 'overall'] = 1.0
            appearance = dict(_fx_appearance)
        sections = [
            ('reflection', 'Light Reflection'),
            ('glow', 'Glow'),
            ('highlight', 'Highlight'),
        ]
        yy = content_height - 60.0
        left_x = 18
        right_x = 216
        column_positions = (left_x, right_x)

        for effect, title in sections:
            prefix = self._icon_effect_prefix() + effect + '_'
            defaults = {
                'enabled': False, 'color': (1.0, 1.0, 1.0),
                'intensity': 0.5, 'opacity': 0.65, 'size': 0.5,
                'x': 0.0, 'y': 0.0, 'angle': 45.0, 'radius': 0.5,
            }
            # Section heading and its independent body controls.
            bui.textwidget(
                parent=content, position=(18, yy), size=(w - 56, 24),
                text=title, scale=.82, color=(.70, .87, 1.0),
                h_align='left', v_align='center')
            yy -= 35

            enabled = bool(appearance.get(prefix + 'enabled', defaults['enabled']))
            self._visual_effect_controls[(effect, 'enabled')] = bw(
                parent=content, position=(18, yy - 2), size=(96, 30),
                button_type='square', label=('ON' if enabled else 'OFF'),
                text_scale=.70,
                color=((.08, .48, .32) if enabled else (.30, .30, .34)),
                textcolor=(1, 1, 1), autoselect=True,
                on_activate_call=bui.WeakCall(self._toggle_icon_effect, effect, 'enabled'))
            effect_color = tuple(appearance.get(prefix + 'color', defaults['color']))
            self._visual_effect_controls[(effect, 'color')] = bw(
                parent=content, position=(124, yy - 2), size=(180, 30),
                button_type='square', label='Effect Color…', text_scale=.62,
                color=effect_color, textcolor=(.05, .05, .07) if sum(effect_color) > 1.75 else (1, 1, 1),
                autoselect=True,
                on_activate_call=bui.WeakCall(self._choose_icon_effect_color, effect, 'color'))
            yy -= 40

            size_field = 'radius' if effect == 'glow' else 'size'
            size_label = 'Spread' if effect == 'glow' else 'Size'
            rows = [
                (('intensity', 'Intensity'), ('opacity', 'Opacity')),
                ((size_field, size_label), ('x', 'X Offset')),
                ((None, ''), ('y', 'Y Offset')),
            ]
            if effect != 'glow':
                rows[2] = (('angle', 'Angle'), ('y', 'Y Offset'))

            row_y = yy
            for left_item, right_item in rows:
                for col_x, item in zip(column_positions, (left_item, right_item)):
                    field, label = item
                    if field is None:
                        continue
                    value = float(appearance.get(prefix + field, defaults.get(field, 0.0)))
                    if field == 'angle':
                        shown = f'{value:.0f}°'
                    elif field in ('x', 'y'):
                        shown = f'{value:.0f}'
                    else:
                        shown = f'{value * 100:.0f}%'
                    bui.textwidget(
                        parent=content, position=(col_x, row_y), size=(70, 24),
                        text=label, scale=.59, color=(.90, .91, .95),
                        h_align='left', v_align='center')
                    if field == 'angle':
                        # Angle deliberately remains a pair of precise step buttons.
                        bw(
                            parent=content, position=(col_x + 72, row_y - 2),
                            size=(26, 28), button_type='square', label='−',
                            text_scale=.72, color=(.28, .30, .35),
                            textcolor=(1, 1, 1), autoselect=True, repeat=True,
                            on_activate_call=bui.WeakCall(
                                self._adjust_icon_effect, effect, field, -1))
                        value_widget = bui.textwidget(
                            parent=content, position=(col_x + 100, row_y),
                            size=(42, 24), text=shown, scale=.62,
                            color=(1, 1, 1), h_align='center', v_align='center')
                        bw(
                            parent=content, position=(col_x + 144, row_y - 2),
                            size=(26, 28), button_type='square', label='+',
                            text_scale=.72, color=(.28, .30, .35),
                            textcolor=(1, 1, 1), autoselect=True, repeat=True,
                            on_activate_call=bui.WeakCall(
                                self._adjust_icon_effect, effect, field, 1))
                        self._visual_effect_controls[(effect, field)] = value_widget
                    else:
                        _stepper_mode = bool(appearance.get('visual_effects_stepper_mode', False))
                        if _stepper_mode:
                            bw(parent=content, position=(col_x + 72, row_y - 2),
                               size=(25, 28), button_type='square', label='−',
                               text_scale=.70, color=(.28, .30, .35),
                               textcolor=(1, 1, 1), autoselect=True, repeat=True,
                               on_activate_call=bui.WeakCall(
                                   self._adjust_icon_effect, effect, field, -1))
                            value_widget = bui.textwidget(
                                parent=content, position=(col_x + 99, row_y),
                                size=(48, 24), text=shown, scale=.58,
                                color=(1, 1, 1), h_align='center', v_align='center')
                            bw(parent=content, position=(col_x + 149, row_y - 2),
                               size=(25, 28), button_type='square', label='+',
                               text_scale=.70, color=(.28, .30, .35),
                               textcolor=(1, 1, 1), autoselect=True, repeat=True,
                               on_activate_call=bui.WeakCall(
                                   self._adjust_icon_effect, effect, field, 1))
                        else:
                            minimum, maximum = (-120.0, 120.0) if field in ('x', 'y') else (0.0, 1.0)
                            slider = bui.sliderwidget(
                                parent=content, position=(col_x + 72, row_y - 1),
                                size=(88, 22), value=value, min_value=minimum,
                                max_value=maximum, increment=1.0 if field in ('x', 'y') else 0.01,
                                on_drag_call=bui.WeakCall(
                                    self._change_icon_effect_slider, effect, field),
                                autoselect=True)
                            value_widget = bui.textwidget(
                                parent=content, position=(col_x + 160, row_y),
                                size=(34, 24), text=shown, scale=.58,
                                color=(1, 1, 1), h_align='center', v_align='center')
                            self._visual_effect_controls[(effect, field)] = slider
                        self._visual_effect_controls[(effect, field)] = value_widget if _stepper_mode else self._visual_effect_controls.get((effect, field))
                        self._visual_effect_controls[(effect, field + '_value')] = value_widget
                row_y -= 36
            yy -= 108

            # Reset belongs below this effect's own controls.
            bw(
                parent=content, position=(270, yy - 30), size=(132, 28),
                button_type='square', label='Reset Section', text_scale=.62,
                color=(.34, .24, .30), textcolor=(1, 1, 1), autoselect=True,
                on_activate_call=bui.WeakCall(self._reset_icon_effect, effect))
            yy -= 50

            # Match the standard Appearance separator exactly: underscore
            # glyphs, shared Separator color, and shared Separator brightness.
            line_y = yy - 8
            _sep_a = (_current_settings().get('appearance', {}) or {})
            _sep_rgb = _appearance_brightened(
                _sep_a.get('separator_color', (1, 1, 1)),
                _appearance_brightness_for(_sep_a, 'separator_color_brightness', 0.0))
            _separator_length = max(60, min(160, int(_sep_a.get('separator_length', 136))))
            _separator_thickness = max(0.20, min(0.65, float(_sep_a.get('separator_thickness', 0.35))))
            _separator_widget = bui.textwidget(
                parent=content, position=(8, line_y), size=(w - 56, 14),
                text=_separator_line_text(_sep_a, 0.78),
                scale=_separator_thickness,
                color=(_sep_rgb[0], _sep_rgb[1], _sep_rgb[2],
                       0.24 * max(0.0, min(1.0, float(_sep_a.get('separator_opacity', 1.0))))),
                h_align='center', v_align='center')
            self._visual_effect_separator_widgets.append(_separator_widget)
            yy -= 35

        # Advanced is a distinct final block after the standard shared
        # separator emitted by the Highlight section. Do not add the legacy
        # purple image divider here.
        bui.textwidget(
            parent=content, position=(18, yy - 17), size=(w - 56, 24),
            text='Advanced', scale=.80, color=(.85, .75, 1.0),
            h_align='left', v_align='center')
        # Native BombSquad checkbox; its checked state means sliders are active.
        _stepper_mode = bool(appearance.get('visual_effects_stepper_mode', False))
        self._visual_effect_controls[('ui', 'stepper_mode')] = bui.checkboxwidget(
            parent=content, position=(18, yy - 58), size=(330, 32),
            text=('Use Slider Controls' if not _stepper_mode else 'Use + / - Controls'),
            value=not _stepper_mode, autoselect=True,
            on_value_change_call=bui.WeakCall(self._toggle_visual_effect_stepper_mode))
        overall = float(appearance.get(self._icon_effect_prefix() + 'overall', 1.0))
        bui.textwidget(
            parent=content, position=(18, yy - 91), size=(154, 24),
            text='Overall intensity', scale=.64, color=(.90, .91, .95),
            h_align='left', v_align='center')
        if _stepper_mode:
            bw(parent=content, position=(174, yy - 95), size=(28, 28),
               button_type='square', label='−', text_scale=.70,
               color=(.28, .30, .35), textcolor=(1, 1, 1), autoselect=True, repeat=True,
               on_activate_call=bui.WeakCall(self._adjust_icon_effect, 'all', 'overall', -1))
            self._visual_effect_overall = bui.textwidget(
                parent=content, position=(205, yy - 91), size=(62, 24),
                text=f'{overall * 100:.0f}%', scale=.66, color=(1, 1, 1),
                h_align='center', v_align='center')
            bw(parent=content, position=(270, yy - 95), size=(28, 28),
               button_type='square', label='+', text_scale=.70,
               color=(.28, .30, .35), textcolor=(1, 1, 1), autoselect=True, repeat=True,
               on_activate_call=bui.WeakCall(self._adjust_icon_effect, 'all', 'overall', 1))
            self._visual_effect_overall_slider = None
        else:
            self._visual_effect_overall_slider = bui.sliderwidget(
                parent=content, position=(174, yy - 93), size=(110, 24),
                value=overall, min_value=0.0, max_value=1.0, increment=0.01,
                on_drag_call=bui.WeakCall(self._change_icon_effect_overall),
                autoselect=True)
            self._visual_effect_overall = bui.textwidget(
                parent=content, position=(286, yy - 91), size=(40, 24),
                text=f'{overall * 100:.0f}%', scale=.66, color=(1, 1, 1),
                h_align='center', v_align='center')
        bw(
            parent=content, position=(330, yy - 93), size=(88, 28),
            button_type='square', label='Reset All', text_scale=.54,
            color=(.48, .20, .25), textcolor=(1, 1, 1), autoselect=True,
            on_activate_call=bui.WeakCall(self._reset_icon_effect, 'all'))

        bw(
            parent=root, position=((w - 160) / 2, 16), size=(160, 32),
            button_type='square', label='Done', text_scale=.72,
            color=(.05, .40, .50), textcolor=(1, 1, 1), autoselect=True,
            on_activate_call=bui.WeakCall(self._done_save_and_close_visual_effects))
        bui.containerwidget(edit=root, cancel_button=close)
        self._refresh_visual_effect_controls('all')

    def _toggle_visual_effects_fullscreen(self):
        """Toggle the shared fullscreen state for this complete modal panel."""
        proxy = getattr(self, '_cc_fullscreen_proxy_visual_effects', None)
        if proxy is not None:
            _cc_toggle_panel_fullscreen(proxy)

    def _toggle_visual_effect_stepper_mode(self, slider_controls_enabled):
        """Switch control types in-place without closing or recreating the panel."""
        self._set('visual_effects_stepper_mode', not bool(slider_controls_enabled))
        self._open_icon_visual_effects(rebuild=True)

    def _done_save_and_close_visual_effects(self):
        """Keep edits in the parent Appearance draft and close this subpanel."""
        # The main Appearance Save is the only persistent commit point.
        self._visual_effects_snapshot = None
        self._visual_effects_snapshot_prefix = None
        self._close_visual_effects()

    def _refresh_visual_effect_controls(self, effect='all'):
        """Refresh existing widgets in place; never recreate the modal panel."""
        controls = getattr(self, '_visual_effect_controls', {})
        effects = ('reflection', 'glow', 'highlight') if effect == 'all' else (effect,)
        a = _current_settings().get('appearance', {}) or {}
        base_prefix = self._icon_effect_prefix()
        for name in effects:
            prefix = base_prefix + name + '_'
            enabled_widget = controls.get((name, 'enabled'))
            if enabled_widget is not None:
                enabled = bool(a.get(prefix + 'enabled', False))
                try:
                    bui.buttonwidget(edit=enabled_widget,
                                     label='ON' if enabled else 'OFF',
                                     color=(.08, .48, .32) if enabled else (.30, .30, .34))
                except Exception:
                    pass
            button = controls.get((name, 'color'))
            if button is not None:
                rgb = tuple(a.get(prefix + 'color', (1.0, 1.0, 1.0)))
                studio_key = _color_studio_brightness_key_for_color(prefix + 'color')
                try:
                    studio_brightness = (max(0.0, min(1.0, float(a.get(studio_key, 0.0))))
                                         if studio_key else 0.0)
                except (TypeError, ValueError, OverflowError):
                    studio_brightness = 0.0
                studio_color = _color_studio_brightened(rgb, studio_brightness)
                _update_color_button_preview(button, studio_color, rgb)
            for field in ('intensity', 'opacity', 'size', 'radius', 'x', 'y', 'angle'):
                widget = controls.get((name, field))
                value_widget = controls.get((name, field + '_value'))
                if widget is None and value_widget is None:
                    continue
                fallback = {'intensity': .5, 'opacity': .65, 'size': .5,
                            'radius': .5, 'x': 0.0, 'y': 0.0, 'angle': 45.0}.get(field, 0.0)
                try:
                    value = float(a.get(prefix + field, fallback))
                    shown = f'{value:.0f}°' if field == 'angle' else (f'{value:.0f}' if field in ('x', 'y') else f'{value * 100:.0f}%')
                    if field == 'angle':
                        if widget is not None: bui.textwidget(edit=widget, text=shown)
                    elif bool(a.get('visual_effects_stepper_mode', False)):
                        target = value_widget or widget
                        if target is not None: bui.textwidget(edit=target, text=shown)
                    elif widget is not None:
                        slider_min, slider_max = (-120.0, 120.0) if field in ('x', 'y') else (0.0, 1.0)
                        bui.sliderwidget(edit=widget, value=max(slider_min, min(slider_max, value)))
                        if value_widget is not None: bui.textwidget(edit=value_widget, text=shown)
                except Exception:
                    pass
        try:
            _sep_rgb = _appearance_brightened(
                a.get('separator_color', (1, 1, 1)),
                _appearance_brightness_for(a, 'separator_color_brightness', 0.0))
            _sep_rgba = (_sep_rgb[0], _sep_rgb[1], _sep_rgb[2],
                         0.24 * max(0.0, min(1.0, float(a.get('separator_opacity', 1.0)))))
            _separator_length = max(60, min(160, int(a.get('separator_length', 136))))
            _separator_thickness = max(0.20, min(0.65, float(a.get('separator_thickness', 0.35))))
            for _separator_widget in getattr(self, '_visual_effect_separator_widgets', []):
                if _separator_widget.exists():
                    bui.textwidget(edit=_separator_widget, color=_sep_rgba,
                                   text=_separator_line_text(a, 0.78),
                                   scale=_separator_thickness)
        except Exception:
            pass
        try:
            overall = max(0.0, min(1.0, float(a.get(base_prefix + 'overall', 1.0))))
            bui.textwidget(edit=self._visual_effect_overall, text=f'{overall * 100:.0f}%')
            if self._visual_effect_overall_slider is not None:
                bui.sliderwidget(edit=self._visual_effect_overall_slider, value=overall)
        except Exception:
            pass

    def _close_visual_effects(self):
        """Cancel this subpanel's edits unless Done explicitly accepted them."""
        snapshot = getattr(self, '_visual_effects_snapshot', None)
        snapshot_prefix = getattr(self, '_visual_effects_snapshot_prefix', None)
        if snapshot is not None and snapshot_prefix:
            with _settings_lock:
                appearance = _settings.setdefault('appearance', {})
                for key in list(appearance):
                    if str(key).startswith(snapshot_prefix):
                        appearance.pop(key, None)
                appearance.update(snapshot)
            self._appearance_saved = False
            self._sync_controls()
            self._update_preview()
            _refresh_all_party_windows()
            _refresh_all_main_windows()
        self._visual_effects_snapshot = None
        self._visual_effects_snapshot_prefix = None
        root = getattr(self, '_visual_effects_root', None)
        if root is not None:
            try: bui.containerwidget(edit=root, transition='out_scale')
            except Exception: pass
        self._visual_effects_root = None
        self._visual_effect_controls = {}
        self._visual_effect_separator_widgets = []
        self._select_individual_icon(getattr(self, '_individual_icon_selected', ''))

    def _toggle_icon_effect(self, effect, field='enabled'):
        key = self._icon_effect_prefix() + effect + '_' + field
        a = _current_settings().get('appearance', {}) or {}
        self._set(key, not bool(a.get(key, False)))
        self._refresh_visual_effect_controls(effect)
        _refresh_all_party_windows(); _refresh_all_main_windows()

    def _change_icon_effect_overall(self, value):
        # Set the shared icon-effect intensity from the draggable slider.
        value = round(max(0.0, min(1.0, float(value))), 2)
        key = self._icon_effect_prefix() + 'overall'
        self._set(key, value)
        try:
            bui.textwidget(edit=self._visual_effect_overall, text=f'{value * 100:.0f}%')
        except Exception:
            pass
        _refresh_all_party_windows(); _refresh_all_main_windows()

    def _change_icon_effect_slider(self, effect, field, value):
        """Apply a Visual Effects slider value to the selected icon draft."""
        try:
            value = float(value)
        except (TypeError, ValueError, OverflowError):
            return
        if field in ('x', 'y'):
            value = float(round(max(-120.0, min(120.0, value))))
        else:
            value = round(max(0.0, min(1.0, value)), 2)
        key = self._icon_effect_prefix() + effect + '_' + field
        self._set(key, value)
        value_widget = getattr(self, '_visual_effect_controls', {}).get((effect, field + '_value'))
        if value_widget is not None:
            shown = f'{value:.0f}' if field in ('x', 'y') else f'{value * 100:.0f}%'
            try:
                bui.textwidget(edit=value_widget, text=shown)
            except Exception:
                pass
        _refresh_all_party_windows(); _refresh_all_main_windows()

    def _adjust_icon_effect(self, effect, field, direction):
        prefix = self._icon_effect_prefix()
        key = prefix + ('overall' if field == 'overall' else effect + '_' + field)
        a = _current_settings().get('appearance', {}) or {}
        fallbacks = {
            'overall': 1.0, 'angle': 45.0,
        }
        old = float(a.get(key, fallbacks.get(field, 0.5)))
        if field in ('angle',):
            step, value = 5.0, (old + direction * 5.0) % 360.0
        elif field in ('x', 'y'):
            step, value = 1.0, max(-120.0, min(120.0, old + direction))
        else:
            value = max(0.0, min(1.0, old + direction * 0.05))
        self._set(key, round(value, 2))
        self._refresh_visual_effect_controls('all' if field == 'overall' else effect)
        if field == 'overall':
            try: bui.textwidget(edit=self._visual_effect_overall, text=f'{value * 100:.0f}%')
            except Exception: pass
        _refresh_all_party_windows(); _refresh_all_main_windows()

    def _choose_icon_effect_color(self, effect, field='color'):
        key = self._icon_effect_prefix() + effect + '_' + field
        a = _current_settings().get('appearance', {}) or {}
        if key not in a:
            fallback = (1.0, 1.0, 1.0)
            self._set(key, tuple(fallback))
        label = f'{effect.title()} Effect'
        self._open_color_picker(key, label)

    def _reset_icon_effect(self, effect):
        defaults = {
            'enabled': False, 'color': (1.0, 1.0, 1.0),
            'intensity': 0.5, 'opacity': 0.65, 'size': 0.5,
            'radius': 0.5, 'x': 0.0, 'y': 0.0, 'angle': 45.0,
        }
        prefix = self._icon_effect_prefix()
        with _settings_lock:
            a = _settings.setdefault('appearance', {})
            names = ('reflection', 'glow', 'highlight') if effect == 'all' else (effect,)
            for name in names:
                for field, value in defaults.items():
                    a[prefix + name + '_' + field] = value
            if effect == 'all':
                a[prefix + 'overall'] = 1.0
        self._appearance_saved = False
        self._sync_controls()
        self._update_preview()
        self._select_individual_icon(getattr(self, '_individual_icon_selected', ''))
        self._refresh_visual_effect_controls('all' if effect == 'all' else effect)
        _refresh_all_party_windows(); _refresh_all_main_windows()

    def _individual_icon_setting_keys(self, item_key):
        group = getattr(self, '_individual_icon_group', 'sun')
        return f'{group}_item_{item_key}_color', f'{group}_item_{item_key}_opacity'

    def _select_individual_icon(self, item_key):
        self._individual_icon_selected = item_key
        a = _current_settings().get('appearance', {}) or {}
        lookup = {k:(e,n) for k,e,n in self._individual_icon_items}
        emoji, name = lookup[item_key]
        ck, ok = self._individual_icon_setting_keys(item_key)
        default_color_key = {'sun':'sun_icon_color','moon':'moon_icon_color','weather':'weather_icon_color'}[self._individual_icon_group]
        color = tuple(a.get(ck, a.get(default_color_key,(1,1,1))))
        group = self._individual_icon_group
        item_brightness = max(0.0, min(1.0, float(_appearance_brightness_for(a, f'{group}_item_{item_key}_brightness', 0.0))))
        global_icon_brightness = max(0.0, min(1.0, float(_appearance_brightness_for(a, 'icon_color_brightness', 0.0))))
        group_brightness_key = {'sun':'sun_color_brightness','moon':'moon_color_brightness','weather':'weather_icon_color_brightness'}[group]
        group_brightness = max(0.0, min(1.0, float(_appearance_brightness_for(a, group_brightness_key, 0.0))))
        studio_item_key = _color_studio_brightness_key_for_color(ck)
        studio_group_key = _color_studio_brightness_key_for_color(default_color_key)
        brightness = _appearance_brightness_level(
            item_brightness, global_icon_brightness, group_brightness,
            _color_studio_brightness_for(a, 'color_studio_icon_color_brightness'),
            _color_studio_brightness_for(a, studio_item_key) if studio_item_key else 0.0,
            _color_studio_brightness_for(a, studio_group_key) if studio_group_key else 0.0)
        opacity = max(0.0,min(1.0,float(a.get(ok, a.get({'sun':'sun_icon_opacity','moon':'moon_icon_opacity','weather':'weather_icon_opacity'}[group],1.0)))))
        try:
            bui.textwidget(edit=self._individual_icon_selected_text, text='Preview')
            _apply_icon_effect_layers(
                getattr(self, '_individual_icon_effect_layers', None), emoji,
                (160, 270), (110, 36),
                1.0, a, self._icon_effect_prefix())
            bui.textwidget(edit=self._individual_icon_preview, text=emoji, color=_appearance_rgba(_appearance_brightened(color,brightness),opacity))
            bui.textwidget(edit=self._individual_icon_opacity_text, text=f'Opacity  {opacity*100:.0f}%')
            # Brightness has been replaced by the Visual Effects button.
            choose_buttons = getattr(self, '_individual_icon_choose_color_button', None)
            if choose_buttons is not None:
                studio_key = _color_studio_brightness_key_for_color(ck)
                studio_brightness = max(0.0, min(1.0, float(a.get(studio_key, 0.0)))) if studio_key else 0.0
                studio_color = _color_studio_brightened(color, studio_brightness)
                panel_color = _appearance_brightened(color, brightness)
                _update_color_button_preview(choose_buttons, studio_color, panel_color)
            for key,button in self._individual_icon_buttons.items():
                bui.buttonwidget(edit=button, color=(.05,.48,.56) if key==item_key else (.12,.32,.40))
        except Exception: pass

    def _change_individual_icon_opacity(self, delta):
        key = getattr(self,'_individual_icon_selected',None)
        if key is None: return
        _, ok = self._individual_icon_setting_keys(key)
        a = _current_settings().get('appearance',{}) or {}
        group = self._individual_icon_group
        base_opacity = a.get({'sun':'sun_icon_opacity','moon':'moon_icon_opacity','weather':'weather_icon_opacity'}[group],1.0)
        value = round(max(0.0,min(1.0,float(a.get(ok,base_opacity))+delta)),2)
        self._set(ok,value)
        self._select_individual_icon(key)
        _refresh_all_party_windows(); _refresh_all_main_windows()

    def _change_individual_icon_brightness(self, delta):
        key = getattr(self,'_individual_icon_selected',None)
        if key is None: return
        bk = f'{self._individual_icon_group}_item_{key}_brightness'
        a = _current_settings().get('appearance',{}) or {}
        value = round(max(0.0,min(1.0,float(a.get(bk,0.0))+delta)),2)
        self._set(bk,value)
        self._select_individual_icon(key)
        _refresh_all_party_windows(); _refresh_all_main_windows()

    def _choose_individual_icon_color(self):
        key = getattr(self,'_individual_icon_selected',None)
        if key is None: return
        ck,_ = self._individual_icon_setting_keys(key)
        a = _current_settings().get('appearance',{}) or {}
        group = self._individual_icon_group
        default_key = {'sun':'sun_icon_color','moon':'moon_icon_color','weather':'weather_icon_color'}[group]
        if ck not in a: self._set(ck,tuple(a.get(default_key,(1,1,1))))
        self._open_color_picker(ck, f'{group.title()} {key} Color')

    def _reset_individual_icon_style(self):
        key = getattr(self,'_individual_icon_selected',None)
        if key is None: return
        ck,ok = self._individual_icon_setting_keys(key)
        with _settings_lock:
            a = _settings.setdefault('appearance', {})
            # Restore this icon's factory style, independent of saved customization.
            a[ck] = (1.0, 1.0, 1.0)
            a[ok] = 1.0
            a[f'{self._individual_icon_group}_item_{key}_brightness'] = 0.0
        self._appearance_saved = False
        self._select_individual_icon(key); self._update_preview()
        _refresh_all_party_windows(); _refresh_all_main_windows()
        push(f'{key.replace("_", " ").title()} color reset to white (unsaved).', color=(1.0, .85, .45), log=True)

    def _open_color_details(self, color_key, brightness_key, label):
        """Open a vertically arranged detail editor with live color preview."""
        current = getattr(self, '_color_details_root', None)
        if current is not None:
            try:
                bui.containerwidget(edit=current, transition='out_scale')
            except Exception:
                pass
        w, h = 420.0, (540.0 if color_key == 'separator_color' else (540.0 if color_key in ('moon_icon_color', 'weather_icon_color') else 450.0))
        x, y = _screen_center(w, h)
        root = bui.containerwidget(parent=_overlay_parent(), position=(x,y), size=(w,h),
                                   transition='in_scale', scale=1.0, color=(.17,.16,.20), claim_outside_clicks=False)
        self._color_details_root = root
        bui.textwidget(parent=root, position=(18,h-48), size=(w-70,28),
                       text=label + ' Details', scale=.92, color=(1,1,1),
                       h_align='center', v_align='center')
        close = bw(parent=root, position=(w-48,h-48), size=(32,32), button_type='square',
                   label='✕', text_scale=.8, color=(.62,.16,.34), textcolor=(1,1,1),
                   autoselect=True, on_activate_call=bui.WeakCall(self._close_color_details))
        a = _current_settings().get('appearance', {}) or {}
        self._color_details_original = json.loads(json.dumps(a))
        self._color_details_done = False
        opacity_keys = {
            'clock_color': 'clock_opacity', 'icon_color': 'icon_opacity',
            'weekday_color': 'weekday_opacity', 'main_color': 'main_opacity',
            'sun_icon_color': 'sun_icon_opacity', 'moon_icon_color': 'moon_icon_opacity',
            'weather_icon_color': 'weather_icon_opacity', 'settings_button_color': 'settings_button_opacity',
            'guide_text_color': 'guide_text_opacity', 'separator_color': 'separator_opacity',
        }
        opacity_key = opacity_keys.get(color_key, 'clock_opacity')
        brightness = max(0.0, min(1.0, float(a.get(brightness_key, 0.0))))
        base = tuple(a.get(color_key, (1.0,1.0,1.0)))
        self._color_detail_brightness_key = brightness_key
        self._color_detail_brightness_value = brightness
        self._color_detail_base_color = base
        self._color_detail_color_key = color_key
        self._color_detail_opacity_key = opacity_key
        # Reset this per-panel; otherwise a prior panel's parts can prevent a
        # single-widget preview from being refreshed live.
        self._color_detail_preview_parts = []
        self._color_detail_change_button = None
        self._color_detail_change_button_key = color_key
        # Visual preview: clock is a real ticking HH:MM:SS sample with separate
        # configured segment colors; icon options show an emoji, not a label.
        self._color_detail_preview_parts = []
        preview_y = h - 115
        if color_key == 'clock_color':
            import time as _clock_time_module
            _now = _clock_time_module.localtime()
            _parts = [('hours', f'{_now.tm_hour:02d}', 'clock_hours_color'),
                      ('colon1', ':', 'clock_color'),
                      ('minutes', f'{_now.tm_min:02d}', 'clock_minutes_color'),
                      ('colon2', ':', 'clock_color'),
                      ('seconds', f'{_now.tm_sec:02d}', 'clock_seconds_color')]
            _x_positions = (34, 105, 126, 198, 219)
            for (_part, _txt, _ck), _x in zip(_parts, _x_positions):
                _rgb = tuple(a.get(_ck, base if _ck == color_key else (1.0, 1.0, 1.0)))
                _bright = float(a.get(brightness_key, brightness))
                _widget = bui.textwidget(parent=root, position=(_x, preview_y), size=(70 if _part not in ('colon1','colon2') else 22,42),
                    text=_txt, scale=1.0, color=_appearance_rgba(_appearance_brightened(_rgb, _bright),
                    float(a.get(opacity_key, 1.0))), h_align='center', v_align='center')
                self._color_detail_preview_parts.append((_widget, _part, _ck))
            self._color_detail_preview = self._color_detail_preview_parts[0][0]
            self._color_detail_clock_timer = bui.AppTimer(1.0, bui.WeakCall(self._tick_color_detail_clock), repeat=True)
        elif color_key in ('icon_color', 'sun_icon_color', 'moon_icon_color', 'weather_icon_color'):
            _emoji_sets = {
                'icon_color': [('🌤️', 'Partly Cloudy'), ('☀️', 'Sun'), ('🌙', 'Moon')],
                'sun_icon_color': [('☀️', 'Day'), ('🌇', 'Sunset'), ('🌅', 'Sunrise')],
                'moon_icon_color': [(str(emoji), name) for emoji, name in zip(
                    reversed(_current_settings().get('moon_phase_emojis') or ['🌑','🌒','🌓','🌔','🌕','🌖','🌗','🌘']),
                    ('Waning Crescent', 'Last Quarter', 'Waning Gibbous', 'Full Moon',
                     'Waxing Gibbous', 'First Quarter', 'Waxing Crescent', 'New Moon'))],
                'weather_icon_color': [('🌧️', 'Rain'), ('🌦️', 'Sun and Rain'), ('🌥️', 'Sun Behind Large Cloud'),
                                       ('🌤️', 'Sun Behind Small Cloud'), ('⛈️', 'Thunderstorm'), ('⛅', 'Sun Behind Cloud'),
                                       ('☁️', 'Cloud'), ('🌩️', 'Lightning'), ('🌨️', 'Snow'), ('🌫️', 'Fog'), ('🌪️', 'Tornado')],
            }
            _items = _emoji_sets[color_key]
            self._color_detail_preview_parts = []
            _cols = 4 if color_key in ('moon_icon_color','weather_icon_color') else len(_items)
            _gap = 86 if _cols == 4 else (350.0 / max(1, len(_items)))
            for _i, (_emoji, _english_name) in enumerate(_items):
                _col = _i % _cols
                _row = _i // _cols
                _xx = 24 + _col * (_gap if _cols == 4 else _gap)
                _yy = preview_y - _row * 44
                _widget = bui.textwidget(parent=root, position=(_xx,_yy), size=(76,30), text=_emoji,
                    scale=.95, color=_appearance_rgba(_appearance_brightened(base, brightness),
                    float(a.get(opacity_key, 1.0))), h_align='center', v_align='center')
                self._color_detail_preview_parts.append((_widget, _english_name, color_key))
            self._color_detail_preview = self._color_detail_preview_parts[0][0]
        elif color_key == 'main_color':
            _sample = _main_text()
            self._color_detail_preview = bui.textwidget(parent=root, position=(22,preview_y), size=(376,42),
                text=_sample, scale=.50, color=_appearance_rgba(_appearance_brightened(base, brightness),
                float(a.get(opacity_key, 1.0))), h_align='center', v_align='center')
        else:
            _sample = {'weekday_color': _weekday_text(), 'settings_button_color': '⚙  Settings',
                       'guide_text_color': 'ClockChat settings preview', 'separator_color': '_' * 36,
                       'weather_icon_color': '🌦️'}.get(color_key, label)
            _sample_scale = (max(0.40, min(1.30, float(a.get('separator_thickness', 0.35)) * 2.0))
                             if color_key == 'separator_color' else .72)
            self._color_detail_preview = bui.textwidget(parent=root, position=(22,preview_y), size=(376,42),
                text=_sample, scale=_sample_scale, color=_appearance_rgba(_appearance_brightened(base, brightness),
                float(a.get(opacity_key, 1.0))), h_align='center', v_align='center')
        # The five commonly adjusted text/color groups use direct sliders for
        # brightness and opacity, with labels and values kept outside the track.
        _use_detail_sliders = color_key in (
            'separator_color', 'guide_text_color', 'main_color',
            'weekday_color', 'clock_color')
        _reordered_detail_layout = color_key in (
            'separator_color', 'guide_text_color', 'main_color',
            'weekday_color', 'clock_color')
        if _use_detail_sliders:
            # For the requested text/separator detail panels, put Choose Color
            # on the upper row and the complete Brightness control below it.
            # Keep the reordered text/separator panels visually consistent:
            # Choose Color is centered on its own upper row, then Brightness
            # is a separate caption directly above the slider (not beside it).
            # The caption's lower edge sits 4 px above the slider track.
            _brightness_label_y = h - (210 if _reordered_detail_layout else 192)
            _brightness_control_y = h - (238 if _reordered_detail_layout else 195)
            bui.textwidget(parent=root, position=(28,_brightness_label_y), size=(92,22),
                           text='Brightness', scale=.66, color=(.9,.9,.94),
                           h_align='left', v_align='center')
            self._color_detail_brightness_slider = bui.sliderwidget(
                parent=root, position=(124,_brightness_control_y), size=(205,24),
                value=brightness, min_value=0.0, max_value=1.0, increment=0.01,
                on_drag_call=bui.WeakCall(self._set_detail_brightness), autoselect=True)
            self._color_detail_brightness_text = bui.textwidget(
                parent=root, position=(340,_brightness_control_y), size=(54,24),
                text=f'{brightness*100:.0f}%', scale=.68, color=(.88,.9,.94),
                h_align='center', v_align='center')
        else:
            self._color_detail_brightness_slider = None
            bw(parent=root, position=(28,h-192), size=(52,30), button_type='square', label='−',
               text_scale=.82, color=(.28,.30,.34), textcolor=(1,1,1), autoselect=True, repeat=True,
               on_activate_call=bui.WeakCall(self._change_detail_brightness, -0.05))
            self._color_detail_brightness_text = bui.textwidget(parent=root, position=(86,h-192), size=(100,30),
               text=f'{brightness*100:.0f}%', scale=.7, color=(.88,.9,.94), h_align='center', v_align='center')
            bw(parent=root, position=(190,h-192), size=(52,30), button_type='square', label='+',
               text_scale=.82, color=(.28,.30,.34), textcolor=(1,1,1), autoselect=True, repeat=True,
               on_activate_call=bui.WeakCall(self._change_detail_brightness, .05))
        _change_color_label = "Change Color :" if color_key == 'clock_color' else 'Choose Color…'
        _colon_button_base = tuple(a.get(color_key, (1.0, 1.0, 1.0)))
        _colon_button_color = _appearance_brightened(_colon_button_base, brightness)
        _colon_button_text = (0.05,0.05,0.07) if sum(_colon_button_color) > 1.75 else (1.0,1.0,1.0)
        self._clock_colon_change_button = None
        _studio_key_for_detail = _color_studio_brightness_key_for_color(color_key)
        try:
            _studio_detail_brightness = max(0.0, min(1.0, float(a.get(_studio_key_for_detail, 0.0)))) if _studio_key_for_detail else 0.0
        except (TypeError, ValueError, OverflowError):
            _studio_detail_brightness = 0.0
        _studio_detail_color = _color_studio_brightened(_colon_button_base, _studio_detail_brightness)
        _change_button_y = h - (184 if _reordered_detail_layout else 235)
        _change_button_x = (w - 214) / 2.0 if _reordered_detail_layout else 28
        _change_button = _color_button_preview(
            root, (_change_button_x,_change_button_y), (214,32), _change_color_label,
            _studio_detail_color, _colon_button_color,
            bui.WeakCall(self._open_color_picker, color_key, label))
        self._color_detail_change_button = _change_button
        self._color_detail_change_button_key = color_key
        self._color_detail_studio_brightness_key = _studio_key_for_detail
        if color_key == 'clock_color':
            self._clock_colon_change_button = _change_button
        bui.textwidget(parent=root, position=(28,h-278), size=(180,22),
                       text='Opacity / Transparency', scale=.68,
                       color=(.9,.9,.94), h_align='left', v_align='center')
        current_opacity = max(0.0,min(1.0,float(a.get(opacity_key,1.0))))
        if _use_detail_sliders:
            self._color_detail_opacity_slider = bui.sliderwidget(
                parent=root, position=(124,h-318), size=(205,24),
                value=current_opacity, min_value=0.0, max_value=1.0, increment=0.01,
                on_drag_call=bui.WeakCall(self._set_detail_opacity, opacity_key), autoselect=True)
            self._color_detail_opacity = bui.textwidget(
                parent=root, position=(340,h-318), size=(54,24),
                text=f'{current_opacity*100:.0f}%', scale=.68, color=(.88,.9,.94),
                h_align='center', v_align='center')
        else:
            self._color_detail_opacity_slider = None
            bw(parent=root, position=(28,h-315), size=(52,30), button_type='square', label='−',
               text_scale=.82, color=(.28,.30,.34), textcolor=(1,1,1), autoselect=True, repeat=True,
               on_activate_call=bui.WeakCall(self._change_detail_opacity, opacity_key, -.05))
            self._color_detail_opacity = bui.textwidget(parent=root, position=(86,h-315), size=(100,30),
               text=f'{current_opacity*100:.0f}%', scale=.7, color=(.88,.9,.94), h_align='center', v_align='center')
            bw(parent=root, position=(190,h-315), size=(52,30), button_type='square', label='+',
               text_scale=.82, color=(.28,.30,.34), textcolor=(1,1,1), autoselect=True, repeat=True,
               on_activate_call=bui.WeakCall(self._change_detail_opacity, opacity_key, .05))
        if color_key == 'separator_color':
            _separator_length = max(60, min(160, int(a.get('separator_length', 136))))
            _separator_thickness = max(0.20, min(0.65, float(a.get('separator_thickness', 0.35))))
            bui.textwidget(parent=root, position=(28, h-365), size=(92,22),
                           text='Line length', scale=.62, color=(.9,.9,.94),
                           h_align='left', v_align='center')
            self._separator_length_slider = bui.sliderwidget(
                parent=root, position=(126, h-394), size=(205,24),
                value=float(_separator_length), min_value=60.0, max_value=160.0,
                increment=1.0, on_drag_call=bui.WeakCall(self._change_separator_dimension, 'length'),
                autoselect=True)
            self._separator_length_text = bui.textwidget(
                parent=root, position=(340, h-394), size=(54,24),
                text=str(_separator_length), scale=.68, color=(.88,.9,.94),
                h_align='center', v_align='center')
            bui.textwidget(parent=root, position=(28, h-430), size=(92,22),
                           text='Line thickness', scale=.62, color=(.9,.9,.94),
                           h_align='left', v_align='center')
            self._separator_thickness_slider = bui.sliderwidget(
                parent=root, position=(126, h-459), size=(205,24),
                value=_separator_thickness, min_value=0.20, max_value=0.65,
                increment=0.01, on_drag_call=bui.WeakCall(self._change_separator_dimension, 'thickness'),
                autoselect=True)
            self._separator_thickness_text = bui.textwidget(
                parent=root, position=(340, h-459), size=(54,24),
                text=f'{_separator_thickness:.2f}', scale=.68, color=(.88,.9,.94),
                h_align='center', v_align='center')
        if color_key == 'clock_color':
            bui.textwidget(parent=root, position=(16,100), size=(360,20), text='Clock segments', scale=.68,
                           color=(.86,.9,.95), h_align='left', v_align='center')
            self._clock_segment_color_buttons = {}
            for i, (part, title) in enumerate((('hours','HH'),('minutes','MM'),('seconds','SS'))):
                ck = 'clock_'+part+'_color'
                col = tuple(a.get(ck, (1,1,1)))
                self._clock_segment_color_buttons[ck] = bw(parent=root, position=(28+i*120,62), size=(108,30), button_type='square',
                   label=title+' Color', text_scale=.62, color=col, textcolor=(.05,.05,.07) if sum(col)>1.75 else (1,1,1),
                   autoselect=True, on_activate_call=bui.WeakCall(self._open_color_picker, ck, title+' Color'))
        done = bw(parent=root, position=(274,18), size=(118,32), button_type='square', label='Done',
                  text_scale=.76, color=(.05,.40,.50), textcolor=(1,1,1), autoselect=True,
                  on_activate_call=bui.WeakCall(self._done_save_and_close_color_details))
        bui.containerwidget(edit=root, cancel_button=close)
        _cc_install_fullscreen_toggle_for_root(self, root, w, h, 'color_details', position=(12, h-49))

    def _change_separator_dimension(self, kind, value):
        # Apply separator length/thickness live and refresh all rendered dividers.
        if kind == 'length':
            value = max(60, min(160, int(round(float(value)))))
            key = 'separator_length'
            shown = str(value)
            text_widget = getattr(self, '_separator_length_text', None)
        elif kind == 'thickness':
            value = round(max(0.20, min(0.65, float(value))), 2)
            key = 'separator_thickness'
            shown = f'{value:.2f}'
            text_widget = getattr(self, '_separator_thickness_text', None)
        else:
            return
        self._set(key, value)
        try:
            if text_widget is not None:
                bui.textwidget(edit=text_widget, text=shown)
        except Exception:
            pass
        try:
            preview = getattr(self, '_color_detail_preview', None)
            if preview is not None and getattr(self, '_color_detail_color_key', None) == 'separator_color':
                current = _current_settings().get('appearance', {}) or {}
                if kind == 'length':
                    bui.textwidget(edit=preview, text=_separator_line_text(current, 0.265, 2.0),
                                   scale=max(0.40, min(1.30, float(current.get('separator_thickness', 0.35)) * 2.0)))
                else:
                    bui.textwidget(edit=preview,
                                   text=_separator_line_text(current, 0.265, 2.0),
                                   scale=max(0.40, min(1.30, value * 2.0)))
        except Exception:
            pass
        _refresh_all_party_windows()
        _refresh_all_main_windows()

    def _tick_color_detail_clock(self):
        root = getattr(self, '_color_details_root', None)
        if root is None:
            return
        try:
            import time as _clock_time_module
            _now = _clock_time_module.localtime()
            _values = {'hours': f'{_now.tm_hour:02d}', 'colon1': ':', 'minutes': f'{_now.tm_min:02d}',
                       'colon2': ':', 'seconds': f'{_now.tm_sec:02d}'}
            a = _current_settings().get('appearance', {}) or {}
            brightness = float(a.get(getattr(self, '_color_detail_brightness_key', 'clock_color_brightness'), 0.0))
            opacity = float(a.get(getattr(self, '_color_detail_opacity_key', 'clock_opacity'), 1.0))
            # The clock timer may outlive a clock panel. Never replace emoji
            # samples (whose part names are English labels) with placeholder 00.
            for widget, part, color_key in getattr(self, '_color_detail_preview_parts', []):
                if part not in _values:
                    continue
                bui.textwidget(edit=widget, text=_values[part])
                # The shared clock_color key is exclusively for the two colons;
                # HH/MM/SS must always read their own persisted color keys.
                if part in ('hours', 'minutes', 'seconds'):
                    rgb = tuple(a.get(color_key, (1.0, 1.0, 1.0)))
                else:
                    rgb = tuple(a.get('clock_color', (1.0, 1.0, 1.0)))
                bui.textwidget(edit=widget, color=_appearance_rgba(_appearance_brightened(rgb, brightness), opacity))
        except Exception:
            pass

    def _change_detail_brightness(self, delta):
        key = getattr(self, '_color_detail_brightness_key', None)
        if not key:
            return
        a = _current_settings().get('appearance', {}) or {}
        value = round(max(0.0, min(1.0, float(a.get(key, 0.0)) + float(delta))), 2)
        self._set_detail_brightness(value)

    def _set_detail_brightness(self, value):
        key = getattr(self, '_color_detail_brightness_key', None)
        if not key:
            return
        value = round(max(0.0, min(1.0, float(value))), 2)
        self._set(key, value)
        self._color_detail_brightness_value = value
        try: bui.textwidget(edit=self._color_detail_brightness_text, text=f'{value*100:.0f}%')
        except Exception: pass
        try:
            slider = getattr(self, '_color_detail_brightness_slider', None)
            if slider is not None:
                bui.sliderwidget(edit=slider, value=value)
        except Exception: pass
        latest = (_current_settings().get('appearance', {}) or {})
        base = tuple(latest.get(getattr(self, '_color_detail_color_key', ''),
                                getattr(self, '_color_detail_base_color', (1,1,1))))
        self._color_detail_base_color = base
        preview = _appearance_rgba(_appearance_brightened(base, value),
            float(latest.get(getattr(self, '_color_detail_opacity_key', 'clock_opacity'), 1.0)))
        try: bui.textwidget(edit=self._color_detail_preview, color=preview)
        except Exception: pass
        # Update every segment in the ticking clock preview, not just HH.
        try:
            for widget, part, segment_key in getattr(self, '_color_detail_preview_parts', []):
                segment_color = tuple(latest.get(segment_key, base))
                bui.textwidget(edit=widget, color=_appearance_rgba(
                    _appearance_brightened(segment_color, value),
                    float(latest.get(getattr(self, '_color_detail_opacity_key', 'clock_opacity'), 1.0))))
        except Exception:
            pass
        try:
            color_button = getattr(self, '_color_detail_change_button', None)
            target = getattr(self, '_color_detail_color_key', '')
            studio_key = getattr(self, '_color_detail_studio_brightness_key', None)
            studio_brightness = max(0.0, min(1.0, float(latest.get(studio_key, 0.0)))) if studio_key else 0.0
            _update_color_button_preview(color_button,
                _color_studio_brightened(base, studio_brightness),
                _appearance_brightened(base, value))
            if target == 'clock_color':
                _update_color_button_preview(getattr(self, '_clock_colon_change_button', None),
                    _color_studio_brightened(base, studio_brightness),
                    _appearance_brightened(base, value))
        except Exception:
            pass
        _refresh_all_party_windows(); _refresh_all_main_windows()

    def _change_detail_opacity(self, key, delta):
        a = _current_settings().get('appearance', {}) or {}
        value = round(max(0.0, min(1.0, float(a.get(key,1.0)) + float(delta))), 2)
        self._set_detail_opacity(key, value)

    def _set_detail_opacity(self, key, value):
        value = round(max(0.0, min(1.0, float(value))), 2)
        self._set(key, value)
        try:
            bui.textwidget(edit=self._color_detail_opacity, text=f'{value*100:.0f}%')
        except Exception: pass
        try:
            slider = getattr(self, '_color_detail_opacity_slider', None)
            if slider is not None:
                bui.sliderwidget(edit=slider, value=value)
        except Exception: pass
        _refresh_all_party_windows(); _refresh_all_main_windows()
        try:
            a_now = _current_settings().get('appearance', {}) or {}
            base = getattr(self, '_color_detail_base_color', (1,1,1))
            bright_key = getattr(self, '_color_detail_brightness_key', None)
            bright = float(a_now.get(bright_key, 0.0)) if bright_key else 0.0
            rgb = _appearance_brightened(base, bright)
            bui.textwidget(edit=self._color_detail_preview,
                           color=_appearance_rgba(rgb, float(a_now.get(key, 1.0))))
            self._refresh_color_details_preview()
            self._update_preview()
        except Exception: pass

    def _done_save_and_close_color_details(self):
        """Keep color-detail edits as a draft until main Appearance Save."""
        self._color_details_done = True
        _refresh_all_party_windows()
        _refresh_all_main_windows()
        _key = getattr(self, '_color_detail_color_key', '')
        if _key == 'clock_color':
            _a_now = (_current_settings().get('appearance', {}) or {})
            for _index, (_part_key, _part_label) in enumerate((
                    ('clock_hours_color', 'HH'), ('clock_minutes_color', 'MM'),
                    ('clock_seconds_color', 'SS'), ('clock_color', 'Colon :'))):
                _part_color = tuple(_a_now.get(_part_key, (1.0, 1.0, 1.0)))
                bui.AppTimer(0.16 * (_index + 1), bui.Call(
                    push, f'{_part_label} color staged.', color=_part_color, log=True))
        elif _key in ('sun_icon_color', 'moon_icon_color', 'weather_icon_color', 'icon_color'):
            push('Emoji icon colors staged. Main Appearance Save commits them.',
                 color=tuple((_current_settings().get('appearance', {}) or {}).get(_key, (1.0, 1.0, 1.0))), log=True)
        else:
            push('Color settings staged. Main Appearance Save commits them.',
                 color=tuple((_current_settings().get('appearance', {}) or {}).get(_key, (1.0, 1.0, 1.0))), log=True)
        self._close_color_details()

    def _close_color_details(self):
        if not getattr(self, '_color_details_done', False):
            original = getattr(self, '_color_details_original', None)
            if original is not None:
                with _settings_lock:
                    _settings['appearance'] = json.loads(json.dumps(original))
                self._appearance_saved = False
                self._sync_controls()
                self._update_preview()
                _refresh_all_party_windows(); _refresh_all_main_windows()
        self._color_details_done = False
        self._color_details_original = None
        timer = getattr(self, '_color_detail_clock_timer', None)
        if timer is not None:
            try: timer.cancel()
            except Exception: pass
            self._color_detail_clock_timer = None
        root=getattr(self,'_color_details_root',None)
        if root is not None:
            try: bui.containerwidget(edit=root,transition='out_scale')
            except Exception: pass
        self._color_details_root=None

    def _change_advanced_brightness(self, key, delta):
        a = _current_settings().get('appearance', {}) or {}
        value = max(0.0, min(1.0, float(a.get(key, 0.0)) + float(delta)))
        value = round(value, 2)
        self._set(key, value)
        try:
            bui.textwidget(edit=self._advanced_brightness_texts[key], text=f'{value*100:.0f}%')
        except Exception:
            pass
        _refresh_all_party_windows()
        _refresh_all_main_windows()
        if key == 'settings_button_color_brightness':
            _apply_main_settings_gradient()
        # Keep the main Appearance preview synchronized with advanced controls,
        # not only the live Party Chat widgets.
        try:
            self._update_preview()
        except Exception:
            pass

    def _set(self,key,value):
        # Appearance edits live in memory as a draft until Save is pressed.
        # If the main panel's own brightness slider is changed, switch that
        # target back from the independent Studio override to the main value.
        with _settings_lock:
            _appearance = _settings.setdefault('appearance',{})
            _appearance[key]=value
            if str(key).endswith('_brightness') and not str(key).startswith('color_studio_'):
                _appearance.pop('color_studio_override_' + str(key), None)
        self._appearance_saved = False
        key_name = str(key).lower()
        heavy_tokens = ('color', 'brightness', 'opacity', 'shadow', 'separator',
                        'rainbow', 'gradient', 'effect', 'weather', 'icon')
        self._animate_appearance_title(2 if any(t in key_name for t in heavy_tokens) else 1)
        self._sync_controls(); self._update_preview()
        # Keep any open Color Studio detail sample live for color, brightness,
        # and opacity changes; don't require changing an emoji or reopening it.
        try:
            self._refresh_color_details_preview(key)
        except Exception:
            pass
        try:
            if getattr(self, '_individual_icon_preview', None) is not None:
                self._select_individual_icon(getattr(self, '_individual_icon_selected', None))
        except Exception:
            pass
        if key in ('separator_color', 'separator_color_brightness', 'separator_opacity',
                   'separator_length', 'separator_thickness'):
            try:
                self._refresh_visual_effect_controls('all')
            except Exception:
                pass

    def _update_preview(self):
        try:
            now=datetime.now(); s=_current_settings(); a=s.get('appearance',{}) or {}
            clock_visible=bool(s.get('clock_enabled',True))
            icon_text=_sun_event_icon(now)
            weekday_text=_weekday_text(now)
            # Preview follows the same core visibility rules as Party Chat.
            clock_text=_clock_time_text(now)
            clock_opacity = float(a.get('clock_opacity', 1.0))
            icon_opacity = float(a.get('icon_opacity', 1.0))
            weekday_opacity = float(a.get('weekday_opacity', 1.0))

            # Preview-only enlargement: scale controls and saved values remain
            # the real values used by Party Chat. Only the rendered preview is
            # magnified so the three elements are easier to inspect.
            PREVIEW_SCALE_FACTOR = 2.6

            # Refresh Appearance panel dividers live when separator color or brightness changes.
            try:
                _sep_rgb_live = _appearance_brightened(
                    a.get('separator_color', (1, 1, 1)), a.get('separator_color_brightness', 1.0))
                _sep_rgba_live = (_sep_rgb_live[0], _sep_rgb_live[1], _sep_rgb_live[2],
                                 0.24 * max(0.0, min(1.0, float(a.get('separator_opacity', 1.0)))))
                _separator_length_live = max(60, min(160, int(a.get('separator_length', 136))))
                _separator_thickness_live = max(0.20, min(0.65, float(a.get('separator_thickness', 0.35))))
                for _sep_widget in getattr(self, '_appearance_separator_widgets', []):
                    if _sep_widget.exists():
                        bui.textwidget(edit=_sep_widget, color=_sep_rgba_live,
                                       text=_separator_line_text(a),
                                       scale=_separator_thickness_live)
            except Exception:
                pass

            # Preview-only position offsets (independent of saved Party Chat settings).
            # Positive X moves right; negative X moves left.
            # Positive Y moves up in this preview coordinate system; negative Y moves down.
            
            PREVIEW_CLOCK_X = -8
            PREVIEW_CLOCK_Y = -30
            PREVIEW_CLOCK_SHADOW_X_OFFSET = 0
            PREVIEW_ICON_SHADOW_X_OFFSET = 0
            PREVIEW_WEEKDAY_SHADOW_X_OFFSET = 0

            px = {'icon': (236,66), 'clock': (200,66), 'weekday': (226,50)}
            _layout_delta = _appearance_layout_deltas(a)
            # The preview is magnified by PREVIEW_SCALE_FACTOR. Scale every
            # saved position offset and layout-mode delta by that same factor,
            # so its visual movement matches the real Party Chat coordinates.
            _clock_layout_dx, _clock_layout_dy = (
                value * PREVIEW_SCALE_FACTOR for value in _layout_delta['clock'])
            _preview_clock_offset_x = int(a.get('clock_x', 0)) * PREVIEW_SCALE_FACTOR
            _preview_clock_offset_y = int(a.get('clock_y', 0)) * PREVIEW_SCALE_FACTOR

            # Build the preview glass from the exact live Party Chat geometry.
            # The preview is only a scaled representation: each live position,
            # size and center is transformed once by PREVIEW_SCALE_FACTOR.
            glass_color = tuple(a.get('glass_color', (0.18, 0.24, 0.34)))
            glass_opacity = max(0.0, min(1.0, float(a.get('glass_opacity', 0.28))))

            _clock_preview_scale = max(0.25, min(1.20, float(a.get('clock_scale', .60))))
            _clock_preview_text_width = max(0.0, float(
                bui.get_string_width(clock_text, suppress_warning=True)) * _clock_preview_scale)
            _clock_preview_glass_width = max(34.0, min(150.0, _clock_preview_text_width + 12.0))
            _clock_preview_glass_height = max(
                18.0, min(42.0, 24.0 * (_clock_preview_scale / .60) + 8.0))

            # Live clock anchor (relative to the party window's bottom edge).
            _live_clock_x = X_FROM_LEFT - 68 + int(a.get('clock_x', 0)) + _layout_delta['clock'][0]
            _live_clock_y = 6 + int(a.get('clock_y', 0)) + _layout_delta['clock'][1]
            _preview_clock_text_x = (
                px['clock'][0] + _preview_clock_offset_x + PREVIEW_CLOCK_X + _clock_layout_dx)
            _preview_clock_text_y = (
                px['clock'][1] + _preview_clock_offset_y + PREVIEW_CLOCK_Y + _clock_layout_dy)

            _live_clock_glass_pos = (
                _live_clock_x + 79.0 - _clock_preview_glass_width + PARTY_CLOCK_GLASS_X,
                _live_clock_y + 12.0 - _clock_preview_glass_height * 0.5 + PARTY_CLOCK_GLASS_Y)
            _live_clock_glass_size = (
                max(1.0, _clock_preview_glass_width + PARTY_CLOCK_GLASS_EXTRA_WIDTH),
                max(1.0, _clock_preview_glass_height + PARTY_CLOCK_GLASS_EXTRA_HEIGHT))
            _preview_clock_pos = (
                _preview_clock_text_x + (_live_clock_glass_pos[0] - _live_clock_x) * PREVIEW_SCALE_FACTOR,
                _preview_clock_text_y + (_live_clock_glass_pos[1] - _live_clock_y) * PREVIEW_SCALE_FACTOR)
            _preview_clock_size = (
                _live_clock_glass_size[0] * PREVIEW_SCALE_FACTOR,
                _live_clock_glass_size[1] * PREVIEW_SCALE_FACTOR)

            # Emoji uses the live widget's actual 25x26 (or 32x30) geometry.
            # Its preview position is derived from the clock anchor, not from
            # an unrelated fixed X/Y offset; this prevents the two glass panels
            # from drifting into each other when scale or layout changes.
            _icon_preview_scale = max(0.25, min(1.20, float(a.get('icon_scale', .55))))
            _live_icon_position = (
                (X_FROM_LEFT - 88 + int(a.get('icon_x', 0)) + _layout_delta['icon'][0],
                 5 + int(a.get('icon_y', 0)) + _layout_delta['icon'][1]) if clock_visible else
                (X_FROM_LEFT - BTN_SIZE - 2 + int(a.get('icon_x', 0)) + _layout_delta['icon'][0],
                 12 + int(a.get('icon_y', 0)) + _layout_delta['icon'][1]))
            _live_icon_size = (25.0, 26.0) if clock_visible else (32.0, 30.0)
            _icon_preview_text_width = max(0.0, float(
                bui.get_string_width(icon_text, suppress_warning=True)) * _icon_preview_scale)
            _icon_preview_glass_width = max(18.0, min(48.0, _icon_preview_text_width + 10.0))
            _icon_preview_glass_height = max(
                18.0, min(42.0, 23.0 * (_icon_preview_scale / .55) + 8.0))
            _live_icon_glass_pos = (
                _live_icon_position[0] + _live_icon_size[0] * 0.5
                    - _icon_preview_glass_width * 0.5 + PARTY_ICON_GLASS_X,
                _live_icon_position[1] + _live_icon_size[1] * 0.5
                    - _icon_preview_glass_height * 0.5 + PARTY_ICON_GLASS_Y)
            _live_icon_glass_size = (
                max(1.0, _icon_preview_glass_width + PARTY_ICON_GLASS_EXTRA_WIDTH),
                max(1.0, _icon_preview_glass_height + PARTY_ICON_GLASS_EXTRA_HEIGHT))
            _preview_icon_position = (
                _preview_clock_text_x + (_live_icon_position[0] - _live_clock_x) * PREVIEW_SCALE_FACTOR,
                _preview_clock_text_y + (_live_icon_position[1] - _live_clock_y) * PREVIEW_SCALE_FACTOR)
            _preview_icon_size = (
                _live_icon_size[0] * PREVIEW_SCALE_FACTOR,
                _live_icon_size[1] * PREVIEW_SCALE_FACTOR)
            _preview_icon_pos = (
                _preview_clock_text_x + (_live_icon_glass_pos[0] - _live_clock_x) * PREVIEW_SCALE_FACTOR,
                _preview_clock_text_y + (_live_icon_glass_pos[1] - _live_clock_y) * PREVIEW_SCALE_FACTOR)
            _preview_icon_glass_size = (
                _live_icon_glass_size[0] * PREVIEW_SCALE_FACTOR,
                _live_icon_glass_size[1] * PREVIEW_SCALE_FACTOR)

            # Reproduce Party Chat's weekday width, alignment and vertical
            # center before scaling. This also handles short/long weekday names.
            _weekday_preview_scale = max(0.25, min(1.20, float(a.get('weekday_scale', .43))))
            _weekday_text_scale = max(0.10, min(2.0, _weekday_preview_scale * float(PARTY_WEEKDAY_TEXT_SCALE)))
            _weekday_preview_text_width = max(0.0, float(
                bui.get_string_width(weekday_text, suppress_warning=True)) * _weekday_preview_scale)
            _weekday_base_width = 68.0 if clock_visible else 60.0
            _weekday_live_width = max(
                _weekday_base_width, min(240.0, _weekday_preview_text_width + 10.0))
            _weekday_live_height = 42.0 if clock_visible else 34.0
            _weekday_align_live = str(a.get('weekday_align', 'right'))
            _weekday_live_pos = (
                (X_FROM_LEFT - 68 + int(a.get('weekday_x', 0)) + _layout_delta['weekday'][0],
                 -17 + int(a.get('weekday_y', 0)) + _layout_delta['weekday'][1]) if clock_visible else
                (X_FROM_LEFT - 49 + int(a.get('weekday_x', 0)) + _layout_delta['weekday'][0],
                 -10 + int(a.get('weekday_y', 0)) + _layout_delta['weekday'][1]))
            _weekday_old_x = _weekday_live_pos[0]
            if _weekday_align_live == 'right':
                _weekday_live_pos = (
                    _weekday_old_x + _weekday_base_width - _weekday_live_width,
                    _weekday_live_pos[1])
            elif _weekday_align_live == 'center':
                _weekday_live_pos = (
                    _weekday_old_x + (_weekday_base_width - _weekday_live_width) * 0.5,
                    _weekday_live_pos[1])
            _weekday_live_size = (_weekday_live_width, _weekday_live_height)

            _weekday_preview_glass_width = max(24.0, _weekday_preview_text_width + 10.0)
            if _weekday_align_live == 'right':
                _weekday_preview_glass_x = (
                    _weekday_live_pos[0] + _weekday_live_size[0] - _weekday_preview_glass_width)
            elif _weekday_align_live == 'center':
                _weekday_preview_glass_x = (
                    _weekday_live_pos[0] + _weekday_live_size[0] * 0.5
                    - _weekday_preview_glass_width * 0.5)
            else:
                _weekday_preview_glass_x = _weekday_live_pos[0]
            _weekday_preview_glass_height = max(
                14.0, min(_weekday_live_size[1],
                          18.0 * (_weekday_preview_scale / .43) + 8.0))
            _live_weekday_glass_pos = (
                _weekday_preview_glass_x + APPEARANCE_WEEKDAY_GLASS_X,
                _weekday_live_pos[1] + _weekday_live_size[1] * 0.5
                    - _weekday_preview_glass_height * 0.5 + APPEARANCE_WEEKDAY_GLASS_Y)
            _live_weekday_glass_size = (
                max(1.0, _weekday_preview_glass_width + APPEARANCE_WEEKDAY_GLASS_EXTRA_WIDTH),
                max(1.0, _weekday_preview_glass_height + APPEARANCE_WEEKDAY_GLASS_EXTRA_HEIGHT))

            # Appearance-only text position offsets are applied after glass
            # geometry is calculated. The weekday text moves independently;
            # the glass remains anchored to the original weekday layout.
            _preview_weekday_position = (
                _preview_clock_text_x + (_weekday_live_pos[0] - _live_clock_x) * PREVIEW_SCALE_FACTOR
                    + (PARTY_WEEKDAY_TEXT_X_OFFSET + APPEARANCE_WEEKDAY_TEXT_X_OFFSET) * PREVIEW_SCALE_FACTOR,
                _preview_clock_text_y + (_weekday_live_pos[1] - _live_clock_y) * PREVIEW_SCALE_FACTOR
                    + (PARTY_WEEKDAY_TEXT_Y_OFFSET + APPEARANCE_WEEKDAY_TEXT_Y_OFFSET) * PREVIEW_SCALE_FACTOR)
            _preview_weekday_size = (
                _weekday_live_size[0] * PREVIEW_SCALE_FACTOR,
                _weekday_live_size[1] * PREVIEW_SCALE_FACTOR)
            _preview_weekday_pos = (
                _preview_clock_text_x + (_live_weekday_glass_pos[0] - _live_clock_x) * PREVIEW_SCALE_FACTOR,
                _preview_clock_text_y + (_live_weekday_glass_pos[1] - _live_clock_y) * PREVIEW_SCALE_FACTOR)
            _preview_weekday_glass_size = (
                _live_weekday_glass_size[0] * PREVIEW_SCALE_FACTOR,
                _live_weekday_glass_size[1] * PREVIEW_SCALE_FACTOR)

            # Each translucent panel is independently tied to its own live
            # widget. No union/merge operation is used for neighboring panels.
            preview_glass_specs = {
                'clock': ('clock_glass', _preview_clock_pos, _preview_clock_size),
                'icon': ('icon_glass', _preview_icon_pos, _preview_icon_glass_size),
                'weekday': ('weekday_glass', _preview_weekday_pos, _preview_weekday_glass_size),
            }
            _preview_glass_widgets = getattr(self, '_preview_glass_widgets', {})
            for glass_target, (glass_key, glass_pos, glass_size) in preview_glass_specs.items():
                glass_widget = _preview_glass_widgets.get(glass_target)
                if glass_widget is not None:
                    try:
                        _op = glass_opacity if bool(a.get(glass_key, False)) else 0.0
                        bui.imagewidget(edit=glass_widget, position=glass_pos, size=glass_size,
                            color=glass_color, opacity=_op)
                    except Exception:
                        pass

            # IMPORTANT: do not pass opacity= to textwidget(edit=...). In the
            # target runtime that keyword can abort the whole preview refresh.
            _preview_clock_x = (px['clock'][0] + _preview_clock_offset_x
                                + PREVIEW_CLOCK_X + _clock_layout_dx)
            _preview_clock_y = (px['clock'][1] + _preview_clock_offset_y
                                + PREVIEW_CLOCK_Y + _clock_layout_dy)
            _preview_clock_scale = max(0.25, min(1.20, float(a.get('clock_scale', .60)))) * PREVIEW_SCALE_FACTOR
            bui.textwidget(edit=self._preview_clock, text='', position=(_preview_clock_x,_preview_clock_y),
                           size=(240,24 * PREVIEW_SCALE_FACTOR), scale=_preview_clock_scale, color=(0,0,0,0), shadow=0.0,
                           h_align=str(a.get('clock_align','right')))
            _preview_now = datetime.now()
            _preview_values = {'hours':f'{_preview_now.hour:02d}', 'colon1':':',
                               'minutes':f'{_preview_now.minute:02d}', 'colon2':':',
                               'seconds':f'{_preview_now.second:02d}'}
            # Mirror the actual Party Chat segment geometry exactly, applying
            # the same preview enlargement factor to both positions and widths.
            # Scaling only the font while leaving offsets unscaled makes the
            # preview digits collide or spread differently from the live clock.
            _live_segment_specs = {'hours': (6, 18), 'colon1': (24, 5),
                                   'minutes': (29, 18), 'colon2': (47, 5),
                                   'seconds': (52, 18)}
            _preview_geometry_factor = PREVIEW_SCALE_FACTOR
            for _widget, _part, _key, _old_offset, _old_width in getattr(self, '_preview_clock_segments', []):
                _offset, _width = _live_segment_specs[_part]
                _rgb = tuple(a.get(_key, (1.0,1.0,1.0)))
                bui.textwidget(edit=_widget, text=_preview_values[_part] if clock_visible else '',
                    position=(_preview_clock_x + _offset * _preview_geometry_factor, _preview_clock_y),
                    size=(_width * _preview_geometry_factor, 24 * _preview_geometry_factor),
                    scale=_preview_clock_scale,
                    color=_appearance_rgba(_appearance_brightened(_rgb, float(_appearance_brightness_for(a, 'clock_color_brightness', 0.0))), clock_opacity),
                    shadow=0.0, h_align='center', v_align='center')
            # Draw each clock-shadow segment using the exact same geometry as
            # its foreground segment. This prevents the colon/digits from drifting
            # outside the shadow when the clock X offset is adjusted.
            for _shadow_index, (_widget, _part, _key, _old_offset, _old_width) in enumerate(
                    getattr(self, '_preview_clock_segments', [])):
                _offset, _width = _live_segment_specs[_part]
                _apply_shadow_layers(
                    getattr(self, '_preview_shadow_layers', {}).get('clock', [])[ _shadow_index ],
                    'clock', _preview_values[_part] if clock_visible else '',
                    (_preview_clock_x + _offset * _preview_geometry_factor, _preview_clock_y),
                    (_width * _preview_geometry_factor, 24 * _preview_geometry_factor), _preview_clock_scale,
                    'center', 'center', a, x_offset=PREVIEW_CLOCK_SHADOW_X_OFFSET,
                    shadow_scale=PREVIEW_SCALE_FACTOR)

            is_moon_icon = bool(icon_text) and icon_text == _moon_phase_emoji(now)
            preview_icon_color = a.get(
                'moon_icon_color' if is_moon_icon else 'sun_icon_color',
                a.get('icon_color', (1,1,1)))
            if is_moon_icon:
                try:
                    _phase_idx = _moon_phase_index(now)[0]
                    preview_icon_color, icon_opacity = _individual_icon_style(a, 'moon', f'phase_{int(_phase_idx)}', preview_icon_color, icon_opacity)
                    _moon_item_key = f'phase_{int(_phase_idx)}'
                    icon_item_brightness = _appearance_brightness_level(
                        _appearance_brightness_for(a, f'moon_item_{_moon_item_key}_brightness', 0.0),
                        _color_studio_brightness_for(a, f'color_studio_moon_item_{_moon_item_key}_brightness'))
                except Exception: pass
            else:
                _sun_key = {'🌅':'sunrise','🌇':'sunset','☀️':'day'}.get(icon_text)
                if _sun_key:
                    preview_icon_color, icon_opacity = _individual_icon_style(a, 'sun', _sun_key, preview_icon_color, icon_opacity)
                    icon_item_brightness = _appearance_brightness_level(
                        _appearance_brightness_for(a, f'sun_item_{_sun_key}_brightness', 0.0),
                        _color_studio_brightness_for(a, f'color_studio_sun_item_{_sun_key}_brightness'))
            icon_item_brightness = locals().get('icon_item_brightness', 0.0)
            # _preview_icon_position was mapped from the live icon anchor above.
            _preview_effect_item = (
                f'phase_{int(_moon_phase_index(now)[0])}' if is_moon_icon else
                {'🌅': 'sunrise', '🌇': 'sunset', '☀️': 'day'}.get(icon_text))
            if _preview_effect_item:
                _preview_effect_group = 'moon' if is_moon_icon else 'sun'
                _apply_icon_effect_layers(
                    getattr(self, '_preview_icon_effect_layers', None), icon_text,
                    _preview_icon_position, _preview_icon_size,
                    max(0.25, min(1.20, float(a.get('icon_scale', .55)))) * PREVIEW_SCALE_FACTOR,
                    a, f'{_preview_effect_group}_item_{_preview_effect_item}_fx_')
            bui.textwidget(edit=self._preview_icon, text=icon_text,
                           position=_preview_icon_position,
                           size=_preview_icon_size,
                           scale=max(0.25, min(1.20, float(a.get('icon_scale', .55)))) * PREVIEW_SCALE_FACTOR,
                           color=_appearance_rgba(_appearance_brightened(
                               preview_icon_color,
                               _appearance_brightness_level(
                                   _appearance_brightness_for(a, 'icon_color_brightness', 0.0),
                                   _color_studio_brightness_for(a, 'color_studio_icon_color_brightness'),
                                   _appearance_brightness_for(a, 'moon_color_brightness', 0.0) if is_moon_icon else _appearance_brightness_for(a, 'sun_color_brightness', 0.0),
                                   _color_studio_brightness_for(a, 'color_studio_moon_color_brightness' if is_moon_icon else 'color_studio_sun_color_brightness'),
                                   icon_item_brightness)), icon_opacity),
                           shadow=0.0,
                           h_align='center')
            _apply_shadow_layers(getattr(self, '_preview_shadow_layers', {}).get('icon', []), 'icon',
                icon_text, _preview_icon_position, _preview_icon_size,
                max(0.25, min(1.20, float(a.get('icon_scale', .55)))) * PREVIEW_SCALE_FACTOR,
                'center', 'center', a,
                x_offset=PREVIEW_ICON_SHADOW_X_OFFSET, shadow_scale=PREVIEW_SCALE_FACTOR)

            bui.textwidget(edit=self._preview_weekday, text=weekday_text,
                           position=_preview_weekday_position,
                           size=_preview_weekday_size,
                           scale=_weekday_text_scale * PREVIEW_SCALE_FACTOR,
                           color=_appearance_rgba(_appearance_brightened(a.get('weekday_color',(1,1,1)), _appearance_brightness_for(a, 'weekday_color_brightness', 0.0)), weekday_opacity),
                           shadow=0.0,
                           h_align=_weekday_align_live)
            _apply_shadow_layers(getattr(self, '_preview_shadow_layers', {}).get('weekday', []), 'weekday',
                weekday_text, _preview_weekday_position,
                _preview_weekday_size,
                _weekday_text_scale * PREVIEW_SCALE_FACTOR,
                _weekday_align_live, 'center', a,
                x_offset=PREVIEW_WEEKDAY_SHADOW_X_OFFSET, shadow_scale=PREVIEW_SCALE_FACTOR)

        except Exception:
            pass

    def _preset(self,name):
        presets={
            'default': {'layout_mode':'icon_clock_weekday','clock_x':0,'clock_y':0,'icon_x':0,'icon_y':0,'weekday_x':0,'weekday_y':0,'clock_scale':.60,'icon_scale':.55,'weekday_scale':.43,'clock_align':'right','weekday_align':'left'},
            'compact': {'layout_mode':'icon_clock_weekday','clock_x':0,'clock_y':0,'icon_x':4,'icon_y':0,'weekday_x':4,'weekday_y':0,'clock_scale':.52,'icon_scale':.48,'weekday_scale':.38,'clock_align':'right','weekday_align':'left'},
            'minimal': {'layout_mode':'icon_clock_weekday','clock_x':0,'clock_y':0,'icon_x':0,'icon_y':0,'weekday_x':0,'weekday_y':0,'clock_scale':.60,'icon_scale':.55,'weekday_scale':.43,'clock_align':'right','weekday_align':'left'},
            'full': {'layout_mode':'icon_clock_weekday','clock_x':0,'clock_y':0,'icon_x':0,'icon_y':0,'weekday_x':0,'weekday_y':0,'clock_scale':.72,'icon_scale':.65,'weekday_scale':.50,'clock_align':'right','weekday_align':'left'},
        }
        with _settings_lock:
            current = dict(_settings.get('appearance', {}) or {})
            current.update(presets.get(name,presets['default']))
            _settings['appearance']=current
        self._appearance_saved = False
        self._animate_appearance_title(3)
        # Presets also remain drafts until the Save button is pressed.
        self._sync_controls(); self._update_preview()
        push(f'Appearance preset: {name.title()} (unsaved).',color=(1,.55,.1))

    def _sync_controls(self):
        a=_current_settings().get('appearance',{}) or {}
        mode = str(a.get('layout_mode', 'icon_clock_weekday'))
        for name, button in getattr(self, '_layout_buttons', {}).items():
            try: bui.buttonwidget(edit=button, color=(.20,.42,.34) if name == mode else (.25,.27,.32))
            except Exception: pass
        for key in ('clock_x','clock_y','icon_x','icon_y','weekday_x','weekday_y','main_x','main_y'):
            try:
                effective=self._position_base(key)+int(a.get(key,0))
                bui.textwidget(edit=self._widgets[key],text=f"{'X' if key.endswith('_x') else 'Y'}: {effective}")
            except Exception:pass
        for key in ('clock_scale','icon_scale','weekday_scale','main_scale'):
            try:bui.textwidget(edit=self._widgets[key],text=f"{float(a.get(key,.60)):.2f}x")
            except Exception:pass
        for key in ('clock_align','weekday_align'):
            try:bui.buttonwidget(edit=self._widgets[key],label=str(a.get(key,'right')).title())
            except Exception:pass
        for key in ('clock_color','icon_color','sun_icon_color','moon_icon_color','weekday_color','weather_icon_color','settings_button_color','guide_text_color','separator_color'):
            try:
                color=tuple(a.get(key,(1,1,1)))
                bui.buttonwidget(edit=self._widgets[key], label=_appearance_color_name(color), color=color,
                                 textcolor=(0.05,0.05,0.07) if sum(color)>1.75 else (1,1,1))
            except Exception:pass
        for key, button in getattr(self, '_shadow_buttons', {}).items():
            try:
                label = {'weekday_shadow': 'Weekday', 'clock_shadow': 'Clock / Time',
                         'icon_shadow': 'Emoji', 'main_shadow': 'Main Page (Top)'}.get(key, key)
                enabled = bool(a.get(key, False))
                bui.buttonwidget(edit=button,
                    label=label + (': On' if enabled else ': Off'),
                    color=(.20,.42,.34) if enabled else (.28,.30,.34))
            except Exception:
                pass
        for key, button in getattr(self, '_shadow_color_btns', {}).items():
            try:
                color = tuple(a.get(key + '_color', (0.0, 0.0, 0.0)))
                bui.buttonwidget(edit=button, label='Shadow Color: ' + _appearance_color_name(color), color=color)
            except Exception:
                pass
        for key, attr, label in (('rainbow_start_color', '_rainbow_start_btn', 'Start'),
                                 ('rainbow_middle_color', '_rainbow_middle_btn', 'Middle'),
                                 ('rainbow_end_color', '_rainbow_end_btn', 'End')):
            try:
                color = a.get(key)
                button = getattr(self, attr)
                bui.buttonwidget(edit=button, color=tuple(color) if color is not None else (.28,.29,.32),
                                 label=label if color is not None else 'Empty')
            except Exception: pass
        for key in ('clock_opacity','icon_opacity','weekday_opacity','main_opacity'):
            try:bui.textwidget(edit=self._widgets[key], text=f'{float(a.get(key,1.0))*100:.0f}%')
            except Exception:pass
        for key, widget in getattr(self, '_advanced_brightness_texts', {}).items():
            try: bui.textwidget(edit=widget, text=f'{max(0.0, min(1.0, float(a.get(key, 0.0)))*100):.0f}%')
            except Exception: pass
        for key, button in getattr(self, '_advanced_color_buttons', {}).items():
            try:
                color = tuple(a.get(key, (1,1,1)))
                bui.buttonwidget(edit=button, label=_appearance_color_name(color), color=color,
                                 textcolor=(.05,.05,.07) if sum(color)>1.75 else (1,1,1))
            except Exception: pass
        # All Advanced option swatches mirror the active draft color instantly.
        for key, button in getattr(self, '_widgets', {}).items():
            if key not in ('clock_color', 'icon_color', 'sun_icon_color', 'moon_icon_color',
                           'weekday_color', 'weather_icon_color', 'settings_button_color',
                           'guide_text_color', 'separator_color', 'main_color'):
                continue
            try:
                color = tuple(a.get(key, (1, 1, 1)))
                bui.buttonwidget(edit=button, color=color,
                    label=_appearance_color_name(color),
                    textcolor=(.05, .05, .07) if sum(color) > 1.75 else (1, 1, 1))
            except Exception:
                pass
        try:
            color=tuple(a.get('main_color',(1,1,1)))
            bui.buttonwidget(edit=self._widgets['main_color'], label=_appearance_color_name(color), color=color,
                             textcolor=(0.05,0.05,0.07) if sum(color)>1.75 else (1,1,1))
        except Exception:pass

    def _reset_to_default(self):
        self._animate_appearance_title(3)
        # Reset Appearance controls to their built-in defaults as a draft.
        # The change is persisted only when the user presses Save.
        defaults = {
            'clock_x': 0, 'clock_y': 0, 'icon_x': 0, 'icon_y': 0,
            'weekday_x': 0, 'weekday_y': 0, 'main_x': 0, 'main_y': 0,
            'clock_scale': 0.60, 'icon_scale': 0.55, 'weekday_scale': 0.43, 'main_scale': 0.60,
            'clock_align': 'right', 'weekday_align': 'right',
            'clock_color': (1.0, 1.0, 1.0),
            'clock_hours_color': (1.0, 1.0, 1.0),
            'clock_minutes_color': (1.0, 1.0, 1.0),
            'clock_seconds_color': (1.0, 1.0, 1.0),
            'icon_color': (1.0, 1.0, 1.0),
            'sun_icon_color': (1.0, 1.0, 1.0),
            'moon_icon_color': (1.0, 1.0, 1.0),
            'weekday_color': (1.0, 1.0, 1.0),
            'main_color': (1.0, 1.0, 1.0),
            'weather_icon_color': (1.0, 1.0, 1.0),
            'settings_button_color': (0.05, 0.40, 0.50),
            'guide_text_color': (0.84, 0.86, 0.91),
            'separator_color': (1.0, 1.0, 1.0),
            'clock_opacity': 1.0, 'icon_opacity': 1.0,
            'weekday_opacity': 1.0, 'main_opacity': 1.0,
            'clock_color_brightness': 0.0, 'icon_color_brightness': 0.0,
            'weekday_color_brightness': 0.0, 'main_color_brightness': 0.0,
            'sun_color_brightness': 0.0, 'moon_color_brightness': 0.0,
            'weather_icon_color_brightness': 0.0,
            'settings_button_color_brightness': 0.0,
            'guide_text_color_brightness': 0.0,
            'separator_color_brightness': 0.0,
            'separator_length': 136, 'separator_thickness': 0.35,
            'glass_enabled': False, 'clock_glass': False, 'icon_glass': False,
            'weekday_glass': False, 'main_glass': False, 'glass_opacity': 0.28,
            'glass_color': (0.18, 0.24, 0.34),
            'clock_shadow': False, 'icon_shadow': False,
            'weekday_shadow': False, 'main_shadow': False,
            'clock_shadow_color': (0.0,0.0,0.0), 'icon_shadow_color': (0.0,0.0,0.0),
            'weekday_shadow_color': (0.0,0.0,0.0), 'main_shadow_color': (0.0,0.0,0.0),
            'clock_shadow_opacity': 0.70, 'icon_shadow_opacity': 0.70,
            'weekday_shadow_opacity': 0.70, 'main_shadow_opacity': 0.70,
            'clock_shadow_blur': 2.0, 'icon_shadow_blur': 2.0,
            'weekday_shadow_blur': 2.0, 'main_shadow_blur': 2.0,
            'clock_shadow_distance': 2.0, 'icon_shadow_distance': 2.0,
            'weekday_shadow_distance': 2.0, 'main_shadow_distance': 2.0,
            'rainbow_enabled': False, 'main_button_depth': 0.0,
            'rainbow_start_color': (0.20, 0.65, 1.0),
            'rainbow_middle_color': (0.65, 0.35, 1.0),
            'rainbow_end_color': (1.0, 0.25, 0.55),
            'rainbow_direction': 'top_down',
            'rainbow_speed': 1.0,
        }
        with _settings_lock:
            _settings['appearance'] = dict(defaults)
        # Keep the visible +/- control's local source in sync with Reset.
        self._main_button_depth = 0.0
        self._appearance_saved = False
        self._sync_controls()
        try:
            for glass_key, glass_label in (('clock_glass', 'Clock / Time'), ('icon_glass', 'Emoji'),
                                          ('weekday_glass', 'Weekday'), ('main_glass', 'Main Page (Top)')):
                bui.buttonwidget(edit=self._glass_buttons[glass_key], label=glass_label + ': Off', color=(.28,.30,.34))
            bui.textwidget(edit=self._glass_opacity_text, text='28%')
            bui.buttonwidget(edit=self._glass_color_btn, label='Glass Tint', color=defaults['glass_color'])
        except Exception:
            pass
        try:
            bui.checkboxwidget(edit=self._rainbow_enabled_widget, value=False, text='Gradient Off')
            bui.textwidget(edit=self._main_button_depth_text, text='0%')
            bui.buttonwidget(edit=self._rainbow_start_btn, color=defaults['rainbow_start_color'], label='Start')
            bui.buttonwidget(edit=self._rainbow_middle_btn, color=defaults['rainbow_middle_color'], label='Middle')
            bui.buttonwidget(edit=self._rainbow_end_btn, color=defaults['rainbow_end_color'], label='End')
            bui.buttonwidget(edit=self._rainbow_speed_btn, label='Gradient Speed: 1x')
            bui.buttonwidget(edit=self._rainbow_direction_btn,
                             label='Gradient Direction: Top → Bottom')
        except Exception:
            pass
        _apply_main_settings_gradient()
        self._update_preview()
        push('Appearance reset to defaults (unsaved).', color=(1.0, 1.0, 1.0), log=True)

    def _save(self):
        # This is the only persistent Save for Appearance. Keep the previous
        # baseline untouched unless both persistence steps finish successfully.
        with _settings_lock:
            data = json.loads(json.dumps(_settings, ensure_ascii=False))
        try:
            _save_settings_transactionally(data)
        except Exception as exc:
            self._appearance_saved = False
            push('Appearance save failed. Previous saved settings were restored; draft remains open.',
                 color=(1.0, .28, .28), log=True)
            print(f'ClockChat Appearance save failed: {exc}')
            return
        self._appearance_original = json.loads(json.dumps(data.get('appearance', {}) or {}))
        self._appearance_saved = True
        self._animate_appearance_title(3)
        _refresh_all_party_windows()
        _refresh_all_main_windows()
        self._update_preview()
        push('ClockChat Appearance settings saved.', color=(0.4, 1.0, 0.55), log=True)

    def _back_to_settings(self):
        """Discard this panel's unsaved draft and return to main Settings."""
        global _appearance_window, _settings_window
        if not getattr(self, '_appearance_saved', False):
            with _settings_lock:
                _settings['appearance'] = json.loads(json.dumps(
                    getattr(self, '_appearance_original', {}) or {}))
            _refresh_all_party_windows()
            _refresh_all_main_windows()
        try:
            if self._preview_timer is not None:
                self._preview_timer.cancel()
            if self._appearance_title_timer is not None:
                self._appearance_title_timer.cancel()
        except Exception:
            pass
        _appearance_window = None
        _settings_window = None
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        # Match the working forward-navigation pattern: begin the old panel's
        # exit transition, clear the child-panel reference, and immediately
        # create the main Settings overlay. A delayed callback can be skipped
        # or leave the overlay stack empty on some builds.
        _SettingsWindow()

    def _close(self):
        global _appearance_window,_settings_window
        # Closing without Save discards every Appearance edit made in this session.
        if not getattr(self, '_appearance_saved', False):
            with _settings_lock:
                _settings['appearance'] = json.loads(json.dumps(
                    getattr(self, '_appearance_original', {}) or {}))
            _refresh_all_party_windows()
            _refresh_all_main_windows()
            _apply_main_settings_gradient()
        try:
            if self._preview_timer is not None:self._preview_timer.cancel()
            if self._appearance_title_timer is not None:self._appearance_title_timer.cancel()
        except Exception:pass
        try:bui.containerwidget(edit=self._root,transition='out_scale')
        except Exception:pass
        _appearance_window=None
        try:bui.AppTimer(.08,_open_settings)
        except Exception:_open_settings()


def _apply_main_settings_gradient():
    """Apply the configured static or animated gradient to Settings buttons."""
    window = _settings_window
    if window is None:
        return
    a = _current_settings().get('appearance', {}) or {}
    buttons = getattr(window, '_gradient_buttons', None) or []
    enabled = bool(a.get('rainbow_enabled', False))
    reverse_gradient = a.get('rainbow_direction', 'top_down') == 'bottom_up'
    try:
        speed = max(0.0, min(2.0, float(a.get('rainbow_speed', 1.0))))
    except (TypeError, ValueError):
        speed = 1.0
    button_depth = max(0.0, min(0.5, float(a.get('main_button_depth', 0.0))))
    stops = []
    for key in ('rainbow_start_color', 'rainbow_middle_color', 'rainbow_end_color'):
        value = a.get(key)
        if isinstance(value, (list, tuple)) and len(value) == 3:
            try:
                stops.append(tuple(max(0.0, min(1.0, float(v))) for v in value))
            except (TypeError, ValueError):
                pass
    # At 1x, the animated color band completes one cycle in about 8 seconds.
    phase = (time.monotonic() * speed / 8.0) % 1.0 if speed > 0 else 0.0

    def color_at(t):
        if len(stops) == 1:
            return stops[0]
        # Treat the stop list as a loop while animating, so the motion wraps
        # smoothly from End back to Start without a sudden blank/default color.
        if speed > 0:
            segment = t * len(stops)
            left = int(segment) % len(stops)
            right = (left + 1) % len(stops)
            local_t = segment - int(segment)
        else:
            segment = t * (len(stops) - 1)
            left = min(len(stops) - 2, int(segment))
            right = left + 1
            local_t = max(0.0, min(1.0, segment - left))
        return tuple(stops[left][j] * (1.0-local_t) + stops[right][j] * local_t for j in range(3))

    for i, button in enumerate(buttons):
        if not enabled or not stops:
            base_color = tuple(a.get('settings_button_color', (.05, .40, .50)))
        else:
            t = i / max(1, len(buttons) - 1)
            if reverse_gradient:
                t = 1.0 - t
            if speed > 0 and len(stops) > 1:
                t = (t + phase) % 1.0
                base_color = color_at(t)
            elif len(stops) == 1:
                base_color = stops[0]
            else:
                segment = t * (len(stops) - 1)
                left = min(len(stops) - 2, int(segment))
                local_t = max(0.0, min(1.0, segment - left))
                base_color = tuple(stops[left][j] * (1.0-local_t) + stops[left+1][j] * local_t for j in range(3))
        color = tuple(max(0.0, min(1.0, channel)) for channel in base_color)
        try:
            bui.buttonwidget(edit=button, color=color, scale=1.0 + (button_depth * 0.30))
        except Exception:
            pass


class _CCFullscreenPanelProxy:
    """Fullscreen adapter for nested modal panels built inside other windows."""
    def __init__(self, owner, root, width, height, scroll=None):
        self._owner = owner
        self._root = root
        self._w = float(width)
        self._h = float(height)
        self._scroll = scroll
        self._fullscreen_btn = None
        self._fullscreen = _cc_fullscreen_enabled()
        # Small help/info popups remain readable and compact in fullscreen mode.
        self._fullscreen_max_scale = None


_cc_fullscreen_panels = weakref.WeakSet()


def _cc_register_fullscreen_panel(window):
    try:
        _cc_fullscreen_panels.add(window)
    except Exception:
        pass
    # A pending update must be shown on whichever ClockChat settings page
    # was just opened, not only after returning to the main settings menu.
    # Queue the check on the UI thread; an unreferenced AppTimer can be
    # discarded before it fires on some builds.
    try:
        bui.pushcall(_clockchat_show_pending_update)
    except Exception as exc:
        print('ClockChat updater: could not queue pending-update check:', exc)
        try:
            _clockchat_show_pending_update()
        except Exception as inner_exc:
            print('ClockChat updater: pending-update check failed:', inner_exc)


def _cc_fullscreen_scale(width, height):
    """Return a uniform screen-fit scale for a complete ClockChat panel."""
    try:
        screen_w, screen_h = bui.get_virtual_screen_size()
        return max(0.50, min(float(screen_w) / float(width), float(screen_h) / float(height)))
    except Exception:
        return 1.0


def _cc_apply_fullscreen_state(window, enabled):
    """Apply scale and centered position together to avoid a drifting panel."""
    try:
        scale = _cc_fullscreen_scale(window._w, window._h) if enabled else 1.0
        max_scale = getattr(window, '_fullscreen_max_scale', None)
        if enabled and max_scale is not None:
            scale = min(scale, float(max_scale))
        try:
            screen_w, screen_h = bui.get_virtual_screen_size()
            pos = ((float(screen_w) - float(window._w) * scale) / 2.0,
                   (float(screen_h) - float(window._h) * scale) / 2.0)
        except Exception:
            pos = _screen_center(window._w, window._h)
        bui.containerwidget(edit=window._root, scale=scale, position=pos)
    except Exception as exc:
        print(f'ClockChat fullscreen layout error: {exc}')


def _cc_fullscreen_enabled():
    return bool(_current_settings().get('fullscreen_mode', False))


def _cc_add_fullscreen_button(window, position=None):
    if getattr(window, '_fullscreen_btn', None) is not None:
        return
    window._fullscreen = _cc_fullscreen_enabled()
    _cc_apply_fullscreen_state(window, window._fullscreen)
    if position is None:
        position = (12, window._h - 49)
    window._fullscreen_btn = bw(
        parent=window._root,
        position=position,
        size=(38, 34),
        button_type='square',
        label='▣' if window._fullscreen else '⛶',
        text_scale=0.82,
        color=(0.30, 0.42, 0.30) if window._fullscreen else (0.16, 0.38, 0.48),
        textcolor=(1, 1, 1),
        autoselect=True,
        on_activate_call=bui.WeakCall(_cc_toggle_panel_fullscreen, window),
    )
    _cc_register_fullscreen_panel(window)


def _cc_install_fullscreen_toggle(window):
    """Register every settings window for shared scaling, but expose controls
    only in the main Settings menu and the Appearance panel."""
    cls = window.__class__.__name__
    window._fullscreen = _cc_fullscreen_enabled()
    # Keep compact dialogs readable while still allowing a visible increase.
    # Color swatches/RGB controls become unwieldy if the picker is screen-fit
    # without a cap; info dialogs get a smaller, deliberate enlargement.
    if cls == '_AppearanceColorWindow':
        window._fullscreen_max_scale = 1.10
    else:
        window._fullscreen_max_scale = None
    _cc_register_fullscreen_panel(window)
    _cc_apply_fullscreen_state(window, window._fullscreen)
    if cls != '_AppearanceWindow':
        return
    if getattr(window, '_fullscreen_btn', None) is not None:
        return
    _cc_add_fullscreen_button(window, (72, window._h - 49))


def _cc_install_fullscreen_toggle_for_root(owner, root, width, height, name, scroll=None, position=None):
    """Register nested/detail modal roots for shared scaling; never add a button."""
    proxy_attr = '_cc_fullscreen_proxy_' + str(name)
    old_proxy = getattr(owner, proxy_attr, None)
    if old_proxy is not None:
        try:
            if old_proxy._root is root:
                return old_proxy
        except Exception:
            pass
    proxy = _CCFullscreenPanelProxy(owner, root, width, height, scroll)
    proxy._fullscreen_proxy_name = str(name)
    # Compact Info and Shadow dialogs must not balloon beyond the main
    # Appearance panel's fullscreen scale. Their smaller base dimensions
    # would otherwise produce a much larger multiplier than Appearance.
    if str(name) in ('info_popup', 'shadow_settings'):
        proxy._fullscreen_max_scale = _cc_fullscreen_scale(620.0, 560.0)
    elif str(name) == 'advanced_rgb':
        proxy._fullscreen_max_scale = 1.10
    else:
        proxy._fullscreen_max_scale = None
    setattr(owner, proxy_attr, proxy)
    _cc_register_fullscreen_panel(proxy)
    _cc_apply_fullscreen_state(proxy, proxy._fullscreen)
    return proxy


def _cc_toggle_panel_fullscreen(window):
    enabled = not _cc_fullscreen_enabled()
    with _settings_lock:
        _settings['fullscreen_mode'] = enabled
    _save_settings()

    # Update every currently-open ClockChat panel, including parent panels
    # behind nested dialogs, so all windows always share one global state.
    panels = list(_cc_fullscreen_panels)
    if window not in panels:
        panels.append(window)
    for panel in panels:
        root = getattr(panel, '_root', None)
        try:
            if root is None or not root.exists():
                _cc_fullscreen_panels.discard(panel)
                continue
        except Exception:
            pass
        scroll_widget = getattr(panel, '_scroll', None)
        saved_scroll = None
        if scroll_widget is not None:
            try:
                value = bui.scrollwidget(query=scroll_widget, scroll_position=True)
                if isinstance(value, (tuple, list)) and len(value) >= 2:
                    saved_scroll = (float(value[0]), float(value[1]))
            except Exception:
                pass
        panel._fullscreen = enabled
        _cc_apply_fullscreen_state(panel, enabled)
        if scroll_widget is not None and saved_scroll is not None:
            try:
                bui.scrollwidget(edit=scroll_widget, scroll_position=saved_scroll)
            except Exception:
                pass
        try:
            btn = getattr(panel, '_fullscreen_btn', None)
            if btn is not None:
                bui.buttonwidget(edit=btn,
                    label='▣' if enabled else '⛶',
                    color=(0.30, 0.42, 0.30) if enabled else (0.16, 0.38, 0.48))
        except Exception as exc:
            print(f'ClockChat fullscreen toggle error: {exc}')


class _SettingsWindow:
    def __init__(self, fullscreen=None, scroll_position=None):
        global _settings_window
        _settings_window = self
        self._w = 630.0
        self._h = 560.0
        self._fullscreen = _cc_fullscreen_enabled() if fullscreen is None else bool(fullscreen)
        x, y = _screen_center(self._w, self._h)
        root_scale = 1.0
        if self._fullscreen:
            try:
                screen_w, screen_h = bui.get_virtual_screen_size()
                # Uniformly scale the complete panel (including every child
                # widget, label, button and the scroll area) to fit the screen.
                # Keep the original layout proportions to avoid overlapping or
                # clipping the small controls on unusual aspect ratios.
                root_scale = min(
                    float(screen_w) / self._w,
                    float(screen_h) / self._h,
                )
                root_scale = max(0.50, root_scale)
            except Exception:
                root_scale = 1.0
        parent = _overlay_parent()
        if self._fullscreen:
            try:
                screen_w, screen_h = bui.get_virtual_screen_size()
                x = (float(screen_w) - self._w * root_scale) / 2.0
                y = (float(screen_h) - self._h * root_scale) / 2.0
            except Exception:
                pass
        self._root = bui.containerwidget(
            parent=parent,
            position=(x, y),
            size=(self._w, self._h),
            transition='in_scale',
            scale=root_scale,
            color=(0.17, 0.16, 0.20),
            claim_outside_clicks=False,
        )

        bui.textwidget(
            parent=self._root,
            position=(20, self._h - 48),
            size=(self._w - 82, 30),
            text='ClockChat Settings',
            h_align='center',
            v_align='center',
            scale=1.15,
            color=(1, 1, 1),
        )
        # Main Settings has no Lab section; keep its own close/back control.
        self._back_btn = bw(parent=self._root, position=(12, self._h - 49), size=(42, 34),
                            button_type='square', label='‹‹‹', text_scale=0.78,
                            color=(0.25, 0.28, 0.36), textcolor=(1, 1, 1),
                            autoselect=True, on_activate_call=bui.WeakCall(self._close))
        # Fullscreen toggle sits immediately beside the existing back button.
        # Rebuild the same settings window so Ballistica applies its scale to
        # the entire widget tree, not merely to the background container.
        self._fullscreen_btn = bw(
            parent=self._root,
            position=(60, self._h - 49),
            size=(42, 34),
            button_type='square',
            label='⛶' if not self._fullscreen else '▣',
            text_scale=0.88,
            color=(0.16, 0.38, 0.48) if not self._fullscreen else (0.30, 0.42, 0.30),
            textcolor=(1, 1, 1),
            autoselect=True,
            on_activate_call=bui.WeakCall(self._toggle_fullscreen),
        )

        self._close_btn = bw(
            parent=self._root,
            position=(self._w - 52, self._h - 49),
            size=(34, 34),
            button_type='square',
            label='✕',
            text_scale=0.9,
            color=(0.55, 0.12, 0.12),
            textcolor=(1, 1, 1),
            autoselect=True,
            on_activate_call=bui.WeakCall(self._close),
        )

        settings = _current_settings()

        # Scrollable settings content; title and close button stay fixed.
        self._scroll = bui.scrollwidget(
            parent=self._root,
            position=(20, 55),
            size=(self._w - 40, 420),
            highlight=False,
            capture_arrows=True,
            claims_left_right=True,
            claims_up_down=True,
        )
        self._settings_content = bui.containerwidget(
            parent=self._scroll,
            size=(self._w - 40, 1100),
            background=False,
        )
        # Start at the first (top) page of the settings list.  The content
        # is taller than the viewport, so without an explicit initial scroll
        # position the game can reopen the list near the bottom.
        try:
            initial_scroll = (0, 390) if scroll_position is None else scroll_position
            bui.scrollwidget(edit=self._scroll, scroll_position=initial_scroll)
        except Exception:
            pass
        settings_parent = self._settings_content

        # Main sections: content, upper divider and lower divider are
        # three fully independent Y controls for each section.
        _MAIN_SETTINGS_SEPARATOR_Y = {
            'clock_time': 612,
            'weekday_format': 443,
            'date_format': 365,
            'sun_icons': 288,
            'weather_top': 215,
            'weather_bottom': 140,
            'moon_icons': 85,
            'smart_display_content': 10,
            'smart_display_top': 20,
            'network_status_content': -45,
            'network_status_top': -42,
            'appearance_content': -126,
            'appearance_top': -110,
        }
        _WEATHER_SECTION_BASE_Y = 205

        # Each section's content has its own parent container, positioned
        # only by its *_content variable. The two divider widgets are siblings
        # under settings_parent and therefore cannot move with the content.
        _main_section_parents = {
            section: bui.containerwidget(
                parent=settings_parent,
                position=(0, _settings_content_pos(
                    0, _MAIN_SETTINGS_SEPARATOR_Y[section + '_content'])[1]),
                size=(self._w - 40, 150),
                background=False,
            )
            for section in ('smart_display', 'network_status', 'appearance')
        }

        def _anchored_section_pos(section, x, relative_y):
            return (x, relative_y)

        def _section_pos(section, x, relative_y):
            if section == 'weather':
                anchor_y = _MAIN_SETTINGS_SEPARATOR_Y['weather_top']
            else:
                anchor_y = _MAIN_SETTINGS_SEPARATOR_Y[section]
            return _settings_content_pos(x, anchor_y + relative_y)

        def _section_separator(section, relative_y=0):
            if section == 'weather':
                anchor_y = _MAIN_SETTINGS_SEPARATOR_Y['weather_top']
            else:
                anchor_y = _MAIN_SETTINGS_SEPARATOR_Y[section]
            return _settings_separator(settings_parent, anchor_y + relative_y)

        # Weather Location button.
        bui.textwidget(
            parent=settings_parent,
            position=_settings_content_pos(18, 795),
            size=(185, 26),
            text='Weather Location',
            scale=0.86,
            color=(1, 1, 1),
            h_align='left',
            v_align='center',
        )
        self._location_btn = bw(
            parent=settings_parent,
            position=_settings_content_pos(195, 791),
            size=(325, 36),
            button_type='square',
            label=(
                _city_search_alias(settings.get('city_name') or 'رشت')
                or settings.get('city_display_name')
                or _english_city_fallback(settings.get('city_name') or 'رشت')
                or 'Select city'
            ),
            text_scale=0.82,
            color=(0.05, 0.40, 0.50),
            textcolor=(1, 1, 1),
            autoselect=True,
            on_activate_call=bui.WeakCall(self._open_city_picker),
        )

        # Refresh controls.
        bui.textwidget(
            parent=settings_parent,
            position=_settings_content_pos(18, 737),
            size=(185, 26),
            text='Refresh',
            scale=0.86,
            color=(1, 1, 1),
            h_align='left',
            v_align='center',
        )
        self._refresh_seconds_value = max(
            WEATHER_REFRESH_MIN_SECONDS,
            min(WEATHER_REFRESH_MAX_SECONDS,
                round(int(settings['refresh_seconds']) / WEATHER_REFRESH_STEP_SECONDS)
                * WEATHER_REFRESH_STEP_SECONDS),
        )
        self._refresh_value = bui.textwidget(
            parent=settings_parent,
            position=_settings_content_pos(195, 737),
            size=(325, 26),
            text=f"{self._refresh_seconds_value} seconds",
            scale=0.83,
            color=(0.85, 0.85, 0.9),
            h_align='center',
            v_align='center',
        )
        self._refresh_slider = bui.sliderwidget(
            parent=settings_parent,
            position=_settings_content_pos(195, 696),
            size=(325, 24),
            value=self._refresh_seconds_value,
            min_value=WEATHER_REFRESH_MIN_SECONDS,
            max_value=WEATHER_REFRESH_MAX_SECONDS,
            increment=WEATHER_REFRESH_STEP_SECONDS,
            autoselect=True,
            on_drag_call=bui.WeakCall(self._set_refresh_from_slider),
        )

        # Clock / Time panel.
        bui.textwidget(
            parent=settings_parent, position=_settings_content_pos(18, 642), size=(165, 26), text='Clock / Time',
            scale=0.86, color=(1,1,1), h_align='left', v_align='center',
        )
        self._clock_settings_btn = bw(
            parent=settings_parent, position=_settings_content_pos(180, 637), size=(125, 36), button_type='square',
            label='Edit', text_scale=0.80, color=(0.05,0.40,0.50), textcolor=(1,1,1),
            autoselect=True, on_activate_call=bui.WeakCall(self._open_clock_settings),
        )
        bui.textwidget(
            parent=settings_parent, position=_settings_content_pos(315, 642), size=(290, 26),
            text='Clock and time display settings', scale=0.68, color=(0.85,0.85,0.9),
            h_align='center', v_align='center',
        )

        # Unimplemented optional fields: they are visible, but activating them
        # immediately shows the requested English notice and keeps them off.
        self._humidity = self._make_unavailable_checkbox('Humidity', 560)
        self._wind = self._make_unavailable_checkbox('Wind', 515)
        self._forecast = self._make_unavailable_checkbox('Forecast', 470)

        # Weekday format control.
        bui.textwidget(
            parent=settings_parent,
            position=_settings_content_pos(18, 393),
            size=(165, 26),
            text='Weekday Format',
            scale=0.86,
            color=(1, 1, 1),
            h_align='left',
            v_align='center',
        )
        self._weekday_format_btn = bw(
            parent=settings_parent,
            position=_settings_content_pos(180, 388),
            size=(125, 36),
            button_type='square',
            label='Full' if settings.get('weekday_format', 'full') == 'full' else 'Short',
            text_scale=0.80,
            color=(0.05, 0.40, 0.50),
            textcolor=(1, 1, 1),
            autoselect=True,
            on_activate_call=bui.WeakCall(self._toggle_weekday_format),
        )
        bui.textwidget(
            parent=settings_parent,
            position=_settings_content_pos(315, 393),
            size=(290, 26),
            text='Full: Monday   •   Short: Mon',
            scale=0.70,
            color=(0.85, 0.85, 0.9),
            h_align='center',
            v_align='center',
        )

        # Date format control (below the three existing optional settings).
        bui.textwidget(
            parent=settings_parent,
            position=_settings_content_pos(18, 317),
            size=(165, 26),
            text='Date Format',
            scale=0.86,
            color=(1, 1, 1),
            h_align='left',
            v_align='center',
        )
        self._date_mode_btn = bw(
            parent=settings_parent,
            position=_settings_content_pos(180, 312),
            size=(125, 36),
            button_type='square',
            label=_date_mode_label(settings.get('date_mode', 'jalali')),
            text_scale=0.80,
            color=(0.05, 0.40, 0.50),
            textcolor=(1, 1, 1),
            autoselect=True,
            on_activate_call=bui.WeakCall(self._open_date_picker),
        )
        self._date_value_widget = bui.textwidget(
            parent=settings_parent,
            position=_settings_content_pos(315, 317),
            size=(290, 26),
            text=_date_text(datetime.now(), settings.get('date_mode', 'jalali')),
            scale=0.75,
            color=(0.85, 0.85, 0.9),
            h_align='center',
            v_align='center',
        )

        bui.textwidget(
            parent=settings_parent,
            position=_section_pos('weather', 18, -40),
            size=(165, 26),
            text='Weather Icons',
            scale=0.86,
            color=(1, 1, 1),
            h_align='left',
            v_align='center',
        )
        self._weather_icons_btn = bw(
            parent=settings_parent,
            position=_section_pos('weather', 180, -45),
            size=(125, 36),
            button_type='square',
            label='Edit',
            text_scale=0.80,
            color=(0.05, 0.40, 0.50),
            textcolor=(1, 1, 1),
            autoselect=True,
            on_activate_call=bui.WeakCall(self._open_weather_icon_picker),
        )
        bui.textwidget(
            parent=settings_parent,
            position=_section_pos('weather', 315, -40),
            size=(290, 26),
            text='Customize weather emojis',
            scale=0.68,
            color=(0.85, 0.85, 0.9),
            h_align='center',
            v_align='center',
        )

        bui.textwidget(
            parent=settings_parent,
            position=_settings_content_pos(18, 241),
            size=(165, 26),
            text='Sun Icons',
            scale=0.86,
            color=(1, 1, 1),
            h_align='left',
            v_align='center',
        )
        self._sun_icons_btn = bw(
            parent=settings_parent,
            position=_settings_content_pos(180, 236),
            size=(125, 36),
            button_type='square',
            label='Edit',
            text_scale=0.80,
            color=(0.05, 0.40, 0.50),
            textcolor=(1, 1, 1),
            autoselect=True,
            on_activate_call=bui.WeakCall(self._open_sun_icon_picker),
        )
        bui.textwidget(
            parent=settings_parent,
            position=_settings_content_pos(315, 241),
            size=(290, 26),
            text=f"🌅 {_current_settings().get('sunrise_icon_time', '06:00')}   ☀️ {_current_settings().get('sun_day_icon_time', '09:00')}   🌇 {_current_settings().get('sunset_icon_time', '18:00')}",
            scale=0.68,
            color=(0.85, 0.85, 0.9),
            h_align='center',
            v_align='center',
        )

        bui.textwidget(parent=settings_parent, position=_section_pos('moon_icons', 18, 20), size=(165, 26), text='Moon Icons', scale=0.86, color=(1,1,1), h_align='left', v_align='center')
        self._moon_btn = bw(parent=settings_parent, position=_section_pos('moon_icons', 180, 15), size=(125,36), button_type='square', label='Edit', text_scale=.80, color=(.05,.40,.50), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._open_moon_settings))
        bui.textwidget(parent=settings_parent, position=_section_pos('moon_icons', 315, 20), size=(290,26), text=_moon_info_text(), scale=.68, color=(0.85, 0.85, 0.9), h_align='center', v_align='center')

        bui.textwidget(parent=_main_section_parents['smart_display'], position=_anchored_section_pos('smart_display', 18, 32), size=(145, 26), text='Smart Display', scale=0.82, color=(1,1,1), h_align='left', v_align='center')

        # Each lower section's divider is attached to that section's layout:
        # moving the anchor also moves its title, button and secondary title.
        self._main_settings_separators = {
            'clock_time': _settings_separator(settings_parent, _MAIN_SETTINGS_SEPARATOR_Y['clock_time']),
            'weekday_format': _settings_separator(settings_parent, _MAIN_SETTINGS_SEPARATOR_Y['weekday_format']),
            'date_format': _settings_separator(settings_parent, _MAIN_SETTINGS_SEPARATOR_Y['date_format']),
            'sun_icons': _settings_separator(settings_parent, _MAIN_SETTINGS_SEPARATOR_Y['sun_icons']),
            'weather_top': _section_separator('weather', 0),
            'weather_bottom': _section_separator(
                'weather', _MAIN_SETTINGS_SEPARATOR_Y['weather_bottom'] - _WEATHER_SECTION_BASE_Y),
            'moon_icons': _section_separator('moon_icons', 0),
            'smart_display_top': _settings_separator(
                settings_parent, _MAIN_SETTINGS_SEPARATOR_Y['smart_display_top']),
            'network_status_top': _settings_separator(
                settings_parent, _MAIN_SETTINGS_SEPARATOR_Y['network_status_top']),
            'appearance_top': _settings_separator(
                settings_parent, _MAIN_SETTINGS_SEPARATOR_Y['appearance_top']),
        }
        self._smart_btn = bw(parent=_main_section_parents['smart_display'], position=_anchored_section_pos('smart_display', 180, 27), size=(125,36), button_type='square', label='Edit', text_scale=.80, color=(.05,.40,.50), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._open_smart_display))
        bui.textwidget(parent=_main_section_parents['smart_display'], position=_anchored_section_pos('smart_display', 315, 32), size=(285,26), text='Temperature rules & emojis', scale=.66, color=(0.85, 0.85, 0.9), h_align='left', v_align='center')

        bui.textwidget(parent=_main_section_parents['network_status'], position=_anchored_section_pos('network_status', 18, 23), size=(145, 26), text='Network Status', scale=0.82, color=(1,1,1), h_align='left', v_align='center')
        self._network_status_btn = bw(parent=_main_section_parents['network_status'], position=_anchored_section_pos('network_status', 180, 18), size=(125,36), button_type='square', label='Edit', text_scale=.80, color=(.05,.40,.50), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._open_network_status))
        bui.textwidget(parent=_main_section_parents['network_status'], position=_anchored_section_pos('network_status', 315, 23), size=(285,26), text='Connection indicator options', scale=.66, color=(0.85, 0.85, 0.9), h_align='left', v_align='center')

        # Appearance is its own anchored section: move its title, Customize
        # button, and divider together by changing _MAIN_SETTINGS_SEPARATOR_Y.
        self._appearance_title_widget = bui.textwidget(
            parent=_main_section_parents['appearance'],
            position=_anchored_section_pos('appearance', 18, 40),
            size=(165, 26), text='Appearance', scale=0.86,
            color=(1, 1, 1), h_align='left', v_align='center')
        self._appearance_btn = bw(parent=_main_section_parents['appearance'], position=_anchored_section_pos('appearance', 195, 35), size=(325,36), button_type='square', label='Customize', text_scale=0.80, color=(0.05,0.40,0.50), textcolor=(1,1,1), autoselect=True, on_activate_call=bui.WeakCall(self._open_appearance))

        # Gradient applies to the actual main-page controls in visual top-to-bottom order.
        # Gradient order must match the actual vertical order on the main page (top to bottom).
        self._gradient_buttons = [self._location_btn,
                                  self._clock_settings_btn, self._weekday_format_btn, self._date_mode_btn,
                                  self._sun_icons_btn, self._weather_icons_btn, self._moon_btn,
                                  self._smart_btn, self._network_status_btn, self._appearance_btn]
        _apply_main_settings_gradient()
        # Animate only while this main Settings window is active; callback
        # self-cancels after navigating away/closing to avoid a repeating timer leak.
        self._gradient_animation_timer = bui.AppTimer(0.10, bui.WeakCall(self._animate_gradient_tick), repeat=True)
        # Fixed bottom note: stays attached to the main panel and is not scrollable.
        bui.textwidget(
            parent=self._root,
            position=(28, 15),
            size=(self._w - 36, 18),
            text='Minimum refresh: 20 seconds • Step: 5 seconds',
            scale=0.64,
            color=(0.70, 0.70, 0.75),
            h_align='center',
            v_align='center',
        )

        bui.containerwidget(edit=self._root, cancel_button=self._close_btn)
        _cc_register_fullscreen_panel(self)
        # If the update check finished while a child panel was open, show its
        # result only after the main ClockChat settings panel is back on screen.
        try:
            bui.AppTimer(0.10, _clockchat_show_pending_update)
        except Exception:
            pass

    def _toggle_fullscreen(self):
        """Switch between the normal panel and a screen-fitted panel."""
        global _settings_window
        next_fullscreen = not self._fullscreen
        with _settings_lock:
            _settings['fullscreen_mode'] = next_fullscreen
        _save_settings()
        # Keep the user's exact scroll location across the rebuild; resetting
        # to the default offset made the panel jump when toggling fullscreen.
        saved_scroll = (0, 390)
        try:
            value = bui.scrollwidget(query=self._scroll, scroll_position=True)
            if value is not None:
                saved_scroll = value
        except Exception:
            pass
        try:
            timer = getattr(self, '_gradient_animation_timer', None)
            if timer is not None:
                timer.cancel()
        except Exception:
            pass
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        _settings_window = None
        _SettingsWindow(fullscreen=next_fullscreen, scroll_position=saved_scroll)

    def _animate_gradient_tick(self):
        if _settings_window is not self:
            try:
                timer = getattr(self, '_gradient_animation_timer', None)
                if timer is not None:
                    timer.cancel()
                self._gradient_animation_timer = None
            except Exception:
                pass
            return
        a = _current_settings().get('appearance', {}) or {}
        if bool(a.get('rainbow_enabled', False)) and float(a.get('rainbow_speed', 1.0) or 0.0) > 0:
            _apply_main_settings_gradient()

    def _make_unavailable_checkbox(self, label, y):
        return bui.checkboxwidget(
            parent=self._settings_content,
            position=_settings_content_pos(28, y),
            size=(500, 38),
            text=label,
            value=False,
            autoselect=True,
            on_value_change_call=bui.WeakCall(self._feature_unavailable),
        )

    def _feature_unavailable(self, value):
        # Always keep it off; these options are placeholders until the
        # corresponding data/UI is implemented.
        if value:
            push('This feature is not active yet.', color=(1, 0.8, 0.3))
            try:
                bui.checkboxwidget(edit=self._humidity, value=False)
                bui.checkboxwidget(edit=self._wind, value=False)
                bui.checkboxwidget(edit=self._forecast, value=False)
            except Exception:
                pass

    def _toggle_clock_format(self):
        with _settings_lock:
            current = _settings.get('clock_format', '24h')
            new_value = '12h' if current == '24h' else '24h'
            _settings['clock_format'] = new_value
        _save_settings()
        push(f'Clock format {new_value} saved.', color=(1.0, 0.55, 0.1))
        _update_settings_format_controls()
    def _toggle_weekday_format(self):
        with _settings_lock:
            current = _settings.get('weekday_format', 'full')
            new_value = 'short' if current == 'full' else 'full'
            _settings['weekday_format'] = new_value
        _save_settings()
        label = 'Full' if new_value == 'full' else 'Short'
        push(f'Weekday format {label} saved.', color=(1.0, 0.55, 0.1))
        _update_settings_format_controls()
        try:
            _appearance_editor = globals().get('_appearance_window')
            if _appearance_editor is not None and _appearance_editor.exists():
                _appearance_editor._update_preview()
        except Exception:
            pass

    def _set_refresh_from_slider(self, value):
        # Snap the native slider value to the exact 5-second interval.
        new_value = int(round(float(value) / WEATHER_REFRESH_STEP_SECONDS)
                         * WEATHER_REFRESH_STEP_SECONDS)
        new_value = max(WEATHER_REFRESH_MIN_SECONDS,
                        min(WEATHER_REFRESH_MAX_SECONDS, new_value))
        with _settings_lock:
            if int(_settings['refresh_seconds']) == new_value:
                return
            _settings['refresh_seconds'] = new_value
        _save_settings()
        try:
            bui.textwidget(edit=self._refresh_value, text=f'{new_value} seconds')
        except Exception:
            pass
        # Update the next refresh deadline without launching a network request
        # for every intermediate slider movement.
        _set_weather_timer_due(new_value)

    def _open_clock_settings(self):
        global _clock_settings_window, _settings_window
        if _clock_settings_window is not None:
            return
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _settings_window = None
        _ClockSettingsWindow()

    def _open_moon_settings(self):
        global _moon_settings_window, _settings_window
        if _moon_settings_window is not None: return
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _settings_window=None; _MoonSettingsWindow()

    def _open_smart_display(self):
        global _smart_display_window, _settings_window
        if _smart_display_window is not None: return
        try: bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception: pass
        _settings_window=None; _SmartDisplayWindow()

    def _open_network_status(self):
        global _network_status_window, _settings_window
        if _network_status_window is not None:
            return
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        _settings_window = None
        _NetworkStatusWindow()

    def _open_appearance(self):
        global _appearance_window, _settings_window
        if _appearance_window is not None:
            return
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        _settings_window = None
        _AppearanceWindow()

    def _open_weather_icon_picker(self):
        global _weather_icon_picker_window, _settings_window
        if _weather_icon_picker_window is not None:
            return
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        _settings_window = None
        _WeatherIconPickerWindow()

    def _open_sun_icon_picker(self):
        global _sun_icon_picker_window, _settings_window
        if _sun_icon_picker_window is not None:
            return
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        _settings_window = None
        _SunIconTimePicker()

    def _open_date_picker(self):
        global _date_picker_window, _settings_window
        if _date_picker_window is not None:
            return
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        _settings_window = None
        _DatePickerWindow()

    def _open_city_picker(self):
        global _city_picker_window, _settings_window
        if _city_picker_window is not None:
            return
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        _settings_window = None
        _CityPickerWindow()

    def _close(self):
        global _settings_window
        try:
            timer = getattr(self, '_gradient_animation_timer', None)
            if timer is not None:
                timer.cancel()
        except Exception:
            pass
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass
        _settings_window = None


def _open_settings():
    global _settings_window
    if _settings_window is not None:
        return
    # The startup check is normally already running; this call is a safe
    # fallback for cases where the settings panel opens before app startup
    # has triggered it. The scheduler prevents duplicate checks per session.
    _clockchat_schedule_update_check()
    _SettingsWindow()


# ---------------------------------------------------------------------------
# PartyWindow: Clock + settings access remain in chat.
# ---------------------------------------------------------------------------

if getattr(party.PartyWindow, '_clockchat_mod_new_patched', False):
    party.PartyWindow.__init__ = getattr(
        party.PartyWindow,
        '_clockchat_mod_new_original_init',
        party.PartyWindow.__init__,
    )

if getattr(mainmenu.MainMenuWindow, '_clockchat_mod_new_patched', False):
    mainmenu.MainMenuWindow.__init__ = getattr(
        mainmenu.MainMenuWindow,
        '_clockchat_mod_new_original_init',
        mainmenu.MainMenuWindow.__init__,
    )

_orig_party_init = party.PartyWindow.__init__


def _refresh_all_party_windows():
    # Existing PartyWindow instances pick up appearance changes on their next
    # one-second update; this helper also forces an immediate visual refresh.
    try:
        live = getattr(party.PartyWindow, '_clockchat_live_windows', None)
        if live is None:
            return
        for obj in list(live):
            try:
                root = getattr(obj, '_root_widget', None)
                if root is None or not root.exists():
                    live.discard(obj)
                    continue
                _update_party_clock(weakref.ref(obj))
            except Exception:
                pass
    except Exception:
        pass


def _update_party_clock(window_ref):
    window = window_ref()
    if window is None:
        return
    try:
        root = getattr(window, "_root_widget", None)
        if root is None or not root.exists():
            return
        now = datetime.now()
        settings = _current_settings()
        clock_enabled = bool(settings.get('clock_enabled', True))
        a = settings.get('appearance', {}) or {}
        base_y = window._height - Y_FROM_TOP

        # IMPORTANT: bauiv1.textwidget does not expose an opacity argument.
        # Keep opacity out of the edit call so one unsupported keyword cannot
        # abort the whole one-second clock refresh.
        # Use the same default anchors and saved offsets as Appearance.
        # Shared layout-mode deltas are applied once immediately below.
        clock_x = X_FROM_LEFT - 68 + int(a.get('clock_x', 0))
        clock_y = base_y + 6 + int(a.get('clock_y', 0))
        icon_x = X_FROM_LEFT - 88 + int(a.get('icon_x', 0))
        icon_y = base_y + 5 + int(a.get('icon_y', 0))
        weekday_x = X_FROM_LEFT - 68 + int(a.get('weekday_x', 0))
        weekday_y = base_y - 17 + int(a.get('weekday_y', 0))

        # Match the exact same arrangement deltas used by the Appearance preview.
        _layout_delta = _appearance_layout_deltas(a)
        clock_x += _layout_delta['clock'][0]
        clock_y += _layout_delta['clock'][1]
        icon_x += _layout_delta['icon'][0]
        icon_y += _layout_delta['icon'][1]
        weekday_x += _layout_delta['weekday'][0]
        weekday_y += _layout_delta['weekday'][1]

        # Adaptive glass panels: derive each rectangle from the live text,
        # while clock and emoji retain their own original width calculations.
        # its current scale/alignment, and its current layout position. This
        # keeps glass attached when format, weekday length, icon, or offsets
        # change instead of relying on the old fixed rectangles.
        glass_widgets = getattr(window, '_clockchat_glass_widgets', {})

        def _glass_text_width(value, scale):
            try:
                return max(0.0, float(bui.get_string_width(
                    str(value), suppress_warning=True)) * float(scale))
            except Exception:
                return 0.0

        # Keep the original adaptive glass geometry from the independent-glass
        # version. Layout/offset changes move each glass with its own element;
        # they do not change its shape or dimensions.
        _clock_scale_live = float(a.get('clock_scale', .60))
        _clock_text_live = _clock_time_text(now)
        _clock_text_width = _glass_text_width(_clock_text_live, _clock_scale_live)
        _clock_glass_width = max(34.0, min(150.0, _clock_text_width + 12.0))
        _clock_glass_height = max(18.0, min(42.0, 24.0 * (_clock_scale_live / .60) + 8.0))
        _clock_glass_right = clock_x + 79.0
        _clock_glass_pos = (
            _clock_glass_right - _clock_glass_width,
            clock_y + 12.0 - _clock_glass_height * 0.5)
        _clock_glass_size = (_clock_glass_width, _clock_glass_height)

        _live_icon_text = _sun_event_icon(now)
        _live_icon_pos = (
            (icon_x, icon_y) if clock_enabled else
            (X_FROM_LEFT - BTN_SIZE - 2 + int(a.get('icon_x', 0)) + _layout_delta['icon'][0],
             base_y + 12 + int(a.get('icon_y', 0)) + _layout_delta['icon'][1]))
        _live_icon_size = (25, 26) if clock_enabled else (32, 30)
        _icon_scale_live = float(a.get('icon_scale', .55))
        _icon_text_width = _glass_text_width(_live_icon_text, _icon_scale_live)
        _icon_glass_width = max(18.0, min(48.0, _icon_text_width + 10.0))
        _icon_glass_height = max(18.0, min(42.0, 23.0 * (_icon_scale_live / .55) + 8.0))
        _icon_glass_pos = (
            _live_icon_pos[0] + _live_icon_size[0] * .5 - _icon_glass_width * .5,
            _live_icon_pos[1] + _live_icon_size[1] * .5 - _icon_glass_height * .5)
        _icon_glass_size = (_icon_glass_width, _icon_glass_height)

        _weekday_text_live = _weekday_text(now)
        _weekday_live_pos = (
            (weekday_x, weekday_y) if clock_enabled else
            (X_FROM_LEFT - 49 + int(a.get('weekday_x', 0)) + _layout_delta['weekday'][0],
             base_y - 10 + int(a.get('weekday_y', 0)) + _layout_delta['weekday'][1]))
        _weekday_scale_live = max(0.25, min(1.20, float(a.get('weekday_scale', .43))))
        _weekday_text_scale_live = max(0.10, min(2.0, _weekday_scale_live * float(PARTY_WEEKDAY_TEXT_SCALE)))
        _weekday_align_live = str(a.get('weekday_align', 'right'))
        _weekday_text_width = _glass_text_width(
            _weekday_text_live, _weekday_scale_live)
        _weekday_base_width = 68.0 if clock_enabled else 60.0
        _weekday_live_width = max(_weekday_base_width, min(240.0, _weekday_text_width + 10.0))
        _weekday_live_size = (_weekday_live_width, 42.0 if clock_enabled else 34.0)
        _weekday_old_x = _weekday_live_pos[0]
        if _weekday_align_live == 'right':
            _weekday_live_pos = (_weekday_old_x + _weekday_base_width - _weekday_live_width,
                                 _weekday_live_pos[1])
        elif _weekday_align_live == 'center':
            _weekday_live_pos = (_weekday_old_x + (_weekday_base_width - _weekday_live_width) * 0.5,
                                 _weekday_live_pos[1])
        _weekday_glass_width = max(24.0, _weekday_text_width + 10.0)
        if _weekday_align_live == 'right':
            _weekday_glass_x = (
                _weekday_live_pos[0] + _weekday_live_size[0]
                - _weekday_glass_width)
        elif _weekday_align_live == 'center':
            _weekday_glass_x = (
                _weekday_live_pos[0] + _weekday_live_size[0] * .5
                - _weekday_glass_width * .5)
        else:
            _weekday_glass_x = _weekday_live_pos[0]
        _weekday_glass_height = max(
            14.0, min(float(_weekday_live_size[1]),
                      18.0 * (_weekday_scale_live / .43) + 8.0))
        _weekday_glass_pos = (
            _weekday_glass_x,
            _weekday_live_pos[1] + _weekday_live_size[1] * .5
            - _weekday_glass_height * .5)
        _weekday_glass_size = (_weekday_glass_width, _weekday_glass_height)

        # Preserve the original Party Chat glass tuning values and apply them
        # after adaptive measurement, exactly once.
        _clock_glass_pos = (_clock_glass_pos[0] + PARTY_CLOCK_GLASS_X,
                            _clock_glass_pos[1] + PARTY_CLOCK_GLASS_Y)
        _clock_glass_size = (_clock_glass_size[0] + PARTY_CLOCK_GLASS_EXTRA_WIDTH,
                             _clock_glass_size[1] + PARTY_CLOCK_GLASS_EXTRA_HEIGHT)
        _icon_glass_pos = (_icon_glass_pos[0] + PARTY_ICON_GLASS_X,
                           _icon_glass_pos[1] + PARTY_ICON_GLASS_Y)
        _icon_glass_size = (_icon_glass_size[0] + PARTY_ICON_GLASS_EXTRA_WIDTH,
                            _icon_glass_size[1] + PARTY_ICON_GLASS_EXTRA_HEIGHT)
        _weekday_glass_pos = (_weekday_glass_pos[0] + PARTY_WEEKDAY_GLASS_X,
                              _weekday_glass_pos[1] + PARTY_WEEKDAY_GLASS_Y)
        _weekday_glass_size = (_weekday_glass_size[0] + PARTY_WEEKDAY_GLASS_EXTRA_WIDTH,
                               _weekday_glass_size[1] + PARTY_WEEKDAY_GLASS_EXTRA_HEIGHT)

        # Keep every glass panel independent, even when rectangles overlap.
        _glass_rects = {
            'clock': (_clock_glass_pos, _clock_glass_size, 'clock_glass'),
            'icon': (_icon_glass_pos, _icon_glass_size, 'icon_glass'),
            'weekday': (_weekday_glass_pos, _weekday_glass_size, 'weekday_glass'),
        }
        # Match Main Page glass exactly in Party Chat: same RGB tint and the
        # same stored opacity for every panel. Geometry remains independent;
        # overlap must not silently lower a panel's opacity.
        _glass_base_opacity = max(0.0, min(1.0, float(a.get('glass_opacity', 0.28))))
        _glass_color = tuple(a.get('glass_color', (0.18,0.24,0.34)))
        for _target, (_pos, _size, _setting_key) in _glass_rects.items():
            _gw = glass_widgets.get(_target)
            if _gw is not None and _gw.exists():
                try:
                    _op = _glass_base_opacity if bool(a.get(_setting_key, False)) else 0.0
                    bui.imagewidget(edit=_gw, position=_pos, size=_size,
                        color=_glass_color, opacity=_op)
                except Exception:
                    pass
        time_widget = getattr(window, "_clockchat_time_widget", None)
        if time_widget is not None and time_widget.exists():
            try:
                bui.textwidget(edit=time_widget, text='', position=(clock_x, clock_y),
                    scale=float(a.get('clock_scale', .60)), color=(0,0,0,0), shadow=0.0,
                    h_align=str(a.get('clock_align', 'right')), v_align='center')
                _now_parts = {'hours': f'{now.hour:02d}', 'colon1': ':',
                              'minutes': f'{now.minute:02d}', 'colon2': ':', 'seconds': f'{now.second:02d}'}
                _seg_widths = {'hours':18, 'colon1':5, 'minutes':18, 'colon2':5, 'seconds':18}
                # Original clock widget is 78px wide and right-aligned; keep all segments
                # inside that same box rather than extending from its left edge.
                _seg_offsets = {'hours':6, 'colon1':24, 'minutes':29, 'colon2':47, 'seconds':52}
                _seg_colors = {'hours':'clock_hours_color', 'colon1':'clock_color',
                               'minutes':'clock_minutes_color', 'colon2':'clock_color',
                               'seconds':'clock_seconds_color'}
                for _seg, _part, _stored_color_key in getattr(window, '_clockchat_time_segments', []):
                    # Resolve the color from the visible segment identity, not from
                    # the widget's stored tuple. This prevents stale/legacy widgets
                    # from accidentally making HH/MM/SS inherit the colon color.
                    _color_key = _seg_colors.get(_part, _stored_color_key)
                    _rgb = a.get(_color_key, (1.0, 1.0, 1.0))
                    bui.textwidget(edit=_seg, text=_now_parts[_part] if clock_enabled else '',
                        position=(clock_x + _seg_offsets[_part], clock_y),
                        size=(_seg_widths[_part],24), scale=float(a.get('clock_scale',.60)),
                        color=_appearance_rgba(_appearance_brightened(_rgb, float(_appearance_brightness_for(a, 'clock_color_brightness', 0.0))), float(a.get('clock_opacity',1.0))),
                        shadow=0.0, h_align='center', v_align='center')
                # Keep each shadow copy aligned to the corresponding foreground
                # segment (HH, :, MM, :, SS), rather than shadowing one combined
                # string with a different width/alignment model.
                for _shadow_index, (_seg, _part, _stored_color_key) in enumerate(
                        getattr(window, '_clockchat_time_segments', [])):
                    _apply_shadow_layers(
                        getattr(window, '_clockchat_shadow_layers', {}).get('clock', [])[_shadow_index],
                        'clock', _now_parts[_part] if clock_enabled else '',
                        (clock_x + _seg_offsets[_part], clock_y),
                        (_seg_widths[_part], 24), float(a.get('clock_scale', .60)),
                        'center', 'center', a)
            except Exception as exc:
                if bui.do_once():
                    print('ClockChat time update error:', exc)

        icon_widget = getattr(window, "_clockchat_icon_widget", None)
        if icon_widget is not None and icon_widget.exists():
            try:
                icon_text = _sun_event_icon(now)
                is_moon_icon = bool(icon_text) and icon_text == _moon_phase_emoji(now)
                _icon_brightness = 1.0
                live_icon_color = a.get(
                    'moon_icon_color' if is_moon_icon else 'sun_icon_color',
                    a.get('icon_color', (1,1,1)))
                _live_item_opacity = 1.0
                _live_item_brightness = 0.0
                if is_moon_icon:
                    try:
                        _phase_idx = _moon_phase_index(now)[0]
                        live_icon_color, _live_item_opacity = _individual_icon_style(a, 'moon', f'phase_{int(_phase_idx)}', live_icon_color, 1.0)
                        _moon_item_key = f'phase_{int(_phase_idx)}'
                        _live_item_brightness = _appearance_brightness_level(
                            _appearance_brightness_for(a, f'moon_item_{_moon_item_key}_brightness', 0.0),
                            _color_studio_brightness_for(a, f'color_studio_moon_item_{_moon_item_key}_brightness'))
                    except Exception: pass
                else:
                    _sun_key = {'🌅':'sunrise','🌇':'sunset','☀️':'day'}.get(icon_text)
                    if _sun_key:
                        live_icon_color, _live_item_opacity = _individual_icon_style(a, 'sun', _sun_key, live_icon_color, 1.0)
                        _live_item_brightness = _appearance_brightness_level(
                            _appearance_brightness_for(a, f'sun_item_{_sun_key}_brightness', 0.0),
                            _color_studio_brightness_for(a, f'color_studio_sun_item_{_sun_key}_brightness'))
                _live_icon_position = (
                    icon_x if clock_enabled else X_FROM_LEFT - BTN_SIZE - 2 + int(a.get('icon_x', 0)),
                    icon_y if clock_enabled else base_y + 12 + int(a.get('icon_y', 0)))
                _live_icon_size = (25, 26) if clock_enabled else (32, 30)
                _live_effect_item = (
                    f'phase_{int(_moon_phase_index(now)[0])}' if is_moon_icon else
                    {'🌅': 'sunrise', '🌇': 'sunset', '☀️': 'day'}.get(icon_text))
                if _live_effect_item:
                    _live_effect_group = 'moon' if is_moon_icon else 'sun'
                    _apply_icon_effect_layers(
                        getattr(window, '_clockchat_icon_effect_layers', None),
                        icon_text, _live_icon_position, _live_icon_size,
                        float(a.get('icon_scale', .55)), a,
                        f'{_live_effect_group}_item_{_live_effect_item}_fx_')
                bui.textwidget(
                    edit=icon_widget,
                    text=icon_text,
                    position=_live_icon_position,
                    size=_live_icon_size,
                    scale=float(a.get('icon_scale', .55)),
                    color=_appearance_rgba(_appearance_brightened(
                        live_icon_color,
                        _appearance_brightness_level(
                            _appearance_brightness_for(a, 'icon_color_brightness', 0.0),
                            _color_studio_brightness_for(a, 'color_studio_icon_color_brightness'),
                            _appearance_brightness_for(a, 'moon_color_brightness', 0.0) if is_moon_icon else _appearance_brightness_for(a, 'sun_color_brightness', 0.0),
                            _color_studio_brightness_for(a, 'color_studio_moon_color_brightness' if is_moon_icon else 'color_studio_sun_color_brightness'),
                            _live_item_brightness)), min(float(a.get('icon_opacity',1.0)), _live_item_opacity)),
                    shadow=0.0,
                    h_align='center', v_align='center')
                _apply_shadow_layers(getattr(window, '_clockchat_shadow_layers', {}).get('icon', []), 'icon',
                    icon_text, (icon_x if clock_enabled else X_FROM_LEFT - BTN_SIZE - 2 + int(a.get('icon_x', 0)),
                                icon_y if clock_enabled else base_y + 12 + int(a.get('icon_y', 0))),
                    (25,26) if clock_enabled else (32,30), float(a.get('icon_scale', .55)), 'center', 'center', a)
            except Exception as exc:
                if bui.do_once():
                    print('ClockChat icon update error:', exc)

        # Shared Party Chat fine adjustment: move weekday text and its shadow.
        # Appearance-only offsets are intentionally excluded from the live widget.
        # Neither adjustment moves/resizes the weekday glass or changes text scale.
        _weekday_text_position = (
            _weekday_live_pos[0] + PARTY_WEEKDAY_TEXT_X_OFFSET,
            _weekday_live_pos[1] + PARTY_WEEKDAY_TEXT_Y_OFFSET)
        weekday_widget = getattr(window, "_clockchat_weekday_widget", None)
        if weekday_widget is not None and weekday_widget.exists():
            try:
                bui.textwidget(
                    edit=weekday_widget,
                    text=_weekday_text(now),
                    position=_weekday_text_position,
                    size=_weekday_live_size,
                    scale=_weekday_text_scale_live,
                    color=_appearance_rgba(_appearance_brightened(a.get('weekday_color', (1,1,1)), _appearance_brightness_for(a, 'weekday_color_brightness', 0.0)), a.get('weekday_opacity', 1.0)),
                    shadow=0.0,
                    h_align=str(a.get('weekday_align', 'right')), v_align='center')
                _apply_shadow_layers(getattr(window, '_clockchat_shadow_layers', {}).get('weekday', []), 'weekday',
                    _weekday_text(now), _weekday_text_position,
                    _weekday_live_size, _weekday_text_scale_live,
                    str(a.get('weekday_align','right')), 'center', a)
            except Exception as exc:
                if bui.do_once():
                    print('ClockChat weekday update error:', exc)
    except Exception as exc:
        if bui.do_once():
            print('ClockChat Party clock error:', exc)

def _patched_party_init(self, *args, **kwargs):
    _orig_party_init(self, *args, **kwargs)
    if getattr(self, "_clockchat_mod_new_created", False):
        return
    self._clockchat_mod_new_created = True

    try:
        y = self._height - Y_FROM_TOP

        self._clockchat_button = bw(
            parent=self._root_widget,
            position=(X_FROM_LEFT, y),
            size=(BTN_SIZE, BTN_SIZE),
            button_type="square",
            label="Clock",
            text_scale=2.0,
            color=BTN_COLOR,
            textcolor=TEXT_COLOR,
            autoselect=True,
            on_activate_call=_on_clock_press,
        )

        now = datetime.now()
        settings = _current_settings()
        appearance = settings.get('appearance', {}) or {}
        clock_enabled = bool(settings.get('clock_enabled', True))

        # Separate glass panels are created behind each foreground element.
        try:
            glass_color = tuple(appearance.get('glass_color', (0.18,0.24,0.34)))
            glass_opacity = float(appearance.get('glass_opacity', 0.28))
            self._clockchat_glass_widgets = {
                'clock': bui.imagewidget(parent=self._root_widget, position=(X_FROM_LEFT - 72, y + 2), size=(86,32),
                    texture=bui.gettexture('softRect'), color=glass_color,
                    opacity=glass_opacity if bool(appearance.get('clock_glass', False)) else 0.0),
                'icon': bui.imagewidget(parent=self._root_widget, position=(X_FROM_LEFT - 92, y + 1), size=(33,27),
                    texture=bui.gettexture('softRect'), color=glass_color, opacity=0.0),
                'weekday': bui.imagewidget(parent=self._root_widget, position=(X_FROM_LEFT - 72, y - 21), size=(76,50),
                    texture=bui.gettexture('softRect'), color=glass_color,
                    opacity=glass_opacity if bool(appearance.get('weekday_glass', False)) else 0.0),
            }
        except Exception:
            self._clockchat_glass_widgets = {}

        # Create visual-effect copies first, then shadow copies, then foreground.
        self._clockchat_icon_effect_layers = _create_icon_effect_layers(self._root_widget)
        self._clockchat_shadow_layers = {
            'clock': [_create_shadow_layers(self._root_widget, 'clock') for _ in range(5)],
            'icon': _create_shadow_layers(self._root_widget, 'icon'),
            'weekday': _create_shadow_layers(self._root_widget, 'weekday'),
        }
        # Party layout is intentionally locked to the proven FINAL35 geometry.
        # Appearance controls may change scale/color/opacity, but never move
        # these three widgets away from the Clock button.
        try:
            # Keep a hidden compatibility widget for existing geometry/shadow helpers;
            # render HH, colons, MM, colons and SS separately for independent colors.
            self._clockchat_time_widget = bui.textwidget(
                parent=self._root_widget, position=(X_FROM_LEFT - 68, y + 6),
                size=(78, 24), text='', color=TEXT_COLOR, scale=0.60,
                h_align='right', v_align='center')
            self._clockchat_time_segments = []
            _segment_specs = (('hours', 6, 18), ('colon1', 24, 5),
                              ('minutes', 29, 18), ('colon2', 47, 5), ('seconds', 52, 18))
            _segment_values = {'hours': f'{now.hour:02d}', 'colon1': ':',
                               'minutes': f'{now.minute:02d}', 'colon2': ':', 'seconds': f'{now.second:02d}'}
            _appearance_init = _current_settings().get('appearance', {}) or {}
            _segment_keys = {'hours':'clock_hours_color', 'colon1':'clock_color',
                             'minutes':'clock_minutes_color', 'colon2':'clock_color',
                             'seconds':'clock_seconds_color'}
            for _part, _offset, _width in _segment_specs:
                _rgb = _appearance_init.get(_segment_keys[_part], TEXT_COLOR)
                _seg = bui.textwidget(parent=self._root_widget,
                    position=(X_FROM_LEFT - 68 + _offset, y + 6), size=(_width,24),
                    text=_segment_values[_part] if clock_enabled else '',
                    color=_appearance_rgba(_appearance_brightened(_rgb, float(_appearance_brightness_for(_appearance_init, 'clock_color_brightness', 0.0))), float(_appearance_init.get('clock_opacity',1.0))),
                    scale=0.60, h_align='center', v_align='center')
                self._clockchat_time_segments.append((_seg, _part, _segment_keys[_part]))
        except Exception as exc:
            self._clockchat_time_widget = None
            print('ClockChat_Mod time widget error:', exc)

        try:
            self._clockchat_icon_widget = bui.textwidget(
                parent=self._root_widget,
                position=(X_FROM_LEFT - 88 if clock_enabled else X_FROM_LEFT - BTN_SIZE - 2,
                          y + 5 if clock_enabled else y + 12),
                size=(25, 26) if clock_enabled else (32, 30),
                text=_sun_event_icon(now) if clock_enabled else '',
                color=TEXT_COLOR,
                scale=0.55,
                h_align='center',
                v_align='center',
            )
        except Exception as exc:
            self._clockchat_icon_widget = None
            print('ClockChat_Mod icon widget error:', exc)

        try:
            self._clockchat_weekday_widget = bui.textwidget(
                parent=self._root_widget,
                position=(X_FROM_LEFT - 68 if clock_enabled else X_FROM_LEFT - 49,
                          y - 17 if clock_enabled else y - 10),
                size=(68, 42) if clock_enabled else (60, 34),
                text=_weekday_text(now) if clock_enabled else '',
                color=TEXT_COLOR,
                scale=0.43,
                h_align='right' if clock_enabled else 'center',
                v_align='center',
            )
        except Exception as exc:
            self._clockchat_weekday_widget = None
            print('ClockChat_Mod weekday widget error:', exc)

        # Apply appearance only after the widgets have been created with the
        # same safe arguments used by the proven FINAL35 build.
        try:
            _update_party_clock(weakref.ref(self))
        except Exception:
            pass

        live = getattr(party.PartyWindow, '_clockchat_live_windows', None)
        if live is None:
            live = weakref.WeakSet()
            party.PartyWindow._clockchat_live_windows = live
        live.add(self)

        window_ref = weakref.ref(self)
        _update_party_clock(window_ref)
        self._clockchat_timer = bui.DisplayTimer(
            CLOCK_UPDATE_SECONDS,
            lambda: _update_party_clock(window_ref),
            repeat=True,
        )
    except Exception as exc:
        print("ClockChat_Mod_New PartyWindow error:", exc)


# ---------------------------------------------------------------------------
# Main menu: season/date/weather remains visible without opening chat.
# ---------------------------------------------------------------------------

_orig_mainmenu_init = mainmenu.MainMenuWindow.__init__


def _main_text_fit_layout(text, requested_scale, start_x=35):
    """Dynamically fit the Main Page line into its free horizontal space.

    Measure the actual rendered string with Ballistica's babase API, then
    reduce only this line's scale when its measured width would reach the
    reserved right-side HUD controls (Ticket/currency). Recomputed whenever
    the text or screen layout changes, so short strings stay at their chosen
    scale while longer date/weather strings shrink automatically.
    """
    base_scale = max(0.05, float(requested_scale))
    try:
        screen_w, _screen_h = bui.get_virtual_screen_size()
        screen_w = max(1.0, float(screen_w))
        # Reserve the right-side HUD area (Ticket, tokens and profile) while
        # allowing the text to use the remaining adaptive portion of the
        # virtual screen. This is a width limit, not a fixed font size.
        available_width = max(120.0, screen_w * 0.40)

        # Measure with the UI API so measurement uses the same font system
        # as the textwidget which will render this line.
        measured_width = max(0.0, float(bui.get_string_width(
            str(text), suppress_warning=True))) * base_scale
        if measured_width <= 0.0:
            return base_scale, available_width

        # Fit the line by scale only. Do not also pass maxwidth to the
        # textwidget: Ballistica applies maxwidth as a second independent
        # shrink operation, which makes the visible glyphs narrower than the
        # width used by the network-marker calculation.
        target_width = max(100.0, available_width - 12.0)
        fit_scale = min(base_scale, base_scale * (target_width / measured_width))
        return max(0.05, fit_scale), None
    except Exception as exc:
        try:
            print('ClockChat Main Page auto-fit error:', exc)
        except Exception:
            pass
        return base_scale, None


def _main_network_indicator_position(text, root, main_widget, main_x, main_y, main_scale):
    """Position the network marker using the same live glyph metrics as effects."""
    try:
        text = str(text)
        weather_segment = text.rsplit(' | ', 1)[-1]
        inside = (weather_segment.rsplit('(', 1)[-1].split(')', 1)[0]
                  if '(' in weather_segment else '')
        with _weather_lock:
            is_day = _weather_data.get('is_day')
        if is_day is None:
            is_day = _is_day()

        # This mirrors _update_main_widget exactly:
        # daytime -> weather glyph; nighttime with two symbols -> separator.
        if bool(is_day):
            anchor = inside.split('-', 1)[0].strip()
        elif '-' in inside:
            anchor = '-'
        else:
            anchor = inside.strip()

        if not anchor:
            return None

        anchor_index = text.rfind(anchor)
        if anchor_index < 0:
            return None

        prefix = text[:anchor_index]
        prefix_width = max(0.0, float(bui.get_string_width(
            prefix, suppress_warning=True)))
        through_width = max(0.0, float(bui.get_string_width(
            prefix + anchor, suppress_warning=True)))
        anchor_advance = max(0.0, through_width - prefix_width)

        # Emoji fonts reserve a wide advance cell, but the visible weather
        # pictogram is drawn toward the leading side of that cell. Align the
        # marker with the visible emoji, not the center of the reserved cell.
        # The night separator is an ordinary text glyph, so keep its true
        # measured center.
        anchor_fraction = 0.5 if '-' in inside else 0.08
        center_x = (float(main_x)
                    + (prefix_width + anchor_advance * anchor_fraction)
                    * float(main_scale))

        # Night mode: keep the smart text-width/center calculation intact,
        # then shift only the network marker 5 UI units to the left of the
        # measured center of the middle separator. Day mode remains unchanged.
        if not bool(is_day) and '-' in inside:
            center_x -= 7.0

        # Calibrate the text-metric origin against the actual MainMenu layout.
        # On the tested HUD layout, get_string_width()'s advance is consistently
        # about 75 capture pixels farther right than the visible glyph origin.
        # Convert that measured capture-space offset to virtual UI units so it
        # scales with the device's virtual-screen width instead of being a raw
        # device-pixel constant.
        try:
            virtual_width = float(bui.get_virtual_screen_size()[0])
            # The previous 75px calibration moved the marker past the
            # weather icon on the user's latest capture. Reduce the correction
            # to 50px-equivalent so the marker shifts right by the measured
            # remaining gap while retaining virtual-screen scaling.
            center_x -= virtual_width * (46.0 / 1536.0)
        except Exception:
            center_x -= 33.333

        center_y = float(main_y) + 292.5 - 18.0
        return (center_x - 12.0, center_y - 12.0)
    except Exception as exc:
        try:
            print('ClockChat Main Page network position error:', exc)
        except Exception:
            pass
        return None


def _update_main_widget(window_ref):
    window = window_ref()
    if window is None:
        return

    try:
        root = getattr(window, '_root_widget', None)
        widget = getattr(window, '_clockchat_main_widget', None)
        if root is None or not root.exists():
            if widget is not None and widget.exists():
                try:
                    widget.delete()
                except Exception:
                    pass
            return
        if widget is not None and widget.exists():
            a = _current_settings().get('appearance', {}) or {}
            # Build the displayed string once. The effect anchor is derived
            # from this exact same string so a weather refresh cannot make the
            # effect renderer chase a newer glyph than the one on screen.
            full_main_text = _main_text()
            requested_main_scale = float(a.get('main_scale', _main_text_scale()))
            main_x = 35 + int(a.get('main_x', 0))
            main_y = 20 + int(a.get('main_y', 0))
            main_scale, main_maxwidth = _main_text_fit_layout(
                full_main_text, requested_main_scale, main_x)
            text_color = _appearance_rgba(
                _appearance_brightened(a.get('main_color', (1,1,1)),
                                       _appearance_brightness_for(a, 'main_color_brightness', 0.0)),
                a.get('main_opacity', 1.0))

            # Keep the complete Main Page line in its original single text widget.
            # Only the transparent effect layers are positioned over the weather
            # glyph; the weather emoji itself is never moved or split into widgets.
            bui.textwidget(edit=widget, text=full_main_text,
                           position=(main_x, main_y), size=(-270, 585),
                           scale=main_scale, maxwidth=main_maxwidth,
                           color=text_color, shadow=0.0,
                           h_align='left', v_align='center')

            weather_layers = getattr(window, '_clockchat_main_weather_effect_layers', None)
            weather_segment = full_main_text.rsplit(' | ', 1)[-1]
            inside_parens = (weather_segment.rsplit('(', 1)[-1].split(')', 1)[0]
                             if '(' in weather_segment else '')
            visible_glyph = inside_parens.split('-', 1)[0].strip()
            with _weather_lock:
                main_weather_code = _weather_data.get('weather_code')
                main_is_day = _weather_data.get('is_day')
            if main_is_day is None:
                main_is_day = _is_day()
            glyph = visible_glyph if (bool(main_is_day) or '-' in inside_parens) else ''
            glyph_index = full_main_text.rfind(glyph) if glyph else -1

            if glyph_index >= 0 and weather_layers is not None:
                try:
                    # Measure only the prefix and glyph advance. Effects are
                    # rendered in the original Main Page textwidget's full
                    # layout frame, so Ballistica uses the same baseline,
                    # alignment, font fallback and scaling for both.
                    prefix_text = full_main_text[:glyph_index]
                    prefix_width = max(0.0, float(bui.get_string_width(
                        prefix_text, suppress_warning=True)))
                    prefix_plus_glyph_width = float(bui.get_string_width(
                        prefix_text + glyph, suppress_warning=True))
                    glyph_advance = max(
                        0.0, prefix_plus_glyph_width - prefix_width)
                    _, weather_key = _weather_item_appearance(main_weather_code, a)
                    _apply_main_weather_effect_layers(
                        weather_layers, glyph, (main_x, main_y), (-270, 585),
                        main_scale, prefix_width, glyph_advance, a,
                        f'weather_item_{weather_key}_fx_')
                except Exception:
                    _apply_icon_effect_layers(weather_layers, '', (-270, 585),
                                              (1, 1), main_scale, a,
                                              'weather_item_cloudy_fx_')
            elif weather_layers is not None:
                # Clear night can display only the Moon phase, not a weather
                # glyph. In that case hide the weather-specific effect layers.
                _apply_icon_effect_layers(weather_layers, '', (-270, 585),
                                          (1, 1), main_scale, a,
                                          'weather_item_cloudy_fx_')

            # Clear any legacy segmented widgets left by a hot reload of an
            # earlier version. They are not part of the current Main Page line.
            for legacy_name in ('_clockchat_main_weather_glyph_widget',
                                '_clockchat_main_suffix_widget'):
                legacy_widget = getattr(window, legacy_name, None)
                if legacy_widget is not None and legacy_widget.exists():
                    bui.textwidget(edit=legacy_widget, text='', color=(1, 1, 1, 0))
            main_glass = getattr(window, '_clockchat_main_glass_widget', None)
            if main_glass is not None and main_glass.exists():
                try:
                    _main_glass_text_width = max(
                        0.0, float(bui.get_string_width(
                            full_main_text, suppress_warning=True))
                        * float(main_scale))
                    # Keep the glass tied to the exact live Main Page string
                    # and its fitted scale. Ballistica's width metric can be a
                    # little conservative for fallback-font glyphs (notably
                    # emoji); add a proportional safety allowance as well as
                    # scale-aware side padding so the final glyph never hangs
                    # outside the panel. This is adaptive, not a fixed width.
                    # Anchor the glass to the same left origin as the live
                    # Main Page textwidget. Use asymmetric padding: the left
                    # edge needs a little more breathing room before "Autumn",
                    # while the right edge should finish shortly after the
                    # final weather/moon glyph instead of extending too far.
                    _main_glass_left_pad = max(
                        38.0, 52.0 * (float(main_scale) / .55))
                    _main_glass_right_pad = max(
                        12.0, 18.0 * (float(main_scale) / .55))
                    _main_glass_width = max(
                        36.0,
                        _main_glass_text_width * 1.02
                        + _main_glass_left_pad + _main_glass_right_pad)
                    _main_glass_height = max(
                        30.0, 46.0 * (float(main_scale) / .55))
                    # The Main Page textwidget is left-aligned at main_x.
                    # Its negative width is a Ballistica sizing convention,
                    # not a 270-unit offset to the left. Anchor the glass to
                    # the actual text origin so it follows the rendered line.
                    _main_text_frame_left = float(main_x)
                    _main_glass_pos = (
                        _main_text_frame_left - _main_glass_left_pad + MAIN_GLASS_X,
                        main_y + 292.5 - _main_glass_height * .5 + MAIN_GLASS_Y)
                    _main_glass_size = (
                        _main_glass_width + MAIN_GLASS_EXTRA_WIDTH,
                        _main_glass_height + MAIN_GLASS_EXTRA_HEIGHT)
                    bui.imagewidget(edit=main_glass,
                        position=_main_glass_pos,
                        size=_main_glass_size,
                        color=tuple(a.get('glass_color', (0.18,0.24,0.34))),
                        opacity=float(a.get('glass_opacity', 0.28))
                        if bool(a.get('main_glass', False)) else 0.0)
                except Exception:
                    pass
            _apply_shadow_layers(getattr(window, '_clockchat_shadow_layers', {}).get('main', []), 'main',
                _main_text(), (35 + int(a.get('main_x', 0)), 20 + int(a.get('main_y', 0))),
                (-270, 585), main_scale, 'left', 'center', a)

            # Network status marker: text/icon only, with no glass panel.
            network_widget = getattr(window, '_clockchat_network_widget', None)
            if network_widget is not None and network_widget.exists():
                network_position = _main_network_indicator_position(
                    full_main_text, root, widget, main_x, main_y, main_scale)
                network_glyph = _network_status_glyph()
                marker_visible = bool(network_position is not None and network_glyph)
                if marker_visible:
                    bui.textwidget(
                        edit=network_widget,
                        text=network_glyph,
                        position=network_position,
                        size=(24, 24),
                        scale=0.58,
                        color=_appearance_rgba(
                            _appearance_brightened(a.get('main_color', (1, 1, 1)),
                                                   _appearance_brightness_for(a, 'main_color_brightness', 0.0)),
                            a.get('main_opacity', 1.0)),
                        h_align='center', v_align='center', shadow=0.0)
                else:
                    bui.textwidget(edit=network_widget, text='', color=(1, 1, 1, 0))
    except Exception:
        pass


def _create_main_overlay(window_ref):
    window = window_ref()
    if window is None:
        return
    try:
        root = getattr(window, '_root_widget', None)
        if root is None or not root.exists():
            return

        widget = getattr(window, '_clockchat_main_widget', None)
        if widget is not None and widget.exists():
            return

        # Optional glass panel behind the Main Page (Top) text.
        a = _current_settings().get('appearance', {}) or {}
        try:
            window._clockchat_main_glass_widget = bui.imagewidget(
                # Start at the actual left-aligned Main Page text origin;
                # _update_main_widget applies the adaptive measured bounds.
                parent=root, position=(35 + int(a.get('main_x', 0)) - 52 + MAIN_GLASS_X,
                                       294 + int(a.get('main_y', 0)) + MAIN_GLASS_Y),
                size=(36, 36), texture=bui.gettexture('softRect'),
                color=tuple(a.get('glass_color', (0.18,0.24,0.34))),
                opacity=float(a.get('glass_opacity', 0.28)) if bool(a.get('main_glass', False)) else 0.0)
        except Exception:
            window._clockchat_main_glass_widget = None
        # Network status marker intentionally has no glass widget.
        # Create shadow copies before the foreground main-page text.
        window._clockchat_shadow_layers = {'main': _create_shadow_layers(root, 'main')}
        # Create weather effect layers first so they sit behind the original
        # Main Page text and never cover or replace its weather emoji.
        window._clockchat_main_weather_effect_layers = _create_icon_effect_layers(root)
        # EXACT original ClockChat position/size/scale. Keep the complete
        # season/date/weather string in this one original text widget.
        initial_main_text = _main_text()
        initial_appearance = _current_settings().get('appearance', {}) or {}
        initial_main_scale, initial_main_maxwidth = _main_text_fit_layout(
            initial_main_text,
            float(initial_appearance.get('main_scale', _main_text_scale())),
            35 + int(initial_appearance.get('main_x', 0)))
        window._clockchat_main_widget = bui.textwidget(
            parent=root,
            position=(35 + int(initial_appearance.get('main_x', 0)), 20 + int(initial_appearance.get('main_y', 0))),
            size=(-270, 585),
            text=initial_main_text,
            color=_appearance_rgba(_appearance_brightened(initial_appearance.get('main_color', (1,1,1)), _appearance_brightness_for(initial_appearance, 'main_color_brightness', 0.0)), initial_appearance.get('main_opacity', 1.0)),
            shadow=0.0,
            scale=initial_main_scale,
            maxwidth=initial_main_maxwidth,
            h_align='left',
            v_align='center',
        )
        _initial_main_x = 35 + int(initial_appearance.get('main_x', 0))
        _initial_main_y = 20 + int(initial_appearance.get('main_y', 0))
        window._clockchat_network_widget = bui.textwidget(
            parent=root,
            position=(_main_network_indicator_position(
                initial_main_text, root, window._clockchat_main_widget,
                _initial_main_x, _initial_main_y, initial_main_scale)
                or (_initial_main_x, _initial_main_y + 262.5)),
            size=(24, 24),
            text=_network_status_glyph(),
            color=_appearance_rgba(
                _appearance_brightened(initial_appearance.get('main_color', (1,1,1)),
                                       _appearance_brightness_for(initial_appearance, 'main_color_brightness', 0.0)),
                initial_appearance.get('main_opacity', 1.0)),
            shadow=0.0,
            scale=0.58,
            h_align='center',
            v_align='center',
        )
        _update_main_widget(weakref.ref(window))
    except Exception as exc:
        print('ClockChat MainMenu error:', exc)


def _patched_mainmenu_init(self, *args, **kwargs):
    _orig_mainmenu_init(self, *args, **kwargs)
    if getattr(self, '_clockchat_mod_new_created', False):
        return
    self._clockchat_mod_new_created = True

    try:
        window_ref = weakref.ref(self)
        # Create once on the top-level overlay stack.  No fast recreate loop
        # is needed; the parent itself is what keeps this above normal menu
        # controls.
        _create_main_overlay(window_ref)
        _main_live_windows.add(self)
        self._clockchat_main_timer = bui.DisplayTimer(
            CLOCK_UPDATE_SECONDS,
            lambda: _update_main_widget(window_ref),
            repeat=True,
        )
    except Exception as exc:
        print('ClockChat MainMenu error:', exc)


party.PartyWindow._clockchat_mod_new_original_init = party.PartyWindow.__init__
party.PartyWindow.__init__ = _patched_party_init
party.PartyWindow._clockchat_mod_new_patched = True

mainmenu.MainMenuWindow._clockchat_mod_new_original_init = mainmenu.MainMenuWindow.__init__
mainmenu.MainMenuWindow.__init__ = _patched_mainmenu_init
mainmenu.MainMenuWindow._clockchat_mod_new_patched = True


# ---------------------------------------------------------------------------
# ClockChat self-updater (GitHub manifest; only this exact plugin file).
# ---------------------------------------------------------------------------

_CLOCKCHAT_UPDATE_MANIFEST = (
    'https://raw.githubusercontent.com/Sorena274376Dev/'
    'ClockChat-Updates/main/update.json'
)
_CLOCKCHAT_UPDATE_VERSION = '1.7'
_CLOCKCHAT_UPDATE_LOCK = threading.Lock()
_CLOCKCHAT_UPDATE_CHECK_STARTED = False
_CLOCKCHAT_UPDATE_CHECK_DONE = False
_CLOCKCHAT_UPDATE_STATE = {
    'status': 'idle', 'downloaded': 0, 'total': 0,
    'message': '', 'error': '', 'version': '', 'cancel_requested': False,
}
_CLOCKCHAT_UPDATE_WINDOW = None
_CLOCKCHAT_PENDING_UPDATE = None


class _ClockChatIPv4HTTPSConnection(http.client.HTTPSConnection):
    """HTTPS connection used only by ClockChat updater; resolve IPv4 only."""
    def connect(self):
        # Preserve normal proxy-tunnel behavior if one is configured.
        if getattr(self, '_tunnel_host', None):
            return http.client.HTTPSConnection.connect(self)

        try:
            addresses = socket.getaddrinfo(
                self.host, self.port, socket.AF_INET, socket.SOCK_STREAM
            )
        except OSError:
            # Some embedded Android Python builds fail IPv4 DNS resolution
            # even when the same host is reachable from the system resolver.
            # Keep TLS SNI and certificate validation bound to the hostname.
            addresses = []

        if not addresses and self.host == 'raw.githubusercontent.com':
            addresses = [
                (socket.AF_INET, socket.SOCK_STREAM, 0, '', (ip, self.port))
                for ip in (
                    '185.199.108.133',
                    '185.199.109.133',
                    '185.199.110.133',
                    '185.199.111.133',
                )
            ]

        last_error = None
        for family, socktype, proto, _canonname, sockaddr in addresses:
            sock = None
            try:
                sock = socket.socket(family, socktype, proto)
                if self.timeout is not socket._GLOBAL_DEFAULT_TIMEOUT:
                    sock.settimeout(self.timeout)
                if self.source_address:
                    sock.bind(self.source_address)
                sock.connect(sockaddr)
                self.sock = self._context.wrap_socket(
                    sock, server_hostname=self.host
                )
                return
            except Exception as exc:
                last_error = exc
                if sock is not None:
                    try:
                        sock.close()
                    except Exception:
                        pass
        if last_error is not None:
            raise last_error
        raise OSError('No IPv4 address available for updater host.')


class _ClockChatIPv4HTTPSHandler(urllib.request.HTTPSHandler):
    """HTTPS handler that routes updater requests through IPv4 only."""
    def https_open(self, req):
        return self.do_open(
            _ClockChatIPv4HTTPSConnection, req, context=self._context
        )


def _clockchat_urlopen(request, timeout):
    # A private opener keeps the IPv4 preference limited to updater traffic.
    opener = urllib.request.build_opener(_ClockChatIPv4HTTPSHandler)
    return opener.open(request, timeout=timeout)


def _clockchat_version_tuple(value):
    try:
        parts = str(value).strip().split('.')
        if not parts or any(not part.isdigit() for part in parts):
            return ()
        return tuple(int(part) for part in parts)
    except Exception:
        return ()


def _clockchat_version_is_newer(remote, local):
    a = _clockchat_version_tuple(remote)
    b = _clockchat_version_tuple(local)
    if not a or not b:
        return False
    width = max(len(a), len(b))
    return a + (0,) * (width - len(a)) > b + (0,) * (width - len(b))


def _clockchat_check_update_worker():
    global _CLOCKCHAT_UPDATE_CHECK_DONE
    print('ClockChat updater: check worker started.')
    try:
        req = urllib.request.Request(
            _CLOCKCHAT_UPDATE_MANIFEST,
            headers={'User-Agent': 'ClockChat-Updater/1.0'},
        )
        # Mobile connections can occasionally stall while reading GitHub.
        # Retry only network/transport failures; do not retry invalid manifests.
        raw = None
        last_network_error = None
        for attempt in range(3):
            try:
                with _clockchat_urlopen(req, timeout=30) as response:
                    raw = response.read(64 * 1024 + 1)
                last_network_error = None
                break
            except (urllib.error.URLError, TimeoutError, socket.timeout,
                    OSError, http.client.HTTPException) as exc:
                last_network_error = exc
                if attempt < 2:
                    time.sleep(2 * (attempt + 1))
        if last_network_error is not None:
            raise last_network_error
        if raw is None:
            raise OSError('Could not read the update manifest.')
        if len(raw) > 64 * 1024:
            raise ValueError('Update manifest is too large.')
        manifest = json.loads(raw.decode('utf-8'))
        if not isinstance(manifest, dict):
            raise ValueError('Invalid update manifest.')
        remote_version = str(manifest.get('version', '')).strip()
        minimum_version = str(manifest.get('minimum_version', '1.0')).strip()
        download_url = str(manifest.get('download_url', '')).strip()
        if not download_url.startswith('https://raw.githubusercontent.com/Sorena274376Dev/ClockChat-Updates/'):
            raise ValueError('Untrusted update download URL.')
        if not _clockchat_version_tuple(remote_version):
            raise ValueError('Invalid update version.')
        if not _clockchat_version_tuple(minimum_version):
            raise ValueError('Invalid minimum version.')
        print('ClockChat updater: manifest received; local=' + _CLOCKCHAT_UPDATE_VERSION + ', remote=' + remote_version + '.')
        if _clockchat_version_is_newer(minimum_version, _CLOCKCHAT_UPDATE_VERSION):
            raise ValueError('This update requires a newer base version.')
        if _clockchat_version_is_newer(remote_version, _CLOCKCHAT_UPDATE_VERSION):
            print('ClockChat updater: newer version found; sending result to game UI.')
            changelog = manifest.get('changelog', [])
            if not isinstance(changelog, list):
                changelog = []
            details = '\n'.join(str(item)[:100] for item in changelog[:4])
            bui.pushcall(
                lambda: _clockchat_open_update_window(remote_version, download_url, details),
                from_other_thread=True,
            )
        else:
            print('ClockChat updater: no newer version is available.')
        with _CLOCKCHAT_UPDATE_LOCK:
            _CLOCKCHAT_UPDATE_CHECK_DONE = True
    except Exception as exc:
        # Allow another attempt the next time the settings panel is opened.
        global _CLOCKCHAT_UPDATE_CHECK_STARTED
        with _CLOCKCHAT_UPDATE_LOCK:
            _CLOCKCHAT_UPDATE_CHECK_STARTED = False
        print('ClockChat update check skipped:', repr(exc))


def _clockchat_start_update_download(download_url, remote_version):
    with _CLOCKCHAT_UPDATE_LOCK:
        if _CLOCKCHAT_UPDATE_STATE.get('status') == 'downloading':
            return
        _CLOCKCHAT_UPDATE_STATE.update({
            'status': 'downloading', 'downloaded': 0, 'total': 0,
            'message': 'Downloading update...', 'error': '',
            'version': remote_version, 'cancel_requested': False,
        })

    def worker():
        temp_path = None
        downloaded = 0
        old_path = None
        backup_path = None
        moved_old_to_backup = False
        try:
            old_path = os.path.realpath(__file__)
            mods_dir = os.path.dirname(old_path)
            normalized = old_path.replace('\\', '/')
            if '/mods/' not in normalized.lower():
                raise RuntimeError('ClockChat plugin folder could not be verified.')

            # The release filename is taken from the manifest download URL.
            # This allows a future release to use a different .py filename.
            parsed_url = urllib.parse.urlparse(download_url)
            new_filename = os.path.basename(
                urllib.parse.unquote(parsed_url.path)
            )
            if (not new_filename or not new_filename.lower().endswith('.py')
                    or new_filename in ('.', '..')
                    or not re.fullmatch(r'[A-Za-z0-9_.-]+', new_filename)):
                raise ValueError('Invalid ClockChat update filename.')
            new_path = os.path.join(mods_dir, new_filename)
            if os.path.realpath(new_path) != os.path.realpath(old_path) and os.path.exists(new_path):
                raise FileExistsError(
                    'A different plugin already uses the new filename: ' + new_filename
                )

            temp_path = new_path + '.clockchat-update-tmp'
            backup_path = old_path + '.backup'

            req = urllib.request.Request(
                download_url,
                headers={'User-Agent': 'ClockChat-Updater/1.0'},
            )
            with _clockchat_urlopen(req, timeout=30) as response:
                total_header = response.headers.get('Content-Length')
                total = int(total_header) if total_header and total_header.isdigit() else 0
                if total and (total < 1024 or total > 5 * 1024 * 1024):
                    raise ValueError('Downloaded file size is outside the allowed range.')
                with open(temp_path, 'wb') as output:
                    while True:
                        with _CLOCKCHAT_UPDATE_LOCK:
                            if _CLOCKCHAT_UPDATE_STATE.get('cancel_requested'):
                                raise InterruptedError('Download cancelled.')
                        chunk = response.read(64 * 1024)
                        if not chunk:
                            break
                        downloaded += len(chunk)
                        if downloaded > 5 * 1024 * 1024:
                            raise ValueError('Update file is too large.')
                        output.write(chunk)
                        with _CLOCKCHAT_UPDATE_LOCK:
                            _CLOCKCHAT_UPDATE_STATE['downloaded'] = downloaded
                            _CLOCKCHAT_UPDATE_STATE['total'] = total
                    output.flush()
                    os.fsync(output.fileno())

            with _CLOCKCHAT_UPDATE_LOCK:
                if _CLOCKCHAT_UPDATE_STATE.get('cancel_requested'):
                    raise InterruptedError('Download cancelled.')

            if os.path.getsize(temp_path) < 1024:
                raise ValueError('Downloaded update file is incomplete.')
            with open(temp_path, 'rb') as source_file:
                source_bytes = source_file.read()
            source_text = source_bytes.decode('utf-8-sig')
            compile(source_text, new_path, 'exec')
            if 'class ClockChatModNew(Plugin)' not in source_text:
                raise ValueError('Downloaded file is not a ClockChat plugin.')

            # Do not trust the manifest version alone: the Python source must
            # declare the exact same version before any installed file moves.
            match = re.search(
                r"(?m)^\s*_CLOCKCHAT_UPDATE_VERSION\s*=\s*['\"]([^'\"]+)['\"]",
                source_text,
            )
            if match is None:
                raise ValueError('Downloaded ClockChat file has no version declaration.')
            source_version = match.group(1).strip()
            if _clockchat_version_tuple(source_version) != _clockchat_version_tuple(remote_version):
                raise ValueError(
                    'Version mismatch: manifest says ' + str(remote_version)
                    + ' but downloaded file says ' + source_version + '.'
                )

            # Move the old plugin out of the .py scan path, then install the
            # downloaded file under the filename specified by its URL.
            # The .backup suffix prevents BombSquad from loading two copies.
            if os.path.exists(backup_path):
                os.remove(backup_path)
            os.replace(old_path, backup_path)
            moved_old_to_backup = True
            try:
                os.replace(temp_path, new_path)
                temp_path = None
            except Exception:
                if not os.path.exists(old_path) and os.path.exists(backup_path):
                    os.replace(backup_path, old_path)
                    moved_old_to_backup = False
                raise

            with _CLOCKCHAT_UPDATE_LOCK:
                _CLOCKCHAT_UPDATE_STATE.update({
                    'status': 'complete',
                    'message': 'Installed as ' + new_filename + '. Please restart the game.',
                    'downloaded': downloaded,
                    'total': total or downloaded,
                })
        except InterruptedError:
            with _CLOCKCHAT_UPDATE_LOCK:
                _CLOCKCHAT_UPDATE_STATE.update({
                    'status': 'cancelled',
                    'message': 'Download cancelled.',
                    'error': '',
                })
        except Exception as exc:
            # If installation failed after moving the old file, restore it.
            try:
                if moved_old_to_backup and old_path and backup_path:
                    if not os.path.exists(old_path) and os.path.exists(backup_path):
                        os.replace(backup_path, old_path)
            except Exception as restore_exc:
                print('ClockChat updater rollback failed:', restore_exc)
            with _CLOCKCHAT_UPDATE_LOCK:
                _CLOCKCHAT_UPDATE_STATE.update({
                    'status': 'error',
                    'message': 'Update could not be installed. Your current version is unchanged.',
                    'error': str(exc)[:180],
                })
        finally:
            if temp_path and os.path.exists(temp_path):
                try:
                    os.remove(temp_path)
                except Exception:
                    pass

    threading.Thread(target=worker, name='ClockChatUpdateDownload', daemon=True).start()

class _ClockChatUpdateWindow:
    def __init__(self, version, download_url, changelog=''):
        global _CLOCKCHAT_UPDATE_WINDOW
        _CLOCKCHAT_UPDATE_WINDOW = self
        self._download_url = download_url
        self._version = version
        self._started = False
        x, y = _screen_center(460, 270)
        self._root = bui.containerwidget(
            parent=_overlay_parent(), position=(x, y), size=(460, 270),
            scale=1.0, color=(0.16, 0.16, 0.19),
            transition='in_scale', claim_outside_clicks=True,
        )
        bui.textwidget(
            parent=self._root, position=(30, 218), size=(400, 30),
            text='ClockChat Update Available', scale=1.0,
            color=(1, 1, 1), h_align='center', v_align='center',
        )
        self._status = bui.textwidget(
            parent=self._root, position=(28, 166), size=(404, 40),
            text='Version ' + version + ' is available.', scale=0.78,
            color=(0.85, 0.9, 1), h_align='center', v_align='center',
        )
        self._details = bui.textwidget(
            parent=self._root, position=(35, 112), size=(390, 48),
            text=changelog[:220], scale=0.62, color=(0.8, 0.8, 0.8),
            h_align='center', v_align='center',
        )
        self._download_btn = bw(
            parent=self._root, position=(48, 48), size=(170, 42),
            button_type='square', label='Download Update', text_scale=0.72,
            color=(0.16, 0.42, 0.28), textcolor=(1, 1, 1), autoselect=True,
            on_activate_call=bui.WeakCall(self._download),
        )
        self._later_btn = bw(
            parent=self._root, position=(242, 48), size=(170, 42),
            button_type='square', label='Later', text_scale=0.78,
            color=(0.28, 0.30, 0.36), textcolor=(1, 1, 1), autoselect=True,
            on_activate_call=bui.WeakCall(self._close),
        )
        self._timer = None

    def _download(self):
        if self._started:
            return
        self._started = True
        bui.buttonwidget(
            edit=self._download_btn, label='Cancel',
            on_activate_call=bui.WeakCall(self._cancel), enabled=True,
        )
        bui.buttonwidget(edit=self._later_btn, enabled=False)
        bui.textwidget(edit=self._status, text='Downloading update... 0%')
        _clockchat_start_update_download(self._download_url, self._version)
        self._timer = bui.AppTimer(0.2, self._tick, repeat=True)

    def _cancel(self):
        with _CLOCKCHAT_UPDATE_LOCK:
            if _CLOCKCHAT_UPDATE_STATE.get('status') == 'downloading':
                _CLOCKCHAT_UPDATE_STATE['cancel_requested'] = True
        bui.buttonwidget(edit=self._download_btn, label='Cancelling...', enabled=False)
        bui.textwidget(edit=self._status, text='Cancelling download...')

    def _tick(self):
        with _CLOCKCHAT_UPDATE_LOCK:
            state = dict(_CLOCKCHAT_UPDATE_STATE)
        status = state.get('status')
        if status == 'downloading':
            total = state.get('total') or 0
            downloaded = state.get('downloaded') or 0
            if total:
                percent = min(99, int(downloaded * 100 / total))
                progress = 'Downloading update... ' + str(percent) + '%'
            else:
                progress = 'Downloading update... ' + format(downloaded / 1048576.0, '.2f') + ' MB'
            bui.textwidget(edit=self._status, text=progress)
        elif status == 'complete':
            bui.textwidget(edit=self._status, text=state.get('message', 'Please restart the game to complete the update.'))
            bui.textwidget(edit=self._details, text='Backup saved as .backup')
            bui.buttonwidget(edit=self._download_btn, label='Downloaded', enabled=False)
            if self._timer is not None:
                self._timer = None
        elif status == 'cancelled':
            bui.textwidget(edit=self._status, text='Download cancelled.')
            bui.buttonwidget(
                edit=self._download_btn, label='Download Update',
                on_activate_call=bui.WeakCall(self._download), enabled=True,
            )
            bui.buttonwidget(edit=self._later_btn, enabled=True)
            self._started = False
            if self._timer is not None:
                self._timer = None
        elif status == 'error':
            message = state.get('message', 'Update failed.')
            detail = state.get('error', '')
            bui.textwidget(edit=self._status, text=message)
            bui.textwidget(edit=self._details, text=detail)
            bui.buttonwidget(
                edit=self._download_btn, label='Retry',
                on_activate_call=bui.WeakCall(self._download), enabled=True,
            )
            bui.buttonwidget(edit=self._later_btn, enabled=True)
            self._started = False
            if self._timer is not None:
                self._timer = None

    def _close(self):
        global _CLOCKCHAT_UPDATE_WINDOW
        _CLOCKCHAT_UPDATE_WINDOW = None
        try:
            bui.containerwidget(edit=self._root, transition='out_scale')
        except Exception:
            pass


def _clockchat_any_settings_panel_open():
    """Return True when any registered ClockChat settings panel is visible."""
    try:
        for panel in list(_cc_fullscreen_panels):
            root = getattr(panel, '_root', None)
            if root is not None and root.exists():
                return True
    except Exception:
        pass
    # Keep compatibility with the main settings window if it has not yet
    # been added to the shared panel registry.
    try:
        root = getattr(_settings_window, '_root', None)
        return root is not None and root.exists()
    except Exception:
        return False


def _clockchat_open_update_window(version, download_url, changelog=''):
    global _CLOCKCHAT_UPDATE_WINDOW, _CLOCKCHAT_PENDING_UPDATE
    try:
        print('ClockChat updater: UI callback received for version ' + str(version) + '.')
        # Do not interrupt gameplay or unrelated screens. Show the update as
        # soon as any ClockChat settings page is open.
        if not _clockchat_any_settings_panel_open():
            print('ClockChat updater: settings panel not detected; keeping update pending.')
            _CLOCKCHAT_PENDING_UPDATE = (version, download_url, changelog)
            return
        if _CLOCKCHAT_UPDATE_WINDOW is not None:
            return
        _CLOCKCHAT_PENDING_UPDATE = None
        _CLOCKCHAT_UPDATE_WINDOW = None
        print('ClockChat updater: opening update window.')
        _ClockChatUpdateWindow(version, download_url, changelog)
    except Exception as exc:
        print('ClockChat update window error:', exc)


def _clockchat_show_pending_update():
    global _CLOCKCHAT_PENDING_UPDATE
    if not _clockchat_any_settings_panel_open() or _CLOCKCHAT_PENDING_UPDATE is None:
        return
    pending = _CLOCKCHAT_PENDING_UPDATE
    _CLOCKCHAT_PENDING_UPDATE = None
    _clockchat_open_update_window(*pending)


def _clockchat_schedule_update_check():
    """Check once per app session, triggered when the app starts."""
    global _CLOCKCHAT_UPDATE_CHECK_STARTED
    with _CLOCKCHAT_UPDATE_LOCK:
        if _CLOCKCHAT_UPDATE_CHECK_STARTED or _CLOCKCHAT_UPDATE_CHECK_DONE:
            print('ClockChat updater: check already started or completed.')
            return
        _CLOCKCHAT_UPDATE_CHECK_STARTED = True
    print('ClockChat updater: scheduling background check.')
    try:
        threading.Thread(
            target=_clockchat_check_update_worker,
            name='ClockChatUpdateCheck', daemon=True,
        ).start()
    except Exception as exc:
        with _CLOCKCHAT_UPDATE_LOCK:
            _CLOCKCHAT_UPDATE_CHECK_STARTED = False
        print('ClockChat update scheduler error:', exc)


# ---------------------------------------------------------------------------
# Plugin.
# ---------------------------------------------------------------------------

# ba_meta export plugin
class ClockChatModNew(Plugin):
    def has_settings_ui(self) -> bool:
        """Tell BombSquad's plugin settings screen this mod has settings."""
        return True

    def show_settings_ui(self, source_widget) -> None:
        """Open ClockChat's settings from the plugin-list settings button."""
        _open_settings()

    def _set_network_status_disabled(self):
        _set_network_status('online', None, 'Network Status disabled')

    def on_app_running(self) -> None:
        global _weather_next_due
        # Re-read the persistent selection at runtime too; this covers cases
        # where the module was imported before the app's user-directory state
        # was fully initialized.
        _load_settings()
        # Persist any legacy migration (for example the old Iran Khvah value)
        # immediately so it cannot return on the next reload.
        _save_settings()

        # Fetch immediately at app start using the persisted city/refresh values.
        token = _bump_weather_token()
        settings = _current_settings()
        with _weather_lock:
            _weather_data['location_name'] = (_city_search_alias(settings.get('city_name') or 'رشت') or _english_city_fallback(settings.get('city_name') or 'رشت'))
        _set_weather_timer_due(settings['refresh_seconds'])
        _start_weather_fetch(settings['city_query'], token)

        # Poll the due time frequently; the actual network request still runs
        # only when the user-selected refresh interval has elapsed.
        self._weather_scheduler = bui.AppTimer(
            0.25,
            _weather_refresh_tick,
            repeat=True,
        )
        if _coerce_bool((settings.get('network_status') or {}).get('enabled', True), True):
            _set_network_status('connecting', None, 'Initial network check')
            _start_network_probe()
            self._network_status_scheduler = bui.AppTimer(
                30.0, _start_network_probe, repeat=True)
        else:
            self._set_network_status_disabled()

        # Check for ClockChat updates once at app startup. Any available
        # update stays pending until the main ClockChat settings panel opens.
        _clockchat_schedule_update_check()

