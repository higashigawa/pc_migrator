# -*- coding: utf-8 -*-
"""
PC移行ツール  -  旧PCで「退避」、新PCで「復元」
------------------------------------------------------------
対象OS : Windows 10 / 11
要件   : Python 3.10 以上（標準ライブラリのみ）
配布   : pyinstaller --onefile --noconsole --name PCMigrator pc_migrator.py

退避データの構成:
  PCMigrate_<PC名>_<ユーザー>_<日時>/
    manifest.json        … 復元時に読む目録
    report.txt           … 棚卸しレポート（手動対応チェックリスト付き）
    errors.txt           … コピー失敗など
    backup_log.txt / restore_log_*.txt
    files/UserFolders/…  … デスクトップ・ドキュメント等
    files/Custom/…       … 追加フォルダ
    files/Browser/…      … Chrome/Edge ブックマーク、Firefox バックアップ
    files/Outlook/…      … 署名、PST
    settings/*.json      … プリンタ・ネットワークドライブ・環境変数・アプリ一覧
    settings/wifi/*.xml  … Wi-Fi プロファイル
    settings/certs/*     … 個人証明書（PFX はパスワード保護）
    settings/taskband.reg / files/Taskbar/ … タスクバーのピン留め
    files/StickyNotes/   … 付箋（plum.sqlite）
    settings/desktop_icons.json … デスクトップのアイコン配置
    settings/winget.json … winget のアプリ一覧（新PCで一括インストール）
    files/IME/UserDict/  … Microsoft IME ユーザー辞書
    verify.txt           … コピー後の検証結果
    settings/zones.json / settings/proxy.json … インターネットオプションのサイト登録・プロキシ
"""
from __future__ import annotations

import base64
import ctypes
import datetime as dt
import hashlib
import json
import os
import queue
import re
import shutil
import sqlite3
import stat
import subprocess
import sys
import threading
import time
import traceback
import tkinter as tk
from tkinter import filedialog, messagebox, scrolledtext, simpledialog, ttk
from urllib.request import pathname2url

IS_WIN = os.name == "nt"
if IS_WIN:
    import winreg
    from ctypes import wintypes

APP_NAME = "PC移行ツール"
APP_VER = "1.2.0"
MANIFEST = "manifest.json"
CHUNK = 4 * 1024 * 1024
NO_WINDOW = 0x08000000 if IS_WIN else 0

# ファイル属性
ATTR_READONLY = 0x1
ATTR_HIDDEN = 0x2
ATTR_SYSTEM = 0x4
ATTR_ARCHIVE = 0x20
ATTR_NORMAL = 0x80
KEEP_ATTRS = ATTR_READONLY | ATTR_HIDDEN | ATTR_SYSTEM | ATTR_ARCHIVE
ATTR_REPARSE = 0x400
ATTR_OFFLINE = 0x1000
ATTR_RECALL_ON_OPEN = 0x40000
ATTR_RECALL_ON_DATA = 0x400000
CLOUD_ATTRS = ATTR_OFFLINE | ATTR_RECALL_ON_OPEN | ATTR_RECALL_ON_DATA
# ジャンクション / シンボリックリンク（辿らない）。OneDrive のクラウド reparse は辿る
LINK_TAGS = {0xA0000003, 0xA000000C}

SKIP_FILES = {"thumbs.db"}
VIRTUAL_PORTS = {"PORTPROMPT:", "SHRFAX:", "NUL:", "XPSPORT:"}

# (User Shell Folders の値名, 表示名, 退避フォルダ名 兼 既定フォルダ名)
SHELL_FOLDERS = [
    ("Desktop", "デスクトップ", "Desktop"),
    ("Personal", "ドキュメント", "Documents"),
    ("My Pictures", "ピクチャ", "Pictures"),
    ("My Video", "ビデオ", "Videos"),
    ("My Music", "ミュージック", "Music"),
    ("{374DE290-123F-4565-9164-39C4925E467B}", "ダウンロード", "Downloads"),
    ("Favorites", "お気に入り", "Favorites"),
]

STICKY_DIR = r"%LOCALAPPDATA%\Packages\Microsoft.MicrosoftStickyNotes_8wekyb3d8bbwe\LocalState"
STICKY_EXE = "Microsoft.Notes.exe"
TASKBAR_DIR = r"%APPDATA%\Microsoft\Internet Explorer\Quick Launch\User Pinned\TaskBar"
TASKBAND_KEY = r"HKCU\Software\Microsoft\Windows\CurrentVersion\Explorer\Taskband"

INET_KEY = r"Software\Microsoft\Windows\CurrentVersion\Internet Settings"
ZONEMAP_KEY = INET_KEY + r"\ZoneMap"
POL_INET_KEY = r"Software\Policies\Microsoft\Windows\CurrentVersion\Internet Settings"
ZONE_NAMES = {1: "ローカルイントラネット", 2: "信頼済みサイト"}
ZONE_FLAGS = ("IntranetName", "UNCAsIntranet", "AutoDetect", "ProxyBypass")
PROXY_VALUES = ("ProxyEnable", "ProxyServer", "ProxyOverride", "AutoConfigURL")

IME_DICT_DIR = r"%APPDATA%\Microsoft\IME\15.0\IMEJP\UserDict"
IME_DICT_FILE = "imjp15cu.dic"
IME_TOOL = r"%SystemRoot%\System32\IME\IMEJP\IMJPDCT.EXE"
GOOGLE_IME_DICT = r"%USERPROFILE%\AppData\LocalLow\Google\Google Japanese Input\user_dictionary.db"

CHROMIUM = [
    ("Chrome", r"%LOCALAPPDATA%\Google\Chrome\User Data", "chrome.exe"),
    ("Edge", r"%LOCALAPPDATA%\Microsoft\Edge\User Data", "msedge.exe"),
]

RESTORE_CATS = [
    ("user_folders", "ユーザーフォルダ"),
    ("custom", "追加フォルダ"),
    ("chromium", "Chrome / Edge ブックマーク（既存はバックアップして置換）"),
    ("firefox", "Firefox ブックマーク（デスクトップに展開）"),
    ("outlook_signatures", "Outlook 署名"),
    ("pst", "Outlook PST ファイル"),
    ("printers", "プリンタ（共有プリンタを再接続・既定を設定）"),
    ("netdrives", "ネットワークドライブ"),
    ("wifi", "Wi-Fi プロファイル"),
    ("env", "ユーザー環境変数（既存は上書きせず、Path は追記）"),
    ("zones", "ローカルイントラネット・信頼済みサイトのサイト"),
    ("proxy", "プロキシ設定（現在の設定は置き換え）"),
    ("sticky", "付箋（既存はバックアップして置換）"),
    ("certs", "個人証明書（PFX をインポート）"),
    ("taskbar", "タスクバーのピン留め（最後にエクスプローラーを再起動）"),
    ("ime", "IME ユーザー辞書（ユーザー辞書ツールで取り込み）"),
    ("winget", "アプリの一括インストール（winget・時間がかかります）"),
    ("desktop_icons", "デスクトップのアイコン配置（最後に適用）"),
]

POLICIES = [
    ("newer", "新しい場合のみ上書き（推奨）"),
    ("skip", "既存ファイルは上書きしない"),
    ("always", "常に上書き"),
]

CHECKLIST = [
    "ブラウザの保存パスワード・Cookie（暗号化されており移行不可 → ブラウザ同期 or CSV エクスポート）",
    "アプリ本体の再インストールとライセンス認証（アプリ一覧を参照）",
    "ローカル / TCP-IP プリンタのドライバ導入と再作成",
    "Outlook のアカウント設定と PST の再接続（ファイル → 開く/エクスポート → Outlook データファイルを開く）",
    "証明書: 秘密鍵をエクスポートできないもの（TPM 保護・Intune/SCEP 配布など）は再発行",
    "VPN クライアント・資格情報マネージャー",
    "WinHTTP プロキシ（システム全体・要管理者）: report の内容を見て必要なら netsh winhttp で設定",
    "GPO で配布されているサイト登録・プロキシは、新PCがドメイン参加すれば自動で適用される",
    "タスクバーのピン留めの表示確認（アプリ未インストールだとアイコンが欠ける）",
    "スタートメニューのピン留め / 既定のアプリ",
    "退避データ（特に Wi-Fi キー・PST）は作業後に削除、または暗号化ドライブで保管",
]

PS_PRINTERS = r"""
$p = @(Get-Printer | Select-Object Name,@{n='Type';e={"$($_.Type)"}},PortName,DriverName,Shared,ShareName,ComputerName)
$ports = @(Get-PrinterPort | Select-Object Name,PrinterHostAddress)
$def = (Get-CimInstance Win32_Printer -Filter "Default=TRUE").Name
[pscustomobject]@{printers=$p; ports=$ports; default=$def} | ConvertTo-Json -Depth 4 -Compress
"""


# ------------------------------------------------------------------ utils
class Cancelled(Exception):
    pass


def now_stamp() -> str:
    return dt.datetime.now().strftime("%Y%m%d_%H%M%S")


def fmt_size(n: float) -> str:
    for u in ("B", "KB", "MB", "GB"):
        if n < 1024:
            return f"{n:.0f} {u}" if u == "B" else f"{n:.1f} {u}"
        n /= 1024
    return f"{n:.2f} TB"


def lp(path: str) -> str:
    """260文字超のパス対策（\\\\?\\ プレフィックス）"""
    if not IS_WIN:
        return path
    path = os.path.abspath(path)
    if path.startswith("\\\\?\\"):
        return path
    if path.startswith("\\\\"):
        return "\\\\?\\UNC\\" + path[2:]
    return "\\\\?\\" + path


def set_attrs(path: str, attrs: int) -> bool:
    """ファイル/フォルダの属性を設定（隠し・システム・読み取り専用・アーカイブ）"""
    if not IS_WIN:
        return True
    try:
        f = ctypes.windll.kernel32.SetFileAttributesW
        f.argtypes = [wintypes.LPCWSTR, wintypes.DWORD]
        f.restype = wintypes.BOOL
        return bool(f(lp(path), attrs or ATTR_NORMAL))
    except Exception:  # noqa: BLE001
        return False


def norm(p: str) -> str:
    return os.path.normcase(os.path.abspath(p)).rstrip("\\/")


def is_under(child: str, parent: str) -> bool:
    c, p = norm(child), norm(parent)
    return c == p or c.startswith(p + os.sep)


def replace_ci(s: str, old: str, new: str) -> str:
    return re.sub(re.escape(old), lambda _m: new, s, flags=re.IGNORECASE) if old else s


def as_list(x):
    if x is None:
        return []
    return x if isinstance(x, list) else [x]


def dec(b: bytes) -> str:
    if not b:
        return ""
    try:
        return b.decode("utf-8")
    except UnicodeDecodeError:
        return b.decode("cp932", "replace")


def run_cmd(args, timeout=120):
    """args は list か str（netsh のように独自クォートが必要なものは str で渡す）"""
    try:
        cp = subprocess.run(args, stdin=subprocess.DEVNULL, capture_output=True,
                            timeout=timeout, creationflags=NO_WINDOW)
        return cp.returncode, (dec(cp.stdout) + dec(cp.stderr)).strip()
    except Exception as e:  # noqa: BLE001
        return -1, str(e)


def run_ps(script: str, timeout=180):
    pre = ("$ProgressPreference='SilentlyContinue';"
           "[Console]::OutputEncoding=[System.Text.Encoding]::UTF8;")
    enc = base64.b64encode((pre + script).encode("utf-16-le")).decode("ascii")
    try:
        cp = subprocess.run(
            ["powershell.exe", "-NoProfile", "-NonInteractive",
             "-ExecutionPolicy", "Bypass", "-EncodedCommand", enc],
            stdin=subprocess.DEVNULL, capture_output=True,
            timeout=timeout, creationflags=NO_WINDOW)
        return cp.returncode, dec(cp.stdout).strip(), dec(cp.stderr).strip()
    except Exception as e:  # noqa: BLE001
        return -1, "", str(e)


def ps_quote(s: str) -> str:
    return "'" + s.replace("'", "''") + "'"


def is_admin() -> bool:
    try:
        return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:  # noqa: BLE001
        return False


def is_running(exe: str) -> bool:
    _, out = run_cmd(["tasklist", "/FI", f"IMAGENAME eq {exe}", "/NH"])
    return exe.lower() in out.lower()


def wjson(path, obj):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(obj, f, ensure_ascii=False, indent=2)


def rjson(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def write_text(path, lines):
    with open(path, "w", encoding="utf-8-sig", newline="\r\n") as f:
        f.write("\n".join(lines) + "\n")


# --------------------------------------------------------------- registry
def reg_values(root, path, view=0) -> dict:
    out = {}
    try:
        with winreg.OpenKey(root, path, 0, winreg.KEY_READ | view) as k:
            i = 0
            while True:
                try:
                    name, val, typ = winreg.EnumValue(k, i)
                except OSError:
                    break
                out[name] = (val, typ)
                i += 1
    except OSError:
        pass
    return out


def reg_subkeys(root, path, view=0) -> list:
    res = []
    try:
        with winreg.OpenKey(root, path, 0, winreg.KEY_READ | view) as k:
            i = 0
            while True:
                try:
                    res.append(winreg.EnumKey(k, i))
                except OSError:
                    break
                i += 1
    except OSError:
        pass
    return res


def rv(vals: dict, name: str, default=""):
    return vals.get(name, (default, None))[0]


# -------------------------------------------------------------- discovery
def shell_folder(value_name: str, default_name: str) -> str:
    vals = reg_values(winreg.HKEY_CURRENT_USER,
                      r"Software\Microsoft\Windows\CurrentVersion\Explorer\User Shell Folders")
    if value_name in vals:
        return os.path.expandvars(vals[value_name][0])
    return os.path.join(os.environ.get("USERPROFILE", ""), default_name)


def is_onedrive(path: str) -> bool:
    for k in ("OneDrive", "OneDriveCommercial", "OneDriveConsumer"):
        r = os.environ.get(k)
        if r and is_under(path, r):
            return True
    return "onedrive" in path.lower()


def system_info() -> dict:
    cv = reg_values(winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Microsoft\Windows NT\CurrentVersion")
    build = str(rv(cv, "CurrentBuildNumber"))
    prod = str(rv(cv, "ProductName"))
    if build.isdigit() and int(build) >= 22000:
        prod = prod.replace("Windows 10", "Windows 11")
    return {
        "computer": os.environ.get("COMPUTERNAME", ""),
        "user": os.environ.get("USERNAME", ""),
        "domain": os.environ.get("USERDOMAIN", ""),
        "profile": os.environ.get("USERPROFILE", ""),
        "os": f"{prod} {rv(cv, 'DisplayVersion')} (build {build})",
    }


def chromium_profiles(user_data: str):
    res = []
    if os.path.isdir(user_data):
        for name in sorted(os.listdir(user_data)):
            if name == "Default" or name.startswith("Profile "):
                bm = os.path.join(user_data, name, "Bookmarks")
                if os.path.isfile(bm):
                    res.append((name, bm))
    return res


def firefox_profiles():
    base = os.path.expandvars(r"%APPDATA%\Mozilla\Firefox\Profiles")
    res = []
    if os.path.isdir(base):
        for name in sorted(os.listdir(base)):
            bb = os.path.join(base, name, "bookmarkbackups")
            if os.path.isdir(bb) and os.listdir(bb):
                res.append((name, bb))
    return res


def find_psts():
    dirs = [os.path.expandvars(r"%LOCALAPPDATA%\Microsoft\Outlook"),
            os.path.join(shell_folder("Personal", "Documents"), "Outlook Files")]
    res = []
    for d in dirs:
        if os.path.isdir(d):
            for name in os.listdir(d):
                p = os.path.join(d, name)
                if name.lower().endswith(".pst") and os.path.isfile(p):
                    res.append(p)
    return res


def network_drives():
    res = []
    for letter in reg_subkeys(winreg.HKEY_CURRENT_USER, "Network"):
        v = reg_values(winreg.HKEY_CURRENT_USER, "Network\\" + letter)
        if rv(v, "RemotePath"):
            res.append({"letter": letter.upper(), "path": rv(v, "RemotePath"),
                        "user": rv(v, "UserName")})
    return res


def user_env():
    vals = reg_values(winreg.HKEY_CURRENT_USER, "Environment")
    return [{"name": n, "value": v, "type": t} for n, (v, t) in vals.items()
            if t in (winreg.REG_SZ, winreg.REG_EXPAND_SZ)]


def installed_apps():
    key = r"SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall"
    seen = {}
    for root, view in ((winreg.HKEY_LOCAL_MACHINE, winreg.KEY_WOW64_64KEY),
                       (winreg.HKEY_LOCAL_MACHINE, winreg.KEY_WOW64_32KEY),
                       (winreg.HKEY_CURRENT_USER, 0)):
        for sub in reg_subkeys(root, key, view):
            v = reg_values(root, key + "\\" + sub, view)
            name = str(rv(v, "DisplayName")).strip()
            if not name or rv(v, "SystemComponent", 0) == 1 or "ParentKeyName" in v:
                continue
            seen.setdefault(name.lower(), {
                "name": name,
                "version": str(rv(v, "DisplayVersion")),
                "publisher": str(rv(v, "Publisher")),
            })
    return sorted(seen.values(), key=lambda a: a["name"].lower())


def broadcast_env_change():
    try:
        f = ctypes.windll.user32.SendMessageTimeoutW
        f.argtypes = [wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPCWSTR,
                      wintypes.UINT, wintypes.UINT, ctypes.POINTER(ctypes.c_size_t)]
        res = ctypes.c_size_t()
        f(0xFFFF, 0x001A, 0, "Environment", 0x0002, 5000, ctypes.byref(res))
    except Exception:  # noqa: BLE001
        pass


# ------------------------------------------------- 付箋 / タスクバー / 証明書
def backup_sticky(out_dir, rep) -> int | None:
    """付箋 DB を SQLite のバックアップ API で整合性のあるスナップショットとして保存。
    戻り値: 付箋の件数（不明なら -1）、データなしなら None"""
    ls = os.path.expandvars(STICKY_DIR)
    src = os.path.join(ls, "plum.sqlite")
    if not os.path.isfile(src):
        rep.log("付箋: データなし")
        return None
    os.makedirs(out_dir, exist_ok=True)
    dst = os.path.join(out_dir, "plum.sqlite")
    try:
        s = sqlite3.connect("file:" + pathname2url(src) + "?mode=ro", uri=True)
        d = sqlite3.connect(dst)
        with d:
            s.backup(d)
        s.close()
        d.close()
        method = "SQLite スナップショット"
    except sqlite3.Error as e:
        rep.log(f"付箋: スナップショット失敗（{e}）→ ファイルコピーで退避")
        if os.path.exists(dst):
            os.remove(dst)
        for suf in ("", "-wal", "-shm"):
            if os.path.exists(src + suf):
                shutil.copy2(src + suf, dst + suf)
        method = "ファイルコピー"
    count = -1
    try:
        c = sqlite3.connect("file:" + pathname2url(dst) + "?mode=ro", uri=True)
        count = c.execute("SELECT COUNT(*) FROM Note").fetchone()[0]
        c.close()
    except sqlite3.Error:
        pass
    rep.log(f"付箋: 退避完了（{method}、{count if count >= 0 else '?'} 件）")
    return count


def restore_sticky(src_dir, rep):
    ls = os.path.expandvars(STICKY_DIR)
    if not os.path.isdir(ls):
        rep.log("【要対応】付箋アプリを一度起動して閉じてから、付箋だけ再度復元してください")
        return
    if is_running(STICKY_EXE):
        rep.log("⚠ 付箋アプリが起動中のためスキップ（終了して再実行してください）")
        return
    ts = now_stamp()
    for suf in ("", "-wal", "-shm"):
        cur = os.path.join(ls, "plum.sqlite" + suf)
        if os.path.exists(cur):
            os.replace(cur, f"{cur}.pcm_bak_{ts}")
    for suf in ("", "-wal", "-shm"):
        s = os.path.join(src_dir, "plum.sqlite" + suf)
        if os.path.exists(s):
            shutil.copy2(s, os.path.join(ls, "plum.sqlite" + suf))
    rep.log(f"付箋: 復元完了（既存は plum.sqlite*.pcm_bak_{ts} として保存）")


def start_explorer():
    if is_admin():  # 昇格したままシェルを起動しないよう、権限を落として起動
        rc, _ = run_cmd(["runas", "/trustlevel:0x20000", "explorer.exe"])
        if rc == 0:
            return
    subprocess.Popen(["explorer.exe"])


# ---------------------------------------------------------------- winget
ANSI_RE = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")


def winget_lines(text: str) -> list[str]:
    """winget の出力からスピナー・進捗バーを除いた行"""
    out = []
    for line in ANSI_RE.sub("", text).replace("\r", "\n").split("\n"):
        t = line.strip()
        if not t or set(t) <= set("-\\|/ █▒░"):
            continue
        if re.match(r"^[█▒░\s]+", t) and re.search(r"(KB|MB|GB|%)\s*$", t):
            continue
        if not out or out[-1] != t:
            out.append(t)
    return out


def winget_ok() -> bool:
    rc, _ = run_cmd(["winget", "--version"], timeout=60)
    return rc == 0


def winget_packages(data) -> list:
    res = []
    for src in data.get("Sources", []):
        name = src.get("SourceDetails", {}).get("Name", "")
        for p in src.get("Packages", []):
            res.append({"id": p.get("PackageIdentifier", ""), "source": name})
    return res


def winget_export(path, rep):
    if not winget_ok():
        rep.log("⚠ winget が使えないためアプリ一覧の書き出しをスキップ（Microsoft Store の「アプリ インストーラー」を更新）")
        return None
    rc, out = run_cmd(["winget", "export", "-o", path, "--accept-source-agreements",
                       "--disable-interactivity"], timeout=900)
    try:
        pkgs = winget_packages(rjson(path))
    except (OSError, ValueError):
        rep.log(f"⚠ winget export に失敗: {' / '.join(winget_lines(out))[:300]}")
        return None
    msgs = winget_lines(out)
    rep.log(f"winget: {len(pkgs)} 個のアプリを書き出し")
    return {"rel": "settings/winget.json", "packages": pkgs, "messages": msgs}


def winget_import(src_json, ids, out_json, rep, cancel):
    rep.status("winget でアプリをインストール中…（時間がかかります）")
    if not winget_ok():
        rep.log("【要対応】winget が使えません。Microsoft Store で「アプリ インストーラー」を更新して、"
                "アプリの一括インストールだけ再度復元してください")
        return
    data = rjson(src_json)
    want = set(ids)
    for src in data.get("Sources", []):
        src["Packages"] = [p for p in src.get("Packages", []) if p.get("PackageIdentifier") in want]
    data["Sources"] = [s_ for s_ in data.get("Sources", []) if s_["Packages"]]
    wjson(out_json, data)
    rep.log(f"winget: {len(want)} 個のアプリをインストールします（インストール済みのものは自動でスキップ）")
    proc = subprocess.Popen(
        ["winget", "import", "-i", out_json, "--accept-package-agreements",
         "--accept-source-agreements", "--ignore-unavailable", "--ignore-versions",
         "--disable-interactivity"],
        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        creationflags=NO_WINDOW)
    try:
        for raw in iter(proc.stdout.readline, b""):
            if cancel.is_set():
                proc.terminate()
                raise Cancelled()
            for line in winget_lines(dec(raw)):
                rep.log("  winget: " + line)
                rep.status("winget: " + line[:80])
        rc = proc.wait()
    finally:
        if proc.poll() is None:
            proc.kill()
    rep.log(f"winget: 完了（終了コード {rc}）" if rc == 0 else
            f"⚠ winget: 一部失敗の可能性（終了コード {rc}）。ログで失敗したアプリを確認してください")


# ------------------------------------------------ デスクトップのアイコン配置
LVM_GETITEMCOUNT = 0x1004
LVM_SETITEMPOSITION32 = 0x1031
LVM_GETITEMPOSITION = 0x1010
LVM_GETITEMTEXTW = 0x1073
LVM_GETITEMSPACING = 0x1033
LVS_AUTOARRANGE = 0x0100
DESKTOP_BAG = r"Software\Microsoft\Windows\Shell\Bags\1\Desktop"

if IS_WIN:
    class LVITEMW(ctypes.Structure):
        _fields_ = [("mask", wintypes.UINT), ("iItem", ctypes.c_int), ("iSubItem", ctypes.c_int),
                    ("state", wintypes.UINT), ("stateMask", wintypes.UINT),
                    ("pszText", ctypes.c_void_p), ("cchTextMax", ctypes.c_int),
                    ("iImage", ctypes.c_int), ("lParam", ctypes.c_ssize_t),
                    ("iIndent", ctypes.c_int), ("iGroupId", ctypes.c_int),
                    ("cColumns", wintypes.UINT), ("puColumns", ctypes.c_void_p),
                    ("piColFmt", ctypes.c_void_p), ("iGroup", ctypes.c_int)]


class DesktopListView:
    """エクスプローラーのデスクトップ（SysListView32）をプロセス越しに操作する。
    アイコンの表示名と座標を読み書きする（DesktopOK と同じ方式）。"""
    BUF = 4096

    def __init__(self):
        if ctypes.sizeof(ctypes.c_void_p) != 8 and os.environ.get("PROCESSOR_ARCHITEW6432"):
            raise RuntimeError("64bit 版の Python / exe で実行してください（32bit ではデスクトップを操作できません）")
        u, k = ctypes.windll.user32, ctypes.windll.kernel32
        self.u, self.k = u, k
        u.FindWindowW.restype = wintypes.HWND
        u.FindWindowW.argtypes = [wintypes.LPCWSTR, wintypes.LPCWSTR]
        u.FindWindowExW.restype = wintypes.HWND
        u.FindWindowExW.argtypes = [wintypes.HWND, wintypes.HWND, wintypes.LPCWSTR, wintypes.LPCWSTR]
        u.SendMessageW.restype = ctypes.c_ssize_t
        u.SendMessageW.argtypes = [wintypes.HWND, wintypes.UINT, ctypes.c_size_t, ctypes.c_ssize_t]
        u.GetWindowLongW.restype = ctypes.c_long
        u.GetWindowLongW.argtypes = [wintypes.HWND, ctypes.c_int]
        u.GetClientRect.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.RECT)]
        u.GetWindowThreadProcessId.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.DWORD)]
        u.InvalidateRect.argtypes = [wintypes.HWND, ctypes.c_void_p, wintypes.BOOL]
        u.ClientToScreen.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.POINT)]
        k.OpenProcess.restype = wintypes.HANDLE
        k.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
        k.VirtualAllocEx.restype = ctypes.c_void_p
        k.VirtualAllocEx.argtypes = [wintypes.HANDLE, ctypes.c_void_p, ctypes.c_size_t,
                                     wintypes.DWORD, wintypes.DWORD]
        k.VirtualFreeEx.argtypes = [wintypes.HANDLE, ctypes.c_void_p, ctypes.c_size_t, wintypes.DWORD]
        k.ReadProcessMemory.argtypes = [wintypes.HANDLE, ctypes.c_void_p, ctypes.c_void_p,
                                        ctypes.c_size_t, ctypes.POINTER(ctypes.c_size_t)]
        k.WriteProcessMemory.argtypes = [wintypes.HANDLE, ctypes.c_void_p, ctypes.c_void_p,
                                         ctypes.c_size_t, ctypes.POINTER(ctypes.c_size_t)]
        k.CloseHandle.argtypes = [wintypes.HANDLE]

        self.lv = self.find()
        if not self.lv:
            raise RuntimeError("デスクトップのアイコン領域が見つかりません")
        pid = wintypes.DWORD()
        u.GetWindowThreadProcessId(self.lv, ctypes.byref(pid))
        self.proc = k.OpenProcess(0x0008 | 0x0010 | 0x0020 | 0x0400, False, pid.value)
        if not self.proc:
            raise RuntimeError("エクスプローラーのプロセスを開けません")
        self.mem = k.VirtualAllocEx(self.proc, None, self.BUF, 0x3000, 0x04)
        if not self.mem:
            k.CloseHandle(self.proc)
            raise RuntimeError("エクスプローラー内にメモリを確保できません")

    def find(self):
        u = self.u
        defview = u.FindWindowExW(u.FindWindowW("Progman", None), None, "SHELLDLL_DefView", None)
        w = None
        while not defview:  # 壁紙スライドショー等では WorkerW の下にある
            w = u.FindWindowExW(None, w, "WorkerW", None)
            if not w:
                return None
            defview = u.FindWindowExW(w, None, "SHELLDLL_DefView", None)
        return u.FindWindowExW(defview, None, "SysListView32", None)

    def close(self):
        if getattr(self, "mem", None):
            self.k.VirtualFreeEx(self.proc, self.mem, 0, 0x8000)
            self.mem = None
        if getattr(self, "proc", None):
            self.k.CloseHandle(self.proc)
            self.proc = None

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    def _write(self, off, data: bytes):
        n = ctypes.c_size_t()
        self.k.WriteProcessMemory(self.proc, self.mem + off, data, len(data), ctypes.byref(n))

    def _read(self, off, size) -> bytes:
        buf = ctypes.create_string_buffer(size)
        n = ctypes.c_size_t()
        self.k.ReadProcessMemory(self.proc, self.mem + off, buf, size, ctypes.byref(n))
        return buf.raw[:n.value]

    def count(self) -> int:
        return self.u.SendMessageW(self.lv, LVM_GETITEMCOUNT, 0, 0)

    def size(self):
        r = wintypes.RECT()
        self.u.GetClientRect(self.lv, ctypes.byref(r))
        return r.right - r.left, r.bottom - r.top

    def spacing(self):
        v = self.u.SendMessageW(self.lv, LVM_GETITEMSPACING, 0, 0)
        return v & 0xFFFF, (v >> 16) & 0xFFFF

    def origin(self):
        """リストビューのクライアント座標 (0,0) のスクリーン座標"""
        pt = wintypes.POINT(0, 0)
        self.u.ClientToScreen(self.lv, ctypes.byref(pt))
        return pt.x, pt.y

    def auto_arrange(self) -> bool:
        return bool(self.u.GetWindowLongW(self.lv, -16) & LVS_AUTOARRANGE)

    def text(self, i) -> str:
        item = LVITEMW()
        hdr = ctypes.sizeof(LVITEMW)
        item.iSubItem = 0
        item.pszText = self.mem + hdr
        item.cchTextMax = (self.BUF - hdr) // 2 - 1
        self._write(0, bytes(item))
        n = self.u.SendMessageW(self.lv, LVM_GETITEMTEXTW, i, self.mem)
        return self._read(hdr, n * 2).decode("utf-16-le", "replace")

    def pos(self, i):
        self.u.SendMessageW(self.lv, LVM_GETITEMPOSITION, i, self.mem)
        pt = wintypes.POINT.from_buffer_copy(self._read(0, ctypes.sizeof(wintypes.POINT)))
        return pt.x, pt.y

    def set_pos(self, i, x, y):
        self._write(0, bytes(wintypes.POINT(x, y)))
        self.u.SendMessageW(self.lv, LVM_SETITEMPOSITION32, i, self.mem)

    def items(self):
        return [(self.text(i), *self.pos(i)) for i in range(self.count())]

    def redraw(self):
        self.u.InvalidateRect(self.lv, None, True)


def desktop_icon_size():
    v = reg_values(winreg.HKEY_CURRENT_USER, DESKTOP_BAG)
    return rv(v, "IconSize", None)


def use_physical_pixels():
    """このスレッドを Per-Monitor DPI 対応にし、エクスプローラーと同じ物理ピクセル座標で扱う"""
    try:
        f = ctypes.windll.user32.SetThreadDpiAwarenessContext
        f.restype = ctypes.c_void_p
        f.argtypes = [ctypes.c_void_p]
        f(ctypes.c_void_p(-4))  # DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2
    except Exception:  # noqa: BLE001
        pass


if IS_WIN:
    class MONITORINFO(ctypes.Structure):
        _fields_ = [("cbSize", wintypes.DWORD), ("rcMonitor", wintypes.RECT),
                    ("rcWork", wintypes.RECT), ("dwFlags", wintypes.DWORD)]


def monitors(origin):
    """モニター一覧（作業領域をデスクトップのクライアント座標で）。主モニターが先頭、残りは左上から順"""
    res = []
    proto = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HMONITOR, wintypes.HDC,
                               ctypes.POINTER(wintypes.RECT), wintypes.LPARAM)
    gmi = ctypes.windll.user32.GetMonitorInfoW
    gmi.argtypes = [wintypes.HMONITOR, ctypes.POINTER(MONITORINFO)]
    ox, oy = origin

    def cb(hmon, _hdc, _rc, _lp):
        mi = MONITORINFO()
        mi.cbSize = ctypes.sizeof(MONITORINFO)
        if gmi(hmon, ctypes.byref(mi)):
            w = mi.rcWork
            res.append({"work": [w.left - ox, w.top - oy, w.right - ox, w.bottom - oy],
                        "primary": bool(mi.dwFlags & 1)})
        return True

    ctypes.windll.user32.EnumDisplayMonitors(None, None, proto(cb), 0)
    res.sort(key=lambda m: (not m["primary"], m["work"][0], m["work"][1]))
    return res


def monitor_of(mons, x, y):
    for i, m in enumerate(mons):
        l, t, r, b = m["work"]
        if l <= x < r and t <= y < b:
            return i
    # 作業領域外（タスクバー上など）は一番近いモニター
    def dist(m):
        l, t, r, b = m["work"]
        return max(l - x, 0, x - r) + max(t - y, 0, y - b)
    return min(range(len(mons)), key=lambda i: dist(mons[i])) if mons else 0


def icon_key(name: str) -> str:
    n = name.strip().lower()
    # Windows スポットライトの項目は OS のビルドで表示名が変わる
    if n.startswith("この写真") or n.startswith("learn about this"):
        return "__spotlight__"
    return n


def median(vals, default):
    vals = sorted(vals)
    return vals[len(vals) // 2] if vals else default


def capture_desktop_icons(rep):
    use_physical_pixels()
    with DesktopListView() as dv:
        w, h = dv.size()
        cx, cy = dv.spacing()
        mons = monitors(dv.origin())
        icons = []
        for n, x, y in dv.items():
            mi = monitor_of(mons, x, y)
            l, t = mons[mi]["work"][:2] if mons else (0, 0)
            icons.append({"name": n, "x": x, "y": y, "mon": mi,
                          "col": round((x - l) / cx) if cx else 0,
                          "row": round((y - t) / cy) if cy else 0})
        data = {"version": 2, "width": w, "height": h, "spacing": [cx, cy], "monitors": mons,
                "auto_arrange": dv.auto_arrange(), "icon_size": desktop_icon_size(), "icons": icons}
    rep.log(f"デスクトップのアイコン配置: {len(icons)} 個（モニター {len(mons)} 台、間隔 {cx}×{cy}）")
    if data["auto_arrange"]:
        rep.log("※ 旧PCは「アイコンの自動整列」がオンです（配置は Windows 任せ）")
    return data


def upgrade_layout(data):
    """v1.1.0 で保存したデータ（座標のみ）から列・行を推定する"""
    if data.get("version", 1) >= 2:
        return data
    icons = data.get("icons", [])

    def step(vals):
        u = sorted(set(vals))
        d = [b - a for a, b in zip(u, u[1:]) if b - a > 10]
        return min(d) if d else 0

    cy = step([i["y"] for i in icons]) or 100
    cx = step([i["x"] for i in icons]) or cy
    for i in icons:
        i.update(mon=0, col=round(i["x"] / cx), row=round(i["y"] / cy))
    data.update(spacing=[cx, cy], monitors=[{"work": [0, 0, data.get("width", 0),
                                                       data.get("height", 0)], "primary": True}])
    return data


def wait_desktop(timeout=30):
    """デスクトップのアイコン数が落ち着くまで待つ（復元直後・エクスプローラー再起動後）"""
    end = time.monotonic() + timeout
    last, stable = -1, 0
    while time.monotonic() < end:
        try:
            with DesktopListView() as dv:
                n = dv.count()
        except RuntimeError:
            n = -1
        if n >= 0 and n == last:
            stable += 1
            if stable >= 4:
                return True
        else:
            stable = 0
        last = n
        time.sleep(0.5)
    return False


def apply_desktop_icons(data, rep):
    """旧PCの「モニター・列・行」を新PCのグリッドに当てはめて配置する。
    画面サイズ・アイコン間隔・DPI・モニター台数が違っても並び順を保つ。"""
    rep.status("デスクトップのアイコン配置を適用中…")
    use_physical_pixels()
    data = upgrade_layout(data)
    if not wait_desktop():
        rep.log("⚠ デスクトップの準備ができないため、アイコン配置をスキップしました")
        return
    with DesktopListView() as dv:
        if dv.auto_arrange():
            rep.log("【要対応】新PCで「アイコンの自動整列」がオンのため配置を適用できません。"
                    "デスクトップを右クリック → 表示 → 自動整列をオフにして、この項目だけ再度復元してください")
            return
        ncx, ncy = dv.spacing()
        mons = monitors(dv.origin()) or [{"work": [0, 0, *dv.size()], "primary": True}]
        cur = dv.items()

        # 新PCのグリッドの余白（アイコン左上と作業領域の差）を現在のアイコンから求める
        ocx, ocy = data["spacing"]
        rels = []
        for _n, x, y in cur:
            l, t = mons[monitor_of(mons, x, y)]["work"][:2]
            rels.append(((x - l) % ncx, (y - t) % ncy))
        # 現在のアイコンがなければ旧PCの余白を間隔の比率で換算
        omons = data.get("monitors") or [{"work": [0, 0, 0, 0]}]
        oxs, oys = [], []
        for ic in data.get("icons", []):
            l, t = omons[min(ic.get("mon", 0), len(omons) - 1)]["work"][:2]
            oxs.append((ic["x"] - l) % ocx)
            oys.append((ic["y"] - t) % ocy)
        mx = median([r[0] for r in rels], round(median(oxs, 0) * ncx / ocx))
        my = median([r[1] for r in rels], round(median(oys, 0) * ncy / ocy))

        def grid(mi):
            l, t, r, b = mons[mi]["work"]
            return max(1, (r - l - mx) // ncx), max(1, (b - t - my) // ncy)

        def to_xy(mi, c, r):
            l, t = mons[mi]["work"][:2]
            return l + mx + c * ncx, t + my + r * ncy

        old_mons = len(data.get("monitors") or [1])
        if old_mons > len(mons):
            rep.log(f"旧PCはモニター {old_mons} 台、新PCは {len(mons)} 台です。"
                    "足りないモニターのアイコンは主モニターの空きに配置します")

        saved = {}
        for ic in sorted(data.get("icons", []), key=lambda i: (i.get("mon", 0), i["col"], i["row"])):
            saved.setdefault(icon_key(ic["name"]), []).append(ic)

        taken = set()
        plan = {}      # 新PCのアイテム番号 → (モニター, 列, 行)
        pending = []   # 希望位置に置けない（はみ出し・重複・モニターなし）もの
        missing = []
        others = []    # 旧PCになかった新PCのアイコン
        for i, (name, x, y) in enumerate(cur):
            lst = saved.get(icon_key(name))
            if not lst:
                others.append((i, x, y))
                continue
            ic = lst.pop(0)
            mi = ic.get("mon", 0)
            c, r = ic["col"], ic["row"]
            if mi >= len(mons):
                pending.append((i, 0, 0, 0))
                continue
            cols, rows = grid(mi)
            if 0 <= c < cols and 0 <= r < rows and (mi, c, r) not in taken:
                plan[i] = (mi, c, r)
                taken.add((mi, c, r))
            else:
                pending.append((i, mi, min(c, cols - 1), min(r, rows - 1)))
        for lst in saved.values():
            missing += [ic["name"] for ic in lst]

        # 旧PCになかったアイコンは今の位置のまま。ただし配置先と重なる場合は退かす
        for i, x, y in others:
            mi = monitor_of(mons, x, y)
            l, t = mons[mi]["work"][:2]
            cell = (mi, round((x - l - mx) / ncx), round((y - t - my) / ncy))
            if cell in taken:
                pending.append((i, *cell))
            else:
                taken.add(cell)

        def nearest_free(mi, c, r):
            cols, rows = grid(mi)
            best = None
            for cc in range(cols):
                for rr in range(rows):
                    if (mi, cc, rr) in taken:
                        continue
                    d = (cc - c) ** 2 + (rr - r) ** 2
                    if best is None or d < best[0]:
                        best = (d, cc, rr)
            return (mi, best[1], best[2]) if best else None

        bumped = 0
        for i, mi, c, r in pending:
            cell = nearest_free(mi, c, r) or nearest_free(0, c, r)
            if cell:
                plan[i] = cell
                taken.add(cell)
                bumped += 1

        for i, (mi, c, r) in plan.items():
            dv.set_pos(i, *to_xy(mi, c, r))
        dv.redraw()

    rep.log(f"デスクトップのアイコン配置: {len(plan)} 個を配置"
            f"（間隔 {ocx}×{ocy} → {ncx}×{ncy}、モニター {old_mons} → {len(mons)} 台）")
    if bumped:
        rep.log(f"※ 画面に収まらない・重なるアイコン {bumped} 個は近くの空きに配置しました")
    if missing:
        rep.log(f"※ 新PCのデスクトップにないため配置できなかったアイコン {len(missing)} 個: "
                + "、".join(missing[:30]) + (" …" if len(missing) > 30 else ""))
    rep.log("※ 配置は通常のサインアウト・再起動時に Windows に保存されます（強制終了すると元に戻ることがあります）")


def restore_taskbar(lnk_src, reg_file, rep):
    rep.status("タスクバーのピン留めを復元中（エクスプローラーを再起動します）…")
    dst = os.path.expandvars(TASKBAR_DIR)
    run_cmd(["taskkill", "/f", "/im", "explorer.exe"])
    time.sleep(1.5)
    try:
        n = 0
        if lnk_src and os.path.isdir(lnk_src):
            os.makedirs(dst, exist_ok=True)
            for f in os.listdir(lnk_src):
                if f.lower().endswith(".lnk"):
                    shutil.copy2(os.path.join(lnk_src, f), os.path.join(dst, f))
                    n += 1
        rep.log(f"タスクバー: ショートカット {n} 件をコピー")
        if reg_file and os.path.isfile(reg_file):
            rc, out = run_cmd(["reg", "import", reg_file])
            rep.log("タスクバー: 配置情報をインポート" if rc == 0 else f"⚠ タスクバー配置のインポート失敗: {out[:200]}")
    finally:
        start_explorer()
    rep.log("※ 未インストールのアプリや Store アプリのピンは表示されないことがあります")


def export_certs(out_dir, pw, rep) -> list:
    os.makedirs(out_dir, exist_ok=True)
    script = (f"$pw=ConvertTo-SecureString {ps_quote(pw)} -AsPlainText -Force;"
              f"$dir={ps_quote(out_dir)};" + r"""
$res=@()
foreach($c in Get-ChildItem Cert:\CurrentUser\My){
  $o=[ordered]@{thumb=$c.Thumbprint;subject=$c.Subject;issuer=$c.Issuer;
    notafter=$c.NotAfter.ToString('yyyy-MM-dd');haskey=$c.HasPrivateKey;file='';result=''}
  if($c.HasPrivateKey){
    try{ Export-PfxCertificate -Cert $c -FilePath (Join-Path $dir ($c.Thumbprint+'.pfx')) -Password $pw -ErrorAction Stop | Out-Null
         $o.file=$c.Thumbprint+'.pfx'; $o.result='pfx' }
    catch{ $o.result='key-not-exportable' }
  }
  if(-not $o.file){
    try{ Export-Certificate -Cert $c -FilePath (Join-Path $dir ($c.Thumbprint+'.cer')) -ErrorAction Stop | Out-Null
         $o.file=$c.Thumbprint+'.cer'; if(-not $o.result){$o.result='cer'} }
    catch{ $o.result='failed' }
  }
  $res+=[pscustomobject]$o
}
ConvertTo-Json -InputObject @($res) -Depth 3 -Compress
""")
    rc, out, err = run_ps(script, timeout=300)
    try:
        lst = as_list(json.loads(out)) if out else []
    except ValueError:
        rep.log(f"⚠ 証明書のエクスポートに失敗: {err[:200]}")
        return []
    pfx = sum(1 for c in lst if c["result"] == "pfx")
    ng = sum(1 for c in lst if c["result"] == "key-not-exportable")
    rep.log(f"証明書: {len(lst)} 件（PFX {pfx} / 秘密鍵エクスポート不可 {ng}）")
    return lst


def import_certs(src_dir, lst, pw, rep):
    rep.status("証明書をインポート中…")
    for c in lst:
        name = c.get("subject") or c.get("thumb")
        if c.get("result") == "key-not-exportable":
            rep.log(f"【要対応】秘密鍵がエクスポート不可のため再発行が必要: {name}")
            continue
        if not str(c.get("file", "")).endswith(".pfx"):
            continue  # 秘密鍵なしの証明書は参照用に保存のみ
        path = os.path.join(src_dir, c["file"])
        script = (f"$t={ps_quote(c['thumb'])};"
                  r"if(Test-Path ('Cert:\CurrentUser\My\' + $t)){'EXISTS'}else{"
                  f"$pw=ConvertTo-SecureString {ps_quote(pw)} -AsPlainText -Force;"
                  f"Import-PfxCertificate -FilePath {ps_quote(path)} "
                  r"-CertStoreLocation Cert:\CurrentUser\My -Password $pw -Exportable -ErrorAction Stop | Out-Null;'OK'}")
        rc, out, err = run_ps(script)
        if out.strip() == "EXISTS":
            rep.log(f"証明書: 既に存在  {name}")
        elif out.strip() == "OK":
            rep.log(f"証明書インポート: {name}（期限 {c.get('notafter')}）")
        else:
            rep.log(f"⚠ 証明書インポート失敗: {name}  {err.splitlines()[0][:150] if err else ''}")


# ------------------------------------------- インターネットオプション
def notify_inet_change():
    """WinINet に設定変更を通知（ブラウザ・アプリに即時反映）"""
    try:
        f = ctypes.windll.wininet.InternetSetOptionW
        f.argtypes = [ctypes.c_void_p, wintypes.DWORD, ctypes.c_void_p, wintypes.DWORD]
        f(None, 39, None, 0)  # INTERNET_OPTION_SETTINGS_CHANGED
        f(None, 37, None, 0)  # INTERNET_OPTION_REFRESH
    except Exception:  # noqa: BLE001
        pass


def zone_site_label(e, scheme) -> str:
    if e["key"].startswith("Ranges\\"):
        host = e.get("range", "?")
    else:
        host = ".".join(reversed(e["parts"]))
    return f"{scheme}://{host}"


def zone_sites() -> dict:
    """HKCU の ZoneMap（Domains / Ranges）からゾーン 1・2 の登録を取得"""
    H = winreg.HKEY_CURRENT_USER
    entries = []

    def walk(rel, parts):
        v = reg_values(H, ZONEMAP_KEY + "\\" + rel)
        zones = {n: val for n, (val, t) in v.items()
                 if t == winreg.REG_DWORD and val in ZONE_NAMES}
        if zones:
            e = {"key": rel, "parts": parts, "values": zones}
            if ":Range" in v:
                e["range"] = str(v[":Range"][0])
            entries.append(e)
        for sub in reg_subkeys(H, ZONEMAP_KEY + "\\" + rel):
            walk(rel + "\\" + sub, parts + [sub])

    for top in ("Domains", "Ranges"):
        for sub in reg_subkeys(H, ZONEMAP_KEY + "\\" + top):
            walk(top + "\\" + sub, [sub])

    flags = {n: val for n, (val, t) in reg_values(H, ZONEMAP_KEY).items()
             if n in ZONE_FLAGS and t == winreg.REG_DWORD}
    policy = []
    for root, scope in ((winreg.HKEY_LOCAL_MACHINE, "HKLM"), (H, "HKCU")):
        for site, (val, _t) in reg_values(root, POL_INET_KEY + r"\ZoneMapKey").items():
            policy.append({"site": site, "zone": str(val), "scope": scope})
    return {"entries": entries, "flags": flags, "policy": policy}


def restore_zones(data, rep):
    rep.status("サイトのゾーン登録を復元中…")
    H = winreg.HKEY_CURRENT_USER
    rbase = ZONEMAP_KEY + r"\Ranges"
    ranges = {}
    for sub in reg_subkeys(H, rbase):
        ranges[str(rv(reg_values(H, rbase + "\\" + sub), ":Range")).lower()] = sub
    for e in data.get("entries", []):
        if e["key"].startswith("Ranges\\"):
            r = e.get("range", "")
            sub = ranges.get(r.lower())
            if not sub:  # 既存の Range 番号と衝突しない名前を採番
                names = {x.lower() for x in reg_subkeys(H, rbase)}
                i = 1
                while f"range{i}" in names:
                    i += 1
                sub = f"Range{i}"
                ranges[r.lower()] = sub
            key = rbase + "\\" + sub
        else:
            key = ZONEMAP_KEY + "\\" + e["key"]
        with winreg.CreateKeyEx(H, key, 0, winreg.KEY_WRITE) as k:
            if e.get("range"):
                winreg.SetValueEx(k, ":Range", 0, winreg.REG_SZ, e["range"])
            for scheme, zone in e["values"].items():
                winreg.SetValueEx(k, scheme, 0, winreg.REG_DWORD, int(zone))
                rep.log(f"{ZONE_NAMES.get(int(zone), zone)}: {zone_site_label(e, scheme)}")
    if data.get("flags"):
        with winreg.CreateKeyEx(H, ZONEMAP_KEY, 0, winreg.KEY_WRITE) as k:
            for n, v in data["flags"].items():
                winreg.SetValueEx(k, n, 0, winreg.REG_DWORD, int(v))
        rep.log(f"イントラネット判定の設定: {data['flags']}")
    if data.get("policy"):
        rep.log(f"※ 元PCには GPO 配布のサイト {len(data['policy'])} 件がありました（復元対象外、GPO で適用）")
    notify_inet_change()


def proxy_settings() -> dict:
    H = winreg.HKEY_CURRENT_USER
    v = reg_values(H, INET_KEY)
    vals = {n: {"value": v[n][0], "type": v[n][1]} for n in PROXY_VALUES if n in v}
    res = {"values": vals}
    dcs = reg_values(H, INET_KEY + r"\Connections").get("DefaultConnectionSettings")
    if dcs and dcs[1] == winreg.REG_BINARY and isinstance(dcs[0], bytes):
        res["dcs"] = base64.b64encode(dcs[0]).decode("ascii")
        res["autodetect"] = len(dcs[0]) > 8 and bool(dcs[0][8] & 0x08)
    pol = {}
    for root, scope in ((winreg.HKEY_LOCAL_MACHINE, "HKLM"), (H, "HKCU")):
        for n, (val, _t) in reg_values(root, POL_INET_KEY).items():
            if n in PROXY_VALUES or n == "ProxySettingsPerUser":
                pol[f"{scope}:{n}"] = str(val)
    res["policy"] = pol
    _rc, out = run_cmd(["netsh", "winhttp", "show", "proxy"])
    res["winhttp"] = out
    return res


def proxy_summary(d) -> list[str]:
    v = {n: x["value"] for n, x in d.get("values", {}).items()}
    lines = [
        f"自動検出: {'オン' if d.get('autodetect') else 'オフ'}",
        f"セットアップスクリプト(PAC): {v.get('AutoConfigURL') or '(なし)'}",
        f"プロキシサーバー: {'使用する' if v.get('ProxyEnable') else '使用しない'}  {v.get('ProxyServer', '')}",
        f"例外: {v.get('ProxyOverride') or '(なし)'}",
    ]
    return lines


def restore_proxy(d, rep):
    rep.status("プロキシ設定を復元中…")
    H = winreg.HKEY_CURRENT_USER
    before = proxy_settings()
    rep.log("変更前のプロキシ設定: " + " / ".join(proxy_summary(before)))
    with winreg.CreateKeyEx(H, INET_KEY, 0, winreg.KEY_READ | winreg.KEY_WRITE) as k:
        for n in PROXY_VALUES:
            if n in d.get("values", {}):
                x = d["values"][n]
                winreg.SetValueEx(k, n, 0, x["type"], x["value"])
            elif n != "ProxyEnable":
                try:
                    winreg.DeleteValue(k, n)  # 元PCで未設定の値は消す（PAC の残骸など）
                except OSError:
                    pass
    if d.get("dcs"):
        with winreg.CreateKeyEx(H, INET_KEY + r"\Connections", 0, winreg.KEY_WRITE) as k:
            winreg.SetValueEx(k, "DefaultConnectionSettings", 0, winreg.REG_BINARY,
                              base64.b64decode(d["dcs"]))
    notify_inet_change()
    rep.log("プロキシ設定を復元: " + " / ".join(proxy_summary(d)))
    if d.get("policy"):
        rep.log(f"※ 元PCではポリシーでプロキシが管理されていました: {d['policy']}")


# ----------------------------------------------------------------- engine
class Reporter:
    def __init__(self, q: queue.Queue):
        self.q = q
        self.lines: list[str] = []

    def log(self, msg: str):
        line = f"{dt.datetime.now():%H:%M:%S}  {msg}"
        self.lines.append(line)
        self.q.put(("log", line))

    def status(self, s: str):
        self.q.put(("status", s))

    def progress(self, done: int, total: int):
        self.q.put(("prog", done, total))


def file_hash(path) -> str:
    h = hashlib.sha256()
    try:
        with open(lp(path), "rb") as f:
            while True:
                b = f.read(CHUNK)
                if not b:
                    break
                h.update(b)
    except OSError as e:
        return f"error:{e}"
    return h.hexdigest()


def write_verify(path, results, use_hash):
    ng = sum(len(r["problems"]) for r in results)
    L = [f"{APP_NAME} 検証結果 (v{APP_VER})  {dt.datetime.now():%Y-%m-%d %H:%M:%S}",
         f"照合方法: 有無・サイズ{'・SHA-256' if use_hash else ''}",
         f"結果: {'OK' if ng == 0 else f'NG {ng} 件'}", "=" * 64]
    for r in results:
        st = "OK" if not r["problems"] else f"NG {len(r['problems'])} 件"
        L.append(f"{r['label']}: {r['files']:,} ファイル / フォルダ {r['dirs']:,} / "
                 f"{fmt_size(r['bytes'])}  … {st}"
                 + (f"（既存を保持 {len(r['kept'])} 件）" if r["kept"] else ""))
    for r in results:
        if r["problems"] or r["kept"]:
            L += ["", f"■ {r['label']}"]
            L += [f"  {x}" for x in r["problems"]]
            L += [f"  {x}" for x in r["kept"][:500]]
            if len(r["kept"]) > 500:
                L.append(f"  … ほか {len(r['kept']) - 500} 件")
    write_text(path, L)
    return ng


def run_verify(cp, rep, jobs, use_hash):
    """jobs: (label, src, dst, kind, policy)"""
    results = []
    for label, src, dst, kind, policy in jobs:
        r = cp.verify(label, src, dst, kind, use_hash, policy)
        results.append(r)
        rep.log(f"検証: {label}  {r['files']:,} ファイル / フォルダ {r['dirs']:,}  … "
                + ("OK" if not r["problems"] else f"NG {len(r['problems'])} 件")
                + (f"（既存を保持 {len(r['kept'])} 件）" if r["kept"] else ""))
        for x in r["problems"][:10]:
            rep.log(f"    {x}")
    return results


class Copier:
    def __init__(self, rep: Reporter, cancel: threading.Event, skip_cloud=False):
        self.rep, self.cancel, self.skip_cloud = rep, cancel, skip_cloud
        self.total = self.done = 0
        self.files = self.skipped = self.cloud = 0
        self.hidden = 0  # 隠し/システム属性のファイル数（measure 時に計数）
        self.dir_attrs: dict[str, int] = {}  # 隠し等の属性を持つサブフォルダ
        self.errors: list[str] = []
        self._t = 0.0

    def check(self):
        if self.cancel.is_set():
            raise Cancelled()

    def tick(self, force=False):
        t = time.monotonic()
        if force or t - self._t > 0.2:
            self._t = t
            self.rep.progress(self.done, self.total)

    def walk(self, root, record_errors, dirs: list | None = None):
        stack = [root]
        while stack:
            self.check()
            d = stack.pop()
            try:
                with os.scandir(lp(d)) as it:
                    entries = list(it)
            except OSError as e:
                if record_errors:
                    self.errors.append(f"[読込不可] {d}: {e.strerror or e}")
                continue
            for e in entries:
                full = os.path.join(d, e.name)
                try:
                    st = e.stat(follow_symlinks=False)
                except OSError as ex:
                    if record_errors:
                        self.errors.append(f"[属性取得不可] {full}: {ex.strerror or ex}")
                    continue
                attrs = getattr(st, "st_file_attributes", 0)
                if attrs & ATTR_REPARSE and getattr(st, "st_reparse_tag", 0) in LINK_TAGS:
                    continue  # 「My Music」等のジャンクションは辿らない
                if stat.S_ISDIR(st.st_mode):
                    if dirs is not None:
                        dirs.append(full)
                    if attrs & KEEP_ATTRS & ~ATTR_ARCHIVE:
                        self.dir_attrs[full] = attrs & KEEP_ATTRS
                    stack.append(full)
                elif stat.S_ISREG(st.st_mode) and e.name.lower() not in SKIP_FILES:
                    yield full, st, bool(attrs & CLOUD_ATTRS)

    def measure(self, src, kind) -> int:
        if kind == "file":
            try:
                return os.stat(lp(src)).st_size
            except OSError:
                return 0
        total = 0
        for _, st, cloud in self.walk(src, True):
            if cloud and self.skip_cloud:
                self.cloud += 1
                continue
            if getattr(st, "st_file_attributes", 0) & (ATTR_HIDDEN | ATTR_SYSTEM):
                self.hidden += 1
            total += st.st_size
        return total

    @staticmethod
    def need_copy(st, dst, policy) -> bool:
        try:
            d = os.stat(lp(dst))
        except OSError:
            return True
        if policy == "always":
            return True
        if d.st_size == st.st_size and abs(d.st_mtime - st.st_mtime) <= 2:
            return False
        if policy == "skip":
            return False
        return st.st_mtime > d.st_mtime + 2  # newer

    def copy_file(self, src, dst, st=None, policy="always") -> bool:
        self.check()
        try:
            if st is None:
                st = os.stat(lp(src))
            if not self.need_copy(st, dst, policy):
                self.skipped += 1
                self.done += st.st_size
                self.tick()
                return False
            os.makedirs(lp(os.path.dirname(dst)), exist_ok=True)
            tmp = dst + ".pcm_part"
            if os.path.exists(lp(tmp)):
                set_attrs(tmp, ATTR_NORMAL)
            try:
                with open(lp(src), "rb") as fs, open(lp(tmp), "wb") as fd:
                    while True:
                        self.check()
                        buf = fs.read(CHUNK)
                        if not buf:
                            break
                        fd.write(buf)
                        self.done += len(buf)
                        self.tick()
                shutil.copystat(lp(src), lp(tmp))
                if os.path.exists(lp(dst)):
                    # 隠し・システム・読み取り専用のままだと置換に失敗するため一旦解除
                    if not set_attrs(dst, ATTR_NORMAL):
                        os.chmod(lp(dst), stat.S_IWRITE)
                os.replace(lp(tmp), lp(dst))
            except BaseException:
                try:
                    os.remove(lp(tmp))
                except OSError:
                    pass
                raise
            attrs = getattr(st, "st_file_attributes", 0) & KEEP_ATTRS
            if attrs & ~ATTR_ARCHIVE and not set_attrs(dst, attrs):
                self.errors.append(f"[属性設定失敗] {dst}")
            self.files += 1
            return True
        except Cancelled:
            raise
        except OSError as e:
            self.errors.append(f"[コピー失敗] {src}: {e.strerror or e}")
            return False

    def verify(self, label, src, dst, kind, use_hash=False, policy="always"):
        """コピー元とコピー先を照合（ファイルの有無・サイズ・必要ならハッシュ、フォルダの有無）"""
        res = {"label": label, "files": 0, "bytes": 0, "dirs": 0,
               "problems": [], "kept": []}
        t0 = 0.0

        def tick():
            nonlocal t0
            t = time.monotonic()
            if t - t0 > 0.3:
                t0 = t
                self.rep.status(f"検証中: {label}  {res['files']:,} ファイル")

        if kind == "file":
            try:
                pairs = [(src, os.stat(lp(src)), dst)]
            except OSError:
                pairs = []
            dirs = []
        else:
            dirs = []
            pairs = ((f, st, os.path.join(dst, os.path.relpath(f, src)))
                     for f, st, cloud in self.walk(src, False, dirs)
                     if not (cloud and self.skip_cloud))
        for f, st, d in pairs:
            self.check()
            res["files"] += 1
            res["bytes"] += st.st_size
            tick()
            rel = os.path.relpath(f, src) if kind == "dir" else os.path.basename(f)
            try:
                ds = os.stat(lp(d))
            except OSError:
                res["problems"].append(f"[なし] {rel}")
                continue
            kept = policy != "always" and abs(ds.st_mtime - st.st_mtime) > 2
            if ds.st_size != st.st_size:
                (res["kept"] if kept else res["problems"]).append(
                    f"[{'既存を保持' if kept else 'サイズ違い'}] {rel}  (元 {st.st_size:,} / 先 {ds.st_size:,})")
            elif use_hash and not kept and file_hash(f) != file_hash(d):
                res["problems"].append(f"[内容違い] {rel}")
        for dd in dirs:
            res["dirs"] += 1
            if not os.path.isdir(lp(os.path.join(dst, os.path.relpath(dd, src)))):
                res["problems"].append(f"[フォルダなし] {os.path.relpath(dd, src)}")
        return res

    def copy_tree(self, src, dst, policy="always"):
        n = b = 0
        dirs: list[str] = []
        for full, st, cloud in self.walk(src, False, dirs):
            if cloud and self.skip_cloud:
                continue
            if self.copy_file(full, os.path.join(dst, os.path.relpath(full, src)), st, policy):
                n += 1
                b += st.st_size
        # 空フォルダも含めてフォルダ構成をそのまま作成
        made = 0
        for d in dirs:
            target = os.path.join(dst, os.path.relpath(d, src))
            if not os.path.isdir(lp(target)):
                try:
                    os.makedirs(lp(target), exist_ok=True)
                    made += 1
                except OSError as e:
                    self.errors.append(f"[フォルダ作成失敗] {target}: {e.strerror or e}")
        self.dirs_total = getattr(self, "dirs_total", 0) + len(dirs)
        self.empty_dirs = getattr(self, "empty_dirs", 0) + made
        # 隠しフォルダ等の属性を付与（中身のコピー後に行う）
        for d, attrs in list(self.dir_attrs.items()):
            if is_under(d, src):
                target = os.path.join(dst, os.path.relpath(d, src))
                if os.path.isdir(lp(target)):
                    set_attrs(target, attrs)
                del self.dir_attrs[d]
        return n, b


# ----------------------------------------------------------------- backup
def do_backup(opt, rep: Reporter, cancel: threading.Event) -> str:
    info = system_info()
    dest = opt["dest"]
    man = {"tool": APP_NAME, "version": APP_VER,
           "created": dt.datetime.now().isoformat(timespec="seconds"), **info, "items": {}}
    it = man["items"]
    jobs = []  # (label, src, rel, kind)

    rep.status("退避対象を確認中…")
    if opt["folders"]:
        uf = it["user_folders"] = {}
        for key, label, en in SHELL_FOLDERS:
            if key not in opt["folders"]:
                continue
            src = shell_folder(key, en)
            if not os.path.isdir(src):
                rep.log(f"スキップ（フォルダなし）: {label}  {src}")
                continue
            if opt["skip_onedrive"] and is_onedrive(src):
                rep.log(f"スキップ（OneDrive 同期）: {label}  {src}")
                uf[key] = {"label": label, "source": src, "skipped": "OneDrive 同期"}
                continue
            rel = f"files/UserFolders/{en}"
            uf[key] = {"label": label, "source": src, "rel": rel, "folder": en}
            jobs.append((label, src, rel, "dir"))

    for i, src in enumerate(opt["custom"], 1):
        if not os.path.isdir(src):
            rep.log(f"スキップ（フォルダなし）: {src}")
            continue
        base = os.path.basename(src.rstrip("\\/")) or f"Drive_{src[0]}"
        rel = f"files/Custom/{i:02d}_{base}"
        it.setdefault("custom", []).append({"source": src, "rel": rel})
        jobs.append((f"追加: {src}", src, rel, "dir"))

    if opt["chromium"]:
        for bname, ud, _exe in CHROMIUM:
            for prof, bm in chromium_profiles(os.path.expandvars(ud)):
                rel = f"files/Browser/{bname}/{prof}/Bookmarks"
                it.setdefault("chromium", []).append({"browser": bname, "profile": prof, "rel": rel})
                jobs.append((f"{bname} ブックマーク ({prof})", bm, rel, "file"))

    if opt["firefox"]:
        for prof, bb in firefox_profiles():
            rel = f"files/Browser/Firefox/{prof}"
            it.setdefault("firefox", []).append({"profile": prof, "rel": rel})
            jobs.append((f"Firefox ブックマーク ({prof})", bb, rel, "dir"))

    if opt["sig"]:
        sig = os.path.expandvars(r"%APPDATA%\Microsoft\Signatures")
        if os.path.isdir(sig):
            it["outlook_signatures"] = {"rel": "files/Outlook/Signatures"}
            jobs.append(("Outlook 署名", sig, "files/Outlook/Signatures", "dir"))

    if opt["ime"]:
        d = os.path.expandvars(IME_DICT_DIR)
        if os.path.isfile(os.path.join(d, IME_DICT_FILE)):
            it["ime"] = {"rel": "files/IME/UserDict"}
            jobs.append(("IME ユーザー辞書", d, "files/IME/UserDict", "dir"))
        else:
            rep.log("IME ユーザー辞書: なし")
        if os.path.isfile(os.path.expandvars(GOOGLE_IME_DICT)):
            it["google_ime"] = True
            rep.log("※ Google 日本語入力のユーザー辞書があります（このツールでは未対応）")

    if opt["pst"]:
        docs = shell_folder("Personal", "Documents")
        docs_in = "rel" in it.get("user_folders", {}).get("Personal", {})
        psts = find_psts()
        if psts and is_running("outlook.exe"):
            rep.log("⚠ Outlook が起動中です。PST はロックされてコピーできない可能性があります。")
        for i, p in enumerate(psts, 1):
            ent = {"source": p}
            if docs_in and is_under(p, docs):
                ent["note"] = "ドキュメントに含めて退避"
            else:
                ent["rel"] = f"files/Outlook/PST/{i:02d}_{os.path.basename(p)}"
                jobs.append((f"PST {os.path.basename(p)}", p, ent["rel"], "file"))
            it.setdefault("pst", []).append(ent)

    if opt["taskbar"]:
        tb = os.path.expandvars(TASKBAR_DIR)
        it["taskbar"] = {}
        if os.path.isdir(tb):
            it["taskbar"]["lnk"] = "files/Taskbar/TaskBar"
            jobs.append(("タスクバーのピン留め", tb, "files/Taskbar/TaskBar", "dir"))

    for label, src, _rel, kind in jobs:
        if kind == "dir" and is_under(dest, src):
            raise RuntimeError(f"保存先が退避対象「{label}」の中にあります。外付けドライブ等を指定してください。")

    # --- サイズ計算と空き容量チェック ---
    cp = Copier(rep, cancel, skip_cloud=True)
    rep.status("サイズを計算中…")
    sizes = []
    for label, src, _rel, kind in jobs:
        s = cp.measure(src, kind)
        sizes.append(s)
        rep.log(f"対象: {label}  {fmt_size(s)}")
    cp.total = sum(sizes)
    free = shutil.disk_usage(dest).free
    if cp.total > free - 256 * 1024 * 1024:
        raise RuntimeError(f"保存先の空き容量が不足しています（必要 {fmt_size(cp.total)} / 空き {fmt_size(free)}）")
    rep.log(f"合計 {fmt_size(cp.total)}（空き {fmt_size(free)}、うち隠し/システムファイル {cp.hidden:,} 件）")

    root = os.path.join(dest, f"PCMigrate_{info['computer']}_{info['user']}_{now_stamp()}")
    os.makedirs(root)
    P = lambda rel: os.path.join(root, *rel.split("/"))  # noqa: E731
    rep.log(f"保存先: {root}")
    sdata, stats, completed = {}, [], False

    def save(key, rel, obj):
        wjson(P(rel), obj)
        it[key] = rel
        sdata[key] = obj

    try:
        # --- 設定類 ---
        if opt["printers"]:
            rep.status("プリンタ情報を取得中…")
            rc, out, err = run_ps(PS_PRINTERS)
            try:
                data = json.loads(out)
                data["printers"] = as_list(data.get("printers"))
                data["ports"] = as_list(data.get("ports"))
                save("printers", "settings/printers.json", data)
                rep.log(f"プリンタ: {len(data['printers'])} 台")
            except (ValueError, AttributeError):
                rep.log(f"⚠ プリンタ情報の取得に失敗: {err[:300]}")

        if opt["netdrives"]:
            nd = network_drives()
            save("netdrives", "settings/network_drives.json", nd)
            rep.log(f"ネットワークドライブ: {len(nd)} 件")

        if opt["wifi"]:
            rep.status("Wi-Fi プロファイルを書き出し中…")
            d = P("settings/wifi")
            os.makedirs(d, exist_ok=True)
            key = " key=clear" if opt["wifi_key"] else ""
            if opt["wifi_key"] and not is_admin():
                rep.log("⚠ 管理者でないため Wi-Fi パスワードは含まれない可能性があります")
            rc, out = run_cmd(f'netsh wlan export profile folder="{d}"{key}')
            xmls = sorted(f for f in os.listdir(d) if f.lower().endswith(".xml"))
            if xmls:
                it["wifi"] = {"rel": "settings/wifi", "profiles": xmls, "key_clear": opt["wifi_key"]}
                rep.log(f"Wi-Fi プロファイル: {len(xmls)} 件")
            else:
                rep.log(f"Wi-Fi プロファイルなし / 取得失敗: {out[:200]}")

        if opt["env"]:
            ev = user_env()
            save("env", "settings/env.json", ev)
            rep.log(f"ユーザー環境変数: {len(ev)} 件")

        if opt["winget"]:
            rep.status("winget でアプリ一覧を書き出し中…")
            wg = winget_export(P("settings/winget.json"), rep)
            if wg:
                it["winget"] = wg

        if opt["apps"]:
            apps = installed_apps()
            save("apps", "settings/apps.json", apps)
            rep.log(f"インストール済みアプリ: {len(apps)} 件")

        if opt["zones"]:
            zs = zone_sites()
            save("zones", "settings/zones.json", zs)
            rep.log(f"サイトのゾーン登録: {len(zs['entries'])} 件（GPO 配布 {len(zs['policy'])} 件）")

        if opt["proxy"]:
            px = proxy_settings()
            save("proxy", "settings/proxy.json", px)
            rep.log("プロキシ: " + " / ".join(proxy_summary(px)))

        if opt["sticky"]:
            if is_running(STICKY_EXE):
                rep.log("※ 付箋アプリが起動中です（スナップショットで退避します）")
            cnt = backup_sticky(P("files/StickyNotes"), rep)
            if cnt is not None:
                it["sticky"] = {"rel": "files/StickyNotes", "count": cnt}

        if opt["taskbar"]:
            rc, out = run_cmd(["reg", "export", TASKBAND_KEY, P("settings/taskband.reg"), "/y"])
            if rc == 0:
                it["taskbar"]["reg"] = "settings/taskband.reg"
            else:
                rep.log(f"⚠ タスクバー配置の書き出し失敗: {out[:200]}")
            if not it["taskbar"]:
                del it["taskbar"]

        if opt["desktop_icons"]:
            rep.status("デスクトップのアイコン配置を記録中…")
            try:
                save("desktop_icons", "settings/desktop_icons.json", capture_desktop_icons(rep))
            except Exception as e:  # noqa: BLE001
                rep.log(f"⚠ デスクトップのアイコン配置を取得できません: {e}")

        if opt["certs"]:
            rep.status("証明書をエクスポート中…")
            lst = export_certs(P("settings/certs"), opt["cert_pw"], rep)
            if lst:
                it["certs"] = {"rel": "settings/certs", "list": lst}

        # --- ファイルコピー ---
        for (label, src, rel, kind), size in zip(jobs, sizes):
            rep.status(f"コピー中: {label}")
            if kind == "dir":
                n, b = cp.copy_tree(src, P(rel))
            else:
                ok = cp.copy_file(src, P(rel))
                n, b = (1, size) if ok else (0, 0)
            stats.append((label, n, b))
            rep.log(f"完了: {label}  {n:,} ファイル / {fmt_size(b)}")
        cp.tick(force=True)
        if opt["verify"] and jobs:
            rep.log("-" * 40)
            vres = run_verify(cp, rep, [(lab, src, P(rel), kind, "always") for lab, src, rel, kind in jobs],
                              opt["hash"])
            ng = write_verify(P("verify.txt"), vres, opt["hash"])
            man["verify"] = {"ng": ng, "hash": opt["hash"]}
            rep.log("検証結果: すべて一致" if ng == 0 else f"⚠ 検証結果: 不一致 {ng} 件（verify.txt を確認）")
        completed = True
    finally:
        if not completed:
            man["incomplete"] = True
        try:
            wjson(P(MANIFEST), man)
            write_backup_report(P("report.txt"), man, stats, cp, sdata)
            if cp.errors:
                write_text(P("errors.txt"), cp.errors)
            write_text(P("backup_log.txt"), rep.lines)
        except OSError as e:
            rep.log(f"⚠ レポート書き込み失敗: {e}")

    v = man.get("verify")
    vtxt = "" if not v else ("\n検証: すべて一致" if v["ng"] == 0 else f"\n検証: ⚠ 不一致 {v['ng']} 件（verify.txt）")
    return (f"退避が完了しました。\n\n{cp.files:,} ファイル / {fmt_size(cp.done)}\n"
            f"エラー: {len(cp.errors)} 件{vtxt}\n\n保存先:\n{root}")


def write_backup_report(path, man, stats, cp: Copier, sdata):
    it = man["items"]
    L = []
    a = L.append
    a(f"{APP_NAME} 退避レポート (v{APP_VER})")
    a("=" * 64)
    if man.get("incomplete"):
        a("⚠ このバックアップは途中で中止されたため不完全です")
    for k, lab in (("created", "作成日時"), ("computer", "PC名"), ("domain", "ドメイン"),
                   ("user", "ユーザー"), ("os", "OS"), ("profile", "プロファイル")):
        a(f"{lab}: {man.get(k, '')}")

    a("")
    a("■ ファイル")
    for label, n, b in stats:
        a(f"  {label}: {n:,} ファイル / {fmt_size(b)}")
    for e in it.get("user_folders", {}).values():
        if e.get("skipped"):
            a(f"  {e['label']}: 除外（{e['skipped']}）  {e['source']}")
    a(f"  ※ 隠し/システムファイル {cp.hidden:,} 件を含む（属性も保持）")
    a(f"  ※ フォルダ {getattr(cp, 'dirs_total', 0):,} 個（うち空フォルダ {getattr(cp, 'empty_dirs', 0):,} 個）を作成")
    a("  ※ ジャンクション（ドキュメント内の My Music 等）はリンクのため対象外")
    if cp.cloud:
        a(f"  ※ クラウドのみ（未ダウンロード）のファイル {cp.cloud:,} 件は除外")

    v = man.get("verify")
    if v:
        a(f"  ※ コピー後の検証（{'有無・サイズ・SHA-256' if v['hash'] else '有無・サイズ'}）: "
          + ("すべて一致" if v["ng"] == 0 else f"不一致 {v['ng']} 件 → verify.txt"))

    if it.get("ime"):
        a("")
        a("■ IME ユーザー辞書: 退避済み（新PCでユーザー辞書ツールから取り込み）")
    if it.get("google_ime"):
        a("  ※ Google 日本語入力のユーザー辞書あり → Google 日本語入力の辞書ツールでエクスポートして移行")

    if it.get("winget"):
        wg = it["winget"]
        a("")
        a(f"■ winget で再インストールできるアプリ（{len(wg['packages'])} 個）")
        for p in wg["packages"]:
            a(f"  {p['id']}  [{p['source']}]")
        if wg["messages"]:
            a("  winget のメッセージ（どのソースにもないアプリ = 手動インストールが必要）:")
            for m_ in wg["messages"]:
                a(f"    {m_}")

    if it.get("pst"):
        a("")
        a("■ Outlook PST（新PCの Outlook で再接続が必要）")
        for e in it["pst"]:
            a(f"  {e['source']}" + (f"  ※{e['note']}" if e.get("note") else ""))

    pr = sdata.get("printers")
    if pr:
        ports = {p.get("Name"): p.get("PrinterHostAddress") or "" for p in pr["ports"]}
        a("")
        a("■ プリンタ")
        for p in pr["printers"]:
            mark = "  ★既定" if p.get("Name") == pr.get("default") else ""
            ip = ports.get(p.get("PortName"), "")
            a(f"  {p.get('Name')}{mark}")
            a(f"      種別:{p.get('Type')}  ドライバ:{p.get('DriverName')}  "
              f"ポート:{p.get('PortName')}" + (f" ({ip})" if ip else ""))

    if "netdrives" in sdata:
        a("")
        a("■ ネットワークドライブ")
        for d in sdata["netdrives"] or [{"letter": "-", "path": "(なし)"}]:
            a(f"  {d['letter']}:  {d['path']}")

    if it.get("wifi"):
        a("")
        a(f"■ Wi-Fi プロファイル（パスワード{'含む' if it['wifi']['key_clear'] else 'なし'}）")
        for f in it["wifi"]["profiles"]:
            a(f"  {f}")

    if "env" in sdata:
        a("")
        a("■ ユーザー環境変数")
        for e in sdata["env"]:
            a(f"  {e['name']} = {e['value']}")

    if "apps" in sdata:
        a("")
        a(f"■ インストール済みアプリ（{len(sdata['apps'])} 件）")
        for x in sdata["apps"]:
            a(f"  {x['name']}  {x['version']}  [{x['publisher']}]")

    zs = sdata.get("zones")
    if zs:
        for zone, zname in ZONE_NAMES.items():
            a("")
            a(f"■ {zname}のサイト")
            sites = [zone_site_label(e, sch) for e in zs["entries"]
                     for sch, z in e["values"].items() if z == zone]
            for x in sites or ["(なし)"]:
                a(f"  {x}")
            pol = [p["site"] for p in zs["policy"] if p["zone"] == str(zone)]
            for x in pol:
                a(f"  {x}  ※GPO配布")
        if zs["flags"]:
            a(f"  イントラネット判定: {zs['flags']}")

    px = sdata.get("proxy")
    if px:
        a("")
        a("■ プロキシ設定（ユーザー）")
        for line in proxy_summary(px):
            a(f"  {line}")
        if px.get("policy"):
            a(f"  ※ ポリシー設定あり: {px['policy']}")
        a("  WinHTTP（システム）:")
        for line in px.get("winhttp", "").splitlines():
            if line.strip():
                a(f"    {line.strip()}")

    if it.get("sticky"):
        a("")
        cnt = it["sticky"]["count"]
        a(f"■ 付箋: {cnt if cnt >= 0 else '?'} 件")

    if it.get("taskbar"):
        a("")
        a("■ タスクバーのピン留め")
        lnk = os.path.join(os.path.dirname(path), *it["taskbar"].get("lnk", "x").split("/"))
        if os.path.isdir(lnk):
            for f in sorted(os.listdir(lnk)):
                a(f"  {os.path.splitext(f)[0]}")

    di = sdata.get("desktop_icons")
    if di:
        a("")
        a(f"■ デスクトップのアイコン配置（{len(di['icons'])} 個、モニター {len(di.get('monitors', []))} 台"
          f"{'、自動整列オン' if di['auto_arrange'] else ''}）")
        for ic in sorted(di["icons"], key=lambda c: (c.get("mon", 0), c.get("col", 0), c.get("row", 0))):
            a(f"  モニター{ic.get('mon', 0) + 1} {ic.get('col', 0) + 1}列{ic.get('row', 0) + 1}行  {ic['name']}")

    if it.get("certs"):
        a("")
        a("■ 個人証明書（CurrentUser\\My）")
        lab = {"pfx": "PFX（秘密鍵付き）", "cer": "CER（秘密鍵なし）",
               "key-not-exportable": "⚠ 秘密鍵エクスポート不可 → 再発行", "failed": "⚠ 失敗"}
        for c in it["certs"]["list"]:
            a(f"  {c['subject']}")
            a(f"      発行者:{c['issuer']}  期限:{c['notafter']}  {lab.get(c['result'], c['result'])}")

    a("")
    a("■ 手動対応チェックリスト")
    for line in CHECKLIST:
        a(f"  □ {line}")

    if cp.errors:
        a("")
        a(f"■ エラー {len(cp.errors)} 件（全件は errors.txt）")
        for e in cp.errors[:30]:
            a(f"  {e}")
    write_text(path, L)


# ---------------------------------------------------------------- restore
def do_restore(opt, rep: Reporter, cancel: threading.Event) -> str:
    root, man, sel, pol = opt["src"], opt["manifest"], opt["cats"], opt["policy"]
    it = man.get("items", {})
    P = lambda rel: os.path.join(root, *rel.split("/"))  # noqa: E731
    old_prof = man.get("profile", "")
    new_prof = os.environ.get("USERPROFILE", "")
    fallback = os.path.join(shell_folder("Desktop", "Desktop"), f"移行データ_{man.get('computer', '')}")

    def remap(p):
        if old_prof and is_under(p, old_prof):
            return new_prof + p[len(old_prof):]
        return p

    def drive_ok(p):
        d = os.path.splitdrive(p)[0]
        return bool(d) and os.path.exists(d + "\\")

    jobs = []  # (label, src, dst, kind, policy)
    notes = []

    if "user_folders" in sel:
        for key, e in it.get("user_folders", {}).items():
            if "rel" in e:
                jobs.append((e["label"], P(e["rel"]), shell_folder(key, e["folder"]), "dir", pol))

    if "custom" in sel:
        for e in it.get("custom", []):
            dst = remap(e["source"])
            if not drive_ok(dst):
                dst = os.path.join(fallback, os.path.basename(e["rel"]))
                rep.log(f"元のドライブがないため退避先を変更: {e['source']} → {dst}")
            jobs.append((f"追加: {e['source']}", P(e["rel"]), dst, "dir", pol))

    if "chromium" in sel:
        for e in it.get("chromium", []):
            b = next((c for c in CHROMIUM if c[0] == e["browser"]), None)
            if not b:
                continue
            if is_running(b[2]):
                rep.log(f"⚠ {b[0]} が起動中のためブックマーク復元をスキップ（終了して再実行してください）")
                continue
            dst = os.path.join(os.path.expandvars(b[1]), e["profile"], "Bookmarks")
            if os.path.exists(dst):
                bak = f"{dst}.pcm_bak_{now_stamp()}"
                shutil.copy2(dst, bak)
                rep.log(f"既存ブックマークを退避: {bak}")
            jobs.append((f"{b[0]} ブックマーク ({e['profile']})", P(e["rel"]), dst, "file", "always"))

    if "firefox" in sel:
        for e in it.get("firefox", []):
            dst = os.path.join(fallback, "Firefox", e["profile"])
            jobs.append((f"Firefox ブックマーク ({e['profile']})", P(e["rel"]), dst, "dir", pol))
        if it.get("firefox"):
            notes.append("Firefox: ブックマーク → ブックマークを管理 → インポートとバックアップ → 復元 → "
                         f"ファイルを選択 で {fallback}\\Firefox 内の .jsonlz4 を指定")

    if "ime" in sel and it.get("ime"):
        d = os.path.join(fallback, "IME辞書")
        jobs.append(("IME ユーザー辞書", P(it["ime"]["rel"]), d, "dir", "always"))
        dic = os.path.join(d, IME_DICT_FILE)
        notes.append("IME: タスクバーの「あ」を右クリック → 単語の追加 → ユーザー辞書ツール → "
                     f"ツール → 「Microsoft IME 辞書からの登録」で {dic} を選択")
        opt["post_ime"] = dic

    if "outlook_signatures" in sel and it.get("outlook_signatures"):
        jobs.append(("Outlook 署名", P(it["outlook_signatures"]["rel"]),
                     os.path.expandvars(r"%APPDATA%\Microsoft\Signatures"), "dir", pol))

    if "pst" in sel:
        for e in it.get("pst", []):
            if "rel" not in e:
                continue
            dst = remap(e["source"])
            if not drive_ok(dst):
                dst = os.path.join(fallback, "PST", os.path.basename(e["source"]))
            jobs.append((f"PST {os.path.basename(dst)}", P(e["rel"]), dst, "file", pol))
            notes.append(f"Outlook: 「Outlook データファイルを開く」で接続 → {dst}")
        for e in it.get("pst", []):
            if "rel" not in e and "user_folders" in sel:
                notes.append(f"Outlook: 「Outlook データファイルを開く」で接続 → {remap(e['source'])}")
        if any("rel" in e for e in it.get("pst", [])) and is_running("outlook.exe"):
            rep.log("⚠ Outlook が起動中です。PST が上書きできない場合は終了して再実行してください。")

    cp = Copier(rep, cancel)
    completed = False
    vng = None
    try:
        rep.status("サイズを計算中…")
        sizes = [cp.measure(src, kind) for _l, src, _d, kind, _p in jobs]
        cp.total = sum(sizes)
        if jobs:
            free = shutil.disk_usage(new_prof or "C:\\").free
            rep.log(f"復元対象 合計 {fmt_size(cp.total)}（空き {fmt_size(free)}）")
            if cp.total > free - 1024 ** 3:
                raise RuntimeError(f"空き容量が不足しています（必要 {fmt_size(cp.total)} / 空き {fmt_size(free)}）")

        for label, src, dst, kind, policy in jobs:
            rep.status(f"復元中: {label}")
            if kind == "dir":
                n, b = cp.copy_tree(src, dst, policy)
                rep.log(f"完了: {label}  {n:,} ファイル / {fmt_size(b)}  → {dst}")
            else:
                ok = cp.copy_file(src, dst, policy=policy)
                rep.log(f"{'完了' if ok else 'スキップ'}: {label}  → {dst}")
        cp.tick(force=True)
        if opt.get("verify") and jobs:
            rep.log("-" * 40)
            vres = run_verify(cp, rep, jobs, opt.get("hash"))
            vfile = os.path.join(root, f"verify_restore_{now_stamp()}.txt")
            vng = write_verify(vfile, vres, opt.get("hash"))
            rep.log("検証結果: すべて一致" if vng == 0 else f"⚠ 検証結果: 不一致 {vng} 件（{vfile}）")

        if "printers" in sel and it.get("printers"):
            restore_printers(rjson(P(it["printers"])), rep)
        if "netdrives" in sel and it.get("netdrives"):
            restore_netdrives(rjson(P(it["netdrives"])), rep)
        if "wifi" in sel and it.get("wifi"):
            rep.status("Wi-Fi プロファイルを追加中…")
            d = P(it["wifi"]["rel"])
            for f in sorted(os.listdir(d)):
                if f.lower().endswith(".xml"):
                    cp.check()
                    rc, out = run_cmd(f'netsh wlan add profile filename="{os.path.join(d, f)}" user=current')
                    rep.log(f"Wi-Fi 追加: {f}" if rc == 0 else f"⚠ Wi-Fi 追加失敗: {f}  {out[:200]}")
        if "env" in sel and it.get("env"):
            restore_env(rjson(P(it["env"])), old_prof, new_prof, rep)
        if "zones" in sel and it.get("zones"):
            restore_zones(rjson(P(it["zones"])), rep)
        if "proxy" in sel and it.get("proxy"):
            restore_proxy(rjson(P(it["proxy"])), rep)
        if "sticky" in sel and it.get("sticky"):
            restore_sticky(P(it["sticky"]["rel"]), rep)
        if "certs" in sel and it.get("certs"):
            import_certs(P(it["certs"]["rel"]), it["certs"]["list"], opt.get("cert_pw", ""), rep)
        if "winget" in sel and it.get("winget") and opt.get("winget_ids"):
            winget_import(P(it["winget"]["rel"]), opt["winget_ids"],
                          os.path.join(root, f"winget_selected_{now_stamp()}.json"), rep, cancel)
        if "taskbar" in sel and it.get("taskbar"):
            tb = it["taskbar"]
            restore_taskbar(P(tb["lnk"]) if tb.get("lnk") else None,
                            P(tb["reg"]) if tb.get("reg") else None, rep)
        if "desktop_icons" in sel and it.get("desktop_icons"):
            try:
                apply_desktop_icons(rjson(P(it["desktop_icons"])), rep)
            except Exception as e:  # noqa: BLE001
                rep.log(f"⚠ デスクトップのアイコン配置に失敗: {e}")
        completed = True
    finally:
        rep.log("-" * 40)
        rep.log(f"コピー {cp.files:,} / スキップ {cp.skipped:,} / エラー {len(cp.errors)}"
                + ("" if completed else "  （中断）"))
        for e in cp.errors[:50]:
            rep.log(e)
        for n in notes:
            rep.log("【要対応】" + n)
        try:
            write_text(os.path.join(root, f"restore_log_{now_stamp()}.txt"), rep.lines + cp.errors[50:])
        except OSError:
            pass

    vtxt = "" if vng is None else ("\n検証: すべて一致" if vng == 0 else f"\n検証: ⚠ 不一致 {vng} 件")
    return (f"復元が完了しました。\n\nコピー {cp.files:,} / スキップ {cp.skipped:,} / "
            f"エラー {len(cp.errors)}{vtxt}\n\n手動対応はログと report.txt を確認してください。")


def restore_printers(data, rep: Reporter):
    rep.status("プリンタを再接続中…")
    _rc, out, _err = run_ps("Get-Printer | Select-Object -ExpandProperty Name | ConvertTo-Json -Compress")
    try:
        existing = {str(n).lower() for n in as_list(json.loads(out))} if out else set()
    except ValueError:
        existing = set()
    for p in as_list(data.get("printers")):
        name = str(p.get("Name", ""))
        if name.lower() in existing:
            rep.log(f"プリンタ: 既に存在  {name}")
            continue
        if p.get("Type") == "Connection" or name.startswith("\\\\"):
            rc, _o, err = run_ps(f"Add-Printer -ConnectionName {ps_quote(name)}", timeout=300)
            rep.log(f"プリンタ接続: {name}" if rc == 0 else f"⚠ プリンタ接続失敗: {name}  {err[:200]}")
        elif str(p.get("PortName", "")).upper() not in VIRTUAL_PORTS:
            rep.log(f"【要対応】プリンタ手動作成: {name}  ドライバ:{p.get('DriverName')}  ポート:{p.get('PortName')}")
    d = data.get("default")
    if d:
        script = ("$n=" + ps_quote(d) + ";"
                  "$p=Get-CimInstance Win32_Printer | Where-Object { $_.Name -eq $n };"
                  "if($p){ Invoke-CimMethod -InputObject $p -MethodName SetDefaultPrinter | Out-Null; 'OK' }"
                  "else{ 'NF' }")
        _rc, out, _err = run_ps(script)
        rep.log(f"既定のプリンタを設定: {d}" if out.strip() == "OK" else f"⚠ 既定プリンタ未設定（見つからない）: {d}")


def restore_netdrives(data, rep: Reporter):
    rep.status("ネットワークドライブを再割り当て中…")
    if is_admin():
        rep.log("※ 管理者権限で実行中のため、ドライブはサインインし直すまでエクスプローラーに表示されない場合があります")
    for d in data:
        letter = d["letter"].rstrip(":") + ":"
        if os.path.exists(letter + "\\"):
            rep.log(f"ネットワークドライブ: {letter} は使用中のためスキップ（{d['path']}）")
            continue
        rc, out = run_cmd(["net", "use", letter, d["path"], "/persistent:yes"])
        rep.log(f"ネットワークドライブ: {letter} → {d['path']}" if rc == 0
                else f"⚠ 割り当て失敗: {letter} → {d['path']}  {out[:200]}")


def restore_env(data, old_prof, new_prof, rep: Reporter):
    rep.status("ユーザー環境変数を復元中…")
    cur = reg_values(winreg.HKEY_CURRENT_USER, "Environment")
    cur_l = {n.lower(): n for n in cur}
    with winreg.CreateKeyEx(winreg.HKEY_CURRENT_USER, "Environment", 0,
                            winreg.KEY_READ | winreg.KEY_WRITE) as k:
        for e in data:
            name, typ = e["name"], e["type"]
            val = replace_ci(str(e["value"]), old_prof, new_prof)
            if name.lower() == "path":
                real = cur_l.get("path", name)
                now = str(cur[real][0]) if real in cur else ""
                parts = [x for x in now.split(";") if x]
                have = {x.lower().rstrip("\\") for x in parts}
                add = [x for x in val.split(";") if x and x.lower().rstrip("\\") not in have]
                if add:
                    winreg.SetValueEx(k, real, 0, winreg.REG_EXPAND_SZ, ";".join(parts + add))
                    rep.log(f"環境変数 Path に追記: {';'.join(add)}")
            elif name.lower() in cur_l:
                rep.log(f"環境変数: 既存のためスキップ  {name}")
            else:
                winreg.SetValueEx(k, name, 0, typ, val)
                rep.log(f"環境変数: {name} = {val}")
    broadcast_env_change()


# --------------------------------------------------------------------- UI
class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(f"{APP_NAME}  v{APP_VER}")
        self.geometry("940x860")
        self.minsize(820, 720)
        self.q: queue.Queue = queue.Queue()
        self.cancel = threading.Event()
        self.worker: threading.Thread | None = None
        self.manifest = None
        self._build()
        self.protocol("WM_DELETE_WINDOW", self._on_close)
        self.after(100, self._poll)

    # ---------- layout
    def _build(self):
        info = system_info()
        top = ttk.Frame(self, padding=(10, 8, 10, 0))
        top.pack(fill="x")
        adm = "管理者: はい" if is_admin() else "管理者: いいえ"
        ttk.Label(top, text=f"PC: {info['computer']}    ユーザー: {info['domain']}\\{info['user']}"
                            f"    {info['os']}    {adm}").pack(side="left")
        if not is_admin():
            ttk.Button(top, text="管理者として再起動", command=self._elevate).pack(side="right")

        self.nb = ttk.Notebook(self)
        self.nb.pack(fill="x", padx=10, pady=8)
        self._build_backup(ttk.Frame(self.nb, padding=10))
        self._build_restore(ttk.Frame(self.nb, padding=10))

        bottom = ttk.Frame(self, padding=(10, 0, 10, 10))
        bottom.pack(fill="both", expand=True)
        pr = ttk.Frame(bottom)
        pr.pack(fill="x")
        self.pb = ttk.Progressbar(pr, mode="determinate", maximum=1000)
        self.pb.pack(side="left", fill="x", expand=True)
        self.pct = ttk.Label(pr, text="", width=34, anchor="e")
        self.pct.pack(side="left", padx=6)
        self.b_cancel = ttk.Button(pr, text="中止", command=self.cancel.set, state="disabled")
        self.b_cancel.pack(side="left")
        self.stat = ttk.Label(bottom, text="待機中")
        self.stat.pack(fill="x", pady=(4, 2))
        self.log = scrolledtext.ScrolledText(bottom, height=12, font=("MS Gothic", 10))
        self.log.pack(fill="both", expand=True)

    def _build_backup(self, f):
        self.nb.add(f, text="  退避（旧PC）  ")
        row = ttk.Frame(f)
        row.pack(fill="x")
        ttk.Label(row, text="保存先:").pack(side="left")
        self.dest = tk.StringVar()
        ttk.Entry(row, textvariable=self.dest).pack(side="left", fill="x", expand=True, padx=4)
        ttk.Button(row, text="参照…", command=self._pick_dest).pack(side="left")

        cols = ttk.Frame(f)
        cols.pack(fill="both", expand=True, pady=(8, 0))
        left = ttk.Frame(cols)
        left.pack(side="left", fill="both", expand=True, padx=(0, 6))
        right = ttk.Frame(cols)
        right.pack(side="left", fill="both", expand=True)

        lf = ttk.LabelFrame(left, text="ユーザーフォルダ", padding=6)
        lf.pack(fill="x")
        self.fvars = {}
        for key, label, en in SHELL_FOLDERS:
            path = shell_folder(key, en)
            v = tk.BooleanVar(value=key != "Favorites")
            self.fvars[key] = v
            mark = "  [OneDrive]" if is_onedrive(path) else ""
            ttk.Checkbutton(lf, text=f"{label}   {path}{mark}", variable=v).pack(anchor="w")
        self.skip_od = tk.BooleanVar(value=True)
        ttk.Checkbutton(lf, text="OneDrive 同期中のフォルダは除外（新PCで再同期される）",
                        variable=self.skip_od).pack(anchor="w", pady=(4, 0))

        cf = ttk.LabelFrame(left, text="追加フォルダ（例: C:\\Work、D:\\データ）", padding=6)
        cf.pack(fill="both", expand=True, pady=(6, 0))
        self.custom = tk.Listbox(cf, height=4)
        self.custom.pack(fill="both", expand=True)
        br = ttk.Frame(cf)
        br.pack(fill="x", pady=(4, 0))
        ttk.Button(br, text="追加…", command=self._add_custom).pack(side="left")
        ttk.Button(br, text="削除", command=self._del_custom).pack(side="left", padx=4)

        self.o = {}

        def cb(parent, key, text, val=True):
            v = tk.BooleanVar(value=val)
            self.o[key] = v
            ttk.Checkbutton(parent, text=text, variable=v).pack(anchor="w")

        af = ttk.LabelFrame(right, text="アプリ設定", padding=6)
        af.pack(fill="x")
        cb(af, "chromium", "Chrome / Edge ブックマーク（全プロファイル）")
        cb(af, "firefox", "Firefox ブックマークのバックアップ")
        cb(af, "sig", "Outlook 署名")
        cb(af, "pst", "Outlook PST ファイル（OST は対象外）")
        cb(af, "sticky", "付箋（Sticky Notes）")
        cb(af, "taskbar", "タスクバーのピン留め")
        cb(af, "desktop_icons", "デスクトップのアイコン配置")
        cb(af, "ime", "IME ユーザー辞書（Microsoft IME）")

        sf = ttk.LabelFrame(right, text="環境設定の棚卸し", padding=6)
        sf.pack(fill="x", pady=(6, 0))
        cb(sf, "printers", "プリンタ一覧（共有プリンタは復元時に再接続）")
        cb(sf, "netdrives", "ネットワークドライブ")
        cb(sf, "wifi", "Wi-Fi プロファイル")
        cb(sf, "wifi_key", "   └ パスワードを平文で含める（要管理者・取扱注意）")
        cb(sf, "env", "ユーザー環境変数")
        cb(sf, "certs", "個人証明書（PFX・パスワード保護）")
        cb(sf, "zones", "ローカルイントラネット / 信頼済みサイトのサイト")
        cb(sf, "proxy", "プロキシ設定")
        cb(sf, "apps", "インストール済みアプリ一覧（レポートのみ）")
        cb(sf, "winget", "winget のアプリ一覧（新PCで一括インストール）")

        brow = ttk.Frame(f)
        brow.pack(fill="x", pady=(8, 0))
        self.bvfy = tk.BooleanVar(value=True)
        self.bhash = tk.BooleanVar(value=False)
        ttk.Checkbutton(brow, text="コピー後に検証する", variable=self.bvfy).pack(side="left")
        ttk.Checkbutton(brow, text="ハッシュ（SHA-256）でも照合（時間がかかる）",
                        variable=self.bhash).pack(side="left", padx=(12, 0))
        self.b_backup = ttk.Button(brow, text="退避を開始", command=self._start_backup)
        self.b_backup.pack(side="right")

    def _build_restore(self, f):
        self.nb.add(f, text="  復元（新PC）  ")
        row = ttk.Frame(f)
        row.pack(fill="x")
        ttk.Label(row, text="バックアップ:").pack(side="left")
        self.src = tk.StringVar()
        ttk.Entry(row, textvariable=self.src).pack(side="left", fill="x", expand=True, padx=4)
        ttk.Button(row, text="参照…", command=self._pick_src).pack(side="left")
        ttk.Button(row, text="読込", command=self._load_manifest).pack(side="left", padx=(4, 0))

        self.minfo = ttk.Label(f, text="PCMigrate_～ フォルダを選択してください", foreground="#666")
        self.minfo.pack(fill="x", pady=(6, 4))
        self.rframe = ttk.LabelFrame(f, text="復元する項目", padding=6)
        self.rframe.pack(fill="x")
        self.rvars = {}

        prow = ttk.Frame(f)
        prow.pack(fill="x", pady=(8, 0))
        ttk.Label(prow, text="既存ファイルの扱い:").pack(side="left")
        self.policy = ttk.Combobox(prow, state="readonly", width=32, values=[p[1] for p in POLICIES])
        self.policy.current(0)
        self.policy.pack(side="left", padx=4)
        self.b_restore = ttk.Button(prow, text="復元を開始", command=self._start_restore)
        self.b_restore.pack(side="right")
        vrow = ttk.Frame(f)
        vrow.pack(fill="x", pady=(6, 0))
        self.rvfy = tk.BooleanVar(value=True)
        self.rhash = tk.BooleanVar(value=False)
        ttk.Checkbutton(vrow, text="コピー後に検証する", variable=self.rvfy).pack(side="left")
        ttk.Checkbutton(vrow, text="ハッシュ（SHA-256）でも照合（時間がかかる）",
                        variable=self.rhash).pack(side="left", padx=(12, 0))

    # ---------- handlers
    def _pick_dest(self):
        d = filedialog.askdirectory(title="保存先（外付けドライブ等）を選択")
        if d:
            self.dest.set(os.path.normpath(d))

    def _pick_src(self):
        d = filedialog.askdirectory(title="PCMigrate_～ フォルダを選択")
        if d:
            self.src.set(os.path.normpath(d))
            self._load_manifest()

    def _add_custom(self):
        d = filedialog.askdirectory(title="追加で退避するフォルダ")
        if d:
            d = os.path.normpath(d)
            if d not in self.custom.get(0, "end"):
                self.custom.insert("end", d)

    def _del_custom(self):
        for i in reversed(self.custom.curselection()):
            self.custom.delete(i)

    def _load_manifest(self):
        p = os.path.join(self.src.get().strip(), MANIFEST)
        try:
            man = rjson(p)
        except Exception as e:  # noqa: BLE001
            messagebox.showerror(APP_NAME, f"manifest.json を読み込めません。\n{e}")
            return
        self.manifest = man
        for w in self.rframe.winfo_children():
            w.destroy()
        self.rvars = {}
        it = man.get("items", {})
        for key, label in RESTORE_CATS:
            val = it.get(key)
            if not val:
                continue
            detail = ""
            if key == "user_folders":
                names = [e["label"] for e in val.values() if "rel" in e]
                if not names:
                    continue
                detail = f"（{'・'.join(names)}）"
            elif key == "wifi":
                detail = f"（{len(val['profiles'])} 件）"
            elif key == "certs":
                detail = f"（{len(val['list'])} 件）"
            elif key == "winget":
                detail = f"（{len(val['packages'])} 個・実行前に選択）"
            elif key == "desktop_icons":
                try:
                    n = len(rjson(os.path.join(self.src.get().strip(), *val.split("/")))["icons"])
                    detail = f"（{n} 個）"
                except (OSError, ValueError, KeyError):
                    pass
            elif isinstance(val, list):
                detail = f"（{len(val)} 件）"
            v = tk.BooleanVar(value=True)
            self.rvars[key] = v
            ttk.Checkbutton(self.rframe, text=label + detail, variable=v).pack(anchor="w")
        if not self.rvars:
            ttk.Label(self.rframe, text="復元できる項目がありません").pack(anchor="w")
        warn = "    ⚠ 途中で中止されたバックアップです" if man.get("incomplete") else ""
        self.minfo.config(text=f"元PC: {man.get('computer')}   ユーザー: {man.get('user')}   "
                               f"作成: {man.get('created')}   {man.get('os')}{warn}",
                          foreground="#b00" if warn else "#000")

    def _start_backup(self):
        if self._busy():
            return
        dest = self.dest.get().strip()
        if not dest or not os.path.isdir(dest):
            messagebox.showwarning(APP_NAME, "保存先フォルダを指定してください。")
            return
        o = {k: v.get() for k, v in self.o.items()}
        opt = {
            "dest": dest,
            "folders": [k for k, v in self.fvars.items() if v.get()],
            "skip_onedrive": self.skip_od.get(),
            "custom": list(self.custom.get(0, "end")),
            **o,
        }
        opt["wifi_key"] = o["wifi"] and o["wifi_key"]
        opt["verify"], opt["hash"] = self.bvfy.get(), self.bvfy.get() and self.bhash.get()
        if opt["certs"]:
            pw = self._ask_pw("PFX を保護するパスワードを入力してください（復元時に必要）", confirm=True)
            if pw is None:
                return
            opt["cert_pw"] = pw
        if not (opt["folders"] or opt["custom"] or any(o.values())):
            messagebox.showwarning(APP_NAME, "退避する項目を選択してください。")
            return
        sysdrv = os.environ.get("SystemDrive", "C:").upper()
        if os.path.splitdrive(os.path.abspath(dest))[0].upper() == sysdrv:
            if not messagebox.askyesno(APP_NAME, f"保存先がシステムドライブ（{sysdrv}）です。\n続行しますか？"):
                return
        self._run(do_backup, opt)

    def _start_restore(self):
        if self._busy():
            return
        if not self.manifest:
            messagebox.showwarning(APP_NAME, "バックアップフォルダを読み込んでください。")
            return
        cats = [k for k, v in self.rvars.items() if v.get()]
        if not cats:
            messagebox.showwarning(APP_NAME, "復元する項目を選択してください。")
            return
        man = self.manifest
        if man.get("user") and man["user"].lower() != os.environ.get("USERNAME", "").lower():
            if not messagebox.askyesno(APP_NAME, f"退避元ユーザー（{man['user']}）と現在のユーザー"
                                                 f"（{os.environ.get('USERNAME')}）が異なります。\n続行しますか？"):
                return
        opt = {"src": self.src.get().strip(), "manifest": man, "cats": cats,
               "policy": POLICIES[self.policy.current()][0],
               "verify": self.rvfy.get(), "hash": self.rvfy.get() and self.rhash.get()}
        if "winget" in cats:
            ids = self._pick_winget(man["items"]["winget"]["packages"])
            if ids is None:
                return
            opt["winget_ids"] = ids
            if not ids:
                cats.remove("winget")
        if "certs" in cats and any(c.get("result") == "pfx" for c in man["items"]["certs"]["list"]):
            pw = self._ask_pw("退避時に設定した PFX のパスワードを入力してください")
            if pw is None:
                return
            opt["cert_pw"] = pw
        if "taskbar" in cats and not messagebox.askokcancel(
                APP_NAME, "タスクバーの復元時にエクスプローラーを再起動します。\n開いているフォルダは閉じられます。"):
            return
        self._run(do_restore, opt)

    def _pick_winget(self, pkgs):
        """インストールするアプリを選ぶ。キャンセルは None"""
        dlg = tk.Toplevel(self)
        dlg.title("winget でインストールするアプリ")
        dlg.geometry("560x520")
        dlg.transient(self)
        dlg.grab_set()
        ttk.Label(dlg, text="インストールするアプリを選んでください（Ctrl / Shift で複数選択）。\n"
                            "新PCにインストール済みのものは自動でスキップされます。",
                  padding=8).pack(fill="x")
        fr = ttk.Frame(dlg, padding=(8, 0))
        fr.pack(fill="both", expand=True)
        lb = tk.Listbox(fr, selectmode="extended", activestyle="none")
        sb = ttk.Scrollbar(fr, command=lb.yview)
        lb.config(yscrollcommand=sb.set)
        lb.pack(side="left", fill="both", expand=True)
        sb.pack(side="left", fill="y")
        for p in pkgs:
            lb.insert("end", f"{p['id']}    [{p['source']}]")
        lb.select_set(0, "end")
        cnt = ttk.Label(dlg)
        cnt.pack(anchor="w", padx=8)

        def upd(_e=None):
            cnt.config(text=f"{len(lb.curselection())} / {len(pkgs)} 個を選択中")

        lb.bind("<<ListboxSelect>>", upd)
        upd()
        result = {"ids": None}
        br = ttk.Frame(dlg, padding=8)
        br.pack(fill="x")
        ttk.Button(br, text="すべて選択", command=lambda: (lb.select_set(0, "end"), upd())).pack(side="left")
        ttk.Button(br, text="すべて解除", command=lambda: (lb.select_clear(0, "end"), upd())).pack(side="left", padx=4)

        def ok():
            result["ids"] = [pkgs[i]["id"] for i in lb.curselection()]
            dlg.destroy()

        ttk.Button(br, text="キャンセル", command=dlg.destroy).pack(side="right")
        ttk.Button(br, text="OK", command=ok).pack(side="right", padx=4)
        self.wait_window(dlg)
        return result["ids"]

    def _ask_pw(self, prompt, confirm=False):
        while True:
            pw = simpledialog.askstring(APP_NAME, prompt, show="*", parent=self)
            if pw is None:
                return None
            if not pw:
                messagebox.showwarning(APP_NAME, "パスワードを入力してください。")
                continue
            if confirm and simpledialog.askstring(APP_NAME, "確認のためもう一度入力してください",
                                                  show="*", parent=self) != pw:
                messagebox.showwarning(APP_NAME, "パスワードが一致しません。")
                continue
            return pw

    def _run(self, fn, opt):
        self.cancel.clear()
        self.log.delete("1.0", "end")
        self.pb["value"] = 0
        self.pct.config(text="")
        rep = Reporter(self.q)

        def target():
            try:
                msg = fn(opt, rep, self.cancel)
                self.q.put(("done", True, msg, opt))
            except Cancelled:
                rep.log("中止しました")
                self.q.put(("done", False, "中止しました。"))
            except Exception as e:  # noqa: BLE001
                rep.log(traceback.format_exc())
                self.q.put(("done", False, f"エラーで停止しました。\n{e}"))

        self.worker = threading.Thread(target=target, daemon=True)
        self.worker.start()
        self._set_busy(True)

    def _busy(self):
        return self.worker is not None and self.worker.is_alive()

    def _set_busy(self, busy):
        st = "disabled" if busy else "normal"
        self.b_backup.config(state=st)
        self.b_restore.config(state=st)
        self.b_cancel.config(state="normal" if busy else "disabled")

    def _poll(self):
        try:
            while True:
                m = self.q.get_nowait()
                if m[0] == "log":
                    self.log.insert("end", m[1] + "\n")
                    self.log.see("end")
                elif m[0] == "status":
                    self.stat.config(text=m[1])
                elif m[0] == "prog":
                    done, total = m[1], m[2]
                    if total:
                        self.pb["value"] = min(1000, done * 1000 / total)
                        self.pct.config(text=f"{done * 100 / total:5.1f}%  {fmt_size(done)} / {fmt_size(total)}")
                elif m[0] == "done":
                    self._set_busy(False)
                    self.stat.config(text="完了" if m[1] else "停止")
                    (messagebox.showinfo if m[1] else messagebox.showwarning)(APP_NAME, m[2])
                    post = m[3].get("post_ime") if len(m) > 3 else None
                    tool = os.path.expandvars(IME_TOOL)
                    if post and os.path.isfile(post) and os.path.isfile(tool) and messagebox.askyesno(
                            APP_NAME, "IME のユーザー辞書ツールを開きますか？\n\n"
                                      "ツール → 「Microsoft IME 辞書からの登録」で次のファイルを選ぶと、"
                                      f"旧PCの単語が追加されます。\n\n{post}"):
                        subprocess.Popen([tool])
        except queue.Empty:
            pass
        self.after(100, self._poll)

    def _elevate(self):
        if getattr(sys, "frozen", False):
            exe, params = sys.executable, ""
        else:
            exe, params = sys.executable, f'"{os.path.abspath(sys.argv[0])}"'
        r = ctypes.windll.shell32.ShellExecuteW(None, "runas", exe, params, None, 1)
        if r > 32:
            self.destroy()

    def _on_close(self):
        if self._busy():
            if not messagebox.askyesno(APP_NAME, "処理中です。中止して終了しますか？"):
                return
            self.cancel.set()
            self.worker.join(timeout=5)
        self.destroy()


def main():
    if not IS_WIN:
        print("このツールは Windows 専用です。")
        return
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:  # noqa: BLE001
        pass
    App().mainloop()


if __name__ == "__main__":
    main()
