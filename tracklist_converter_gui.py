#!/usr/bin/env python3
"""
Tracklist to CSV Converter & Downloader Pipeline - Desktop GUI
A dynamic, modern desktop utility to scrape MixesDB categories/mixes,
parse raw tracklists, and seamlessly orchestrate two-stage downloading:
  Stage 1: Search & download sequentially with SpotiFLAC (SpotBye)
  Stage 2: Automatically identify unfounds and search them on Soulseek via Sockseek CLI
"""

import sys
import os
import re
import csv
import time
import io
import json
import queue
import shutil
import asyncio
import tempfile
import threading
import subprocess
import urllib.parse
from datetime import datetime

import tkinter as tk
from tkinter import ttk, messagebox, filedialog

try:
    import requests
    from bs4 import BeautifulSoup
    from unidecode import unidecode
except ImportError as e:
    messagebox.showerror(
        "Missing Dependency",
        f"A required library is missing: {e}\nPlease install requests, beautifulsoup4, and unidecode."
    )
    sys.exit(1)

try:
    from mutagen.flac import FLAC as _MutagenFLAC
    from mutagen import MutagenError as _MutagenError
    MUTAGEN_AVAILABLE = True
except ImportError:
    MUTAGEN_AVAILABLE = False

try:
    from yt_dlp import YoutubeDL as _YoutubeDL
    from yt_dlp.utils import DownloadError as _YtdlpDownloadError, download_range_func as _download_range_func
    from shazamio import Shazam as _Shazam, RateLimited as _ShazamRateLimited
    SHAZAM_AVAILABLE = True
except ImportError:
    SHAZAM_AVAILABLE = False
    _YoutubeDL = None
    _YtdlpDownloadError = Exception
    _download_range_func = None
    _Shazam = None
    _ShazamRateLimited = Exception

# Fields that are safe to keep in FLAC Vorbis Comments (standard music metadata)
# NOTE: 'initialkey' is the standard FLAC/Vorbis key tag.
# 'key' is removed because Mixed in Key 11's ReadProprietaryKey() attempts to
# Base64-decode the Vorbis 'KEY' tag, throwing "invalid length for a Base-64 char array or string"
_FLAC_SAFE_FIELDS = {
    "title", "artist", "albumartist", "album", "date", "year",
    "genre", "tracknumber", "discnumber", "composer", "label",
    "bpm", "initialkey", "isrc", "comment", "lyrics", "description",
    "encoder", "encodedby", "replaygain_track_gain", "replaygain_track_peak",
    "replaygain_album_gain", "replaygain_album_peak", "language", "copyright",
    "organization", "location", "contact", "version", "catalognumber",
    "releasetype", "media", "script", "barcode", "asin",
    "musicbrainz_trackid", "musicbrainz_albumid", "musicbrainz_artistid",
    "musicbrainz_releasegroupid", "acoustid_id", "acoustid_fingerprint",
    "metadata_block_picture",
}

# DJ-software analysis fields that cause Mixed in Key Base64 errors
_FLAC_REMOVE_FIELDS = {
    # Non-standard duplicate key tag that crashes Mixed In Key 11 (INITIALKEY is kept)
    "key",
    "serato_markers_v2", "serato_markers_", "serato_overview",
    "serato_analysis", "serato_autogain", "serato_beatgrid",
    "serato_offsets_", "serato_playcount", "serato_video_assoc",
    "beatgrid", "cuepoints", "mixedinkey", "mixed_in_key",
    "energylevel", "energy",
    "traktor4", "traktor_audio_id",
    "virtualdj_poi", "virtualdj_bpm", "virtualdj_songanalyzed",
    "itunes_cddb_1", "itunes_cddb_tracknumber", "cddb_1", "cddb_discid",
    "musicip_puid", "musicip_fingerprint", "umid", "ufid",
}

# Enable DPI awareness on Windows for crisp high-res rendering
if sys.platform == "win32":
    try:
        import ctypes
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        try:
            import ctypes
            ctypes.windll.user32.SetProcessDPIAware()
        except Exception:
            pass


# ==============================================================================
# CORE SCRAPING & PARSING ENGINE
# ==============================================================================

TRACK_REGEX = re.compile(
    r'^(?:\[[\d:]+\]\s*)?(?:\d{1,3}[\.\)]\s*)?(.*?)\s+[-–—]\s+(.*)$'
)

INVALID_KEYWORDS = ['podcast', 'dj set', 'live at', 'episode', 'essential mix']
AUDIO_EXTENSIONS = {'.flac', '.mp3', '.wav', '.aiff', '.m4a', '.opus', '.ogg', '.alac', '.ape'}


def extract_spotify_url_from_element(element):
    """
    Finds direct Spotify track URL in an HTML element.
    Checks element itself and descendants for a[href], iframe[src], and data-* player attributes.
    """
    if not element:
        return ""

    tags = [element] + (element.find_all(True) if hasattr(element, 'find_all') else [])

    # 1. Check anchor tags
    for tag in tags:
        if getattr(tag, 'name', '') == 'a' and tag.has_attr('href'):
            href = tag['href']
            if 'open.spotify.com/track/' in href or 'spotify.com/track/' in href:
                return href.split('?')[0]  # clean tracking params
            if 'spotify:track:' in href:
                track_id = href.split(':')[-1]
                return f"https://open.spotify.com/track/{track_id}"

    # 2. Check data-player attributes (MixesDB player embeds)
    for tag in tags:
        for attr in ['data-playerurl', 'data-url', 'data-src']:
            val = tag.get(attr, '') if hasattr(tag, 'get') else ''
            if 'open.spotify.com/track/' in val or 'spotify.com/track/' in val:
                return val.split('?')[0]

    # 3. Check iframes
    for tag in tags:
        if getattr(tag, 'name', '') == 'iframe' and tag.has_attr('src'):
            src = tag['src']
            if 'open.spotify.com/embed/track/' in src or 'spotify.com/track/' in src:
                m = re.search(r'track/([a-zA-Z0-9]+)', src)
                if m:
                    return f"https://open.spotify.com/track/{m.group(1)}"

    return ""


def extract_search_link_query_from_element(element):
    """
    Finds magnifying glass / player search links in an element:
    e.g. href="/w/MixesDB:Player_search?q=Artist+-+Title" or title="Search ..."
    Returns the clean search query if found.
    """
    if not element:
        return ""

    tags = [element] + (element.find_all(True) if hasattr(element, 'find_all') else [])

    for tag in tags:
        if getattr(tag, 'name', '') == 'a' and tag.has_attr('href'):
            href = tag['href']
            if 'Player_search' in href or 'search' in href.lower():
                parsed_url = urllib.parse.urlparse(href)
                params = urllib.parse.parse_qs(parsed_url.query)
                if 'q' in params and params['q']:
                    query = params['q'][0].replace('+', ' ').strip()
                    if query:
                        return query

    # Also check title attribute of search icons / links
    for tag in tags:
        if hasattr(tag, 'has_attr') and tag.has_attr('title'):
            title = tag['title']
            if title.lower().startswith('search ') and len(title) > 8:
                clean_q = title[7:].strip('"\' ')
                if clean_q:
                    return clean_q

    return ""


def parse_artist_title_clean(artist, title, unidecode_enabled=True, exclude_ids=True):
    """
    Validates, sanitizes, and normalizes artist and title strings.
    Strips brackets, catalog numbers, and label annotations to optimize for
    OneTagger Beatport matching while preserving remix parentheses.
    """
    if not artist or not title:
        return None

    if unidecode_enabled:
        artist = unidecode(artist)
        title = unidecode(title)

    # Clean leading timestamps/track numbers and brackets on artist
    artist = re.sub(r'^[\[\(]?\d{1,2}:\d{2}(?::\d{2})?[\]\)]?\s*[-–—]?\s*', '', artist).strip()
    artist = re.sub(r'^\[.*?\]\s*', '', artist).strip()
    artist = re.sub(r'^\d{1,3}[\.\)]\s*', '', artist).strip()
    artist = re.sub(r'^[\[\(]?\d{1,2}:\d{2}(?::\d{2})?[\]\)]?\s*[-–—]?\s*', '', artist).strip()

    # Clean square brackets anywhere in title (record labels, catalog IDs, cue marks like [PoleGroup], [Treatment])
    # Note: parentheses () are preserved so remix names like (Descendant Mix) are intact for OneTagger/Beatport
    title = re.sub(r'\[.*?\]', '', title).strip()

    # Normalize multiple whitespace
    artist = re.sub(r'\s+', ' ', artist).strip()
    title = re.sub(r'\s+', ' ', title).strip()

    # Skip date-like lines (e.g., 2024-05-12)
    if re.match(r'^\d{2,4}[-/\.]\d{1,2}', artist):
        return None

    # Skip general show/podcast identifiers
    artist_lower = artist.lower()
    title_lower = title.lower()
    if any(k in title_lower or k in artist_lower for k in INVALID_KEYWORDS):
        return None

    if exclude_ids:
        if '?' in artist or '?' in title or 'ID' in artist.split() or 'ID' in title.split():
            return None
        if artist.strip().upper() == 'ID' or title.strip().upper() == 'ID':
            return None

    search_query = f"{artist} {title}".strip()
    return {
        'Artist': artist,
        'Title': title,
        'Search_Query': search_query,
        'Spotify_URL': '',
        'Status': 'Ready',
        'Matched_File': ''
    }


def parse_track_line(line, unidecode_enabled=True, exclude_ids=True):
    """
    Parses a single raw string into an (artist, title, search_query) dict.
    Returns None if line does not match or is an invalid track.
    """
    clean_line = line.strip()
    if not clean_line or clean_line.startswith('#'):
        return None

    match = TRACK_REGEX.match(clean_line)
    if not match:
        return None

    raw_artist = match.group(1).strip()
    raw_title = match.group(2).strip()

    return parse_artist_title_clean(
        raw_artist,
        raw_title,
        unidecode_enabled=unidecode_enabled,
        exclude_ids=exclude_ids
    )


def fetch_mix_urls_from_category(category_url, abort_event=None, logger=None, max_mixes=0):
    """
    Scrapes a MixesDB Category page to extract all individual mix URLs.
    Supports MediaWiki category structure and pagination.
    """
    if logger:
        logger(f"Fetching category: {category_url}", "info")

    mix_urls = []
    headers = {'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64)'}
    current_url = category_url
    page_count = 0

    while current_url and page_count < 25:
        if abort_event and abort_event.is_set():
            if logger:
                logger("Scraping cancelled by user.", "warning")
            break

        page_count += 1
        try:
            resp = requests.get(current_url, headers=headers, timeout=12)
            resp.raise_for_status()
            soup = BeautifulSoup(resp.text, 'html.parser')

            container = (
                soup.find('div', id='catMixes') or
                soup.find('div', id='mw-pages') or
                soup.find('div', id='mw-content-text')
            )

            if not container:
                break

            links = container.find_all('a')
            found_on_page = 0
            for link in links:
                href = link.get('href')
                if href and href.startswith('/w/') and ':' not in href.replace('/w/', ''):
                    full_url = urllib.parse.urljoin("https://www.mixesdb.com", href)
                    if full_url not in mix_urls:
                        mix_urls.append(full_url)
                        found_on_page += 1
                        if max_mixes > 0 and len(mix_urls) >= max_mixes:
                            break

            if logger and page_count > 1:
                logger(f"Page {page_count}: discovered {found_on_page} additional mixes", "info")

            if max_mixes > 0 and len(mix_urls) >= max_mixes:
                break

            next_link = None
            mw_pages = soup.find('div', id='mw-pages')
            if mw_pages:
                for a in mw_pages.find_all('a'):
                    if 'next page' in a.get_text().lower() or 'next 200' in a.get_text().lower():
                        next_link = urllib.parse.urljoin("https://www.mixesdb.com", a.get('href'))
                        break

            if next_link and next_link != current_url:
                current_url = next_link
                time.sleep(0.5)
            else:
                break

        except Exception as e:
            if logger:
                logger(f"Error fetching category page: {e}", "error")
            break

    return mix_urls


def scrape_mix_page_for_tracks(mix_url, unidecode_enabled=True, exclude_ids=True, headers=None, timeout=12):
    """
    Scrapes an individual MixesDB mix page using a multi-stage hybrid engine:
      1. Inspects structured schema (application/ld+json: MusicPlaylist / MusicRecording)
         for canonical artist and track titles, stripping bracket noise, cue marks, and timestamps.
      2. Inspects HTML track elements for direct Spotify links (open.spotify.com/track/...)
         and magnifying glass search links (MixesDB:Player_search?q=...).
      3. Correlates direct Spotify links and clean queries with tracks.
      4. Falls back to HTML elements and regex parsing when structured schema is absent.
    """
    if headers is None:
        headers = {'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64)'}

    response = requests.get(mix_url, headers=headers, timeout=timeout)
    response.raise_for_status()
    soup = BeautifulSoup(response.text, 'html.parser')

    # Collect HTML track elements from page
    track_elements = soup.find_all(['div', 'li'], class_=lambda c: c and 'list-track' in c)
    if not track_elements:
        tracklist_h2 = soup.find(id='Tracklist')
        if tracklist_h2:
            parent = tracklist_h2.find_parent()
            if parent:
                nxt = parent.find_next_sibling()
                if nxt:
                    track_elements = nxt.find_all(['div', 'li', 'p'])
    if not track_elements:
        content = soup.find('div', id='mw-content-text')
        if content:
            track_elements = content.find_all('li')
    if not track_elements:
        track_elements = soup.find_all('li')

    # Pre-extract Spotify links and search queries per HTML element
    element_metadata = []
    for el in track_elements:
        sp_url = extract_spotify_url_from_element(el)
        srch_q = extract_search_link_query_from_element(el)
        raw_txt = el.get_text().strip()
        element_metadata.append({
            'element': el,
            'spotify_url': sp_url,
            'search_query': srch_q,
            'raw_text': raw_txt
        })

    # Stage 1: Check JSON-LD structured schema (highest accuracy)
    json_ld_tracks = []
    scripts = soup.find_all('script', type='application/ld+json')
    for s in scripts:
        try:
            data = json.loads(s.string)
            if isinstance(data, dict) and data.get('@type') in ('MusicPlaylist', 'ItemList', 'Event'):
                items = data.get('track') or data.get('itemListElement') or []
                for item in items:
                    if isinstance(item, dict):
                        by_artist = item.get('byArtist')
                        artist_name = ""
                        if isinstance(by_artist, dict):
                            artist_name = by_artist.get('name', '')
                        elif isinstance(by_artist, list) and by_artist:
                            artist_name = " & ".join([a.get('name', '') for a in by_artist if isinstance(a, dict)])
                        elif isinstance(by_artist, str):
                            artist_name = by_artist

                        title_name = item.get('name', '')

                        sp_url = ""
                        for url_key in ['url', 'sameAs']:
                            u_val = item.get(url_key, '')
                            if isinstance(u_val, str) and 'spotify.com/track/' in u_val:
                                sp_url = u_val
                                break

                        if artist_name and title_name:
                            json_ld_tracks.append({
                                'artist': artist_name,
                                'title': title_name,
                                'spotify_url': sp_url
                            })
        except Exception:
            pass

    tracks = []

    # If JSON-LD tracks found, correlate with HTML elements for Spotify links
    if json_ld_tracks:
        for idx, jt in enumerate(json_ld_tracks):
            parsed = parse_artist_title_clean(
                jt['artist'],
                jt['title'],
                unidecode_enabled=unidecode_enabled,
                exclude_ids=exclude_ids
            )
            if not parsed:
                continue

            # Prioritize Spotify URL from schema or matching HTML element
            sp_url = jt.get('spotify_url')
            if not sp_url and idx < len(element_metadata):
                sp_url = element_metadata[idx]['spotify_url']

            # If no Spotify URL at same index, check other elements by artist/title fuzzy match
            if not sp_url:
                for em in element_metadata:
                    if em['spotify_url'] and (parsed['Artist'].lower() in em['raw_text'].lower() or parsed['Title'].lower() in em['raw_text'].lower()):
                        sp_url = em['spotify_url']
                        break

            if sp_url:
                parsed['Spotify_URL'] = sp_url
                parsed['Status'] = 'Spotify Link'

            tracks.append(parsed)

    # Stage 2: Fallback to HTML elements if no JSON-LD tracks
    if not tracks:
        for em in element_metadata:
            sp_url = em['spotify_url']
            srch_q = em['search_query']
            raw_txt = em['raw_text']

            parsed = None
            # If magnifying glass search link query exists, parse that first
            if srch_q and ' - ' in srch_q:
                parts = srch_q.split(' - ', 1)
                parsed = parse_artist_title_clean(parts[0], parts[1], unidecode_enabled=unidecode_enabled, exclude_ids=exclude_ids)

            # Otherwise regex parse raw text
            if not parsed and raw_txt:
                match = TRACK_REGEX.match(raw_txt)
                if match:
                    parsed = parse_artist_title_clean(match.group(1), match.group(2), unidecode_enabled=unidecode_enabled, exclude_ids=exclude_ids)

            if parsed:
                if sp_url:
                    parsed['Spotify_URL'] = sp_url
                    parsed['Status'] = 'Spotify Link'
                tracks.append(parsed)

    return tracks


# ==============================================================================
# SOUNDCLOUD / YOUTUBE / LOCAL AUDIO SHAZAM RECOGNITION ENGINE
# ==============================================================================

def find_ffmpeg_binaries(custom_ffmpeg=None):
    """Locate ffmpeg and ffprobe binaries from user config, PATH, or standard OS locations."""
    ffmpeg = None
    ffprobe = None

    if custom_ffmpeg:
        custom_ffmpeg = custom_ffmpeg.strip().strip('"').strip("'")
        if os.path.isfile(custom_ffmpeg):
            ffmpeg = custom_ffmpeg
            sibling = os.path.join(
                os.path.dirname(custom_ffmpeg),
                "ffprobe.exe" if sys.platform == "win32" else "ffprobe"
            )
            if os.path.isfile(sibling):
                ffprobe = sibling

    if not ffmpeg:
        ffmpeg = shutil.which("ffmpeg")
    if not ffprobe:
        ffprobe = shutil.which("ffprobe")

    if sys.platform == "win32":
        win_candidates = [
            r"C:\FFmpeg\bin",
            r"C:\Program Files\FFmpeg\bin",
            os.path.expandvars(r"%LOCALAPPDATA%\Microsoft\WinGet\Links"),
        ]
        for folder in win_candidates:
            if not ffmpeg and os.path.isfile(os.path.join(folder, "ffmpeg.exe")):
                ffmpeg = os.path.join(folder, "ffmpeg.exe")
            if not ffprobe and os.path.isfile(os.path.join(folder, "ffprobe.exe")):
                ffprobe = os.path.join(folder, "ffprobe.exe")

    if ffmpeg and not ffprobe:
        sibling = os.path.join(
            os.path.dirname(ffmpeg),
            "ffprobe.exe" if sys.platform == "win32" else "ffprobe"
        )
        if os.path.isfile(sibling):
            ffprobe = sibling

    return ffmpeg, ffprobe


def is_soundcloud_url(target):
    """Return True if target looks like a SoundCloud URL."""
    t = (target or "").strip().lower()
    return "soundcloud.com/" in t or "on.soundcloud.com/" in t


def is_youtube_url(target):
    """Return True if target looks like a YouTube URL."""
    t = (target or "").strip().lower()
    return "youtube.com/" in t or "youtu.be/" in t


def is_local_audio_file(target):
    """Return True if target is an existing local audio file with supported extension."""
    if not target:
        return False
    p = target.strip().strip('"').strip("'")
    ext = os.path.splitext(p)[1].lower()
    return ext in AUDIO_EXTENSIONS and os.path.isfile(p)


def is_shazam_target(target):
    """Return True if target should be processed with audio Shazam recognition."""
    return is_soundcloud_url(target) or is_youtube_url(target) or is_local_audio_file(target)


def extract_embedded_mix_url_from_mixesdb(mix_url, headers=None, timeout=12):
    """
    Inspects a MixesDB page for an embedded SoundCloud or YouTube mix URL
    when MixesDB itself lists 0 tracks. Returns the URL string or ''.
    """
    if headers is None:
        headers = {'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64)'}
    try:
        resp = requests.get(mix_url, headers=headers, timeout=timeout)
        resp.raise_for_status()
        soup = BeautifulSoup(resp.text, 'html.parser')

        candidates = []
        for iframe in soup.find_all('iframe', src=True):
            src = iframe['src']
            if 'w.soundcloud.com/player' in src:
                parsed_q = urllib.parse.parse_qs(urllib.parse.urlparse(src).query)
                if 'url' in parsed_q and parsed_q['url']:
                    candidates.append(parsed_q['url'][0])
            elif 'soundcloud.com/' in src or 'youtube.com/' in src or 'youtu.be/' in src:
                candidates.append(src)

        for tag in soup.find_all('a', href=True):
            href = tag['href']
            if is_soundcloud_url(href) or is_youtube_url(href):
                candidates.append(href)

        for c in candidates:
            if is_soundcloud_url(c):
                return c
        return candidates[0] if candidates else ""
    except Exception:
        return ""


def _interruptible_sleep(seconds, abort_event=None):
    """Sleep in 0.2s increments so user Stop/Cancel responds immediately."""
    deadline = time.time() + max(0.0, seconds)
    while time.time() < deadline:
        if abort_event and abort_event.is_set():
            return False
        time.sleep(min(0.2, max(0.0, deadline - time.time())))
    return True


def _get_audio_duration_seconds(audio_path, ffmpeg_bin, ffprobe_bin):
    """Return media duration in seconds using ffprobe, with ffmpeg stderr fallback."""
    creationflags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
    if ffprobe_bin:
        try:
            out = subprocess.check_output(
                [
                    ffprobe_bin, "-v", "error",
                    "-show_entries", "format=duration",
                    "-of", "default=noprint_wrappers=1:nokey=1",
                    audio_path
                ],
                stderr=subprocess.DEVNULL,
                creationflags=creationflags,
                timeout=20
            )
            val = float(out.decode("utf-8", errors="ignore").strip())
            if val > 0:
                return val
        except Exception:
            pass

    if ffmpeg_bin:
        try:
            proc = subprocess.run(
                [ffmpeg_bin, "-i", audio_path],
                capture_output=True, text=True,
                creationflags=creationflags, timeout=20
            )
            m = re.search(r"Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)", proc.stderr or "")
            if m:
                h, mins, secs = int(m.group(1)), int(m.group(2)), float(m.group(3))
                return h * 3600 + mins * 60 + secs
        except Exception:
            pass
    return 0.0


def _extract_ffmpeg_clip_bytes(ffmpeg_bin, audio_path, start_sec, clip_sec=12):
    """Slice a mono MP3 snippet directly into RAM using ffmpeg pipe:1."""
    creationflags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
    proc = subprocess.run(
        [
            ffmpeg_bin, "-v", "error",
            "-ss", f"{start_sec:.2f}",
            "-t", str(clip_sec),
            "-i", audio_path,
            "-vn", "-ac", "1", "-ar", "44100",
            "-b:a", "128k", "-f", "mp3", "pipe:1"
        ],
        capture_output=True,
        creationflags=creationflags,
        timeout=30
    )
    if proc.returncode != 0 or not proc.stdout:
        return b""
    return proc.stdout


def _extract_spotify_from_shazam_track(track_dict):
    """Extract a direct open.spotify.com/track/... link if Shazam returned one."""
    if not isinstance(track_dict, dict):
        return ""
    hub = track_dict.get("hub") or {}
    for prov in hub.get("providers", []) or []:
        for act in prov.get("actions", []) or []:
            uri = act.get("uri", "")
            if "open.spotify.com/track/" in uri:
                return uri.split("?")[0]
            if uri.startswith("spotify:track:"):
                return f"https://open.spotify.com/track/{uri.split(':')[-1]}"
    return ""


def _format_ts(seconds):
    """Format seconds as MM:SS or H:MM:SS."""
    total = max(0, int(round(seconds)))
    h, rem = divmod(total, 3600)
    m, s = divmod(rem, 60)
    if h > 0:
        return f"{h}:{m:02d}:{s:02d}"
    return f"{m:02d}:{s:02d}"


def _parse_single_timestamp(token):
    """
    Parse timestamp strings like '42:15', '1:15:00', '1h15m', '45m30s', or seconds '90'.
    Returns float seconds.
    """
    raw = (token or "").strip().lower()
    if not raw:
        raise ValueError("Empty timestamp.")
    if raw in ("start", "beginning"):
        return 0.0

    # Colon-separated HH:MM:SS or MM:SS
    if ":" in raw:
        parts = raw.split(":")
        if len(parts) not in (2, 3):
            raise ValueError(f"Invalid timestamp '{token}'. Use MM:SS or HH:MM:SS.")
        try:
            nums = [float(p) for p in parts]
        except ValueError:
            raise ValueError(f"Invalid timestamp '{token}'. Use numbers like 12:30 or 1:15:00.")
        if any(n < 0 for n in nums):
            raise ValueError(f"Negative timestamp is not allowed: '{token}'.")
        if len(nums) == 2:
            if nums[1] >= 60:
                raise ValueError(f"Seconds must be under 60 in '{token}'.")
            return nums[0] * 60.0 + nums[1]
        if nums[1] >= 60 or nums[2] >= 60:
            raise ValueError(f"Minutes and seconds must be under 60 in '{token}'.")
        return nums[0] * 3600.0 + nums[1] * 60.0 + nums[2]

    # Human duration format like 1h15m30s, 45m, 90s
    m = re.fullmatch(r'(?:(\d+(?:\.\d+)?)h)?\s*(?:(\d+(?:\.\d+)?)m)?\s*(?:(\d+(?:\.\d+)?)s)?', raw)
    if m and any(m.groups()):
        hrs = float(m.group(1) or 0)
        mins = float(m.group(2) or 0)
        secs = float(m.group(3) or 0)
        return hrs * 3600.0 + mins * 60.0 + secs

    # Plain number of seconds
    try:
        val = float(raw)
        if val < 0:
            raise ValueError(f"Negative timestamp is not allowed: '{token}'.")
        return val
    except ValueError:
        raise ValueError(f"Could not parse timestamp '{token}'. Use MM:SS, HH:MM:SS, or ranges like 12:30-18:00.")


def parse_time_ranges(spec_str):
    """
    Parse comma/semicolon-separated time periods into sorted, merged (start, end) tuples.
    Examples:
      '12:30-18:00, 1:15:00-1:22:00' -> [(750.0, 1080.0), (4500.0, 4920.0)]
      '42:15'                        -> [(2520.0, 2580.0)]  (-15s to +45s window)
      '1:10:00-end'                  -> [(4200.0, None)]
    Returns [] when spec_str is blank.
    """
    text = (spec_str or "").strip()
    if not text:
        return []

    raw_intervals = []
    for chunk in re.split(r'[,;]+', text):
        chunk = chunk.strip()
        if not chunk:
            continue

        # Normalize 'to' and en/em dashes into '-'
        norm = re.sub(r'\s+(?:to)\s+', '-', chunk, flags=re.I)
        norm = norm.replace("–", "-").replace("—", "-")

        if "-" in norm:
            left, right = norm.split("-", 1)
            start_s = _parse_single_timestamp(left) if left.strip() else 0.0
            right_clean = right.strip().lower()
            if right_clean in ("", "end", "max"):
                end_s = None
            else:
                end_s = _parse_single_timestamp(right)
                if end_s <= start_s:
                    raise ValueError(f"End time must be after start time in '{chunk}'.")
            raw_intervals.append((start_s, end_s))
        else:
            point_s = _parse_single_timestamp(norm)
            raw_intervals.append((max(0.0, point_s - 15.0), point_s + 45.0))

    if not raw_intervals:
        return []

    # Sort and merge overlapping / adjacent intervals
    raw_intervals.sort(key=lambda iv: iv[0])
    merged = [raw_intervals[0]]
    for s, e in raw_intervals[1:]:
        prev_s, prev_e = merged[-1]
        if prev_e is None:
            continue
        if s <= prev_e:
            merged[-1] = (prev_s, None if e is None else max(prev_e, e))
        else:
            merged.append((s, e))
    return merged


def _clamp_time_ranges(time_ranges, duration):
    """Clamp parsed (start, end) ranges to [0, duration]."""
    if not time_ranges:
        return []
    if not duration or duration <= 0:
        return [(s, e) for s, e in time_ranges if e is None or e > s]
    clamped = []
    for s, e in time_ranges:
        cs = max(0.0, min(float(s), float(duration)))
        ce = float(duration) if e is None else max(0.0, min(float(e), float(duration)))
        if ce - cs >= 4.0:
            clamped.append((cs, ce))
    return clamped


def _shazam_scan_audio_file(
    audio_path,
    source_label,
    ffmpeg_bin,
    ffprobe_bin,
    step_sec=45,
    delay_sec=1.0,
    retry_offset=True,
    unidecode_enabled=True,
    exclude_ids=True,
    time_ranges=None,
    display_offset=0.0,
    abort_event=None,
    on_track=None,
    on_progress=None,
    on_log=None,
):
    """
    Scans an audio file (full or selected time_ranges) using in-memory FFmpeg slices + shazamio.
    Calls on_track(parsed_dict) as each new track is identified.
    """
    duration = _get_audio_duration_seconds(audio_path, ffmpeg_bin, ffprobe_bin)
    if duration <= 0:
        raise RuntimeError(f"Could not read duration for audio file: {audio_path}")

    step = max(15, int(step_sec))
    clip_len = 12

    # Build list of (sample_ts_in_file, window_end_in_file)
    sample_points = []
    clamped_ranges = _clamp_time_ranges(time_ranges, duration) if time_ranges else []
    if clamped_ranges:
        for w_start, w_end in clamped_ranges:
            cur = float(w_start)
            limit = max(cur, w_end - 8.0)
            while cur <= limit:
                sample_points.append((cur, w_end))
                cur += step
            if not sample_points or sample_points[-1][0] < w_start:
                sample_points.append((w_start, w_end))
    else:
        start_at = 15 if duration > 30 else 0
        t_cur = float(start_at)
        limit = max(float(start_at), duration - 8.0)
        while t_cur <= limit:
            sample_points.append((t_cur, duration))
            t_cur += step
        if not sample_points:
            sample_points.append((0.0, duration))

    total_steps = len(sample_points)
    dur_str = _format_ts(duration)
    if on_log:
        range_note = f" across {len(clamped_ranges)} segment(s)" if clamped_ranges else ""
        on_log(
            f"  -> Audio duration: {dur_str} | Sampling {total_steps} point(s) every {step}s{range_note}...\n",
            "info"
        )

    found_tracks = []
    seen_local = set()

    async def _run_scan():
        shazam = _Shazam()
        try:
            for idx, (ts, win_end) in enumerate(sample_points, 1):
                if abort_event and abort_event.is_set():
                    break

                disp_ts = _format_ts(display_offset + ts)
                if on_progress:
                    on_progress(idx, total_steps, f"Shazam [{idx}/{total_steps}] @ {disp_ts} ({source_label[:28]})")

                candidate_offsets = [ts]
                if retry_offset and step >= 35 and (ts + 20.0) <= (win_end - 8.0):
                    candidate_offsets.append(ts + 20.0)

                matched_data = None
                for attempt_idx, cur_ts in enumerate(candidate_offsets):
                    if abort_event and abort_event.is_set():
                        break

                    clip_bytes = _extract_ffmpeg_clip_bytes(ffmpeg_bin, audio_path, cur_ts, clip_len)
                    if not clip_bytes:
                        continue

                    for rate_try in range(2):
                        try:
                            res = await shazam.recognize(clip_bytes)
                            if isinstance(res, dict) and "track" in res:
                                matched_data = res["track"]
                            break
                        except _ShazamRateLimited:
                            if on_log:
                                on_log("    [Shazam] Rate-limited (429), pausing 6s before retry...\n", "warning")
                            await asyncio.sleep(6)
                        except Exception as exc:
                            if on_log and rate_try == 1:
                                on_log(f"    [Shazam] Segment {disp_ts} error: {exc}\n", "warning")
                            break

                    if matched_data:
                        break
                    if attempt_idx == 0 and len(candidate_offsets) > 1:
                        await asyncio.sleep(0.4)

                if matched_data:
                    raw_artist = (matched_data.get("subtitle") or "").strip()
                    raw_title = (matched_data.get("title") or "").strip()
                    parsed = parse_artist_title_clean(
                        raw_artist, raw_title,
                        unidecode_enabled=unidecode_enabled,
                        exclude_ids=exclude_ids
                    )
                    if parsed:
                        sp_url = _extract_spotify_from_shazam_track(matched_data)
                        if sp_url:
                            parsed["Spotify_URL"] = sp_url
                            parsed["Status"] = "Spotify Link"
                        parsed["Source"] = source_label
                        key = parsed["Search_Query"].lower().strip()
                        if key not in seen_local:
                            seen_local.add(key)
                            found_tracks.append(parsed)
                            if on_log:
                                on_log(f"    [{disp_ts}] Matched: {parsed['Artist']} - {parsed['Title']}\n", "success")
                            if on_track:
                                on_track(parsed)

                if idx < total_steps:
                    if not _interruptible_sleep(max(0.8, float(delay_sec)), abort_event):
                        break
        finally:
            try:
                await shazam.close()
            except Exception:
                pass

    loop = asyncio.new_event_loop()
    try:
        asyncio.set_event_loop(loop)
        loop.run_until_complete(_run_scan())
    finally:
        try:
            loop.close()
        except Exception:
            pass
        asyncio.set_event_loop(None)

    return found_tracks


def _resolve_downloaded_path(ydl, entry, dl_dir):
    """Locate downloaded file on disk from yt-dlp entry metadata."""
    filepath = ydl.prepare_filename(entry)
    if os.path.isfile(filepath):
        return filepath
    eid = entry.get("id", "")
    for fname in sorted(os.listdir(dl_dir)):
        cand = os.path.join(dl_dir, fname)
        if os.path.isfile(cand) and (not eid or eid in fname):
            return cand
    return ""


def shazam_recognize_mix(
    target,
    step_sec=45,
    delay_sec=1.0,
    retry_offset=True,
    keep_audio=False,
    unidecode_enabled=True,
    exclude_ids=True,
    custom_ffmpeg=None,
    shazam_downloads_dir=None,
    time_ranges=None,
    abort_event=None,
    on_track=None,
    on_progress=None,
    on_log=None,
):
    """
    Recognize tracks in a SoundCloud URL, YouTube URL, or local audio file
    using yt-dlp + FFmpeg + shazamio.
    Optional time_ranges (list of (start_sec, end_sec) or range string) restricts
    downloading and scanning to only those windows.
    """
    if not SHAZAM_AVAILABLE:
        raise RuntimeError("yt-dlp and shazamio are required for Shazam mix recognition.")

    ffmpeg_bin, ffprobe_bin = find_ffmpeg_binaries(custom_ffmpeg)
    if not ffmpeg_bin:
        raise RuntimeError(
            "FFmpeg was not found. Please link ffmpeg.exe in the Configuration tab or add it to PATH."
        )

    parsed_ranges = parse_time_ranges(time_ranges) if isinstance(time_ranges, str) else list(time_ranges or [])
    clean_target = target.strip().strip('"').strip("'")

    # Local audio file: scan directly without downloading
    if is_local_audio_file(clean_target):
        label = os.path.splitext(os.path.basename(clean_target))[0]
        if on_log:
            on_log(f"  -> Scanning local mix file: {clean_target}\n", "info")
        return _shazam_scan_audio_file(
            clean_target,
            source_label=f"Audio: {label}",
            ffmpeg_bin=ffmpeg_bin,
            ffprobe_bin=ffprobe_bin,
            step_sec=step_sec,
            delay_sec=delay_sec,
            retry_offset=retry_offset,
            unidecode_enabled=unidecode_enabled,
            exclude_ids=exclude_ids,
            time_ranges=parsed_ranges,
            display_offset=0.0,
            abort_event=abort_event,
            on_track=on_track,
            on_progress=on_progress,
            on_log=on_log,
        )

    # Remote SoundCloud / YouTube URL
    if keep_audio:
        if shazam_downloads_dir and shazam_downloads_dir.strip():
            dl_dir = shazam_downloads_dir.strip()
        else:
            base_dir = os.path.dirname(os.path.abspath(sys.executable if getattr(sys, "frozen", False) else __file__))
            dl_dir = os.path.join(base_dir, "shazam_downloads")
        os.makedirs(dl_dir, exist_ok=True)
        temp_ctx = None
    else:
        temp_ctx = tempfile.TemporaryDirectory(prefix="mik_shazam_")
        dl_dir = temp_ctx.name

    all_tracks = []
    try:
        prefix = "SC" if is_soundcloud_url(clean_target) else ("YT" if is_youtube_url(clean_target) else "Mix")
        last_pct = [-1]

        def _ydl_hook(d):
            if abort_event and abort_event.is_set():
                raise _YtdlpDownloadError("Cancelled by user")
            if d.get("status") == "downloading":
                total_b = d.get("total_bytes") or d.get("total_bytes_estimate") or 0
                dl_b = d.get("downloaded_bytes") or 0
                if total_b > 0:
                    pct = int((dl_b / total_b) * 100)
                    if pct >= last_pct[0] + 15:
                        last_pct[0] = pct
                        if on_progress:
                            on_progress(pct, 100, f"Downloading audio stream ({pct}%)...")

        base_ydl_opts = {
            "format": "bestaudio/best",
            "restrictfilenames": False,
            "windowsfilenames": True,
            "quiet": True,
            "no_warnings": True,
            "noprogress": True,
            "ffmpeg_location": os.path.dirname(ffmpeg_bin),
            "progress_hooks": [_ydl_hook],
        }

        # Sectioned partial download when time_ranges are specified on a single mix
        used_partial_ranges = False
        if parsed_ranges and _download_range_func is not None:
            if on_progress:
                on_progress(0, 0, "Fetching mix metadata before segmented download...")
            probe_opts = dict(base_ydl_opts)
            probe_opts.pop("progress_hooks", None)
            with _YoutubeDL(probe_opts) as ydl:
                probe_info = ydl.extract_info(clean_target, download=False)

            is_single_mix = isinstance(probe_info, dict) and probe_info.get("_type") != "playlist"
            if is_single_mix:
                mix_title = probe_info.get("title") or "Mix"
                mix_dur = probe_info.get("duration") or 0
                clamped = _clamp_time_ranges(parsed_ranges, mix_dur) if mix_dur else parsed_ranges
                if mix_dur and not clamped:
                    raise RuntimeError(
                        f"Requested time range(s) are outside the mix duration ({_format_ts(mix_dur)})."
                    )

                if on_log and mix_dur:
                    on_log(f"  -> Mix duration: {_format_ts(mix_dur)} | Fetching {len(clamped)} requested segment(s)...\n", "info")

                partial_ok = True
                for r_idx, (seg_start, seg_end) in enumerate(clamped, 1):
                    if abort_event and abort_event.is_set():
                        break

                    end_val = seg_end if seg_end is not None else (mix_dur if mix_dur else 36000.0)
                    seg_tag = f"{_format_ts(seg_start).replace(':', 'm')}s-{_format_ts(end_val).replace(':', 'm')}s"
                    if on_progress:
                        on_progress(r_idx - 1, len(clamped), f"Downloading segment {r_idx}/{len(clamped)} [{_format_ts(seg_start)}-{_format_ts(end_val)}]...")
                    if on_log:
                        on_log(f"  -> Downloading segment {r_idx}/{len(clamped)} [{_format_ts(seg_start)} - {_format_ts(end_val)}]...\n", "info")

                    seg_opts = dict(base_ydl_opts)
                    seg_opts["outtmpl"] = os.path.join(dl_dir, f"%(title).90B [{seg_tag}] [r{r_idx}_%(id)s].%(ext)s")
                    seg_opts["download_ranges"] = _download_range_func(None, [(seg_start, end_val)])
                    last_pct[0] = -1

                    try:
                        with _YoutubeDL(seg_opts) as ydl:
                            info = ydl.extract_info(clean_target, download=True)
                            filepath = _resolve_downloaded_path(ydl, info, dl_dir) if isinstance(info, dict) else ""
                    except Exception as seg_err:
                        if abort_event and abort_event.is_set():
                            raise
                        if on_log:
                            on_log(f"  -> Partial segment download failed ({seg_err}); falling back to full download.\n", "warning")
                        partial_ok = False
                        break

                    if not filepath or not os.path.isfile(filepath):
                        if on_log:
                            on_log("  -> Partial segment produced no file; falling back to full download.\n", "warning")
                        partial_ok = False
                        break

                    tracks = _shazam_scan_audio_file(
                        filepath,
                        source_label=f"{prefix}: {mix_title}",
                        ffmpeg_bin=ffmpeg_bin,
                        ffprobe_bin=ffprobe_bin,
                        step_sec=step_sec,
                        delay_sec=delay_sec,
                        retry_offset=retry_offset,
                        unidecode_enabled=unidecode_enabled,
                        exclude_ids=exclude_ids,
                        time_ranges=None,
                        display_offset=seg_start,
                        abort_event=abort_event,
                        on_track=on_track,
                        on_progress=on_progress,
                        on_log=on_log,
                    )
                    all_tracks.extend(tracks)

                if partial_ok:
                    used_partial_ranges = True
                    if on_log and keep_audio:
                        on_log(f"  -> Saved segment audio in: {dl_dir}\n", "info")

        if not used_partial_ranges and not (abort_event and abort_event.is_set()):
            if on_progress:
                on_progress(0, 0, "Fetching SoundCloud / YouTube mix stream via yt-dlp...")
            if on_log:
                on_log(f"  -> Downloading mix audio stream via yt-dlp: {clean_target}\n", "info")

            full_opts = dict(base_ydl_opts)
            full_opts["outtmpl"] = os.path.join(dl_dir, "%(title).120B [%(id)s].%(ext)s")
            last_pct[0] = -1

            downloaded_items = []
            with _YoutubeDL(full_opts) as ydl:
                info = ydl.extract_info(clean_target, download=True)
                entries = info.get("entries") if isinstance(info, dict) and info.get("_type") == "playlist" else [info]
                for entry in entries or []:
                    if not isinstance(entry, dict):
                        continue
                    filepath = _resolve_downloaded_path(ydl, entry, dl_dir)
                    if filepath:
                        title = entry.get("title") or os.path.splitext(os.path.basename(filepath))[0]
                        downloaded_items.append((filepath, title))

            if not downloaded_items:
                raise RuntimeError("No audio file was downloaded from URL.")

            if on_log and keep_audio:
                on_log(f"  -> Saved downloaded audio in: {dl_dir}\n", "info")

            for item_path, item_title in downloaded_items:
                if abort_event and abort_event.is_set():
                    break
                tracks = _shazam_scan_audio_file(
                    item_path,
                    source_label=f"{prefix}: {item_title}",
                    ffmpeg_bin=ffmpeg_bin,
                    ffprobe_bin=ffprobe_bin,
                    step_sec=step_sec,
                    delay_sec=delay_sec,
                    retry_offset=retry_offset,
                    unidecode_enabled=unidecode_enabled,
                    exclude_ids=exclude_ids,
                    time_ranges=parsed_ranges,
                    display_offset=0.0,
                    abort_event=abort_event,
                    on_track=on_track,
                    on_progress=on_progress,
                    on_log=on_log,
                )
                all_tracks.extend(tracks)

    finally:
        if temp_ctx is not None:
            try:
                temp_ctx.cleanup()
            except Exception:
                pass

    return all_tracks


# ==============================================================================
# SMART AUDIO MATCHER UTILITIES
# ==============================================================================

def normalize_music_string(text):
    """Normalizes artist/title/filename strings for fuzzy matching."""
    if not text:
        return ""
    text = unidecode(str(text)).lower()
    text = re.sub(r'\.[a-z0-9]{3,4}$', '', text)  # remove extension
    text = re.sub(r'^\d+[\.\-_ ]+', '', text)     # remove track numbers like "01. ", "02 - "
    text = re.sub(r'\(original mix\)', '', text, flags=re.I)
    text = re.sub(r'\(extended mix\)', '', text, flags=re.I)
    text = re.sub(r'\[bp single track.*?\]', '', text, flags=re.I)
    text = re.sub(r'\[.*?\]', '', text)
    text = re.sub(r'\(.*?\)', '', text)
    text = re.sub(r'[^a-z0-9]', ' ', text)
    return ' '.join(text.split())


def match_track_to_file(artist, title, filename):
    """
    Checks if a downloaded filename matches the given artist and title.
    Handles track numbering, remixes, site tags, and minor formatting differences.
    """
    norm_f = normalize_music_string(filename)
    norm_a = normalize_music_string(artist)
    norm_t = normalize_music_string(title)

    if not norm_t:
        return False

    if norm_t in norm_f:
        if norm_a in norm_f:
            return True
        artist_words = [w for w in norm_a.split() if len(w) >= 3]
        if not artist_words or any(w in norm_f for w in artist_words):
            return True

    t_words = [w for w in norm_t.split() if len(w) >= 3]
    if len(t_words) >= 2 and all(w in norm_f for w in t_words):
        artist_words = [w for w in norm_a.split() if len(w) >= 3]
        if not artist_words or any(w in norm_f for w in artist_words):
            return True

    return False


def scan_directory_for_audio_files(directory):
    """Recursively scans a directory and returns a list of (filename, full_path)."""
    results = []
    if not directory or not os.path.exists(directory):
        return results

    try:
        for root, _, files in os.walk(directory):
            for f in files:
                ext = os.path.splitext(f)[1].lower()
                if ext in AUDIO_EXTENSIONS:
                    results.append((f, os.path.join(root, f)))
    except Exception:
        pass
    return results


def find_default_sockseek_config(sockseek_dir=None):
    """
    Locates the default sockseek.conf configuration file on the system.
    Searches standard locations in priority order:
      1. %APPDATA%\\sockseek\\sockseek.conf
      2. ~/.config/sockseek/sockseek.conf
      3. <sockseek_dir>\\sockseek.conf
    """
    candidates = []
    appdata = os.environ.get("APPDATA")
    if appdata:
        candidates.append(os.path.join(appdata, "sockseek", "sockseek.conf"))

    user_home = os.path.expanduser("~")
    candidates.append(os.path.join(user_home, ".config", "sockseek", "sockseek.conf"))

    if sockseek_dir:
        candidates.append(os.path.join(sockseek_dir, "sockseek.conf"))

    for c in candidates:
        if c and os.path.isfile(c):
            return os.path.abspath(c)
    return ""


def parse_sockseek_conf(conf_path):
    """
    Parses a sockseek.conf file into a dictionary of key-value settings.
    Handles comments (# and ;), whitespace, and key = value lines.
    """
    settings = {}
    if not conf_path or not os.path.isfile(conf_path):
        return settings

    try:
        with open(conf_path, "r", encoding="utf-8", errors="replace") as f:
            for line in f:
                line = line.strip()
                if not line or line.startswith("#") or line.startswith(";"):
                    continue
                if "=" in line:
                    k, v = line.split("=", 1)
                    settings[k.strip().lower()] = v.strip().strip("'\"")
    except Exception:
        pass
    return settings


# ==============================================================================
# GUI APPLICATION
# ==============================================================================

class TracklistConverterGUI:
    def __init__(self, root):
        self.root = root
        self.root.title("Tracklist to CSV & Downloader")
        self.root.geometry("1100x820")
        self.root.minsize(900, 650)

        # Base directories
        if getattr(sys, "frozen", False):
            self.base_dir = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
            self.app_dir = os.path.dirname(sys.executable)
        else:
            self.base_dir = os.path.dirname(os.path.abspath(__file__))
            self.app_dir = self.base_dir

        # Application state
        self.master_track_list = []  # List of dicts: {'Artist', 'Title', 'Search_Query', 'Source', 'Status', 'Matched_File'}
        self.seen_queries = set()
        self.worker_thread = None
        self.pipeline_thread = None
        self.sockseek_proc = None
        self.abort_event = threading.Event()
        self.sockseek_abort_event = threading.Event()
        self.msg_queue = queue.Queue()
        self.auto_pipeline_mode = False

        # Appearance & Themes (Full OLED Pitch Black)
        self.COLOR_BG = "#000000"          # True Pitch Black (0x000000)
        self.COLOR_CARD = "#000000"        # True Pitch Black
        self.COLOR_CARD_ALT = "#0a0a0a"    # Subtle Dark Panel
        self.COLOR_BORDER = "#1c1c1f"      # Crisp Subtle Border
        self.COLOR_ACCENT = "#0284c7"      # Vibrant Sky Blue
        self.COLOR_ACCENT_HOV = "#0369a1"  # Blue Hover
        self.COLOR_SUCCESS = "#10b981"     # Vibrant Emerald
        self.COLOR_SUCCESS_HOV = "#059669" # Emerald Hover
        self.COLOR_DANGER = "#ef4444"      # Crimson Red
        self.COLOR_DANGER_HOV = "#dc2626"  # Red Hover
        self.COLOR_PURPLE = "#8b5cf6"      # Vibrant Violet
        self.COLOR_PURPLE_HOV = "#7c3aed"  # Violet Hover
        self.COLOR_BTN_SEC = "#18181b"     # OLED Neutral Surface
        self.COLOR_BTN_SEC_HOV = "#27272a" # OLED Neutral Hover
        self.COLOR_TEXT = "#ffffff"        # Pure Crisp White
        self.COLOR_MUTED = "#9ca3af"       # Zinc 400 Muted Gray
        self.COLOR_ROW_ALT = "#0a0a0a"     # OLED Subtle Row Alt

        self.root.configure(bg=self.COLOR_BG)

        # Set custom window icon if available
        icon_path = os.path.join(self.base_dir, "app_icon.ico")
        if not os.path.exists(icon_path):
            icon_path = os.path.join(self.app_dir, "app_icon.ico")
        if os.path.exists(icon_path):
            try:
                self.root.iconbitmap(icon_path)
            except Exception:
                pass

        # Load pipeline configuration
        self.config_file = os.path.join(self.app_dir, "pipeline_config.json")
        self.pipeline_cfg = self._load_pipeline_config()

        # Persistent disk activity log
        self.log_file_path = os.path.join(self.app_dir, "activity.log")
        try:
            with open(self.log_file_path, "a", encoding="utf-8") as _lf:
                _lf.write(f"\n{'='*60}\n[{datetime.now().strftime('%Y-%m-%d %H:%M:%S')}] Session started\n{'='*60}\n")
        except Exception:
            self.log_file_path = None

        self._configure_styles()
        self._build_ui()

        # Keyboard shortcuts
        self.root.bind("<Control-c>", self._on_ctrl_c)
        self.root.bind("<Control-C>", self._on_ctrl_c)
        self.root.bind("<Control-a>", self._on_ctrl_a)
        self.root.bind("<Control-A>", self._on_ctrl_a)
        self.root.bind("<Delete>", lambda e: self._delete_selected_rows())

        # Start periodic queue polling
        self.root.after(100, self._process_queue)

        # Log auto-detected sockseek config
        sock_conf = self.pipeline_cfg.get("sockseek_config")
        if sock_conf and os.path.isfile(sock_conf):
            parsed = parse_sockseek_conf(sock_conf)
            u = parsed.get("username", "")
            u_str = f" (User: {u})" if u else ""
            self.log(f"Auto-detected Sockseek config: {sock_conf}{u_str}", "info")

    # --------------------------------------------------------------------------
    # CONFIGURATION PERSISTENCE & AUTO-DETECTION (NO HARDCODED PERSONAL PATHS)
    # --------------------------------------------------------------------------
    def _detect_portable_tool_defaults(self):
        """
        Safely detect standard OS paths or binaries already on PATH without
        hardcoding machine-specific drive letters or usernames.
        """
        detected_conf = find_default_sockseek_config()
        conf_settings = parse_sockseek_conf(detected_conf) if detected_conf else {}
        slsk_dir = conf_settings.get("output-dir", "")

        sockseek_exe = shutil.which("sockseek") or ""
        sockseek_dir = os.path.dirname(sockseek_exe) if sockseek_exe else ""

        onetagger_exe = shutil.which("onetagger") or ""
        if not onetagger_exe and sys.platform == "win32":
            for candidate in [
                r"C:\Program Files\OneTagger\onetagger.exe",
                r"C:\Program Files (x86)\OneTagger\onetagger.exe",
                os.path.expandvars(r"%LOCALAPPDATA%\Programs\OneTagger\onetagger.exe"),
            ]:
                if os.path.isfile(candidate):
                    onetagger_exe = candidate
                    break

        ffmpeg_bin, _ = find_ffmpeg_binaries()
        lib_dir = ""
        if slsk_dir and os.path.isdir(os.path.dirname(slsk_dir)):
            lib_dir = os.path.dirname(slsk_dir)

        return {
            "music_library_dir": lib_dir,
            "soulseek_dir": slsk_dir,
            "sockseek_dir": sockseek_dir,
            "sockseek_exe": sockseek_exe,
            "sockseek_config": detected_conf or "",
            "sockseek_profile": "",
            "onetagger_exe": onetagger_exe,
            "spotiflac_exe": shutil.which("SpotBye") or "",
            "spotiflac_dir": "",
            "ffmpeg_exe": ffmpeg_bin or "",
            "shazam_downloads_dir": "",
            "auto_clean_flac_tags": True,
            "auto_check_library": True,
        }

    def _load_pipeline_config(self):
        default_cfg = self._detect_portable_tool_defaults()

        if os.path.exists(self.config_file):
            try:
                with open(self.config_file, "r", encoding="utf-8") as f:
                    data = json.load(f)
                    if isinstance(data, dict):
                        default_cfg.update(data)
            except Exception:
                pass

        # Align sockseek_dir / sockseek_exe if one is set
        if default_cfg.get("sockseek_exe") and not default_cfg.get("sockseek_dir"):
            default_cfg["sockseek_dir"] = os.path.dirname(default_cfg["sockseek_exe"])
        elif default_cfg.get("sockseek_dir") and not default_cfg.get("sockseek_exe"):
            cand_exe = os.path.join(default_cfg["sockseek_dir"], "sockseek.exe")
            if os.path.isfile(cand_exe):
                default_cfg["sockseek_exe"] = cand_exe

        # Re-check sockseek_config inside sockseek_dir if unset
        if not default_cfg.get("sockseek_config") or not os.path.exists(default_cfg["sockseek_config"]):
            detected_conf = find_default_sockseek_config(default_cfg.get("sockseek_dir"))
            if detected_conf and os.path.exists(detected_conf):
                default_cfg["sockseek_config"] = detected_conf

        # Align soulseek_dir if sockseek.conf defines output-dir
        if default_cfg.get("sockseek_config") and os.path.exists(default_cfg["sockseek_config"]):
            parsed = parse_sockseek_conf(default_cfg["sockseek_config"])
            if parsed.get("output-dir") and not default_cfg.get("soulseek_dir"):
                default_cfg["soulseek_dir"] = parsed["output-dir"]

        return default_cfg

    def _save_pipeline_config(self):
        try:
            with open(self.config_file, "w", encoding="utf-8") as f:
                json.dump(self.pipeline_cfg, f, indent=2)
        except Exception as e:
            self.log(f"Error saving config: {e}", "warning")

    # --------------------------------------------------------------------------
    # STYLES & UI CONSTRUCTION
    # --------------------------------------------------------------------------
    def _configure_styles(self):
        style = ttk.Style()
        style.theme_use("clam")

        style.configure(".", background=self.COLOR_BG, foreground=self.COLOR_TEXT, font=("Segoe UI", 9))

        style.configure("TNotebook", background=self.COLOR_BG, borderwidth=0)
        style.configure(
            "TNotebook.Tab",
            background="#0c0c0e",
            foreground=self.COLOR_MUTED,
            padding=[16, 7],
            font=("Segoe UI", 9, "bold"),
            borderwidth=0
        )
        style.map(
            "TNotebook.Tab",
            background=[("selected", self.COLOR_ACCENT)],
            foreground=[("selected", "#ffffff")]
        )

        style.configure(
            "Custom.Treeview",
            background=self.COLOR_BG,
            foreground=self.COLOR_TEXT,
            fieldbackground=self.COLOR_BG,
            rowheight=26,
            borderwidth=0,
            font=("Segoe UI", 9)
        )
        style.configure(
            "Custom.Treeview.Heading",
            background="#121214",
            foreground="#ffffff",
            font=("Segoe UI", 9, "bold"),
            relief="flat",
            padding=[6, 5]
        )
        style.map(
            "Custom.Treeview.Heading",
            background=[("active", "#222225")]
        )
        style.map(
            "Custom.Treeview",
            background=[("selected", self.COLOR_ACCENT)],
            foreground=[("selected", "#ffffff")]
        )

        style.configure(
            "Custom.Horizontal.TProgressbar",
            troughcolor="#0a0a0a",
            background=self.COLOR_ACCENT,
            borderwidth=0,
            thickness=10
        )

    def _build_ui(self):
        self.main_container = tk.Frame(self.root, bg=self.COLOR_BG)
        self.main_container.pack(fill="both", expand=True, padx=14, pady=12)

        self._build_header(self.main_container)
        self._build_input_tabs(self.main_container)
        self._build_results_section(self.main_container)
        self._build_footer(self.main_container)

    def _build_header(self, parent):
        header_frame = tk.Frame(parent, bg=self.COLOR_BG)
        header_frame.pack(fill="x", pady=(0, 10))

        title_label = tk.Label(
            header_frame,
            text="Tracklist to CSV & Downloader",
            font=("Segoe UI", 16, "bold"),
            bg=self.COLOR_BG,
            fg="#ffffff"
        )
        title_label.pack(side="left")

        self.status_pill = tk.Label(
            header_frame,
            text="Ready",
            font=("Segoe UI", 8, "bold"),
            bg=self.COLOR_BTN_SEC,
            fg="#38bdf8",
            highlightthickness=1,
            highlightbackground=self.COLOR_BORDER,
            padx=8,
            pady=3
        )
        self.status_pill.pack(side="right")

    def _build_input_tabs(self, parent):
        self.notebook = ttk.Notebook(parent, style="TNotebook")
        self.notebook.pack(fill="x", pady=(0, 10))

        # Tab 1: MixesDB & SoundCloud Mix Scraper
        self.tab_scraper = tk.Frame(self.notebook, bg=self.COLOR_CARD, padx=14, pady=12, highlightbackground=self.COLOR_BORDER, highlightthickness=1)
        self.notebook.add(self.tab_scraper, text="  MixesDB & SoundCloud  ")
        self._build_scraper_tab(self.tab_scraper)

        # Tab 2: Raw Tracklist Paste
        self.tab_paste = tk.Frame(self.notebook, bg=self.COLOR_CARD, padx=14, pady=12, highlightbackground=self.COLOR_BORDER, highlightthickness=1)
        self.notebook.add(self.tab_paste, text="  Raw tracklist  ")
        self._build_raw_paste_tab(self.tab_paste)

        # Tab 3: Downloader Pipeline
        self.tab_pipeline = tk.Frame(self.notebook, bg=self.COLOR_CARD, padx=14, pady=12, highlightbackground=self.COLOR_BORDER, highlightthickness=1)
        self.notebook.add(self.tab_pipeline, text="  Downloader pipeline  ")
        self._build_pipeline_tab(self.tab_pipeline)

        # Tab 4: Configuration
        self.tab_config = tk.Frame(self.notebook, bg=self.COLOR_CARD, padx=14, pady=10, highlightbackground=self.COLOR_BORDER, highlightthickness=1)
        self.notebook.add(self.tab_config, text="  Configuration  ")
        self._build_config_tab(self.tab_config)

    # --------------------------------------------------------------------------
    # TAB 1: MIXESDB SCRAPER
    # --------------------------------------------------------------------------
    def _build_scraper_tab(self, parent):
        self.scraper_parent = parent

        # Mode and Input Type Selector Row
        top_row = tk.Frame(parent, bg=self.COLOR_CARD)
        top_row.pack(fill="x", pady=(0, 6))

        tk.Label(
            top_row,
            text="Input Mode:",
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT
        ).pack(side="left", padx=(0, 8))

        self.scraper_input_type = tk.StringVar(value="SINGLE")
        rb_single = tk.Radiobutton(
            top_row,
            text="Single URL",
            variable=self.scraper_input_type,
            value="SINGLE",
            command=self._on_scraper_input_type_changed,
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT,
            selectcolor=self.COLOR_BORDER,
            activebackground=self.COLOR_CARD,
            activeforeground="#ffffff",
            font=("Segoe UI", 9)
        )
        rb_single.pack(side="left", padx=(0, 10))

        rb_batch = tk.Radiobutton(
            top_row,
            text="Batch list",
            variable=self.scraper_input_type,
            value="BATCH",
            command=self._on_scraper_input_type_changed,
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT,
            selectcolor=self.COLOR_BORDER,
            activebackground=self.COLOR_CARD,
            activeforeground="#ffffff",
            font=("Segoe UI", 9, "bold")
        )
        rb_batch.pack(side="left", padx=(0, 16))

        tk.Label(
            top_row,
            text="Type:",
            font=("Segoe UI", 8),
            bg=self.COLOR_CARD,
            fg=self.COLOR_MUTED
        ).pack(side="left", padx=(6, 4))

        self.mode_var = tk.StringVar(value="AUTO")
        for val, text in [
            ("AUTO", "Auto"),
            ("CATEGORY", "Category"),
            ("SINGLE", "Single mix"),
            ("SHAZAM", "Shazam"),
        ]:
            rb = tk.Radiobutton(
                top_row,
                text=text,
                variable=self.mode_var,
                value=val,
                bg=self.COLOR_CARD,
                fg=self.COLOR_TEXT,
                selectcolor=self.COLOR_BORDER,
                activebackground=self.COLOR_CARD,
                activeforeground="#ffffff",
                font=("Segoe UI", 8)
            )
            rb.pack(side="left", padx=(0, 8))

        # Single URL Container
        self.single_url_container = tk.Frame(parent, bg=self.COLOR_CARD)
        self.single_url_container.pack(fill="x", pady=(0, 6))

        tk.Label(
            self.single_url_container,
            text="URL or audio path:",
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT
        ).pack(side="left", padx=(0, 8))

        self.url_var = tk.StringVar()
        self.url_var.trace_add("write", self._on_url_changed)

        self.url_entry = tk.Entry(
            self.single_url_container,
            textvariable=self.url_var,
            font=("Segoe UI", 9),
            bg=self.COLOR_BG,
            fg="#ffffff",
            insertbackground="#ffffff",
            relief="flat",
            highlightthickness=1,
            highlightbackground=self.COLOR_BORDER,
            highlightcolor=self.COLOR_ACCENT
        )
        self.url_entry.pack(side="left", fill="x", expand=True, ipady=4, padx=(0, 6))

        btn_paste_url = tk.Button(
            self.single_url_container,
            text="Paste URL",
            command=self._paste_url_from_clipboard,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_BTN_SEC,
            fg="#ffffff",
            activebackground=self.COLOR_BTN_SEC_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=10,
            pady=3
        )
        btn_paste_url.pack(side="left", padx=(0, 6))

        btn_browse_mix = tk.Button(
            self.single_url_container,
            text="Local audio...",
            command=self._browse_mix_audio_file,
            font=("Segoe UI", 9),
            bg=self.COLOR_BTN_SEC,
            fg="#ffffff",
            activebackground=self.COLOR_BTN_SEC_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=8,
            pady=3
        )
        btn_browse_mix.pack(side="left")

        # Batch / Multi-URL Container (toggled on demand)
        self.batch_url_container = tk.Frame(parent, bg=self.COLOR_CARD)

        batch_header = tk.Frame(self.batch_url_container, bg=self.COLOR_CARD)
        batch_header.pack(fill="x", pady=(0, 4))

        tk.Label(
            batch_header,
            text="URLs or audio paths (one per line):",
            font=("Segoe UI", 8, "bold"),
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT
        ).pack(side="left")

        self.lbl_batch_count = tk.Label(
            batch_header,
            text="(0 URLs queued)",
            font=("Segoe UI", 8, "italic"),
            bg=self.COLOR_CARD,
            fg="#38bdf8"
        )
        self.lbl_batch_count.pack(side="left", padx=(8, 0))

        btn_batch_clear = tk.Button(
            batch_header,
            text="Clear",
            command=self._clear_batch_urls,
            font=("Segoe UI", 8),
            bg=self.COLOR_BTN_SEC,
            fg=self.COLOR_MUTED,
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=6,
            pady=1
        )
        btn_batch_clear.pack(side="right", padx=(4, 0))

        btn_batch_load = tk.Button(
            batch_header,
            text="Load .txt...",
            command=self._load_batch_urls_file,
            font=("Segoe UI", 8),
            bg=self.COLOR_BTN_SEC,
            fg="#ffffff",
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=6,
            pady=1
        )
        btn_batch_load.pack(side="right", padx=(4, 0))

        btn_batch_paste = tk.Button(
            batch_header,
            text="Paste lines",
            command=self._paste_batch_urls_from_clipboard,
            font=("Segoe UI", 8),
            bg=self.COLOR_BTN_SEC,
            fg="#ffffff",
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=6,
            pady=1
        )
        btn_batch_paste.pack(side="right", padx=(4, 0))

        batch_input_box = tk.Frame(self.batch_url_container, bg=self.COLOR_BORDER, padx=1, pady=1)
        batch_input_box.pack(fill="x", pady=(0, 4))

        batch_sb = tk.Scrollbar(batch_input_box, orient="vertical")
        self.txt_batch_urls = tk.Text(
            batch_input_box,
            height=4,
            font=("Consolas", 8),
            bg=self.COLOR_BG,
            fg="#ffffff",
            insertbackground="#ffffff",
            relief="flat",
            wrap="none",
            yscrollcommand=batch_sb.set
        )
        batch_sb.config(command=self.txt_batch_urls.yview)
        batch_sb.pack(side="right", fill="y")
        self.txt_batch_urls.pack(side="left", fill="x", expand=True)
        self.txt_batch_urls.bind("<KeyRelease>", lambda e: self._update_batch_count())

        # Filters & Delay Control Frame
        self.ctrl_frame = tk.Frame(parent, bg=self.COLOR_CARD)
        self.ctrl_frame.pack(fill="x", pady=(0, 6))

        self.chk_unidecode_var = tk.BooleanVar(value=True)
        chk_uni = tk.Checkbutton(
            self.ctrl_frame,
            text="Transliterate Unicode",
            variable=self.chk_unidecode_var,
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT,
            selectcolor=self.COLOR_BORDER,
            activebackground=self.COLOR_CARD,
            activeforeground="#ffffff",
            font=("Segoe UI", 8)
        )
        chk_uni.pack(side="left", padx=(0, 10))

        self.chk_exclude_ids_var = tk.BooleanVar(value=True)
        chk_ids = tk.Checkbutton(
            self.ctrl_frame,
            text="Filter unknown IDs",
            variable=self.chk_exclude_ids_var,
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT,
            selectcolor=self.COLOR_BORDER,
            activebackground=self.COLOR_CARD,
            activeforeground="#ffffff",
            font=("Segoe UI", 8)
        )
        chk_ids.pack(side="left", padx=(0, 10))

        self.chk_dedup_var = tk.BooleanVar(value=True)
        chk_dedup = tk.Checkbutton(
            self.ctrl_frame,
            text="Deduplicate tracks",
            variable=self.chk_dedup_var,
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT,
            selectcolor=self.COLOR_BORDER,
            activebackground=self.COLOR_CARD,
            activeforeground="#ffffff",
            font=("Segoe UI", 8)
        )
        chk_dedup.pack(side="left", padx=(0, 10))

        tk.Label(self.ctrl_frame, text="Delay (s):", font=("Segoe UI", 8), bg=self.COLOR_CARD, fg=self.COLOR_MUTED).pack(side="left", padx=(6, 2))
        self.spin_delay = tk.Spinbox(
            self.ctrl_frame,
            from_=0.2,
            to=5.0,
            increment=0.2,
            format="%.1f",
            width=4,
            bg=self.COLOR_BG,
            fg="#ffffff",
            buttonbackground=self.COLOR_BORDER,
            relief="flat",
            font=("Segoe UI", 8)
        )
        self.spin_delay.delete(0, "end")
        self.spin_delay.insert(0, "1.0")
        self.spin_delay.pack(side="left", padx=(0, 8))

        tk.Label(self.ctrl_frame, text="Max mixes/cat:", font=("Segoe UI", 8), bg=self.COLOR_CARD, fg=self.COLOR_MUTED).pack(side="left", padx=(6, 2))
        self.spin_max_mixes = tk.Spinbox(
            self.ctrl_frame,
            from_=0,
            to=500,
            increment=5,
            width=4,
            bg=self.COLOR_BG,
            fg="#ffffff",
            buttonbackground=self.COLOR_BORDER,
            relief="flat",
            font=("Segoe UI", 8)
        )
        self.spin_max_mixes.delete(0, "end")
        self.spin_max_mixes.insert(0, "0")
        self.spin_max_mixes.pack(side="left")
        tk.Label(self.ctrl_frame, text="(0 = all)", font=("Segoe UI", 7, "italic"), bg=self.COLOR_CARD, fg=self.COLOR_MUTED).pack(side="left", padx=(2, 0))

        # Optional Shazam Recognition Control Row
        self.shazam_ctrl_frame = tk.Frame(parent, bg=self.COLOR_CARD)
        self.shazam_ctrl_frame.pack(fill="x", pady=(0, 6))

        self.chk_shazam_var = tk.BooleanVar(value=False)
        self.chk_shazam_var.trace_add("write", self._on_url_changed)
        chk_shazam = tk.Checkbutton(
            self.shazam_ctrl_frame,
            text="Shazam mix recognition (SoundCloud, YouTube, audio)",
            variable=self.chk_shazam_var,
            bg=self.COLOR_CARD,
            fg="#38bdf8" if SHAZAM_AVAILABLE else self.COLOR_MUTED,
            selectcolor=self.COLOR_BORDER,
            activebackground=self.COLOR_CARD,
            activeforeground="#ffffff",
            font=("Segoe UI", 8, "bold")
        )
        chk_shazam.pack(side="left", padx=(0, 12))

        tk.Label(self.shazam_ctrl_frame, text="Sample step (s):", font=("Segoe UI", 8), bg=self.COLOR_CARD, fg=self.COLOR_MUTED).pack(side="left", padx=(4, 2))
        self.spin_shazam_step = tk.Spinbox(
            self.shazam_ctrl_frame,
            from_=15,
            to=120,
            increment=5,
            width=4,
            bg=self.COLOR_BG,
            fg="#ffffff",
            buttonbackground=self.COLOR_BORDER,
            relief="flat",
            font=("Segoe UI", 8)
        )
        self.spin_shazam_step.delete(0, "end")
        self.spin_shazam_step.insert(0, "45")
        self.spin_shazam_step.pack(side="left", padx=(0, 10))

        self.chk_shazam_retry_offset_var = tk.BooleanVar(value=True)
        chk_shazam_offset = tk.Checkbutton(
            self.shazam_ctrl_frame,
            text="Retry +20s on miss",
            variable=self.chk_shazam_retry_offset_var,
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT,
            selectcolor=self.COLOR_BORDER,
            activebackground=self.COLOR_CARD,
            activeforeground="#ffffff",
            font=("Segoe UI", 8)
        )
        chk_shazam_offset.pack(side="left", padx=(0, 10))

        self.chk_shazam_keep_audio_var = tk.BooleanVar(value=False)
        chk_shazam_keep = tk.Checkbutton(
            self.shazam_ctrl_frame,
            text="Keep downloaded audio",
            variable=self.chk_shazam_keep_audio_var,
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT,
            selectcolor=self.COLOR_BORDER,
            activebackground=self.COLOR_CARD,
            activeforeground="#ffffff",
            font=("Segoe UI", 8)
        )
        chk_shazam_keep.pack(side="left")

        # Time Period Segmentation Row (for long mixes)
        self.shazam_range_frame = tk.Frame(parent, bg=self.COLOR_CARD)
        self.shazam_range_frame.pack(fill="x", pady=(0, 6))

        tk.Label(
            self.shazam_range_frame,
            text="Time ranges:",
            font=("Segoe UI", 8, "bold"),
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT
        ).pack(side="left", padx=(0, 6))

        self.shazam_ranges_var = tk.StringVar()
        self.shazam_ranges_var.trace_add("write", self._on_url_changed)
        self.ent_shazam_ranges = tk.Entry(
            self.shazam_range_frame,
            textvariable=self.shazam_ranges_var,
            width=36,
            font=("Segoe UI", 8),
            bg=self.COLOR_BG,
            fg="#ffffff",
            insertbackground="#ffffff",
            relief="flat",
            highlightthickness=1,
            highlightbackground=self.COLOR_BORDER,
            highlightcolor=self.COLOR_ACCENT
        )
        self.ent_shazam_ranges.pack(side="left", ipady=2, padx=(0, 8))

        tk.Label(
            self.shazam_range_frame,
            text="e.g. 12:30-18:00, 1:15:00-1:22:00 (blank = full mix)",
            font=("Segoe UI", 8),
            bg=self.COLOR_CARD,
            fg=self.COLOR_MUTED
        ).pack(side="left")

        # Action Row
        action_row = tk.Frame(parent, bg=self.COLOR_CARD)
        action_row.pack(fill="x")

        self.btn_start = tk.Button(
            action_row,
            text="Start scraping",
            command=self._start_scraping,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_ACCENT,
            fg="#ffffff",
            activebackground=self.COLOR_ACCENT_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=16,
            pady=4
        )
        self.btn_start.pack(side="left", padx=(0, 8))

        self.btn_stop = tk.Button(
            action_row,
            text="Stop",
            command=self._stop_scraping,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_DANGER,
            fg="#ffffff",
            activebackground=self.COLOR_DANGER_HOV,
            activeforeground="#ffffff",
            relief="flat",
            state="disabled",
            cursor="hand2",
            padx=14,
            pady=4
        )
        self.btn_stop.pack(side="left", padx=(0, 8))

        btn_clear_url = tk.Button(
            action_row,
            text="Clear",
            command=self._clear_scraper_inputs,
            font=("Segoe UI", 9),
            bg=self.COLOR_BTN_SEC,
            fg=self.COLOR_TEXT,
            activebackground=self.COLOR_BTN_SEC_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=10,
            pady=4
        )
        btn_clear_url.pack(side="left")

        self.lbl_detected = tk.Label(
            action_row,
            text="",
            font=("Segoe UI", 8, "italic"),
            bg=self.COLOR_CARD,
            fg="#38bdf8"
        )
        self.lbl_detected.pack(side="right")

    # --------------------------------------------------------------------------
    # TAB 2: RAW TEXT PARSER
    # --------------------------------------------------------------------------
    def _build_raw_paste_tab(self, parent):
        top_row = tk.Frame(parent, bg=self.COLOR_CARD)
        top_row.pack(fill="x", pady=(0, 6))

        tk.Label(
            top_row,
            text="Tracklist text (one track per line):",
            font=("Segoe UI", 9),
            bg=self.COLOR_CARD,
            fg=self.COLOR_MUTED
        ).pack(side="left")

        btn_paste_parse = tk.Button(
            top_row,
            text="Paste & parse",
            command=self._paste_and_parse_raw_text,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_PURPLE,
            fg="#ffffff",
            activebackground=self.COLOR_PURPLE_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=12,
            pady=3
        )
        btn_paste_parse.pack(side="right")

        text_frame = tk.Frame(parent, bg=self.COLOR_BORDER, padx=1, pady=1)
        text_frame.pack(fill="x", pady=(0, 8))

        self.txt_raw = tk.Text(
            text_frame,
            height=5,
            font=("Consolas", 9),
            bg=self.COLOR_BG,
            fg="#ffffff",
            insertbackground="#ffffff",
            relief="flat",
            wrap="none"
        )
        self.txt_raw.pack(fill="both", expand=True)

        btn_row = tk.Frame(parent, bg=self.COLOR_CARD)
        btn_row.pack(fill="x")

        btn_parse = tk.Button(
            btn_row,
            text="Parse text",
            command=self._parse_raw_text_input,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_ACCENT,
            fg="#ffffff",
            activebackground=self.COLOR_ACCENT_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=14,
            pady=4
        )
        btn_parse.pack(side="left", padx=(0, 8))

        btn_clear_txt = tk.Button(
            btn_row,
            text="Clear",
            command=lambda: self.txt_raw.delete("1.0", "end"),
            font=("Segoe UI", 9),
            bg=self.COLOR_BTN_SEC,
            fg=self.COLOR_TEXT,
            activebackground=self.COLOR_BTN_SEC_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=10,
            pady=4
        )
        btn_clear_txt.pack(side="left")

    # --------------------------------------------------------------------------
    # TAB 3: DOWNLOADER PIPELINE
    # --------------------------------------------------------------------------
    def _build_pipeline_tab(self, parent):
        action_card = tk.LabelFrame(
            parent,
            text=" Pipeline ",
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_CARD,
            fg="#38bdf8",
            padx=12,
            pady=8
        )
        action_card.pack(fill="x", pady=(0, 10))

        step_row = tk.Frame(action_card, bg=self.COLOR_CARD)
        step_row.pack(fill="x", pady=(0, 6))

        # Button 1: Run Soulseek Batch Search
        self.btn_pipe_sockseek = tk.Button(
            step_row,
            text="1. Run Soulseek",
            command=self._pipeline_step1_run_sockseek,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_SUCCESS,
            fg="#ffffff",
            activebackground=self.COLOR_SUCCESS_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=12,
            pady=5
        )
        self.btn_pipe_sockseek.pack(side="left", padx=(0, 8))

        # Stop Sockseek button
        self.btn_stop_sockseek = tk.Button(
            step_row,
            text="Stop Sockseek",
            command=self._stop_sockseek,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_DANGER,
            fg="#ffffff",
            activebackground=self.COLOR_DANGER_HOV,
            activeforeground="#ffffff",
            relief="flat",
            state="disabled",
            cursor="hand2",
            padx=10,
            pady=5
        )
        self.btn_stop_sockseek.pack(side="left", padx=(0, 8))

        # Button 2: Check downloads and extract unfounds
        self.btn_pipe_check = tk.Button(
            step_row,
            text="2. Check library",
            command=self._pipeline_step2_check_downloads,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_ACCENT,
            fg="#ffffff",
            activebackground=self.COLOR_ACCENT_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=12,
            pady=5
        )
        self.btn_pipe_check.pack(side="left", padx=(0, 8))

        # Button 3: Tag in OneTagger (Beatport)
        self.btn_pipe_onetagger = tk.Button(
            step_row,
            text="3. Open OneTagger",
            command=self._pipeline_step3_launch_onetagger,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_PURPLE,
            fg="#ffffff",
            activebackground=self.COLOR_PURPLE_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=12,
            pady=5
        )
        self.btn_pipe_onetagger.pack(side="left", padx=(0, 8))

        # 1-Click Auto-Pipeline
        btn_pipe_all = tk.Button(
            step_row,
            text="Run full pipeline",
            command=self._pipeline_run_full_auto,
            font=("Segoe UI", 9, "bold"),
            bg="#0284c7",
            fg="#ffffff",
            activebackground="#0369a1",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=12,
            pady=5
        )
        btn_pipe_all.pack(side="right")

        # Exception Sniper Row
        sniper_row = tk.Frame(action_card, bg=self.COLOR_CARD)
        sniper_row.pack(fill="x", pady=(2, 4))

        tk.Label(
            sniper_row,
            text="Missing track tool:",
            font=("Segoe UI", 8, "bold"),
            bg=self.COLOR_CARD,
            fg=self.COLOR_MUTED
        ).pack(side="left", padx=(0, 6))

        btn_launch_spot = tk.Button(
            sniper_row,
            text="Launch SpotBye",
            command=self._pipeline_launch_spotbye,
            font=("Segoe UI", 8, "bold"),
            bg=self.COLOR_BTN_SEC,
            fg="#ffffff",
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=8,
            pady=1
        )
        btn_launch_spot.pack(side="left", padx=(0, 8))

        # Quick Explorer Shortcuts Row
        explorer_row = tk.Frame(action_card, bg=self.COLOR_CARD)
        explorer_row.pack(fill="x", pady=(4, 0))

        tk.Label(
            explorer_row,
            text="Folders:",
            font=("Segoe UI", 8, "bold"),
            bg=self.COLOR_CARD,
            fg=self.COLOR_MUTED
        ).pack(side="left", padx=(0, 8))

        btn_open_lib = tk.Button(
            explorer_row,
            text="Music library",
            command=lambda: self._open_folder_or_link("music_library_dir", "Music Library Folder"),
            font=("Segoe UI", 8),
            bg=self.COLOR_BTN_SEC,
            fg=self.COLOR_TEXT,
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=6,
            pady=1
        )
        btn_open_lib.pack(side="left", padx=(0, 6))

        btn_open_slsk = tk.Button(
            explorer_row,
            text="Soulseek downloads",
            command=lambda: self._open_folder_or_link("soulseek_dir", "Soulseek Downloads Folder"),
            font=("Segoe UI", 8),
            bg=self.COLOR_BTN_SEC,
            fg=self.COLOR_TEXT,
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=6,
            pady=1
        )
        btn_open_slsk.pack(side="left", padx=(0, 6))

        btn_open_sockdir = tk.Button(
            explorer_row,
            text="Sockseek folder",
            command=lambda: self._open_folder_or_link("sockseek_dir", "Sockseek CLI Folder"),
            font=("Segoe UI", 8),
            bg=self.COLOR_BTN_SEC,
            fg=self.COLOR_TEXT,
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=6,
            pady=1
        )
        btn_open_sockdir.pack(side="left", padx=(0, 6))

        btn_open_spoti = tk.Button(
            explorer_row,
            text="SpotBye downloads",
            command=lambda: self._open_folder_or_link("spotiflac_dir", "SpotBye Downloads Folder"),
            font=("Segoe UI", 8),
            bg=self.COLOR_BTN_SEC,
            fg=self.COLOR_TEXT,
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=6,
            pady=1
        )
        btn_open_spoti.pack(side="left", padx=(0, 6))

        btn_open_sockconf = tk.Button(
            explorer_row,
            text="sockseek.conf",
            command=self._open_sockseek_conf,
            font=("Segoe UI", 8),
            bg=self.COLOR_BTN_SEC,
            fg=self.COLOR_TEXT,
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=6,
            pady=1
        )
        btn_open_sockconf.pack(side="left", padx=(0, 6))

        self.lbl_pipeline_summary = tk.Label(
            explorer_row,
            text="Ready",
            font=("Segoe UI", 8, "italic"),
            bg=self.COLOR_CARD,
            fg="#34d399"
        )
        self.lbl_pipeline_summary.pack(side="right")

        # Linked Tool Readiness Strip
        readiness_card = tk.LabelFrame(
            parent,
            text=" Linked tools ",
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_CARD,
            fg="#94a3b8",
            padx=12,
            pady=8
        )
        readiness_card.pack(fill="x")

        readiness_row = tk.Frame(readiness_card, bg=self.COLOR_CARD)
        readiness_row.pack(fill="x")

        self.pipeline_status_labels = {}
        for key, label_txt in [
            ("music_library_dir", "Library"),
            ("sockseek_exe", "Sockseek"),
            ("onetagger_exe", "OneTagger"),
            ("spotiflac_exe", "SpotBye"),
            ("ffmpeg_exe", "FFmpeg"),
        ]:
            pill = tk.Label(
                readiness_row,
                text=f"{label_txt}: ...",
                font=("Segoe UI", 8, "bold"),
                bg=self.COLOR_BTN_SEC,
                fg=self.COLOR_MUTED,
                padx=8,
                pady=3
            )
            pill.pack(side="left", padx=(0, 8))
            self.pipeline_status_labels[key] = pill

        tk.Button(
            readiness_row,
            text="Configure paths...",
            command=lambda: self.notebook.select(self.tab_config),
            font=("Segoe UI", 8, "bold"),
            bg=self.COLOR_ACCENT,
            fg="#ffffff",
            activebackground=self.COLOR_ACCENT_HOV,
            relief="flat",
            cursor="hand2",
            padx=10,
            pady=3
        ).pack(side="right")

    # --------------------------------------------------------------------------
    # TAB 4: MODULAR CONFIGURATION PANEL
    # --------------------------------------------------------------------------
    def _build_config_tab(self, parent):
        cols = tk.Frame(parent, bg=self.COLOR_CARD)
        cols.pack(fill="x", pady=(0, 6))

        left_card = tk.LabelFrame(
            cols,
            text=" Folders ",
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_CARD,
            fg="#38bdf8",
            padx=10,
            pady=6
        )
        left_card.pack(side="left", fill="both", expand=True, padx=(0, 8))

        right_card = tk.LabelFrame(
            cols,
            text=" External programs ",
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_CARD,
            fg="#a78bfa",
            padx=10,
            pady=6
        )
        right_card.pack(side="left", fill="both", expand=True)

        self.config_entries = {}
        self.config_badges = {}

        def _add_path_row(container, label_txt, cfg_key, browse_cmd, extra_btn=None):
            row = tk.Frame(container, bg=self.COLOR_CARD)
            row.pack(fill="x", pady=2)
            tk.Label(row, text=label_txt, font=("Segoe UI", 8), bg=self.COLOR_CARD, fg=self.COLOR_MUTED, width=18, anchor="w").pack(side="left")
            ent = tk.Entry(row, font=("Segoe UI", 8), bg=self.COLOR_BG, fg="#ffffff", insertbackground="#ffffff", relief="flat", highlightthickness=1, highlightbackground=self.COLOR_BORDER)
            ent.insert(0, self.pipeline_cfg.get(cfg_key, ""))
            ent.pack(side="left", fill="x", expand=True, padx=(0, 4), ipady=2)
            badge = tk.Label(row, text="", font=("Segoe UI", 7, "bold"), bg=self.COLOR_CARD, fg=self.COLOR_MUTED, width=9, anchor="e")
            badge.pack(side="left", padx=(0, 4))
            tk.Button(row, text="Browse...", command=browse_cmd, font=("Segoe UI", 7), bg=self.COLOR_BTN_SEC, fg="#ffffff", activebackground=self.COLOR_BTN_SEC_HOV, relief="flat", cursor="hand2").pack(side="left")
            if extra_btn:
                extra_txt, extra_cmd = extra_btn
                tk.Button(row, text=extra_txt, command=extra_cmd, font=("Segoe UI", 7), bg=self.COLOR_BTN_SEC, fg="#ffffff", activebackground=self.COLOR_BTN_SEC_HOV, relief="flat", cursor="hand2").pack(side="left", padx=(3, 0))
            self.config_entries[cfg_key] = ent
            self.config_badges[cfg_key] = badge
            return ent

        # Left column: Folders
        self.ent_lib_dir = _add_path_row(
            left_card, "Music Library (Root):", "music_library_dir",
            lambda: self._browse_dir(self.ent_lib_dir, "music_library_dir")
        )
        self.ent_slsk_dir = _add_path_row(
            left_card, "Soulseek Downloads:", "soulseek_dir",
            lambda: self._browse_dir(self.ent_slsk_dir, "soulseek_dir")
        )
        self.ent_spoti_dir = _add_path_row(
            left_card, "SpotBye Downloads:", "spotiflac_dir",
            lambda: self._browse_dir(self.ent_spoti_dir, "spotiflac_dir")
        )
        self.ent_shazam_dir = _add_path_row(
            left_card, "Shazam Audio Cache:", "shazam_downloads_dir",
            lambda: self._browse_dir(self.ent_shazam_dir, "shazam_downloads_dir")
        )

        # Behavior checkboxes inside left card
        opt_row = tk.Frame(left_card, bg=self.COLOR_CARD)
        opt_row.pack(fill="x", pady=(6, 0))

        self.chk_auto_clean_flac_var = tk.BooleanVar(value=bool(self.pipeline_cfg.get("auto_clean_flac_tags", True)))
        tk.Checkbutton(
            opt_row,
            text="Auto-clean FLAC tags after Soulseek",
            variable=self.chk_auto_clean_flac_var,
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT,
            selectcolor=self.COLOR_BORDER,
            activebackground=self.COLOR_CARD,
            activeforeground="#ffffff",
            font=("Segoe UI", 8)
        ).pack(side="left", padx=(0, 8))

        self.chk_auto_check_lib_var = tk.BooleanVar(value=bool(self.pipeline_cfg.get("auto_check_library", True)))
        tk.Checkbutton(
            opt_row,
            text="Check library after scrape/Shazam",
            variable=self.chk_auto_check_lib_var,
            bg=self.COLOR_CARD,
            fg=self.COLOR_TEXT,
            selectcolor=self.COLOR_BORDER,
            activebackground=self.COLOR_CARD,
            activeforeground="#ffffff",
            font=("Segoe UI", 8)
        ).pack(side="left")

        # Right column: External Executables & CLI Config
        self.ent_sock_exe = _add_path_row(
            right_card, "Sockseek CLI (.exe):", "sockseek_exe",
            lambda: self._browse_file(self.ent_sock_exe, "sockseek_exe", "Select sockseek.exe")
        )
        self.ent_sock_conf = _add_path_row(
            right_card, "Sockseek Config:", "sockseek_config",
            self._browse_sockseek_conf,
            extra_btn=("Edit", self._open_sockseek_conf)
        )
        self.ent_onetagger_exe = _add_path_row(
            right_card, "OneTagger (.exe):", "onetagger_exe",
            lambda: self._browse_file(self.ent_onetagger_exe, "onetagger_exe", "Select onetagger.exe")
        )
        self.ent_spoti_exe = _add_path_row(
            right_card, "SpotBye / SpotiFLAC:", "spotiflac_exe",
            lambda: self._browse_file(self.ent_spoti_exe, "spotiflac_exe", "Select SpotBye / SpotiFLAC Executable")
        )
        self.ent_ffmpeg_exe = _add_path_row(
            right_card, "FFmpeg (.exe):", "ffmpeg_exe",
            lambda: self._browse_file(self.ent_ffmpeg_exe, "ffmpeg_exe", "Select ffmpeg.exe")
        )

        # Extra Sockseek CLI args row
        args_row = tk.Frame(right_card, bg=self.COLOR_CARD)
        args_row.pack(fill="x", pady=2)
        tk.Label(args_row, text="Sockseek Extra Args:", font=("Segoe UI", 8), bg=self.COLOR_CARD, fg=self.COLOR_MUTED, width=18, anchor="w").pack(side="left")
        self.ent_sock_args = tk.Entry(args_row, font=("Segoe UI", 8), bg=self.COLOR_BG, fg="#ffffff", insertbackground="#ffffff", relief="flat", highlightthickness=1, highlightbackground=self.COLOR_BORDER)
        self.ent_sock_args.insert(0, self.pipeline_cfg.get("sockseek_profile", ""))
        self.ent_sock_args.pack(side="left", fill="x", expand=True, ipady=2)

        # Bottom Config Action Bar
        cfg_actions = tk.Frame(parent, bg=self.COLOR_CARD)
        cfg_actions.pack(fill="x", pady=(2, 0))

        tk.Button(
            cfg_actions,
            text="Save configuration",
            command=self._save_pipeline_config_from_ui,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_SUCCESS,
            fg="#ffffff",
            activebackground=self.COLOR_SUCCESS_HOV,
            relief="flat",
            cursor="hand2",
            padx=14,
            pady=4
        ).pack(side="left", padx=(0, 8))

        tk.Button(
            cfg_actions,
            text="Auto-detect tools",
            command=self._auto_detect_all_tools_ui,
            font=("Segoe UI", 8, "bold"),
            bg=self.COLOR_ACCENT,
            fg="#ffffff",
            activebackground=self.COLOR_ACCENT_HOV,
            relief="flat",
            cursor="hand2",
            padx=10,
            pady=4
        ).pack(side="left", padx=(0, 8))

        tk.Button(
            cfg_actions,
            text="Reset paths",
            command=self._reset_pipeline_config,
            font=("Segoe UI", 8),
            bg=self.COLOR_BTN_SEC,
            fg="#f87171",
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=10,
            pady=4
        ).pack(side="left")

        self.lbl_sock_conf_status = tk.Label(
            cfg_actions,
            text="",
            font=("Segoe UI", 8, "italic"),
            bg=self.COLOR_CARD,
            fg="#34d399"
        )
        self.lbl_sock_conf_status.pack(side="right")

        self._update_sockseek_conf_status()
        self._update_tool_badges()

    def _refresh_config_ui_from_cfg(self):
        for cfg_key, ent in getattr(self, "config_entries", {}).items():
            ent.delete(0, "end")
            ent.insert(0, self.pipeline_cfg.get(cfg_key, ""))
        if hasattr(self, "ent_sock_args"):
            self.ent_sock_args.delete(0, "end")
            self.ent_sock_args.insert(0, self.pipeline_cfg.get("sockseek_profile", ""))
        if hasattr(self, "chk_auto_clean_flac_var"):
            self.chk_auto_clean_flac_var.set(bool(self.pipeline_cfg.get("auto_clean_flac_tags", True)))
        if hasattr(self, "chk_auto_check_lib_var"):
            self.chk_auto_check_lib_var.set(bool(self.pipeline_cfg.get("auto_check_library", True)))
        self._update_sockseek_conf_status()
        self._update_tool_badges()

    def _update_tool_badges(self):
        dir_keys = {"music_library_dir", "soulseek_dir", "spotiflac_dir", "shazam_downloads_dir"}
        for cfg_key, badge in getattr(self, "config_badges", {}).items():
            val = self.pipeline_cfg.get(cfg_key, "").strip()
            if cfg_key in dir_keys:
                ok = bool(val and os.path.isdir(val))
            else:
                ok = bool(val and os.path.isfile(val))
                if not ok and cfg_key == "ffmpeg_exe":
                    ff, _ = find_ffmpeg_binaries()
                    ok = bool(ff)
            if ok:
                badge.config(text="✓ Linked", fg="#34d399")
            elif val:
                badge.config(text="✗ Missing", fg="#f87171")
            else:
                badge.config(text="Unlinked", fg=self.COLOR_MUTED)

        for cfg_key, pill in getattr(self, "pipeline_status_labels", {}).items():
            name = pill.cget("text").split(":")[0]
            val = self.pipeline_cfg.get(cfg_key, "").strip()
            if cfg_key == "music_library_dir":
                ok = bool(val and os.path.isdir(val))
            elif cfg_key == "ffmpeg_exe":
                ff, _ = find_ffmpeg_binaries(val)
                ok = bool(ff)
            else:
                ok = bool(val and os.path.isfile(val))
            if ok:
                pill.config(text=f"{name}: ✓", fg="#34d399")
            else:
                pill.config(text=f"{name}: —", fg=self.COLOR_MUTED)

    def _ensure_linked_path(self, cfg_key, label, is_dir=False, filetypes=None, extra_info=""):
        """
        Verify a required external program or folder is configured and exists.
        If missing, safely prompt the user to browse and link it on-demand.
        """
        current = (self.pipeline_cfg.get(cfg_key) or "").strip()
        exists = os.path.isdir(current) if is_dir else os.path.isfile(current)
        if exists:
            return current

        prompt_msg = (
            f"{label} is not linked yet (or the saved path no longer exists).\n\n"
            f"{extra_info}"
            f"Would you like to browse and link {label} now?"
        )
        if not messagebox.askyesno(f"Link {label}", prompt_msg, parent=self.root):
            return ""

        if is_dir:
            chosen = filedialog.askdirectory(parent=self.root, title=f"Select {label}")
        else:
            ft = filetypes or [("Executables", "*.exe"), ("All Files", "*.*")]
            chosen = filedialog.askopenfilename(parent=self.root, title=f"Locate {label}", filetypes=ft)

        if not chosen:
            return ""

        self.pipeline_cfg[cfg_key] = chosen
        if cfg_key == "sockseek_exe":
            sdir = os.path.dirname(chosen)
            self.pipeline_cfg["sockseek_dir"] = sdir
            conf_cand = find_default_sockseek_config(sdir)
            if conf_cand and not self.pipeline_cfg.get("sockseek_config"):
                self.pipeline_cfg["sockseek_config"] = conf_cand
                parsed = parse_sockseek_conf(conf_cand)
                if parsed.get("output-dir") and not self.pipeline_cfg.get("soulseek_dir"):
                    self.pipeline_cfg["soulseek_dir"] = parsed["output-dir"]

        self._save_pipeline_config()
        self._refresh_config_ui_from_cfg()
        self.log(f"Linked {label}: {chosen}", "success")
        return chosen

    def _open_folder_or_link(self, cfg_key, label):
        path = (self.pipeline_cfg.get(cfg_key) or "").strip()
        if not path or not os.path.isdir(path):
            path = self._ensure_linked_path(cfg_key, label, is_dir=True)
            if not path:
                return
        self._open_folder(path)

    def _auto_detect_all_tools_ui(self):
        detected = self._detect_portable_tool_defaults()
        updated = 0
        for k in ("music_library_dir", "soulseek_dir", "sockseek_dir", "sockseek_exe", "sockseek_config", "onetagger_exe", "spotiflac_exe", "ffmpeg_exe"):
            if detected.get(k) and not (self.pipeline_cfg.get(k) and (os.path.exists(self.pipeline_cfg[k]))):
                self.pipeline_cfg[k] = detected[k]
                updated += 1
        self._save_pipeline_config()
        self._refresh_config_ui_from_cfg()
        self.log(f"Auto-detect scan complete ({updated} path(s) populated from PATH / standard installs).", "info")
        self._show_toast(f"Detected {updated} path(s)")

    def _reset_pipeline_config(self):
        if not messagebox.askyesno("Reset Configuration", "Clear all configured folder and program paths back to clean defaults?"):
            return
        self.pipeline_cfg = {
            "music_library_dir": "",
            "soulseek_dir": "",
            "sockseek_dir": "",
            "sockseek_exe": "",
            "sockseek_config": "",
            "sockseek_profile": "",
            "onetagger_exe": "",
            "spotiflac_exe": "",
            "spotiflac_dir": "",
            "ffmpeg_exe": "",
            "shazam_downloads_dir": "",
            "auto_clean_flac_tags": True,
            "auto_check_library": True,
        }
        self._save_pipeline_config()
        self._refresh_config_ui_from_cfg()
        self.log("Configuration reset to clean defaults.", "warning")
        self._show_toast("Configuration Reset")

    def _browse_file(self, entry_widget, config_key, title="Select Executable"):
        path = filedialog.askopenfilename(
            parent=self.root,
            title=title,
            filetypes=[("Executables", "*.exe"), ("All Files", "*.*")]
        )
        if path:
            entry_widget.delete(0, "end")
            entry_widget.insert(0, path)
            self.pipeline_cfg[config_key] = path
            if config_key == "sockseek_exe":
                sdir = os.path.dirname(path)
                self.pipeline_cfg["sockseek_dir"] = sdir
                conf_cand = find_default_sockseek_config(sdir)
                if conf_cand and not self.pipeline_cfg.get("sockseek_config"):
                    self.pipeline_cfg["sockseek_config"] = conf_cand
                    self._refresh_config_ui_from_cfg()
            self._save_pipeline_config()
            self._update_tool_badges()

    def _browse_dir(self, entry_widget, config_key):
        path = filedialog.askdirectory(parent=self.root, title="Select Directory")
        if path:
            entry_widget.delete(0, "end")
            entry_widget.insert(0, path)
            self.pipeline_cfg[config_key] = path
            self._save_pipeline_config()
            self._update_tool_badges()

    def _browse_sockseek_conf(self):
        initial_dir = ""
        current = self.pipeline_cfg.get("sockseek_config", "")
        if current and os.path.exists(os.path.dirname(current)):
            initial_dir = os.path.dirname(current)
        elif os.environ.get("APPDATA"):
            candidate_appdata = os.path.join(os.environ.get("APPDATA"), "sockseek")
            if os.path.exists(candidate_appdata):
                initial_dir = candidate_appdata

        path = filedialog.askopenfilename(
            parent=self.root,
            title="Select Sockseek Configuration File",
            initialdir=initial_dir or None,
            filetypes=[("Sockseek Config (*.conf)", "*.conf"), ("Config / INI Files", "*.conf;*.ini;*.txt"), ("All Files", "*.*")]
        )
        if path:
            self.ent_sock_conf.delete(0, "end")
            self.ent_sock_conf.insert(0, path)
            self.pipeline_cfg["sockseek_config"] = path
            parsed = parse_sockseek_conf(path)
            if "output-dir" in parsed and parsed["output-dir"]:
                self.ent_slsk_dir.delete(0, "end")
                self.ent_slsk_dir.insert(0, parsed["output-dir"])
                self.pipeline_cfg["soulseek_dir"] = parsed["output-dir"]
                self.log(f"Synced Soulseek Output to '{parsed['output-dir']}' from {os.path.basename(path)}", "info")
            self._save_pipeline_config()
            self._update_sockseek_conf_status()
            self._update_tool_badges()

    def _open_sockseek_conf(self):
        conf_path = self.ent_sock_conf.get().strip() if hasattr(self, 'ent_sock_conf') else self.pipeline_cfg.get("sockseek_config", "")
        if not conf_path or not os.path.exists(conf_path):
            conf_path = self._ensure_linked_path(
                "sockseek_config",
                "Sockseek Configuration (sockseek.conf)",
                is_dir=False,
                filetypes=[("Sockseek Config (*.conf)", "*.conf"), ("All Files", "*.*")]
            )
            if not conf_path:
                return
        try:
            if sys.platform == "win32":
                os.startfile(conf_path)
            else:
                subprocess.Popen(["xdg-open", conf_path])
        except Exception:
            try:
                subprocess.Popen(["notepad.exe", conf_path])
            except Exception as e:
                messagebox.showerror("Error Opening File", f"Could not open config file:\n{e}")

    def _update_sockseek_conf_status(self):
        if not hasattr(self, 'lbl_sock_conf_status') or not hasattr(self, 'ent_sock_conf'):
            return
        conf_path = self.ent_sock_conf.get().strip()
        if conf_path and os.path.isfile(conf_path):
            parsed = parse_sockseek_conf(conf_path)
            user = parsed.get("username", "")
            if user:
                self.lbl_sock_conf_status.config(text=f"Sockseek Conf: ✓ {user}", fg="#34d399")
            else:
                self.lbl_sock_conf_status.config(text="Sockseek Conf: ✓ Active", fg="#34d399")
        elif conf_path:
            self.lbl_sock_conf_status.config(text="Sockseek Conf: ✗ Missing", fg="#f87171")
        else:
            self.lbl_sock_conf_status.config(text="Sockseek Conf: Not linked", fg=self.COLOR_MUTED)

    def _save_pipeline_config_from_ui(self):
        for cfg_key, ent in getattr(self, "config_entries", {}).items():
            self.pipeline_cfg[cfg_key] = ent.get().strip()
        if self.pipeline_cfg.get("sockseek_exe"):
            self.pipeline_cfg["sockseek_dir"] = os.path.dirname(self.pipeline_cfg["sockseek_exe"])
        if hasattr(self, 'ent_sock_args'):
            self.pipeline_cfg["sockseek_profile"] = self.ent_sock_args.get().strip()
        if hasattr(self, 'chk_auto_clean_flac_var'):
            self.pipeline_cfg["auto_clean_flac_tags"] = bool(self.chk_auto_clean_flac_var.get())
        if hasattr(self, 'chk_auto_check_lib_var'):
            self.pipeline_cfg["auto_check_library"] = bool(self.chk_auto_check_lib_var.get())

        conf_path = self.pipeline_cfg.get("sockseek_config", "")
        if conf_path and os.path.isfile(conf_path):
            parsed = parse_sockseek_conf(conf_path)
            if parsed.get("output-dir") and not self.pipeline_cfg.get("soulseek_dir"):
                self.pipeline_cfg["soulseek_dir"] = parsed["output-dir"]
                if hasattr(self, 'ent_slsk_dir'):
                    self.ent_slsk_dir.delete(0, "end")
                    self.ent_slsk_dir.insert(0, parsed["output-dir"])

        self._save_pipeline_config()
        self._update_sockseek_conf_status()
        self._update_tool_badges()
        self._show_toast("Configuration saved")
        self.log("Configuration paths and options saved to pipeline_config.json.", "success")

    def _open_folder(self, folder_path):
        if not folder_path or not os.path.exists(folder_path):
            messagebox.showwarning("Folder Not Found", f"Directory does not exist:\n{folder_path}")
            return
        try:
            if sys.platform == "win32":
                os.startfile(folder_path)
            else:
                subprocess.Popen(["xdg-open", folder_path])
        except Exception as e:
            messagebox.showerror("Error", f"Could not open directory:\n{e}")

    # --------------------------------------------------------------------------
    # PIPELINE STEP 1: RUN SOULSEEK (SOCKSEEK CLI) BATCH SEARCH
    # --------------------------------------------------------------------------
    def _pipeline_step1_run_sockseek(self):
        if not self.master_track_list:
            messagebox.showwarning("No Tracks", "Please scrape a tracklist or load a CSV first.")
            return

        sockseek_exe = self._ensure_linked_path(
            "sockseek_exe",
            "Sockseek CLI (sockseek.exe)",
            is_dir=False,
            filetypes=[("Sockseek Executable", "sockseek*.exe"), ("Executables", "*.exe"), ("All Files", "*.*")],
            extra_info="Sockseek CLI is used for automated Soulseek batch searching.\n"
        )
        if not sockseek_exe:
            return
        sockseek_dir = self.pipeline_cfg.get("sockseek_dir") or os.path.dirname(sockseek_exe)

        unfounds = [t for t in self.master_track_list if t.get('Status', '') in ('', 'Ready', 'Unfound', '🔴 Unfound')]
        if not unfounds:
            if messagebox.askyesno("All Tracks Marked Found", "All tracks are currently marked as downloaded.\nDo you want to re-run Soulseek batch search for all tracks anyway?"):
                unfounds = self.master_track_list
            else:
                return

        unfounds_csv = self._export_unfounds_csv(unfounds)

        if hasattr(self, 'btn_pipe_sockseek'):
            self.btn_pipe_sockseek.config(state="disabled")
        if hasattr(self, 'btn_stop_sockseek'):
            self.btn_stop_sockseek.config(state="normal")
        self.status_pill.config(text="Soulseek Searching...", bg="#059669", fg="#ffffff")
        self.sockseek_abort_event.clear()

        self.pipeline_thread = threading.Thread(
            target=self._sockseek_worker,
            args=(sockseek_exe, sockseek_dir, unfounds_csv),
            daemon=True
        )
        self.pipeline_thread.start()

    # --------------------------------------------------------------------------
    # PIPELINE STEP 2: CHECK DOWNLOADS & MATCH TRACKS ACROSS MUSIC LIBRARY
    # --------------------------------------------------------------------------
    def _pipeline_step2_check_downloads(self):
        if not self.master_track_list:
            messagebox.showwarning("No Tracks", "No tracks loaded in table.")
            return

        lib_dir = (self.pipeline_cfg.get("music_library_dir") or "").strip()
        slsk_dir = (self.pipeline_cfg.get("soulseek_dir") or "").strip()

        if (not lib_dir or not os.path.isdir(lib_dir)) and (not slsk_dir or not os.path.isdir(slsk_dir)):
            lib_dir = self._ensure_linked_path(
                "music_library_dir",
                "Music Library Folder",
                is_dir=True,
                extra_info="Your Music Library root folder is scanned to match tracks you already own.\n"
            )
            if not lib_dir:
                return

        dirs_to_scan = []
        if lib_dir and os.path.exists(lib_dir):
            dirs_to_scan.append(lib_dir)
        if slsk_dir and os.path.exists(slsk_dir) and slsk_dir not in dirs_to_scan:
            try:
                if not lib_dir or os.path.commonpath([lib_dir, slsk_dir]) != lib_dir:
                    dirs_to_scan.append(slsk_dir)
            except Exception:
                dirs_to_scan.append(slsk_dir)

        if not dirs_to_scan:
            messagebox.showwarning("Invalid Path", f"No music library directory found to scan:\n{lib_dir}")
            return

        all_audio_files = []
        seen_paths = set()
        for d in dirs_to_scan:
            self.log(f"Scanning all folders in: {d}...", "info")
            scanned = scan_directory_for_audio_files(d)
            for fname, fpath in scanned:
                norm_p = os.path.normpath(fpath).lower()
                if norm_p not in seen_paths:
                    seen_paths.add(norm_p)
                    all_audio_files.append((fname, fpath))

        self.log(f"Indexed {len(all_audio_files)} audio tracks across music library folders.", "info")

        found_slsk_count = 0
        found_lib_count = 0
        unfound_tracks = []

        for track in self.master_track_list:
            artist = track['Artist']
            title = track['Title']

            matched_file = None
            for fname, fpath in all_audio_files:
                if match_track_to_file(artist, title, fname):
                    matched_file = fpath
                    break

            if matched_file:
                norm_p = os.path.normpath(matched_file)
                folder_name = os.path.basename(os.path.dirname(norm_p))
                if folder_name.lower() == 'soulseek':
                    track['Status'] = 'Soulseek'
                    found_slsk_count += 1
                elif folder_name.lower() in ('confirmed', 'downloads', 'fix'):
                    track['Status'] = folder_name
                    found_lib_count += 1
                else:
                    track['Status'] = folder_name if folder_name else 'Library'
                    found_lib_count += 1
                track['Matched_File'] = matched_file
            else:
                track['Status'] = 'Unfound'
                track['Matched_File'] = ''
                unfound_tracks.append(track)

        self._filter_table()

        total = len(self.master_track_list)
        found_total = found_slsk_count + found_lib_count
        unfound_count = len(unfound_tracks)

        summary_msg = f"Library: {found_total}/{total} found ({found_slsk_count} Soulseek, {found_lib_count} other) | {unfound_count} unfound"
        self.log(f"{summary_msg}\n", "success")
        if hasattr(self, 'lbl_pipeline_summary'):
            self.lbl_pipeline_summary.config(text=summary_msg)
        self._show_toast(f"{found_total} found, {unfound_count} unfound")

        if unfound_tracks:
            unfound_csv = self._export_unfounds_csv(unfound_tracks)
            if not getattr(self, "auto_pipeline_mode", False):
                messagebox.showinfo(
                    "Library Scan Complete",
                    f"Checked {len(all_audio_files)} files in {lib_dir}.\n\n"
                    f"Soulseek: {found_slsk_count}\n"
                    f"Library folders: {found_lib_count}\n"
                    f"Unfound: {unfound_count}\n\n"
                    f"Saved unfounds CSV to:\n{unfound_csv}\n\n"
                    f"Run Soulseek to search unfound tracks, or open OneTagger to tag matched files."
                )
        else:
            if not getattr(self, "auto_pipeline_mode", False):
                messagebox.showinfo(
                    "Library Scan Complete",
                    f"All {total} tracks matched files in your library. Open OneTagger to tag them."
                )

    # --------------------------------------------------------------------------
    # PIPELINE STEP 3: TAG IN ONETAGGER (BEATPORT)
    # --------------------------------------------------------------------------
    def _pipeline_step3_launch_onetagger(self):
        onetagger_exe = self._ensure_linked_path(
            "onetagger_exe",
            "OneTagger (onetagger.exe)",
            is_dir=False,
            filetypes=[("OneTagger Executable", "onetagger*.exe"), ("Executables", "*.exe"), ("All Files", "*.*")],
            extra_info="OneTagger fetches Beatport BPM, Key, Genre, Label, and Cover Art.\n"
        )
        if not onetagger_exe:
            return

        slsk_dir = self.pipeline_cfg.get("soulseek_dir", "")
        if not slsk_dir or not os.path.exists(slsk_dir):
            conf_path = self.pipeline_cfg.get("sockseek_config")
            if conf_path and os.path.isfile(conf_path):
                parsed = parse_sockseek_conf(conf_path)
                if parsed.get("output-dir") and os.path.exists(parsed["output-dir"]):
                    slsk_dir = parsed["output-dir"]

        if slsk_dir and os.path.exists(slsk_dir):
            self.root.clipboard_clear()
            self.root.clipboard_append(slsk_dir)
            self.root.update()
            self.log(f"Copied Soulseek music path to clipboard: {slsk_dir}", "info")
            self._show_toast("Music folder copied")

        try:
            subprocess.Popen([onetagger_exe])
            self.log(f"Launched OneTagger: {onetagger_exe}", "success")
            messagebox.showinfo(
                "OneTagger Launched",
                f"OneTagger opened.\n\n"
                f"Audio folder copied to clipboard:\n{slsk_dir}\n\n"
                f"Paste the folder path into OneTagger and select Beatport to tag."
            )
        except Exception as e:
            self.log(f"Failed to launch OneTagger: {e}", "error")
            messagebox.showerror("OneTagger Error", f"Could not launch OneTagger:\n{e}")

    # --------------------------------------------------------------------------
    # PIPELINE SNIPER: SPOTBYE LAUNCH
    # --------------------------------------------------------------------------
    def _pipeline_launch_spotbye(self):
        spoti_exe = self._ensure_linked_path(
            "spotiflac_exe",
            "SpotBye / SpotiFLAC Executable",
            is_dir=False,
            filetypes=[("Executables", "*.exe"), ("All Files", "*.*")],
            extra_info="SpotBye / SpotiFLAC can be used as an optional sniper for missing tracks.\n"
        )
        if not spoti_exe:
            return

        try:
            subprocess.Popen([spoti_exe])
            self.log(f"Launched SpotBye: {spoti_exe}", "success")
            self._show_toast("SpotBye launched")
        except Exception as e:
            self.log(f"Could not launch SpotBye: {e}", "warning")
            messagebox.showerror("Launch Error", f"Could not launch SpotBye:\n{e}")
            return

        messagebox.showinfo(
            "SpotBye Launched",
            "SpotBye opened. Double-click any unfound row to copy its Spotify URL or search query, then paste into SpotBye."
        )

    # --------------------------------------------------------------------------
    # AUTO-PIPELINE
    # --------------------------------------------------------------------------
    def _pipeline_run_full_auto(self):
        if not self.master_track_list:
            messagebox.showwarning("No Tracks", "Please scrape a tracklist or load a CSV first.")
            return

        proceed = messagebox.askyesno(
            "Run Full Pipeline",
            f"Run Soulseek download, library check, and OneTagger handoff for {len(self.master_track_list)} tracks?\n\n"
            f"1. Sockseek downloads unfound tracks.\n"
            f"2. Library check matches downloaded files.\n"
            f"3. OneTagger opens with the download folder copied to clipboard.\n\n"
            f"Proceed?"
        )
        if proceed:
            self.auto_pipeline_mode = True
            self._pipeline_step1_run_sockseek()

    # Aliases for backward compatibility
    _pipeline_step3_run_sockseek = _pipeline_step1_run_sockseek
    _pipeline_step1_spotiflac = _pipeline_launch_spotbye
    _pipeline_run_full_guided = _pipeline_run_full_auto

    def _get_active_collection_prefix(self, default_name="collection"):
        prefix = default_name
        if getattr(self, "scraper_input_type", None) and self.scraper_input_type.get() == "BATCH":
            lines = [l.strip() for l in self.txt_batch_urls.get("1.0", "end").splitlines() if l.strip() and not l.strip().startswith("#")]
            if lines:
                first = urllib.parse.unquote(lines[0])
                if "Category:" in first:
                    cname = first.split("Category:")[-1]
                    clean_c = re.sub(r'[^a-zA-Z0-9_\-]', '_', cname).strip('_').lower()
                    prefix = f"{clean_c}_batch_{len(lines)}" if len(lines) > 1 else clean_c
                else:
                    prefix = f"batch_{len(lines)}_sources"
            else:
                prefix = "batch_collection"
        else:
            raw_url = self.url_var.get().strip()
            if "Category:" in raw_url:
                cat = urllib.parse.unquote(raw_url).split("Category:")[-1]
                prefix = re.sub(r'[^a-zA-Z0-9_\-]', '_', cat).strip('_').lower()
            elif "/w/" in raw_url:
                slug = urllib.parse.unquote(raw_url).split("/w/")[-1]
                prefix = re.sub(r'[^a-zA-Z0-9_\-]', '_', slug).strip('_').lower()
            elif is_local_audio_file(raw_url):
                base = os.path.splitext(os.path.basename(raw_url))[0]
                prefix = re.sub(r'[^a-zA-Z0-9_\-]', '_', base).strip('_').lower() or default_name
            elif is_soundcloud_url(raw_url) or is_youtube_url(raw_url):
                parsed_u = urllib.parse.urlparse(raw_url if "://" in raw_url else "https://" + raw_url)
                parts = [p for p in parsed_u.path.split("/") if p]
                slug = "_".join(parts[-2:]) if len(parts) >= 2 else (parts[-1] if parts else default_name)
                prefix = re.sub(r'[^a-zA-Z0-9_\-]', '_', slug).strip('_').lower() or default_name
        return prefix

    def _export_unfounds_csv(self, unfound_tracks):
        sockseek_dir = (self.pipeline_cfg.get("sockseek_dir") or "").strip()
        if not sockseek_dir:
            sockseek_dir = os.path.join(self.app_dir, "exports")
        os.makedirs(sockseek_dir, exist_ok=True)

        prefix = self._get_active_collection_prefix("collection")
        unfound_filename = f"{prefix}_unfounds.csv"
        unfound_path = os.path.join(sockseek_dir, unfound_filename)

        with open(unfound_path, "w", newline="", encoding="utf-8") as f:
            fieldnames = ['Artist', 'Title', 'Search_Query']
            writer = csv.DictWriter(f, fieldnames=fieldnames, extrasaction="ignore")
            writer.writeheader()
            for t in unfound_tracks:
                writer.writerow(t)

        self.log(f"Generated unfounds CSV ({len(unfound_tracks)} tracks) at: {unfound_path}", "success")
        return unfound_path

    def _auto_export_master_csv(self):
        sockseek_dir = (self.pipeline_cfg.get("sockseek_dir") or "").strip()
        if not sockseek_dir or not os.path.exists(sockseek_dir):
            return

        prefix = self._get_active_collection_prefix("tracklist")
        target = os.path.join(sockseek_dir, f"{prefix}_master_collection.csv")
        try:
            with open(target, "w", newline="", encoding="utf-8") as f:
                fieldnames = ['Artist', 'Title', 'Search_Query', 'Spotify_URL']
                writer = csv.DictWriter(f, fieldnames=fieldnames, extrasaction="ignore")
                writer.writeheader()
                for t in self.master_track_list:
                    writer.writerow(t)
            self.log(f"Synced master collection CSV to: {target}", "info")
        except Exception:
            pass

    def _sockseek_worker(self, sockseek_exe, sockseek_dir, csv_path):
        extra_args = self.pipeline_cfg.get("sockseek_profile", "").strip()
        sockseek_conf = self.pipeline_cfg.get("sockseek_config", "").strip()

        # Kill any lingering sockseek.exe that might be holding the listen port
        try:
            kill_result = subprocess.run(
                ["taskkill", "/F", "/IM", os.path.basename(sockseek_exe)],
                capture_output=True, text=True, timeout=5
            )
            if "SUCCESS" in kill_result.stdout:
                self.msg_queue.put(("log", "[Soulseek] Cleaned up stale sockseek process before start.\n", "warning"))
                import time as _time
                _time.sleep(1)  # give the port a moment to free
        except Exception:
            pass

        cmd = [sockseek_exe, csv_path]

        # Explicitly pass --config if config file is detected and exists
        if sockseek_conf and os.path.isfile(sockseek_conf):
            if not any(arg in extra_args.split() for arg in ["--config", "-c", "--no-config"]):
                cmd.extend(["--config", sockseek_conf])

        if extra_args:
            cmd.extend(extra_args.split())

        self.msg_queue.put(("log", f"\n=== Starting Soulseek (Sockseek CLI) ({os.path.basename(csv_path)}) ===\n", "info"))
        if sockseek_conf and os.path.isfile(sockseek_conf):
            parsed = parse_sockseek_conf(sockseek_conf)
            u = parsed.get("username", "")
            out_d = parsed.get("output-dir", "")
            details = []
            if u:
                details.append(f"Account: {u}")
            if out_d:
                details.append(f"Output: {out_d}")
            det_str = f" ({', '.join(details)})" if details else ""
            self.msg_queue.put(("log", f"Using Sockseek config: {sockseek_conf}{det_str}\n", "info"))
        self.msg_queue.put(("log", f"Command: {' '.join(cmd)}\n", "info"))
        self.msg_queue.put(("progress", (0, 0, f"Running Soulseek on {os.path.basename(csv_path)}...")))

        creationflags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0

        try:
            self.sockseek_proc = subprocess.Popen(
                cmd,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                encoding="utf-8",
                errors="replace",
                bufsize=1,
                cwd=sockseek_dir,
                creationflags=creationflags
            )

            port_error = False
            login_failed = False

            for line in iter(self.sockseek_proc.stdout.readline, ''):
                if self.sockseek_abort_event.is_set():
                    self.sockseek_proc.terminate()
                    break

                try:
                    clean = line.strip()
                except Exception as decode_err:
                    clean = f"[decode warning: {decode_err}]"

                if clean:
                    # Detect port-in-use / login failure
                    low = clean.lower()
                    if "failed to start listening" in low or "port may be in use" in low:
                        port_error = True
                    if "login failed" in low or "soulseek login" in low:
                        login_failed = True
                    level = "error" if ("[error]" in low or "failed" in low) else "info"
                    self.msg_queue.put(("log", f"[Soulseek] {clean}\n", level))

            self.sockseek_proc.wait()
            ret_code = self.sockseek_proc.returncode

            if self.sockseek_abort_event.is_set():
                self.msg_queue.put(("log", "Sockseek CLI was stopped by user.\n", "warning"))
            elif ret_code != 0:
                if port_error:
                    self.msg_queue.put(("log",
                        "⚠️  Port conflict: Sockseek could not bind its listen port (49998).\n"
                        "    Tip: Close any existing Soulseek/Nicotine+ client, wait ~30 s, then retry.\n"
                        "    Or change the listen port in your Sockseek config file.\n",
                        "warning"))
                elif login_failed:
                    self.msg_queue.put(("log",
                        "⚠️  Soulseek login failed. Check your username/password in the Sockseek config.\n",
                        "error"))
                else:
                    self.msg_queue.put(("log", f"⚠️  Sockseek exited with code {ret_code}. Check the log above for details.\n", "warning"))
                # On hard failure, signal failure instead of proceeding to download scan
                self.msg_queue.put(("sockseek_failed", ret_code))
                return
            else:
                self.msg_queue.put(("log", f"Sockseek CLI finished with exit code {ret_code}.\n", "success"))

        except Exception as e:
            self.msg_queue.put(("log", f"Sockseek execution error: {e}\n", "error"))

        finally:
            self.sockseek_proc = None
            self.msg_queue.put(("sockseek_complete", csv_path))

    def _stop_sockseek(self):
        if self.sockseek_proc:
            self.sockseek_abort_event.set()
            try:
                self.sockseek_proc.terminate()
            except Exception:
                pass
            self.log("Stopping Sockseek CLI...", "warning")
            self.lbl_progress_status.config(text="Stopping Sockseek...")

    def _on_sockseek_complete(self, csv_path):
        if hasattr(self, 'btn_pipe_sockseek'):
            self.btn_pipe_sockseek.config(state="normal")
        if hasattr(self, 'btn_stop_sockseek'):
            self.btn_stop_sockseek.config(state="disabled")
        self.progress_bar.stop()
        self.progress_bar.config(value=0)
        self.status_pill.config(text="Soulseek Complete", bg=self.COLOR_BTN_SEC, fg="#38bdf8")

        self.log("Soulseek batch completed.", "info")

        # Auto-clean FLAC tags in the Soulseek download folder before scanning (if enabled)
        slsk_dir = (self.pipeline_cfg.get("soulseek_dir") or "").strip()
        auto_clean = bool(self.pipeline_cfg.get("auto_clean_flac_tags", True))
        if auto_clean and MUTAGEN_AVAILABLE and slsk_dir and os.path.isdir(slsk_dir):
            self.log("🧹 Auto-cleaning FLAC tags (removing Serato/Traktor/MiK analysis fields)...", "info")
            self.status_pill.config(text="Cleaning FLAC Tags...", bg=self.COLOR_BTN_SEC, fg="#fbbf24")
            t = threading.Thread(target=self._flac_tag_clean_worker, args=(slsk_dir,), daemon=True)
            t.start()
        else:
            if auto_clean and not MUTAGEN_AVAILABLE:
                self.log("⚠️  mutagen not installed — skipping auto FLAC tag clean. Run: pip install mutagen", "warning")
            self.log("Scanning downloads...", "info")
            self._pipeline_step2_check_downloads()
            self._on_sockseek_pipeline_continue()

    def _flac_tag_clean_worker(self, folder):
        """Background thread: strip corrupt DJ-analysis fields from all FLACs in folder."""
        import base64
        import pathlib

        def _is_valid_b64(s):
            try:
                stripped = s.strip()
                if len(stripped) % 4 != 0:
                    return False
                base64.b64decode(stripped, validate=True)
                return True
            except Exception:
                return False

        def _looks_like_b64(s):
            if len(s) < 64:
                return False
            b64_chars = set("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/=\n\r ")
            return all(c in b64_chars for c in s)

        def _fields_to_remove(audio):
            to_remove = []
            if not audio.tags:
                return to_remove
            for key in list(audio.tags.keys()):
                kl = key.lower()
                if kl in _FLAC_REMOVE_FIELDS:
                    to_remove.append(key)
                    continue
                if kl in _FLAC_SAFE_FIELDS:
                    continue
                for val in audio.tags[key]:
                    if isinstance(val, str) and _looks_like_b64(val) and not _is_valid_b64(val):
                        to_remove.append(key)
                        break
            return list(dict.fromkeys(to_remove))

        try:
            root = pathlib.Path(folder)
            flac_files = [
                f for f in root.rglob("*.flac")
                if "_tag_backup_before_fix" not in f.parts
            ] + [
                f for f in root.rglob("*.FLAC")
                if "_tag_backup_before_fix" not in f.parts
            ]

            total = len(flac_files)
            if total == 0:
                self.msg_queue.put(("log", "No FLAC files found to clean.\n", "info"))
                self.msg_queue.put(("flac_clean_complete", 0, 0))
                return

            self.msg_queue.put(("log", f"Scanning {total} FLAC file(s) for corrupt DJ analysis tags...\n", "info"))

            fixed = 0
            errors = 0
            for i, fpath in enumerate(flac_files):
                self.msg_queue.put(("progress", (i + 1, total, f"Cleaning FLAC tags... {i+1}/{total}")))
                try:
                    audio = _MutagenFLAC(str(fpath))
                    remove = _fields_to_remove(audio)
                    if remove:
                        if any(k.lower() == "key" for k in remove):
                            if not any(k.lower() == "initialkey" for k in audio.tags.keys()):
                                for k in list(audio.tags.keys()):
                                    if k.lower() == "key":
                                        audio.tags["INITIALKEY"] = audio.tags[k]
                                        break
                        for key in remove:
                            try:
                                del audio.tags[key]
                            except Exception:
                                pass
                        audio.save()
                        self.msg_queue.put(("log",
                            f"  🧹 {fpath.name}  [-{', '.join(r.lower() for r in remove)}]\n", "warning"))
                        fixed += 1
                except _MutagenError as e:
                    self.msg_queue.put(("log", f"  ⚠️  Unreadable: {fpath.name}: {e}\n", "error"))
                    errors += 1
                except Exception as e:
                    self.msg_queue.put(("log", f"  ⚠️  Error on {fpath.name}: {e}\n", "error"))
                    errors += 1

            self.msg_queue.put(("flac_clean_complete", fixed, errors))

        except Exception as e:
            self.msg_queue.put(("log", f"FLAC cleaner error: {e}\n", "error"))
            self.msg_queue.put(("flac_clean_complete", 0, 0))

    def _on_flac_clean_complete(self, fixed, errors):
        """Called on main thread after FLAC tag cleaning finishes."""
        if fixed > 0:
            self.log(f"✅ FLAC clean: {fixed} file(s) cleaned, {errors} error(s).", "success")
        else:
            self.log("✅ FLAC check: all files already clean.", "success")
        self.status_pill.config(text="Soulseek Complete", bg=self.COLOR_BTN_SEC, fg="#38bdf8")
        self.log("Scanning downloads...", "info")
        self._pipeline_step2_check_downloads()
        self._on_sockseek_pipeline_continue()

    def _on_sockseek_pipeline_continue(self):
        """Shared post-sockseek continuation (auto-pipeline OneTagger prompt)."""
        if getattr(self, "auto_pipeline_mode", False):
            self.auto_pipeline_mode = False
            proceed = messagebox.askyesno(
                "Soulseek Batch Completed",
                "Soulseek search, FLAC tag cleaning, and file verification are complete!\n\n"
                "Would you like to launch OneTagger now to fetch official Beatport metadata (Key, BPM, artwork, genre)?"
            )
            if proceed:
                self._pipeline_step3_launch_onetagger()

    def _on_sockseek_failed(self, ret_code):
        """Called when Sockseek exits with a non-zero code (port conflict, login error, etc.)."""
        if hasattr(self, 'btn_pipe_sockseek'):
            self.btn_pipe_sockseek.config(state="normal")
        if hasattr(self, 'btn_stop_sockseek'):
            self.btn_stop_sockseek.config(state="disabled")
        self.progress_bar.stop()
        self.progress_bar.config(value=0)
        self.status_pill.config(text="Soulseek Error", bg=self.COLOR_DANGER, fg="#ffffff")
        self.lbl_progress_status.config(text=f"Soulseek failed (exit {ret_code}). See Activity Log.")

        retry = messagebox.askretrycancel(
            "Soulseek Failed",
            f"Sockseek exited with code {ret_code}. Check the Activity Log for the error.\n\n"
            "Common causes: port 49998 in use by another Soulseek client, invalid credentials in sockseek.conf, or firewall blocking.\n\n"
            "Retry?"
        )
        if retry:
            self._pipeline_step1_run_sockseek()

    # --------------------------------------------------------------------------
    # RESULTS TABLE & EXPORT SECTION
    # --------------------------------------------------------------------------
    def _build_results_section(self, parent):
        results_container = tk.Frame(parent, bg=self.COLOR_BG)
        results_container.pack(fill="both", expand=True, pady=(0, 10))

        table_bar = tk.Frame(results_container, bg=self.COLOR_BG)
        table_bar.pack(fill="x", pady=(0, 6))

        tk.Label(
            table_bar,
            text="Extracted tracks",
            font=("Segoe UI", 11, "bold"),
            bg=self.COLOR_BG,
            fg="#ffffff"
        ).pack(side="left")

        self.lbl_count_badge = tk.Label(
            table_bar,
            text="0 tracks (0 unique)",
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_BTN_SEC,
            fg="#34d399",
            highlightthickness=1,
            highlightbackground=self.COLOR_BORDER,
            padx=8,
            pady=2
        )
        self.lbl_count_badge.pack(side="left", padx=(10, 0))

        btn_load_csv = tk.Button(
            table_bar,
            text="Load CSV...",
            command=self._load_csv_file_dialog,
            font=("Segoe UI", 8, "bold"),
            bg=self.COLOR_BTN_SEC,
            fg="#ffffff",
            activebackground=self.COLOR_BTN_SEC_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=8,
            pady=1
        )
        btn_load_csv.pack(side="left", padx=(10, 0))

        self.status_filter_var = tk.StringVar(value="ALL")
        for s_val, s_text in [("ALL", "All"), ("UNFOUND", "Unfound"), ("FOUND", "Found")]:
            rb = tk.Radiobutton(
                table_bar,
                text=s_text,
                variable=self.status_filter_var,
                value=s_val,
                command=self._filter_table,
                bg=self.COLOR_BG,
                fg=self.COLOR_MUTED,
                selectcolor=self.COLOR_CARD,
                activebackground=self.COLOR_BG,
                activeforeground="#ffffff",
                font=("Segoe UI", 8)
            )
            rb.pack(side="left", padx=(8, 0))

        filter_frame = tk.Frame(table_bar, bg=self.COLOR_BG)
        filter_frame.pack(side="right")

        tk.Label(filter_frame, text="Filter:", font=("Segoe UI", 9), bg=self.COLOR_BG, fg=self.COLOR_MUTED).pack(side="left", padx=(0, 4))
        self.filter_var = tk.StringVar()
        self.filter_var.trace_add("write", lambda *args: self._filter_table())
        self.filter_entry = tk.Entry(
            filter_frame,
            textvariable=self.filter_var,
            width=20,
            font=("Segoe UI", 9),
            bg=self.COLOR_CARD,
            fg="#ffffff",
            insertbackground="#ffffff",
            relief="flat",
            highlightthickness=1,
            highlightbackground=self.COLOR_BORDER,
            highlightcolor=self.COLOR_ACCENT
        )
        self.filter_entry.pack(side="left", padx=(0, 4), ipady=2)

        btn_clear_filter = tk.Button(
            filter_frame,
            text="✕",
            command=lambda: self.filter_var.set(""),
            font=("Segoe UI", 8, "bold"),
            bg=self.COLOR_BTN_SEC,
            fg="#ffffff",
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=5,
            pady=1
        )
        btn_clear_filter.pack(side="left")

        tree_border = tk.Frame(results_container, bg=self.COLOR_BORDER, highlightthickness=1, highlightbackground=self.COLOR_BORDER)
        tree_border.pack(fill="both", expand=True)

        columns = ("num", "status", "artist", "title", "query", "source")
        self.tree = ttk.Treeview(
            tree_border,
            columns=columns,
            show="headings",
            style="Custom.Treeview",
            selectmode="extended"
        )

        self.tree.heading("num", text="#", command=lambda: self._sort_column("num", False))
        self.tree.heading("status", text="Status", command=lambda: self._sort_column("status", False))
        self.tree.heading("artist", text="Artist", command=lambda: self._sort_column("artist", False))
        self.tree.heading("title", text="Title", command=lambda: self._sort_column("title", False))
        self.tree.heading("query", text="Search query", command=lambda: self._sort_column("query", False))
        self.tree.heading("source", text="Source", command=lambda: self._sort_column("source", False))

        self.tree.column("num", width=42, minwidth=35, anchor="center")
        self.tree.column("status", width=120, minwidth=90, anchor="center")
        self.tree.column("artist", width=200, minwidth=130, anchor="w")
        self.tree.column("title", width=240, minwidth=150, anchor="w")
        self.tree.column("query", width=260, minwidth=170, anchor="w")
        self.tree.column("source", width=160, minwidth=90, anchor="w")

        vsb = ttk.Scrollbar(tree_border, orient="vertical", command=self.tree.yview)
        hsb = ttk.Scrollbar(tree_border, orient="horizontal", command=self.tree.xview)
        self.tree.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)

        self.tree.grid(row=0, column=0, sticky="nsew")
        vsb.grid(row=0, column=1, sticky="ns")
        hsb.grid(row=1, column=0, sticky="ew")

        tree_border.grid_rowconfigure(0, weight=1)
        tree_border.grid_columnconfigure(0, weight=1)

        self.tree.tag_configure("even", background=self.COLOR_CARD)
        self.tree.tag_configure("odd", background=self.COLOR_ROW_ALT)
        self.tree.tag_configure("tag_spotiflac", foreground="#34d399")
        self.tree.tag_configure("tag_soulseek", foreground="#38bdf8")
        self.tree.tag_configure("tag_spotify_link", foreground="#10b981")
        self.tree.tag_configure("tag_unfound", foreground="#f87171")

        self._build_context_menu()

        actions_bar = tk.Frame(results_container, bg=self.COLOR_BG)
        actions_bar.pack(fill="x", pady=(8, 0))

        btn_copy_queries = tk.Button(
            actions_bar,
            text="Copy queries",
            command=self._copy_all_search_queries,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_SUCCESS,
            fg="#ffffff",
            activebackground=self.COLOR_SUCCESS_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=12,
            pady=4
        )
        btn_copy_queries.pack(side="left", padx=(0, 6))

        btn_copy_csv = tk.Button(
            actions_bar,
            text="Copy CSV",
            command=self._copy_csv_to_clipboard,
            font=("Segoe UI", 9, "bold"),
            bg="#2563eb",
            fg="#ffffff",
            activebackground="#1d4ed8",
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=12,
            pady=4
        )
        btn_copy_csv.pack(side="left", padx=(0, 6))

        btn_save_csv = tk.Button(
            actions_bar,
            text="Save CSV...",
            command=self._export_to_csv_dialog,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_BTN_SEC,
            fg="#ffffff",
            activebackground=self.COLOR_BTN_SEC_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=12,
            pady=4
        )
        btn_save_csv.pack(side="left", padx=(0, 6))

        btn_quick_sockseek = tk.Button(
            actions_bar,
            text="Run Soulseek",
            command=self._pipeline_step1_run_sockseek,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_SUCCESS,
            fg="#ffffff",
            activebackground=self.COLOR_SUCCESS_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=12,
            pady=4
        )
        btn_quick_sockseek.pack(side="left", padx=(0, 6))

        btn_quick_onetagger = tk.Button(
            actions_bar,
            text="Open OneTagger",
            command=self._pipeline_step3_launch_onetagger,
            font=("Segoe UI", 9, "bold"),
            bg=self.COLOR_PURPLE,
            fg="#ffffff",
            activebackground=self.COLOR_PURPLE_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=12,
            pady=4
        )
        btn_quick_onetagger.pack(side="left", padx=(0, 6))

        btn_clear_all = tk.Button(
            actions_bar,
            text="Clear table",
            command=self._clear_all_results,
            font=("Segoe UI", 9),
            bg=self.COLOR_BTN_SEC,
            fg=self.COLOR_TEXT,
            activebackground=self.COLOR_BTN_SEC_HOV,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2",
            padx=10,
            pady=4
        )
        btn_clear_all.pack(side="right")

    def _build_context_menu(self):
        self.context_menu = tk.Menu(self.root, tearoff=0, bg="#0a0a0a", fg="#ffffff", activebackground=self.COLOR_ACCENT, activeforeground="#ffffff")
        self.context_menu.add_command(label="Copy search query", command=lambda: self._copy_selected_field("query"))
        self.context_menu.add_command(label="Copy 'Artist - Title'", command=self._copy_selected_artist_title)
        self.context_menu.add_command(label="Copy rows as CSV", command=self._copy_selected_rows_csv)
        self.context_menu.add_separator()
        self.context_menu.add_command(label="Send selected to Soulseek", command=self._send_selected_to_sockseek)
        self.context_menu.add_command(label="Open OneTagger", command=self._pipeline_step3_launch_onetagger)
        self.context_menu.add_command(label="Launch SpotBye", command=self._pipeline_launch_spotbye)
        self.context_menu.add_separator()
        self.context_menu.add_command(label="Copy Spotify link or query", command=self._copy_single_query)
        self.context_menu.add_command(label="Open Spotify link", command=self._open_selected_spotify_url)
        self.context_menu.add_command(label="Show local file in Explorer", command=self._open_selected_matched_file)
        self.context_menu.add_separator()
        self.context_menu.add_command(label="Delete selected", command=self._delete_selected_rows)

        self.tree.bind("<Button-3>", self._show_context_menu)
        self.tree.bind("<Double-1>", self._on_tree_double_click)

    def _copy_single_query(self):
        selected_iids = self.tree.selection()
        if not selected_iids:
            return
        iid = selected_iids[0]
        try:
            idx = int(iid) - 1
            if 0 <= idx < len(self.master_track_list):
                t = self.master_track_list[idx]
                sp_url = t.get("Spotify_URL")
                if sp_url:
                    self.root.clipboard_clear()
                    self.root.clipboard_append(sp_url)
                    self.root.update()
                    self._show_toast("Copied Spotify URL")
                    self.log(f"Copied direct Spotify URL for SpotBye: {sp_url}", "info")
                    return
        except Exception:
            pass

        vals = self.tree.item(iid, "values")
        if vals and len(vals) >= 5:
            query = vals[4]
            self.root.clipboard_clear()
            self.root.clipboard_append(query)
            self.root.update()
            self._show_toast(f"Copied: {query}")
            self.log(f"Copied single query for SpotBye: {query}", "info")

    def _copy_selected_spotify_url(self):
        selected_iids = self.tree.selection()
        if not selected_iids:
            return
        for iid in selected_iids:
            try:
                idx = int(iid) - 1
                if 0 <= idx < len(self.master_track_list):
                    t = self.master_track_list[idx]
                    sp_url = t.get("Spotify_URL")
                    if sp_url:
                        self.root.clipboard_clear()
                        self.root.clipboard_append(sp_url)
                        self.root.update()
                        self._show_toast("Copied Spotify URL")
                        self.log(f"Copied Spotify URL: {sp_url}", "info")
                        return
            except Exception:
                pass
        messagebox.showinfo("No Spotify Link", "Selected track does not have a direct Spotify link attached.")

    def _open_selected_spotify_url(self):
        selected_iids = self.tree.selection()
        if not selected_iids:
            return
        for iid in selected_iids:
            try:
                idx = int(iid) - 1
                if 0 <= idx < len(self.master_track_list):
                    t = self.master_track_list[idx]
                    sp_url = t.get("Spotify_URL")
                    if sp_url:
                        import webbrowser
                        webbrowser.open(sp_url)
                        self.log(f"Opened Spotify link in browser: {sp_url}", "info")
                        return
            except Exception:
                pass
        messagebox.showinfo("No Spotify Link", "Selected track does not have a direct Spotify link.")

    def _on_tree_double_click(self, event):
        item = self.tree.identify_row(event.y)
        if not item:
            return
        try:
            idx = int(item) - 1
            if 0 <= idx < len(self.master_track_list):
                t = self.master_track_list[idx]
                fpath = t.get("Matched_File")
                if fpath and os.path.exists(fpath):
                    if sys.platform == "win32":
                        subprocess.Popen(f'explorer /select,"{fpath}"')
                    else:
                        subprocess.Popen(["xdg-open", os.path.dirname(fpath)])
                    return
                sp_url = t.get("Spotify_URL")
                if sp_url:
                    self.root.clipboard_clear()
                    self.root.clipboard_append(sp_url)
                    self.root.update()
                    self._show_toast("Copied Spotify URL")
                    self.log(f"Copied direct Spotify URL for SpotBye: {sp_url}", "info")
                    return
        except Exception:
            pass

        vals = self.tree.item(item, "values")
        if vals and len(vals) >= 5:
            query = vals[4]
            self.root.clipboard_clear()
            self.root.clipboard_append(query)
            self.root.update()
            self._show_toast(f"Copied: {query}")
            self.log(f"Copied single query for SpotBye: {query}", "info")

    def _show_context_menu(self, event):
        item = self.tree.identify_row(event.y)
        if item:
            if item not in self.tree.selection():
                self.tree.selection_set(item)
            self.context_menu.post(event.x_root, event.y_root)

    # --------------------------------------------------------------------------
    # FOOTER & ACTIVITY LOG CONSOLE
    # --------------------------------------------------------------------------
    def _build_footer(self, parent):
        footer_container = tk.Frame(parent, bg=self.COLOR_BG)
        footer_container.pack(fill="x")

        progress_row = tk.Frame(footer_container, bg=self.COLOR_BG)
        progress_row.pack(fill="x", pady=(0, 4))

        self.lbl_progress_status = tk.Label(
            progress_row,
            text="Idle",
            font=("Segoe UI", 8),
            bg=self.COLOR_BG,
            fg=self.COLOR_MUTED,
            anchor="w"
        )
        self.lbl_progress_status.pack(side="left", fill="x", expand=True)

        self.progress_bar = ttk.Progressbar(
            progress_row,
            style="Custom.Horizontal.TProgressbar",
            orient="horizontal",
            mode="determinate",
            length=220
        )
        self.progress_bar.pack(side="right", padx=(8, 0))

        log_header = tk.Frame(footer_container, bg=self.COLOR_BG)
        log_header.pack(fill="x", pady=(2, 2))

        self.log_visible = tk.BooleanVar(value=True)
        self.btn_toggle_log = tk.Button(
            log_header,
            text="▼ Activity Log",
            command=self._toggle_log,
            font=("Segoe UI", 8, "bold"),
            bg=self.COLOR_BG,
            fg=self.COLOR_MUTED,
            activebackground=self.COLOR_BG,
            activeforeground="#ffffff",
            relief="flat",
            cursor="hand2"
        )
        self.btn_toggle_log.pack(side="left")

        # Open log file in Notepad
        btn_open_log = tk.Button(
            log_header,
            text="Open log",
            command=self._open_log_file,
            font=("Segoe UI", 7),
            bg=self.COLOR_BTN_SEC,
            fg=self.COLOR_MUTED,
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=5,
            pady=1
        )
        btn_open_log.pack(side="right", padx=(4, 0))

        # Clear log
        btn_clear_log = tk.Button(
            log_header,
            text="Clear",
            command=self._clear_log,
            font=("Segoe UI", 7),
            bg=self.COLOR_BTN_SEC,
            fg=self.COLOR_MUTED,
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=5,
            pady=1
        )
        btn_clear_log.pack(side="right", padx=(4, 0))

        # Copy log
        btn_copy_log = tk.Button(
            log_header,
            text="Copy log",
            command=self._copy_log_to_clipboard,
            font=("Segoe UI", 7),
            bg=self.COLOR_BTN_SEC,
            fg=self.COLOR_MUTED,
            activebackground=self.COLOR_BTN_SEC_HOV,
            relief="flat",
            cursor="hand2",
            padx=5,
            pady=1
        )
        btn_copy_log.pack(side="right")

        self.log_frame = tk.Frame(footer_container, bg=self.COLOR_BORDER, padx=1, pady=1)
        self.log_frame.pack(fill="x")

        self.log_text = tk.Text(
            self.log_frame,
            height=4,
            font=("Consolas", 8),
            bg="#000000",
            fg="#e4e4e7",
            relief="flat",
            wrap="word",
            state="disabled",
            selectbackground="#1e3a5f",
            selectforeground="#ffffff",
            cursor="xterm"
        )
        self.log_text.pack(fill="x", expand=True)

        self.log_text.tag_config("info", foreground="#94a3b8")
        self.log_text.tag_config("success", foreground="#34d399")
        self.log_text.tag_config("warning", foreground="#fbbf24")
        self.log_text.tag_config("error", foreground="#f87171")

        # Allow text selection while keeping widget read-only
        def _log_key_handler(event):
            if event.state & 0x4:  # Ctrl held
                if event.keysym.lower() in ('c', 'a'):
                    return  # Allow Ctrl+C (copy selection) and Ctrl+A (select all)
            return "break"  # Block all other keypresses
        self.log_text.bind("<Key>", _log_key_handler)
        self.log_text.bind("<Control-a>", lambda e: (self.log_text.tag_add("sel", "1.0", "end"), "break"))
        self.log_text.bind("<Control-A>", lambda e: (self.log_text.tag_add("sel", "1.0", "end"), "break"))

        # Right-click context menu on log
        self.log_context_menu = tk.Menu(self.root, tearoff=0, bg="#18181b", fg="#ffffff",
                                         activebackground="#0284c7", activeforeground="#ffffff",
                                         font=("Segoe UI", 9))
        self.log_context_menu.add_command(label="Copy selection", command=self._copy_log_selection)
        self.log_context_menu.add_command(label="Copy all log", command=self._copy_log_to_clipboard)
        self.log_context_menu.add_separator()
        self.log_context_menu.add_command(label="Open log file", command=self._open_log_file)
        self.log_context_menu.add_command(label="Clear log", command=self._clear_log)
        self.log_text.bind("<Button-3>", self._show_log_context_menu)

    def _toggle_log(self):
        if self.log_visible.get():
            self.log_frame.pack_forget()
            self.btn_toggle_log.config(text="▶ Activity Log")
            self.log_visible.set(False)
        else:
            self.log_frame.pack(fill="x")
            self.btn_toggle_log.config(text="▼ Activity Log")
            self.log_visible.set(True)

    # --------------------------------------------------------------------------
    # LOGGING & QUEUE HANDLING
    # --------------------------------------------------------------------------
    def log(self, message, level="info"):
        timestamp = datetime.now().strftime("%H:%M:%S")
        formatted = f"[{timestamp}] {message}\n"
        self.msg_queue.put(("log", formatted, level))
        # Also write to disk log in real-time
        if getattr(self, "log_file_path", None):
            try:
                with open(self.log_file_path, "a", encoding="utf-8", errors="replace") as lf:
                    lf.write(formatted)
            except Exception:
                pass

    def _process_queue(self):
        while not self.msg_queue.empty():
            try:
                msg_type, payload, *extra = self.msg_queue.get_nowait()
                if msg_type == "log":
                    level = extra[0] if extra else "info"
                    self.log_text.config(state="normal")
                    self.log_text.insert("end", payload, level)
                    self.log_text.see("end")
                    self.log_text.config(state="disabled")
                    # Write queue-direct log messages (e.g. from worker threads) to disk too
                    if getattr(self, "log_file_path", None):
                        try:
                            with open(self.log_file_path, "a", encoding="utf-8", errors="replace") as lf:
                                lf.write(payload)
                        except Exception:
                            pass

                elif msg_type == "track":
                    track_data = payload
                    self._add_track_to_state(track_data)

                elif msg_type == "progress":
                    cur, total, text = payload
                    self.lbl_progress_status.config(text=text)
                    if total > 0:
                        self.progress_bar.config(mode="determinate", maximum=total, value=cur)
                    else:
                        self.progress_bar.config(mode="indeterminate")
                        self.progress_bar.start(10)

                elif msg_type == "complete":
                    self._on_scraping_finished(payload)

                elif msg_type == "sockseek_complete":
                    self._on_sockseek_complete(payload)

                elif msg_type == "sockseek_failed":
                    self._on_sockseek_failed(payload)

                elif msg_type == "flac_clean_complete":
                    fixed_count = payload  # payload = fixed count
                    err_count = extra[0] if extra else 0
                    self._on_flac_clean_complete(fixed_count, err_count)

                elif msg_type == "toast":
                    self._show_toast(payload)

            except queue.Empty:
                break

        self.root.after(100, self._process_queue)

    def _show_toast(self, message):
        self.status_pill.config(text=message, bg="#059669", fg="#ffffff")
        self.root.after(3000, lambda: self.status_pill.config(text="Ready", bg=self.COLOR_BTN_SEC, fg="#38bdf8"))

    # --------------------------------------------------------------------------
    # URL AUTO-DETECTION & CLIPBOARD PASTING
    # --------------------------------------------------------------------------
    def _on_url_changed(self, *args):
        raw_url = self.url_var.get().strip()
        if not raw_url:
            self.lbl_detected.config(text="")
            return

        shazam_on = bool(getattr(self, "chk_shazam_var", None) and self.chk_shazam_var.get())
        has_ranges = bool(getattr(self, "shazam_ranges_var", None) and self.shazam_ranges_var.get().strip())
        seg_suffix = ", segmented" if has_ranges else ""
        unquoted = urllib.parse.unquote(raw_url)
        if is_local_audio_file(raw_url):
            name = os.path.basename(raw_url)
            tag = f"Shazam Ready{seg_suffix}" if shazam_on else "Local Audio (enable Shazam to scan)"
            self.lbl_detected.config(text=f"Detected: {tag} '{name[:30]}'")
        elif is_soundcloud_url(raw_url):
            tag = f"SoundCloud Mix (Shazam Ready{seg_suffix})" if shazam_on else "SoundCloud Mix (enable Shazam option)"
            self.lbl_detected.config(text=f"Detected: {tag}")
        elif is_youtube_url(raw_url):
            tag = f"YouTube Mix (Shazam Ready{seg_suffix})" if shazam_on else "YouTube Mix (enable Shazam option)"
            self.lbl_detected.config(text=f"Detected: {tag}")
        elif "Category:" in unquoted:
            cat_name = unquoted.split("Category:")[-1].replace("_", " ")
            self.lbl_detected.config(text=f"Detected: Artist Category '{cat_name}'")
        elif "/w/" in unquoted:
            slug = urllib.parse.unquote(raw_url).split("/w/")[-1]
            if len(slug) > 35:
                slug = slug[:32] + "..."
            self.lbl_detected.config(text=f"Detected: Single Mix '{slug}'")
        else:
            self.lbl_detected.config(text="Custom / Unknown URL")

    def _browse_mix_audio_file(self):
        initial = (self.pipeline_cfg.get("music_library_dir") or "").strip()
        if not initial or not os.path.isdir(initial):
            initial = os.path.expanduser("~")
        path = filedialog.askopenfilename(
            parent=self.root,
            title="Select Local DJ Mix Audio File for Shazam Scan",
            initialdir=initial,
            filetypes=[
                ("Audio Files", "*.mp3 *.flac *.wav *.m4a *.opus *.ogg *.aiff"),
                ("All Files", "*.*"),
            ]
        )
        if path:
            self.scraper_input_type.set("SINGLE")
            self._on_scraper_input_type_changed()
            self.url_var.set(path)
            if hasattr(self, "chk_shazam_var"):
                self.chk_shazam_var.set(True)
            self._on_url_changed()
            self.log(f"Selected local mix audio file (ready for Start): {path}", "info")
            self._show_toast("Audio file loaded")

    def _on_scraper_input_type_changed(self):
        mode = self.scraper_input_type.get()
        if mode == "SINGLE":
            self.batch_url_container.pack_forget()
            self.single_url_container.pack(fill="x", pady=(0, 6), before=self.ctrl_frame)
        else:
            self.single_url_container.pack_forget()
            self.batch_url_container.pack(fill="x", pady=(0, 6), before=self.ctrl_frame)
            self._update_batch_count()

    def _update_batch_count(self):
        if not hasattr(self, 'txt_batch_urls') or not hasattr(self, 'lbl_batch_count'):
            return
        raw_lines = [l.strip() for l in self.txt_batch_urls.get("1.0", "end").splitlines() if l.strip() and not l.strip().startswith("#")]
        targets = [l.split("|", 1)[0].strip() for l in raw_lines]
        shazam_count = sum(1 for t in targets if is_shazam_target(t))
        cat_count = sum(1 for t in targets if not is_shazam_target(t) and ("Category:" in t or "category:" in t.lower()))
        mix_count = len(targets) - cat_count - shazam_count
        parts = []
        if cat_count:
            parts.append(f"{cat_count} categor{'y' if cat_count == 1 else 'ies'}")
        if mix_count:
            parts.append(f"{mix_count} MixesDB mix{'es' if mix_count != 1 else ''}")
        if shazam_count:
            parts.append(f"{shazam_count} Shazam mix{'es' if shazam_count != 1 else ''}")
        summary = ", ".join(parts) if parts else "0 URLs"
        self.lbl_batch_count.config(text=f"({len(targets)} queued: {summary})")

    def _paste_batch_urls_from_clipboard(self):
        try:
            text = self.root.clipboard_get().strip()
            if text:
                current = self.txt_batch_urls.get("1.0", "end").strip()
                if current:
                    self.txt_batch_urls.insert("end", "\n" + text)
                else:
                    self.txt_batch_urls.delete("1.0", "end")
                    self.txt_batch_urls.insert("1.0", text)
                self._update_batch_count()
                self._show_toast("URLs pasted")
                self.log(f"Pasted URLs into batch queue.", "info")
        except Exception as e:
            self.log(f"Clipboard error: {e}", "warning")

    def _load_batch_urls_file(self):
        path = filedialog.askopenfilename(
            parent=self.root,
            title="Load URLs Text File",
            filetypes=[("Text Files", "*.txt"), ("CSV Files", "*.csv"), ("All Files", "*.*")]
        )
        if path:
            try:
                with open(path, "r", encoding="utf-8", errors="replace") as f:
                    content = f.read().strip()
                if content:
                    self.txt_batch_urls.delete("1.0", "end")
                    self.txt_batch_urls.insert("1.0", content)
                    self._update_batch_count()
                    self._show_toast(f"Loaded {os.path.basename(path)}")
                    self.log(f"Loaded batch URLs from: {path}", "info")
            except Exception as e:
                messagebox.showerror("Error", f"Could not read file:\n{e}")

    def _clear_batch_urls(self):
        self.txt_batch_urls.delete("1.0", "end")
        self._update_batch_count()

    def _clear_scraper_inputs(self):
        self.url_var.set("")
        if hasattr(self, 'shazam_ranges_var'):
            self.shazam_ranges_var.set("")
        if hasattr(self, 'txt_batch_urls'):
            self.txt_batch_urls.delete("1.0", "end")
            self._update_batch_count()
        if hasattr(self, 'lbl_detected'):
            self.lbl_detected.config(text="")

    def _paste_url_from_clipboard(self):
        try:
            text = self.root.clipboard_get().strip()
            if not text:
                return
            lines = [l.strip() for l in text.splitlines() if l.strip() and not l.strip().startswith("#")]
            if len(lines) > 1:
                # Multi-line detected: automatically switch to Batch Mode!
                self.scraper_input_type.set("BATCH")
                self._on_scraper_input_type_changed()
                self.txt_batch_urls.delete("1.0", "end")
                self.txt_batch_urls.insert("1.0", "\n".join(lines))
                self._update_batch_count()
                self._show_toast(f"Batch mode ({len(lines)} URLs)")
                self.log(f"Detected multi-line clipboard: switched to Batch Mode with {len(lines)} URLs.", "info")
            else:
                self.url_var.set(text)
                self.log(f"Pasted URL: {text}", "info")
                self._show_toast("URL pasted")
        except Exception as e:
            self.log(f"Could not read clipboard: {e}", "warning")

    # --------------------------------------------------------------------------
    # SCRAPING THREAD EXECUTION
    # --------------------------------------------------------------------------
    def _start_scraping(self):
        input_type = self.scraper_input_type.get()
        raw_entries = []

        if input_type == "SINGLE":
            raw_url = self.url_var.get().strip()
            if not raw_url:
                messagebox.showwarning("Input Required", "Please enter or paste a MixesDB, SoundCloud, YouTube, or audio path.")
                return
            raw_entries = [raw_url]
        else:
            raw_text = self.txt_batch_urls.get("1.0", "end")
            for line in raw_text.splitlines():
                line = line.strip()
                if line and not line.startswith("#"):
                    raw_entries.append(line)
            if not raw_entries:
                messagebox.showwarning("Input Required", "Please enter at least one URL or audio path in the batch list.")
                return

        default_ranges_str = self.shazam_ranges_var.get().strip() if hasattr(self, "shazam_ranges_var") else ""
        try:
            default_ranges = parse_time_ranges(default_ranges_str)
        except ValueError as err:
            messagebox.showwarning("Invalid Time Range", f"{err}\n\nExamples: 12:30-18:00, 1:15:00-1:22:00")
            return

        # Normalize URLs and optional per-line '| time_ranges' overrides
        cleaned_targets = []
        for entry in raw_entries:
            if "|" in entry:
                u_part, r_part = entry.split("|", 1)
                try:
                    line_ranges = parse_time_ranges(r_part.strip())
                except ValueError as err:
                    messagebox.showwarning("Invalid Time Range", f"In line '{entry[:60]}':\n{err}")
                    return
            else:
                u_part = entry
                line_ranges = default_ranges

            u = u_part.strip().strip('"').strip("'")
            if is_local_audio_file(u):
                norm_u = u
            elif u.startswith("http://") or u.startswith("https://"):
                norm_u = u
            elif is_soundcloud_url(u) or is_youtube_url(u):
                norm_u = "https://" + u.lstrip("/")
            else:
                norm_u = "https://www.mixesdb.com/w/" + u.lstrip("/")
            cleaned_targets.append((norm_u, line_ranges))

        mode = self.mode_var.get()
        shazam_enabled = bool(getattr(self, "chk_shazam_var", None) and self.chk_shazam_var.get())
        has_shazam_targets = any(is_shazam_target(u) for u, _ in cleaned_targets)

        if (mode == "SHAZAM" or has_shazam_targets) and not SHAZAM_AVAILABLE:
            messagebox.showerror(
                "Missing Dependencies",
                "yt-dlp and shazamio are required for SoundCloud / Audio Shazam recognition.\n"
                "Please install them via: pip install yt-dlp shazamio"
            )
            return

        if mode == "SHAZAM" and not shazam_enabled:
            shazam_enabled = True
            if hasattr(self, "chk_shazam_var"):
                self.chk_shazam_var.set(True)
        elif has_shazam_targets and not shazam_enabled:
            proceed_shazam = messagebox.askyesno(
                "Enable Optional Shazam Mix Scan?",
                "SoundCloud / YouTube / Audio mix target(s) detected, and\n"
                "'Shazam mix recognition' is currently unchecked.\n\n"
                "Enable Shazam recognition for this run?\n"
                "(Only populates the tracklist table and checks your library. Nothing will auto-download.)"
            )
            if not proceed_shazam:
                return
            shazam_enabled = True
            if hasattr(self, "chk_shazam_var"):
                self.chk_shazam_var.set(True)

        if shazam_enabled and (mode == "SHAZAM" or has_shazam_targets):
            ff, _ = find_ffmpeg_binaries(self.pipeline_cfg.get("ffmpeg_exe"))
            if not ff:
                linked_ff = self._ensure_linked_path(
                    "ffmpeg_exe",
                    "FFmpeg Binary (ffmpeg.exe)",
                    is_dir=False,
                    filetypes=[("FFmpeg Executable", "ffmpeg*"), ("Executables", "*.exe"), ("All Files", "*.*")],
                    extra_info="FFmpeg is needed to slice audio for Shazam mix recognition.\n"
                )
                if not linked_ff:
                    return

        try:
            delay = float(self.spin_delay.get())
        except ValueError:
            delay = 1.0

        try:
            max_mixes = int(self.spin_max_mixes.get())
        except ValueError:
            max_mixes = 0

        try:
            shazam_step = int(self.spin_shazam_step.get())
        except (ValueError, AttributeError):
            shazam_step = 45

        shazam_retry_offset = bool(getattr(self, "chk_shazam_retry_offset_var", None) and self.chk_shazam_retry_offset_var.get())
        shazam_keep_audio = bool(getattr(self, "chk_shazam_keep_audio_var", None) and self.chk_shazam_keep_audio_var.get())

        unidecode_enabled = self.chk_unidecode_var.get()
        exclude_ids = self.chk_exclude_ids_var.get()
        dedup = self.chk_dedup_var.get()

        self.abort_event.clear()
        self.btn_start.config(state="disabled")
        self.btn_stop.config(state="normal")
        self.status_pill.config(text=f"Processing ({len(cleaned_targets)} targets)...", bg="#2563eb", fg="#ffffff")

        self.worker_thread = threading.Thread(
            target=self._scrape_worker,
            args=(
                cleaned_targets, mode, max_mixes, delay,
                unidecode_enabled, exclude_ids, dedup,
                shazam_enabled, shazam_step, shazam_retry_offset, shazam_keep_audio
            ),
            daemon=True
        )
        self.worker_thread.start()

    def _stop_scraping(self):
        self.abort_event.set()
        self.log("Cancelling operation...", "warning")
        self.lbl_progress_status.config(text="Stopping...")

    def _scrape_worker(
        self, targets, mode, max_mixes, delay,
        unidecode_enabled, exclude_ids, dedup,
        shazam_enabled=False, shazam_step=45, shazam_retry_offset=True, shazam_keep_audio=False
    ):
        headers = {'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64)'}
        total_targets = len(targets)
        total_mixes_scraped = 0
        total_tracks_found = 0

        self.msg_queue.put(("log", f"\n=== Starting Tracklist Extraction: {total_targets} target(s) ===\n", "info"))

        def _shazam_progress_cb(cur, tot, msg):
            self.msg_queue.put(("progress", (cur, tot, msg)))

        def _shazam_log_cb(msg, level="info"):
            self.msg_queue.put(("log", msg, level))

        def _shazam_track_cb(track_dict):
            self.msg_queue.put(("track", track_dict))

        try:
            for t_idx, target_item in enumerate(targets):
                if self.abort_event.is_set():
                    break

                url, item_ranges = target_item if isinstance(target_item, tuple) else (target_item, [])
                target_num = t_idx + 1
                target_mode = mode
                if target_mode == "AUTO":
                    if is_shazam_target(url):
                        target_mode = "SHAZAM"
                    elif "Category:" in urllib.parse.unquote(url):
                        target_mode = "CATEGORY"
                    else:
                        target_mode = "SINGLE"

                slug = (
                    os.path.basename(url) if is_local_audio_file(url)
                    else urllib.parse.unquote(url).split('/w/')[-1].replace('_', ' ')
                )

                if target_mode == "SHAZAM":
                    if not shazam_enabled:
                        self.msg_queue.put(("log", f"\n[{target_num}/{total_targets}] Skipping Shazam target (option disabled): {url}\n", "warning"))
                        continue

                    self.msg_queue.put(("log", f"\n[{target_num}/{total_targets}] Shazam Mix Recognition: {url}\n", "info"))
                    self.msg_queue.put(("progress", (target_num, total_targets, f"[{target_num}/{total_targets}] Preparing Shazam scan...")))

                    try:
                        tracks = shazam_recognize_mix(
                            url,
                            step_sec=shazam_step,
                            delay_sec=delay,
                            retry_offset=shazam_retry_offset,
                            keep_audio=shazam_keep_audio,
                            unidecode_enabled=unidecode_enabled,
                            exclude_ids=exclude_ids,
                            custom_ffmpeg=self.pipeline_cfg.get("ffmpeg_exe"),
                            shazam_downloads_dir=self.pipeline_cfg.get("shazam_downloads_dir"),
                            time_ranges=item_ranges,
                            abort_event=self.abort_event,
                            on_track=_shazam_track_cb,
                            on_progress=_shazam_progress_cb,
                            on_log=_shazam_log_cb,
                        )
                        total_tracks_found += len(tracks)
                        total_mixes_scraped += 1
                        self.msg_queue.put(("log", f"  -> Shazam identified {len(tracks)} unique track(s) from mix.\n", "success"))
                    except Exception as e:
                        self.msg_queue.put(("log", f"  -> Shazam scan failed for {url}: {e}\n", "error"))

                elif target_mode == "CATEGORY":
                    self.msg_queue.put(("log", f"\n[{target_num}/{total_targets}] Fetching Category: {slug}\n", "info"))
                    self.msg_queue.put(("progress", (target_num, total_targets, f"[{target_num}/{total_targets}] Finding mixes in '{slug[:30]}'")))

                    mix_urls = fetch_mix_urls_from_category(url, abort_event=self.abort_event, logger=self.log, max_mixes=max_mixes)

                    if self.abort_event.is_set():
                        break

                    if not mix_urls:
                        self.msg_queue.put(("log", f"  -> No mix URLs found for category '{slug}'.\n", "warning"))
                        continue

                    cat_mix_count = len(mix_urls)
                    self.msg_queue.put(("log", f"  -> Found {cat_mix_count} mixes for {slug}. Scraping tracks...\n", "success"))

                    for m_idx, mix_url in enumerate(mix_urls):
                        if self.abort_event.is_set():
                            break

                        mix_slug = urllib.parse.unquote(mix_url).split('/w/')[-1].replace('_', ' ')
                        mix_progress_text = f"[{target_num}/{total_targets}] Mix {m_idx + 1}/{cat_mix_count}: {mix_slug[:35]}"
                        self.msg_queue.put(("progress", (m_idx + 1, cat_mix_count, mix_progress_text)))

                        try:
                            tracks = scrape_mix_page_for_tracks(
                                mix_url,
                                unidecode_enabled=unidecode_enabled,
                                exclude_ids=exclude_ids,
                                headers=headers
                            )
                            found_in_mix = 0
                            for t in tracks:
                                t['Source'] = mix_slug
                                self.msg_queue.put(("track", t))
                                found_in_mix += 1

                            total_tracks_found += found_in_mix
                            total_mixes_scraped += 1
                            self.msg_queue.put(("log", f"    [{m_idx + 1}/{cat_mix_count}] {mix_slug[:45]} -> {found_in_mix} tracks\n", "info"))

                        except Exception as e:
                            self.msg_queue.put(("log", f"    Failed to scrape {mix_slug}: {e}\n", "error"))

                        if not _interruptible_sleep(delay, self.abort_event):
                            break

                else:
                    # Single Mix Page (MixesDB)
                    self.msg_queue.put(("log", f"\n[{target_num}/{total_targets}] Scraping single mix: {slug}\n", "info"))
                    self.msg_queue.put(("progress", (target_num, total_targets, f"[{target_num}/{total_targets}] Scraping mix '{slug[:40]}'")))

                    try:
                        tracks = scrape_mix_page_for_tracks(
                            url,
                            unidecode_enabled=unidecode_enabled,
                            exclude_ids=exclude_ids,
                            headers=headers
                        )

                        if not tracks and "mixesdb.com" in url.lower():
                            embedded_url = extract_embedded_mix_url_from_mixesdb(url, headers=headers)
                            if embedded_url:
                                if shazam_enabled and SHAZAM_AVAILABLE:
                                    self.msg_queue.put(("log", f"  -> 0 tracks listed on MixesDB. Found embedded audio ({embedded_url}) -> running Shazam fallback...\n", "info"))
                                    tracks = shazam_recognize_mix(
                                        embedded_url,
                                        step_sec=shazam_step,
                                        delay_sec=delay,
                                        retry_offset=shazam_retry_offset,
                                        keep_audio=shazam_keep_audio,
                                        unidecode_enabled=unidecode_enabled,
                                        exclude_ids=exclude_ids,
                                        custom_ffmpeg=self.pipeline_cfg.get("ffmpeg_exe"),
                                        shazam_downloads_dir=self.pipeline_cfg.get("shazam_downloads_dir"),
                                        time_ranges=item_ranges,
                                        abort_event=self.abort_event,
                                        on_track=_shazam_track_cb,
                                        on_progress=_shazam_progress_cb,
                                        on_log=_shazam_log_cb,
                                    )
                                else:
                                    self.msg_queue.put(("log", f"  -> 0 tracks listed on MixesDB, but found embedded audio: {embedded_url} (enable Shazam option to scan).\n", "warning"))
                        else:
                            for t in tracks:
                                t['Source'] = slug
                                self.msg_queue.put(("track", t))

                        total_tracks_found += len(tracks)
                        total_mixes_scraped += 1
                        self.msg_queue.put(("log", f"  -> Extracted {len(tracks)} tracks from {slug}\n", "success"))

                    except Exception as e:
                        self.msg_queue.put(("log", f"  -> Failed to scrape {slug}: {e}\n", "error"))

                    if not _interruptible_sleep(delay, self.abort_event):
                        break

            status = "cancelled" if self.abort_event.is_set() else "done"
            self.msg_queue.put(("complete", {
                "status": status,
                "targets": total_targets,
                "mixes": total_mixes_scraped,
                "tracks_found": total_tracks_found
            }))

        except Exception as e:
            self.msg_queue.put(("log", f"Scraping error: {e}\n", "error"))
            self.msg_queue.put(("complete", {"status": "error", "error": str(e)}))

    def _on_scraping_finished(self, summary):
        self.btn_start.config(state="normal")
        self.btn_stop.config(state="disabled")
        self.progress_bar.stop()
        self.progress_bar.config(value=0)

        status = summary.get("status")
        if status == "done":
            targets = summary.get("targets", 1)
            mixes = summary.get("mixes", 0)
            self.lbl_progress_status.config(text=f"Finished! Total tracks: {len(self.master_track_list)}")
            self.log(f"Scraping completed! Processed {targets} target(s) across {mixes} mix(es). {len(self.master_track_list)} unique tracks ready in table.\n", "success")
            self._show_toast(f"Extracted {len(self.master_track_list)} tracks")
            self._check_all_downloads_silent()
        elif status == "cancelled":
            self.lbl_progress_status.config(text="Scraping stopped by user.")
            self.log("Scraping stopped by user.\n", "warning")
            self._show_toast("Stopped")
            if self.master_track_list:
                self._check_all_downloads_silent()
        else:
            self.lbl_progress_status.config(text="Scraping ended.")

    # --------------------------------------------------------------------------
    # RAW TEXT PARSER (TAB 2)
    # --------------------------------------------------------------------------
    def _paste_and_parse_raw_text(self):
        try:
            clipboard_content = self.root.clipboard_get()
            if not clipboard_content.strip():
                messagebox.showinfo("Clipboard Empty", "Your clipboard does not contain any text.")
                return

            self.txt_raw.delete("1.0", "end")
            self.txt_raw.insert("1.0", clipboard_content)
            self.log("Pasted raw text from clipboard into text area.", "info")
            self._parse_raw_text_input()
        except Exception as e:
            messagebox.showerror("Clipboard Error", f"Could not read from clipboard: {e}")

    def _parse_raw_text_input(self):
        content = self.txt_raw.get("1.0", "end").strip()
        if not content:
            messagebox.showwarning("Input Required", "Please paste or enter some tracklist text first.")
            return

        unidecode_enabled = self.chk_unidecode_var.get()
        exclude_ids = self.chk_exclude_ids_var.get()

        lines = content.splitlines()
        added_count = 0

        self.log(f"Parsing {len(lines)} raw text lines...", "info")
        for line in lines:
            parsed = parse_track_line(line, unidecode_enabled=unidecode_enabled, exclude_ids=exclude_ids)
            if parsed:
                parsed['Source'] = "Direct Paste"
                if self._add_track_to_state(parsed):
                    added_count += 1

        self.log(f"Parsed {added_count} new valid tracks from text input.\n", "success")
        self._show_toast(f"Parsed {added_count} tracks")
        self._check_all_downloads_silent()

    # --------------------------------------------------------------------------
    # LOAD EXISTING CSV FILE
    # --------------------------------------------------------------------------
    def _load_csv_file_dialog(self):
        default_dir = (self.pipeline_cfg.get("sockseek_dir") or self.pipeline_cfg.get("music_library_dir") or "").strip()
        if not default_dir or not os.path.isdir(default_dir):
            default_dir = os.path.expanduser("~")
        file_path = filedialog.askopenfilename(
            parent=self.root,
            title="Open Tracklist CSV",
            initialdir=default_dir,
            filetypes=[("CSV Files", "*.csv"), ("All Files", "*.*")]
        )
        if not file_path:
            return

        try:
            with open(file_path, "r", encoding="utf-8-sig") as f:
                reader = csv.DictReader(f)
                rows = list(reader)

            if not rows:
                messagebox.showwarning("Empty File", "The selected CSV file has no rows.")
                return

            sample = rows[0]
            artist_col = None
            title_col = None
            query_col = None
            spotify_col = None

            for col in sample.keys():
                clow = col.lower().strip()
                if clow == 'artist':
                    artist_col = col
                elif clow in ('title', 'name', 'song'):
                    title_col = col
                elif 'search' in clow or 'query' in clow:
                    query_col = col
                elif 'spotify' in clow or clow == 'url':
                    spotify_col = col

            if not artist_col or not title_col:
                messagebox.showerror(
                    "Format Error",
                    f"Could not identify Artist and Title columns in CSV.\nFound headers: {list(sample.keys())}"
                )
                return

            self.master_track_list.clear()
            self.seen_queries.clear()
            self.tree.delete(*self.tree.get_children())

            base_name = os.path.basename(file_path)
            added_count = 0

            for r in rows:
                artist = r.get(artist_col, '').strip()
                title = r.get(title_col, '').strip()
                query = r.get(query_col, f"{artist} {title}").strip() if query_col else f"{artist} {title}"
                sp_url = r.get(spotify_col, '').strip() if spotify_col else ''

                if not artist or not title:
                    continue

                status = 'Spotify Link' if sp_url else 'Ready'
                track_data = {
                    'Artist': artist,
                    'Title': title,
                    'Search_Query': query,
                    'Spotify_URL': sp_url,
                    'Source': base_name,
                    'Status': status,
                    'Matched_File': ''
                }
                if self._add_track_to_state(track_data):
                    added_count += 1

            self.log(f"Loaded {added_count} tracks from CSV: {file_path}", "success")
            self._show_toast(f"Loaded {added_count} tracks")
            self._pipeline_step2_check_downloads()

        except Exception as e:
            messagebox.showerror("Error Opening CSV", f"Could not open CSV file:\n{e}")

    # --------------------------------------------------------------------------
    # TABLE & STATE MANAGEMENT
    # --------------------------------------------------------------------------
    def _add_track_to_state(self, track_data):
        dedup = self.chk_dedup_var.get()
        query_key = track_data['Search_Query'].lower().strip()

        if dedup and query_key in self.seen_queries:
            return False

        self.seen_queries.add(query_key)
        self.master_track_list.append(track_data)

        num = len(self.master_track_list)
        tag = self._get_row_tag(track_data, num)

        f = self.filter_var.get().lower().strip()
        status_filter = self.status_filter_var.get()
        matches = self._passes_filters(track_data, f, status_filter)

        if matches:
            self.tree.insert(
                "",
                "end",
                iid=str(num),
                values=(
                    num,
                    track_data.get('Status', 'Ready'),
                    track_data['Artist'],
                    track_data['Title'],
                    track_data['Search_Query'],
                    track_data.get('Source', '')
                ),
                tags=tag
            )

        self._update_counter_badge()
        return True

    def _get_row_tag(self, track_data, idx):
        status = track_data.get('Status', 'Ready')
        base_tag = "even" if idx % 2 == 0 else "odd"
        if 'Soulseek' in status:
            return (base_tag, "tag_soulseek")
        elif track_data.get('Matched_File') or 'SpotiFLAC' in status or 'Confirmed' in status or 'Downloads' in status or 'Library' in status or 'Found' in status or 'FIX' in status:
            return (base_tag, "tag_found")
        elif 'Spotify' in status:
            return (base_tag, "tag_spotify_link")
        elif 'Unfound' in status:
            return (base_tag, "tag_unfound")
        return (base_tag,)

    def _passes_filters(self, track_data, text_query, status_filter):
        status = track_data.get('Status', 'Ready')

        if status_filter == "UNFOUND":
            if 'Unfound' not in status:
                return False
        elif status_filter == "FOUND":
            if 'Unfound' in status or status in ('Ready', ''):
                return False

        if text_query:
            if (text_query not in track_data['Artist'].lower() and
                text_query not in track_data['Title'].lower() and
                text_query not in track_data['Search_Query'].lower() and
                text_query not in track_data.get('Source', '').lower() and
                text_query not in status.lower()):
                return False

        return True

    def _update_counter_badge(self):
        total = len(self.master_track_list)
        unique = len(self.seen_queries)
        self.lbl_count_badge.config(text=f"{total} tracks ({unique} unique)")

    def _filter_table(self):
        query = self.filter_var.get().lower().strip()
        status_filter = self.status_filter_var.get()
        self.tree.delete(*self.tree.get_children())

        display_idx = 1
        for idx, track in enumerate(self.master_track_list, start=1):
            if not self._passes_filters(track, query, status_filter):
                continue

            tag = self._get_row_tag(track, display_idx)
            self.tree.insert(
                "",
                "end",
                iid=str(idx),
                values=(
                    idx,
                    track.get('Status', 'Ready'),
                    track['Artist'],
                    track['Title'],
                    track['Search_Query'],
                    track.get('Source', '')
                ),
                tags=tag
            )
            display_idx += 1

    def _sort_column(self, col_name, reverse):
        col_map = {"num": 0, "status": 1, "artist": 2, "title": 3, "query": 4, "source": 5}
        idx = col_map[col_name]

        items = [(self.tree.set(k, col_name), k) for k in self.tree.get_children("")]

        if col_name == "num":
            items.sort(key=lambda t: int(t[0]), reverse=reverse)
        else:
            items.sort(key=lambda t: t[0].lower(), reverse=reverse)

        for index, (_, k) in enumerate(items):
            self.tree.move(k, "", index)
            try:
                track = self.master_track_list[int(k) - 1]
                tag = self._get_row_tag(track, index + 1)
                self.tree.item(k, tags=tag)
            except Exception:
                pass

        self.tree.heading(col_name, command=lambda: self._sort_column(col_name, not reverse))

    def _delete_selected_rows(self):
        selected_iids = self.tree.selection()
        if not selected_iids:
            return

        indices_to_remove = set()
        for iid in selected_iids:
            try:
                indices_to_remove.add(int(iid) - 1)
            except ValueError:
                pass

        new_list = [t for i, t in enumerate(self.master_track_list) if i not in indices_to_remove]
        self.master_track_list = new_list
        self.seen_queries = {t['Search_Query'].lower().strip() for t in self.master_track_list}

        self._filter_table()
        self._update_counter_badge()
        self.log(f"Deleted {len(indices_to_remove)} rows.", "info")

    def _clear_all_results(self):
        if not self.master_track_list:
            return

        if messagebox.askyesno("Clear Table", "Are you sure you want to clear all extracted tracks?"):
            self.master_track_list.clear()
            self.seen_queries.clear()
            self.tree.delete(*self.tree.get_children())
            self._update_counter_badge()
            self.log("Table cleared.", "info")

    def _check_all_downloads_silent(self):
        if not self.pipeline_cfg.get("auto_check_library", True):
            return

        lib_dir = (self.pipeline_cfg.get("music_library_dir") or "").strip()
        slsk_dir = (self.pipeline_cfg.get("soulseek_dir") or "").strip()

        dirs_to_scan = []
        if lib_dir and os.path.exists(lib_dir):
            dirs_to_scan.append(lib_dir)
        if slsk_dir and os.path.exists(slsk_dir) and slsk_dir not in dirs_to_scan:
            try:
                if not lib_dir or os.path.commonpath([lib_dir, slsk_dir]) != lib_dir:
                    dirs_to_scan.append(slsk_dir)
            except Exception:
                dirs_to_scan.append(slsk_dir)

        if not dirs_to_scan:
            self.log("Tip: Link your Music Library folder in the Configuration tab to match tracks against local files.", "info")
            return

        all_files = []
        seen_paths = set()
        for d in dirs_to_scan:
            scanned = scan_directory_for_audio_files(d)
            for fname, fpath in scanned:
                norm_p = os.path.normpath(fpath).lower()
                if norm_p not in seen_paths:
                    seen_paths.add(norm_p)
                    all_files.append((fname, fpath))

        for track in self.master_track_list:
            artist = track['Artist']
            title = track['Title']

            matched_file = None
            for fname, fpath in all_files:
                if match_track_to_file(artist, title, fname):
                    matched_file = fpath
                    break

            if matched_file:
                norm_p = os.path.normpath(matched_file)
                folder_name = os.path.basename(os.path.dirname(norm_p))
                if folder_name.lower() == 'soulseek':
                    track['Status'] = 'Soulseek'
                elif folder_name.lower() in ('confirmed', 'downloads', 'fix'):
                    track['Status'] = folder_name
                else:
                    track['Status'] = folder_name if folder_name else 'Library'
                track['Matched_File'] = matched_file
            else:
                track['Status'] = 'Unfound'
                track['Matched_File'] = ''

        self._filter_table()

    # --------------------------------------------------------------------------
    # FAST COPY & EXPORT ACTIONS
    # --------------------------------------------------------------------------
    def _copy_all_search_queries(self):
        if not self.master_track_list:
            messagebox.showinfo("No Tracks", "The tracks table is currently empty.")
            return

        queries = [t['Search_Query'] for t in self.master_track_list]
        clipboard_text = "\n".join(queries)

        self.root.clipboard_clear()
        self.root.clipboard_append(clipboard_text)
        self.root.update()

        self.log(f"Copied {len(queries)} search queries to clipboard!\n", "success")
        self._show_toast(f"Copied {len(queries)} queries")

    def _copy_csv_to_clipboard(self):
        if not self.master_track_list:
            messagebox.showinfo("No Tracks", "The tracks table is currently empty.")
            return

        output = io.StringIO()
        fieldnames = ['Artist', 'Title', 'Search_Query', 'Spotify_URL']
        writer = csv.DictWriter(output, fieldnames=fieldnames, lineterminator="\n", extrasaction="ignore")

        writer.writeheader()
        for track in self.master_track_list:
            writer.writerow(track)

        csv_text = output.getvalue()
        self.root.clipboard_clear()
        self.root.clipboard_append(csv_text)
        self.root.update()

        self.log(f"Copied CSV data for {len(self.master_track_list)} tracks directly to clipboard!\n", "success")
        self._show_toast("CSV copied")

    def _export_to_csv_dialog(self):
        if not self.master_track_list:
            messagebox.showinfo("No Tracks", "There are no tracks to export.")
            return

        raw_url = self.url_var.get().strip()
        default_name = "tracklist_collection.csv"
        if "Category:" in raw_url:
            artist = urllib.parse.unquote(raw_url).split("Category:")[-1]
            safe_name = re.sub(r'[^a-zA-Z0-9_\-]', '_', artist).strip('_').lower()
            default_name = f"{safe_name}_master_collection.csv"
        elif "/w/" in raw_url:
            slug = urllib.parse.unquote(raw_url).split("/w/")[-1]
            safe_slug = re.sub(r'[^a-zA-Z0-9_\-]', '_', slug).strip('_').lower()
            default_name = f"{safe_slug}_tracklist.csv"

        export_init_dir = (self.pipeline_cfg.get("sockseek_dir") or self.pipeline_cfg.get("music_library_dir") or "").strip()
        if not export_init_dir or not os.path.isdir(export_init_dir):
            export_init_dir = os.path.expanduser("~")

        file_path = filedialog.asksaveasfilename(
            parent=self.root,
            title="Save Tracklist as CSV",
            initialdir=export_init_dir,
            initialfile=default_name,
            defaultextension=".csv",
            filetypes=[("CSV Files", "*.csv"), ("All Files", "*.*")]
        )

        if not file_path:
            return

        try:
            with open(file_path, "w", newline="", encoding="utf-8") as csvfile:
                fieldnames = ['Artist', 'Title', 'Search_Query', 'Spotify_URL']
                writer = csv.DictWriter(csvfile, fieldnames=fieldnames, extrasaction="ignore")
                writer.writeheader()
                for track in self.master_track_list:
                    writer.writerow(track)

            self.log(f"Successfully exported {len(self.master_track_list)} tracks to: {file_path}\n", "success")
            self._show_toast("CSV saved")
            messagebox.showinfo("Export Successful", f"Saved {len(self.master_track_list)} tracks to:\n{file_path}")
        except Exception as e:
            messagebox.showerror("Save Error", f"Failed to save CSV file:\n{e}")

    # --------------------------------------------------------------------------
    # CONTEXT MENU ACTIONS
    # --------------------------------------------------------------------------
    def _copy_selected_field(self, col_name):
        selected_iids = self.tree.selection()
        if not selected_iids:
            return

        col_map = {"status": 1, "artist": 2, "title": 3, "query": 4}
        idx = col_map.get(col_name, 4)

        values = []
        for iid in selected_iids:
            val = self.tree.item(iid, "values")[idx]
            values.append(val)

        text = "\n".join(values)
        self.root.clipboard_clear()
        self.root.clipboard_append(text)
        self.root.update()
        self._show_toast(f"Copied {len(values)} items")

    def _copy_selected_artist_title(self):
        selected_iids = self.tree.selection()
        if not selected_iids:
            return

        lines = []
        for iid in selected_iids:
            vals = self.tree.item(iid, "values")
            artist, title = vals[2], vals[3]
            lines.append(f"{artist} - {title}")

        text = "\n".join(lines)
        self.root.clipboard_clear()
        self.root.clipboard_append(text)
        self.root.update()
        self._show_toast(f"Copied {len(lines)} items")

    def _copy_selected_rows_csv(self):
        selected_iids = self.tree.selection()
        if not selected_iids:
            return

        output = io.StringIO()
        fieldnames = ['Artist', 'Title', 'Search_Query', 'Spotify_URL']
        writer = csv.DictWriter(output, fieldnames=fieldnames, lineterminator="\n", extrasaction="ignore")
        writer.writeheader()

        for iid in selected_iids:
            try:
                idx = int(iid) - 1
                if 0 <= idx < len(self.master_track_list):
                    writer.writerow(self.master_track_list[idx])
                else:
                    vals = self.tree.item(iid, "values")
                    writer.writerow({
                        'Artist': vals[2],
                        'Title': vals[3],
                        'Search_Query': vals[4],
                        'Spotify_URL': ''
                    })
            except Exception:
                pass

        self.root.clipboard_clear()
        self.root.clipboard_append(output.getvalue())
        self.root.update()
        self._show_toast(f"Copied {len(selected_iids)} rows as CSV")

    def _send_selected_to_sockseek(self):
        selected_iids = self.tree.selection()
        if not selected_iids:
            return

        selected_tracks = []
        for iid in selected_iids:
            try:
                selected_tracks.append(self.master_track_list[int(iid) - 1])
            except Exception:
                pass

        if not selected_tracks:
            return

        unfounds_csv = self._export_unfounds_csv(selected_tracks)
        sockseek_exe = self.pipeline_cfg.get("sockseek_exe")
        sockseek_dir = self.pipeline_cfg.get("sockseek_dir")

        self.btn_pipe_sockseek.config(state="disabled")
        self.btn_stop_sockseek.config(state="normal")
        self.status_pill.config(text="Sockseek Running...", bg="#059669", fg="#ffffff")
        self.sockseek_abort_event.clear()

        self.pipeline_thread = threading.Thread(
            target=self._sockseek_worker,
            args=(sockseek_exe, sockseek_dir, unfounds_csv),
            daemon=True
        )
        self.pipeline_thread.start()

    def _open_selected_matched_file(self):
        selected_iids = self.tree.selection()
        if not selected_iids:
            return

        for iid in selected_iids:
            try:
                track = self.master_track_list[int(iid) - 1]
                fpath = track.get('Matched_File')
                if fpath and os.path.exists(fpath):
                    if sys.platform == "win32":
                        subprocess.Popen(f'explorer /select,"{fpath}"')
                    else:
                        subprocess.Popen(["xdg-open", os.path.dirname(fpath)])
                    return
            except Exception:
                pass

        messagebox.showinfo("No File", "Selected track has not been matched to a local downloaded file yet.")

    def _on_ctrl_c(self, event):
        focus_widget = self.root.focus_get()
        if isinstance(focus_widget, (tk.Entry, tk.Text)):
            return

        selected_iids = self.tree.selection()
        if selected_iids:
            self._copy_selected_field("query")

    def _on_ctrl_a(self, event):
        focus_widget = self.root.focus_get()
        if isinstance(focus_widget, tk.Entry):
            focus_widget.select_range(0, "end")
            return "break"
        elif isinstance(focus_widget, tk.Text):
            focus_widget.tag_add("sel", "1.0", "end")
            return "break"
        else:
            self.tree.selection_set(self.tree.get_children())

    def _copy_log_to_clipboard(self):
        log_content = self.log_text.get("1.0", "end").strip()
        if not log_content:
            self._show_toast("Log is empty.")
            return
        self._clipboard_set(log_content)
        self._show_toast("Log copied")
        return

    def _copy_log_selection(self):
        try:
            selected = self.log_text.get("sel.first", "sel.last")
            if selected:
                self._clipboard_set(selected)
                self._show_toast("Selection copied")
            else:
                self._copy_log_to_clipboard()
        except tk.TclError:
            self._copy_log_to_clipboard()

    def _clipboard_set(self, text):
        """Robust clipboard write with ctypes fallback on Windows."""
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append(text)
            self.root.update()
        except Exception:
            pass
        # Fallback: use ctypes WinAPI for guaranteed clipboard flush
        if sys.platform == "win32":
            try:
                import ctypes
                import ctypes.wintypes
                CF_UNICODETEXT = 13
                GMEM_MOVEABLE = 0x0002
                encoded = (text + "\0").encode("utf-16-le")
                hMem = ctypes.windll.kernel32.GlobalAlloc(GMEM_MOVEABLE, len(encoded))
                if hMem:
                    pMem = ctypes.windll.kernel32.GlobalLock(hMem)
                    if pMem:
                        ctypes.memmove(pMem, encoded, len(encoded))
                        ctypes.windll.kernel32.GlobalUnlock(hMem)
                    ctypes.windll.user32.OpenClipboard(0)
                    ctypes.windll.user32.EmptyClipboard()
                    ctypes.windll.user32.SetClipboardData(CF_UNICODETEXT, hMem)
                    ctypes.windll.user32.CloseClipboard()
            except Exception:
                pass

    def _clear_log(self):
        self.log_text.config(state="normal")
        self.log_text.delete("1.0", "end")
        self.log_text.config(state="disabled")
        self._show_toast("Log Cleared")

    def _open_log_file(self):
        if getattr(self, "log_file_path", None) and os.path.isfile(self.log_file_path):
            try:
                subprocess.Popen(["notepad.exe", self.log_file_path])
            except Exception as e:
                self._show_toast(f"Cannot open log: {e}")
        else:
            self._show_toast("No log file found yet.")

    def _show_log_context_menu(self, event):
        try:
            self.log_context_menu.tk_popup(event.x_root, event.y_root)
        finally:
            self.log_context_menu.grab_release()


def main():
    root = tk.Tk()
    app = TracklistConverterGUI(root)
    root.mainloop()


if __name__ == "__main__":
    main()
