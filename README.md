# Tracklist to CSV & Downloader

Desktop utility for extracting DJ mix tracklists, checking them against a local music library, and exporting CSVs. It supports MixesDB pages, pasted tracklists, and optional audio recognition for SoundCloud, YouTube, and local audio files.

## Features

- **MixesDB scraper**: Parses JSON-LD schemas and HTML tracklists, extracts embedded Spotify track links when present, filters unknown `ID` placeholders, transliterates Unicode, and deduplicates across mixes.
- **Optional Shazam recognition**: Scans SoundCloud sets, YouTube mixes, local audio files (`.mp3`, `.flac`, `.wav`, `.m4a`, `.opus`, `.ogg`), or MixesDB pages with no listed tracks that embed an audio stream. Supports optional **Time ranges** (`12:30-18:00, 1:15:00-1:22:00`) to download and scan only selected windows of long mixes, using FFmpeg slicing and a +20s offset retry on missed transitions, then populates the table and checks your library without starting downloads.
- **Raw text and CSV support**: Parse pasted tracklists, load existing CSVs, export `Artist, Title, Search_Query, Spotify_URL` files, or copy selected rows to the clipboard.
- **Modular configuration**: External folders and binaries are configured in the **Configuration** tab or linked when prompted. Settings save locally to `pipeline_config.json`, which is ignored by Git.
- **FLAC tag sanitizer**: Includes `fast_fix_flac_tags.py` to remove duplicate `KEY` Vorbis tags and Serato/Traktor analysis fields that trigger Mixed In Key 11 Base64 length errors, while preserving `INITIALKEY`.

## Requirements

- Python 3.10 or newer (tested on Python 3.14 on Windows)
- Python dependencies:
  ```bash
  pip install -r requirements.txt
  ```
- FFmpeg and FFprobe, required only for Shazam audio scanning (found on `PATH` or linked in **Configuration**)

## Optional external tools

No third-party binaries are bundled or downloaded by this app. Link only the tools you use in the **Configuration** tab or via the prompt dialog when running a step:

- [OneTagger](https://onetagger.github.io/) (`onetagger.exe`) for Beatport and Discogs tagging
- Sockseek CLI (`sockseek.exe` and `sockseek.conf`) for batch searching
- SpotBye or SpotiFLAC for single-track lookups
- [FFmpeg](https://ffmpeg.org/) (`ffmpeg.exe` and `ffprobe.exe`) for Shazam mix scanning

## Quick start

```bash
git clone <your-repo-url>
cd mix-tracklist-pipeline
pip install -r requirements.txt
python tracklist_converter_gui.py
```

1. Open the **Configuration** tab to set your music library folder and any optional tools, or click **Auto-detect tools**.
2. In **MixesDB & SoundCloud**, paste a URL (or enable **Shazam mix recognition (SoundCloud, YouTube, audio)** for an audio mix) and click **Start scraping**.
3. Tracks appear in **Extracted tracks** and match against your linked music library without triggering automatic downloads.

## Build a Windows executable

```bash
pip install pyinstaller
pyinstaller --noconfirm Tracklist_to_CSV_Converter.spec
```

PyInstaller writes the binary to `dist/Tracklist_to_CSV_Converter.exe`.

## Standalone FLAC tag sanitizer

Remove problematic `KEY`, Serato, and Traktor Vorbis tags from FLAC files while keeping `INITIALKEY`:

```bash
python fast_fix_flac_tags.py "/path/to/flac/folder"
```

## Disclaimer

This tool is a tracklist parsing, library indexing, and metadata utility. Users are responsible for following the terms of service and copyright rules of any third-party websites, APIs, or external tools they link.
