import os
import sys
import json
import time
from pathlib import Path
from mutagen.flac import FLAC

ALWAYS_REMOVE = {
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


def clean_target(target_path):
    target = Path(target_path)
    if not target.exists():
        print(f"Error: Target path does not exist: {target}", flush=True)
        return

    if target.is_file():
        if target.suffix.lower() == ".flac":
            flac_files = [str(target)]
        else:
            print(f"File is not a FLAC file: {target}", flush=True)
            return
    else:
        flac_files = []
        for root, _, files in os.walk(target):
            if "_tag_backup" in root:
                continue
            for f in files:
                if f.lower().endswith(".flac"):
                    flac_files.append(os.path.join(root, f))

    total = len(flac_files)
    print(f"Found {total} FLAC file(s) in {target}...", flush=True)
    if total == 0:
        return

    fixed = 0
    clean = 0
    errors = 0
    tag_backups = {}

    start_time = time.time()
    for i, fpath in enumerate(flac_files, 1):
        try:
            audio = FLAC(fpath)
            tags_to_delete = []
            if audio.tags:
                for k in list(audio.tags.keys()):
                    if k.lower() in ALWAYS_REMOVE:
                        tags_to_delete.append(k)

            if tags_to_delete:
                tag_backups[fpath] = {k: list(audio.tags[k]) for k in tags_to_delete}

                # Preserve musical key in INITIALKEY before deleting duplicate KEY
                if any(k.lower() == "key" for k in tags_to_delete):
                    if not any(k.lower() == "initialkey" for k in audio.tags.keys()):
                        for k in list(audio.tags.keys()):
                            if k.lower() == "key":
                                audio.tags["INITIALKEY"] = audio.tags[k]
                                break

                for k in tags_to_delete:
                    try:
                        del audio.tags[k]
                    except Exception:
                        pass

                audio.save()
                fixed += 1
            else:
                clean += 1
        except Exception:
            errors += 1

        if i % 100 == 0 or i == total:
            elapsed = time.time() - start_time
            print(f"  [{i}/{total}] {fixed} fixed, {clean} clean ({elapsed:.1f}s)", flush=True)

    if tag_backups:
        backup_dir = Path(__file__).resolve().parent
        backup_file = backup_dir / "flac_tags_backup.json"
        try:
            existing = {}
            if backup_file.exists():
                try:
                    with open(backup_file, "r", encoding="utf-8") as bf:
                        existing = json.load(bf)
                except Exception:
                    pass
            existing.update(tag_backups)
            with open(backup_file, "w", encoding="utf-8") as bf:
                json.dump(existing, bf, indent=2)
            print(f"Saved tag backup for {len(tag_backups)} files to {backup_file}", flush=True)
        except Exception as e:
            print(f"Could not save tag backup: {e}", flush=True)

    print(f"\nFinished! Total: {total} | Fixed: {fixed} | Already Clean: {clean} | Errors: {errors}", flush=True)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        target = sys.argv[1].strip("\"'")
    else:
        print("=== FLAC Tag Sanitizer for Mixed In Key ===", flush=True)
        target = input("Enter FLAC folder or file path: ").strip("\"' ")

    if target:
        clean_target(target)
    else:
        print("No path entered. Exiting.", flush=True)
