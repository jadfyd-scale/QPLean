#!/usr/bin/env python3
"""Print articles of the Law or the Regulation, provision by provision, with their labels.

    python3 pipeline/show.py reg-18 reg-19        # Arabic and English
    python3 pipeline/show.py reg-81 --ar          # Arabic only

Labels are what norm files use in `at`: ¶2 is the second paragraph, ¶1.3 item (3) of the first
paragraph, "¶1 def 4" the fourth definition of Article 1. The Arabic is the official text.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import art_label, flatten, load_text, slot_label  # noqa: E402


def main(argv):
    keys = [a for a in argv if not a.startswith("--")]
    ar_only = "--ar" in argv
    arts, provs = flatten(load_text())
    by = {a["key"]: a for a in arts}
    for k in keys:
        a = by.get(k)
        if a is None:
            print(f"no article {k}")
            continue
        am = ", ".join(f"{x['action']} by {x['instrument']}" for x in a["amendments"]) or "not amended"
        print(f"=== {k} · {art_label(a)} · {a.get('caption_ar') or ''} · {a.get('caption_en') or ''} · {am}")
        if not a["en_aligned"]:
            print("    (English attached at article level only)")
        for p in provs[a["first"]:a["first"] + a["count"]]:
            print(f"  [{slot_label(p['slot'])}] {p['ar']}")
            if not ar_only and p["en"]:
                print(f"      EN: {p['en']}")
        if not ar_only and not a["en_aligned"] and a.get("en_text"):
            print(f"  EN (article): {a['en_text']}")
        print()


if __name__ == "__main__":
    main(sys.argv[1:])
