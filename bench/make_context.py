"""Build the law text that arm B may read: bench/context/law.md and bench/context/reg.md.

Made mechanically from law/text.json (Arabic is the official text; English is a translation).

What goes in:
  - the definitions article of each instrument (law-1, reg-1);
  - for the Law: the whole body (it is short: 38 articles plus bis articles);
  - for the Regulation: every chapter (grouped by the Arabic chapter heading in text.json) that
    contains at least one article cited in bench/key.jsonl, in full: every article and paragraph
    of that chapter, cited or not, so the selection does not point at the answers.

Issuance articles are left out.

Run from anywhere:  python3 bench/make_context.py
"""

from __future__ import annotations

import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TEXT = os.path.join(ROOT, "law", "text.json")
KEY = os.path.join(HERE, "key.jsonl")
OUT = os.path.join(HERE, "context")

TITLES = {
	"law": ("Law No. (24) of 2015 Regulating Tenders and Auctions",
	        "قانون تنظيم المناقصات والمزايدات الصادر بالقانون رقم (24) لسنة 2015"),
	"reg": ("Executive Regulation of the Law Regulating Tenders and Auctions (Council of Ministers Decision No. (16) of 2019)",
	        "اللائحة التنفيذية لقانون تنظيم المناقصات والمزايدات (قرار مجلس الوزراء رقم (16) لسنة 2019)"),
}


def render_article(a: dict) -> list[str]:
	lines = []
	cap = " / ".join(x for x in (a.get("caption_ar"), a.get("caption_en")) if x)
	label = a["key"].split("-", 1)[1]
	lines.append(f"### Article {label}" + (f" — {cap}" if cap else ""))
	lines.append("")
	if a.get("amendments"):
		ams = ", ".join(sorted({m["instrument"] for m in a["amendments"]}))
		lines.append(f"*Source marks this article as amended by: {ams}.*")
		lines.append("")
	for i, p in enumerate(a["paras"], 1):
		lines.append(f"**¶{i} (AR)** {p['ar']}")
		for it in p.get("items", []):
			lines.append(f"- ({it['n']}) {it['ar']}")
		for d in p.get("defs", []):
			lines.append(f"- {d['ar']}")
		lines.append("")
		if a.get("en_aligned") and p.get("en"):
			lines.append(f"**¶{i} (EN)** {p['en']}")
			for it in p.get("items", []):
				if it.get("en"):
					lines.append(f"- ({it['n']}) {it['en']}")
			lines.append("")
	if not a.get("en_aligned"):
		lines.append(f"**(EN, whole article; the translation is not aligned paragraph by paragraph)** {a.get('en_text') or ''}")
		lines.append("")
	return lines


def main() -> None:
	text = json.load(open(TEXT, encoding="utf-8"))
	arts = [a for a in text["articles"] if a["part"] == "body"]

	cited = set()
	with open(KEY, encoding="utf-8") as f:
		for line in f:
			for c in json.loads(line)["citations"]:
				cited.add(f"{c['instrument']}-{c['article']}")

	os.makedirs(OUT, exist_ok=True)
	for doc in ("law", "reg"):
		doc_arts = [a for a in arts if a["doc"] == doc]
		chapters: list[str] = []
		for a in doc_arts:
			if a["heading_ar"] not in chapters:
				chapters.append(a["heading_ar"])
		if doc == "law":
			keep_ch = set(chapters)
		else:
			keep_ch = {a["heading_ar"] for a in doc_arts if a["key"] in cited}
		keep_ch.add(next(a["heading_ar"] for a in doc_arts if a["key"] == f"{doc}-1"))  # definitions

		en_t, ar_t = TITLES[doc]
		out = [f"# {en_t}", "", f"# {ar_t}", "",
		       "The Arabic text is the official text; the English is a translation and may differ. "
		       "Text as consolidated in the official sources (amendments marked where the source marks them).", ""]
		for ch in chapters:
			if ch not in keep_ch:
				continue
			members = [a for a in doc_arts if a["heading_ar"] == ch]
			en_h = members[0].get("heading_en") or ""
			out.append(f"## {ch}" + (f" ({en_h})" if en_h else ""))
			out.append("")
			for a in members:
				out.extend(render_article(a))
		path = os.path.join(OUT, f"{doc}.md")
		with open(path, "w", encoding="utf-8") as f:
			f.write("\n".join(out).rstrip() + "\n")
		n = sum(1 for a in doc_arts if a["heading_ar"] in keep_ch)
		print(f"{path}: {len(keep_ch)} chapters, {n} articles")


if __name__ == "__main__":
	main()
