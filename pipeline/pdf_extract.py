"""Geometry-aware text extraction for the MoF procurement law PDFs.

The Arabic PDFs (Lusail-typeset, InDesign) store glyphs in visual runs, so a
naive text dump mis-orders bidi runs, reverses lam-alef ligatures and
duplicates zero-width diacritics. This module rebuilds logical-order text:

  1. lam-alef ligature glyphs map to two code points in visual order
     (alef-form, lam) with the alef-form carrying a zero-width box -> swap.
  2. zero-width combining marks are emitted after their base glyph; some are
     drawn twice (once at each edge of the base) -> attach to the preceding
     base and drop the duplicate that lands on the previous base.
  3. glyph runs inside a line are laid out visually -> sort every cluster by
     descending x (RTL reading order) and reverse maximal LTR runs so digits
     and Latin words read left-to-right again.
"""

from __future__ import annotations

import pymupdf
import re
import sys
import unicodedata


ALEF_FORMS = {0x0622, 0x0623, 0x0625, 0x0627, 0x0649}
LAM = 0x0644
MARKS = set(range(0x064B, 0x0653)) | {0x0653, 0x0654, 0x0655, 0x0670}
LTR_CHARS = set("0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ")
LTR_NEUTRAL = set("/.,:-%")
ZERO_W = 0.01


class Cluster:
	__slots__ = ("base", "marks", "x")

	def __init__(self, base: str, x: float):
		self.base = base
		self.marks: list[str] = []
		self.x = x

	@property
	def text(self) -> str:
		return self.base + "".join(self.marks)


def _clusters(chars: list[dict]) -> list[Cluster]:
	out: list[Cluster] = []
	i = 0
	n = len(chars)
	while i < n:
		c = chars[i]
		ch = c["c"]
		width = c["bbox"][2] - c["bbox"][0]
		if width < ZERO_W:
			o = ord(ch)
			nxt = chars[i + 1] if i + 1 < n else None
			if o in ALEF_FORMS and nxt is not None and ord(nxt["c"]) == LAM:
				# visual-order lam-alef ligature -> logical lam + alef
				out.append(Cluster("ل" + ch, nxt["origin"][0]))
				i += 2
				continue
			if o in MARKS:
				if out:
					out[-1].marks.append(ch)
				i += 1
				continue
			# any other zero-width glyph: fold into the previous cluster
			if out:
				out[-1].marks.append(ch)
			i += 1
			continue
		out.append(Cluster(ch, c["origin"][0]))
		i += 1
	# drop the duplicate mark that some glyphs draw on the preceding base
	for a, b in zip(out, out[1:], strict=False):
		for m in list(a.marks):
			if m in b.marks:
				a.marks.remove(m)
	return out


def _is_ltr(cl: Cluster) -> bool:
	return cl.base in LTR_CHARS


def _reorder_rtl(clusters: list[Cluster]) -> str:
	"""Sort clusters into RTL reading order, un-reversing embedded LTR runs."""
	ordered = sorted(clusters, key=lambda c: -c.x)
	out: list[str] = []
	i = 0
	n = len(ordered)
	while i < n:
		if _is_ltr(ordered[i]):
			j = i
			last_ltr = i
			while j < n and (_is_ltr(ordered[j]) or ordered[j].base in LTR_NEUTRAL):
				if _is_ltr(ordered[j]):
					last_ltr = j
				j += 1
			run = ordered[i : last_ltr + 1]
			out.extend(c.text for c in reversed(run))
			i = last_ltr + 1
			continue
		out.append(ordered[i].text)
		i += 1
	return "".join(out)


def _reorder_ltr(clusters: list[Cluster]) -> str:
	return "".join(c.text for c in sorted(clusters, key=lambda c: c.x))


def page_lines(page: pymupdf.Page, rtl: bool) -> list[dict]:
	"""Logical-order lines for one page, with the layout signals segmentation
	needs: font size, boldness and the horizontal extent of the line."""
	width = page.rect.width
	rows: list[dict] = []
	for block in page.get_text("rawdict")["blocks"]:
		if block.get("type") != 0:
			continue
		for line in block.get("lines", []):
			chars = [c for s in line["spans"] for c in s["chars"]]
			if not chars:
				continue
			cls = _clusters(chars)
			if not cls:
				continue
			if rtl and not any("\u0600" <= c.base <= "\u06ff" for c in cls):
				# a pure digit/punctuation line (list markers, page numbers) is a
				# single LTR run: keep it in left-to-right order and close the
				# alignment gaps the typesetter left between its digits
				text = _reorder_ltr(cls)
				text = re.sub(r"(?<=\d)[ \t]+(?=\d)", "", text)
			else:
				text = _reorder_rtl(cls) if rtl else _reorder_ltr(cls)
			text = re.sub(r"[ \t]+", " ", text).strip()
			if not text:
				continue
			body_spans = [s for s in line["spans"] if "".join(c["c"] for c in s["chars"]).strip()]
			size = max((s["size"] for s in body_spans), default=0.0)
			bold = any((s["flags"] & 2**4) or re.search(r"bold|-bd\b|black", s["font"], re.I) for s in body_spans)
			x0, y0, x1, y1 = line["bbox"]
			rows.append(
				dict(
					text=text,
					size=round(size, 1),
					bold=bold,
					x0=round(x0, 1),
					x1=round(x1, 1),
					y0=round(y0, 1),
					width=round(width, 1),
				)
			)
	rows.sort(key=lambda r: (round(r["y0"], 1), -r["x1"] if rtl else r["x0"]))
	return rows


def extract_lines(path: str, rtl: bool) -> list[list[dict]]:
	doc = pymupdf.open(path)
	return [page_lines(page, rtl) for page in doc]


def extract(path: str, rtl: bool) -> list[str]:
	return ["\n".join(r["text"] for r in rows) for rows in extract_lines(path, rtl)]


def normalise(text: str) -> str:
	text = unicodedata.normalize("NFC", text)
	text = text.replace(" ", " ").replace("‏", "").replace("‎", "")
	text = re.sub(r"[ \t]+", " ", text)
	return text.strip()


if __name__ == "__main__":
	src, rtl_flag, dest = sys.argv[1], sys.argv[2] == "rtl", sys.argv[3]
	pages = extract(src, rtl_flag)
	with open(dest, "w", encoding="utf-8") as fh:
		for i, p in enumerate(pages, 1):
			fh.write(f"\n<<<PAGE {i}>>>\n{normalise(p)}\n")
	print(f"{dest}: {len(pages)} pages, {sum(len(p) for p in pages)} chars")
