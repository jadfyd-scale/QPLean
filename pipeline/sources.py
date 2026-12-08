"""The four source PDFs and their layout: file names, running headers and footers, article
and heading patterns.

Copied from 08_Rulepack/tools/segment.py (9 Dec 2026) so that this project imports nothing
from the rule pack. The PDFs are read where they were received, in 07_Archive.
"""

from __future__ import annotations

import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)                       # 20_QPLean
SRC = os.path.join(os.path.dirname(ROOT), "07_Archive", "القانون واللائحة")

DOCS = {
	"law_ar": dict(
		file="قانون_تنظيم_المناقصات_والمزايدات_24_2015.pdf",
		rtl=True,
		lang="ar",
		prefix="law",
		issuance_pages=(3, 4),
		body_from=5,
	),
	"law_en": dict(
		file="242015.pdf",
		rtl=False,
		lang="en",
		prefix="law",
		issuance_pages=(2, 4),
		body_from=5,
	),
	"reg_ar": dict(
		file="اللائحة_التنفيذية_لقانون_تنظيم_المناقصات_والمزايدات_16_2019.pdf",
		rtl=True,
		lang="ar",
		prefix="reg",
		issuance_pages=(7, 7),
		body_from=8,
	),
	"reg_en": dict(
		file="قرار مجلس الوزراء رقم (16) لسنة 20_c65b49.pdf",
		rtl=False,
		lang="en",
		prefix="reg",
		issuance_pages=(1, 2),
		body_from=3,
	),
}

DROP = [
	re.compile(r"^_+$"),
	re.compile(r"^\*+$"),
	re.compile(r"^\d{1,3}$"),
	re.compile(r"^\d{1,3} Law No\. \(24\) of 2015 on the Promulgation"),
	re.compile(r"^\d{1,3} The Executive Regulation of the Law Regulating Tenders"),
	re.compile(r"^قانون رقم \(24\) لسنة 2015 بإصدار قانون تنظيم المناقصات والمزايدات$"),
	re.compile(r"^اللائحة التنفيذية لقانون تنظيم المناقصات والمزايدات الصادر بالقانون رقم"),
	re.compile(r"^اللائحة التنفيذية لقانون تنظيم المناقصات$"),
	re.compile(r"^والمزايدات الصادر بالقانون رقم \(24\) لسنة( 2015)?$"),
	re.compile(r"^2019 ?/ ?16"),
	re.compile(r"^عدد المواد:"),
	re.compile(r"^The Regulation of Tenders and Auctions Law$"),
	re.compile(r"^Executive Regulation of the Law Regulating Tenders and Auctions$"),
	re.compile(r"^Promulgated by Law No\. \(24\) of 2015$"),
	# signature / ratification blocks that trail the issuance articles
	re.compile(r"^(Abdullah Bin Nasser|Tamim Bin Hamad)"),
	re.compile(r"^(Prime Minister|Emir of the State of Qatar|Amir of The State of Qatar)$"),
	re.compile(r"^We ratify this Decision"),
	re.compile(r"^Issued at the (Emiri|Amiri) Diwan"),
	re.compile(r"^Corresponding to\s*:"),
	re.compile(r"^(عبدالله بن ناصر|تميم بن حمد)"),
	re.compile(r"^(رئيس مجلس الوزراء|أمير دولة قطر)$"),
	re.compile(r"^(نصدق على هذا القرار|صدر (بتاريخ|في الديوان)|الموافق\s*:)"),
]

FOOTNOTE_EN = re.compile(
	r"^(\d{1,2})\s*[-–]?\s+((?:Amended|Added|Repealed|Abolished|Substituted|Replaced|Deleted)\b.*)$"
)

EN_ART = re.compile(r"^Article\s*\(\s*(\d+)\s*(?:/\s*(Bis)\s*(\d*)\s*)?\)\s*\d*\s*$", re.I)
AR_ART = re.compile(r"^المادة\s+(\d+)\s*(?:[-–]\s*)?(مكررا|مكرر)?\s*(\d*)\s*(?:[-–]\s*إصدار)?\s*(.*)$")
AR_HEAD = re.compile(r"^(الباب|الفصل)\s")
EN_HEAD = re.compile(
	r"^(Part|Chapter)\s+(One|Two|Three|Four|Five|Six|Seven|Eight|Nine|Ten|Eleven|Twelve)\s*\d*\s*$", re.I
)


def art_key(prefix: str, num: int, bis: str, bis_no: str) -> str:
	k = f"{prefix}-{num}"
	if bis:
		k += "bis" + (bis_no or "")
	return k


def is_caption(row: dict, lang: str) -> bool:
	"""Captions are set apart typographically: bold and one step larger in the
	Arabic originals, centred on the page in the English translations."""
	if lang == "ar":
		return row["bold"] and row["size"] >= 15
	w = row["width"]
	return row["x0"] >= 0.30 * w and row["x1"] <= 0.80 * w
