# Adjudication log

Adjudicated 9 Dec 2026 by a fresh reader: an agent that had not written the key, run either arm, or
seen either arm's reasoning. It read `law/text.json` only. Its full rulings, with Arabic quotes, are
in `adjudication.json` (sha256 `d00e87fe760cd6fb393faba13038b7dcc2acc2730b992bd734cc3aac3b865699`).

**No key corrections.** `key.jsonl` stands as registered; there is no `key.v2.jsonl`. No item was
voided.

## "Depends" equivalence rulings

Neither arm disagreed with the key on any definite item, so the only rulings needed were on the
"depends" facts. The candidates (the key's and each arm's) went to the adjudicator unlabelled and in
random order.

| Item | Decisive fact | Ruling |
|---|---|---|
| q10 | whether the micro company is national (Reg 108 bis ¶1) | all 3 candidates equivalent, all cases right |
| q11 | whether Qatar Development Bank gave a pledge (Law 14) | both candidates equivalent, cases right |
| q12 | the envelope system (Reg 27 ¶2, ¶4) | both candidates equivalent, cases right; the key's wording is the more complete |
| q21 | whether the case is urgent or an emergency (Reg 81 ¶2) | all 3 equivalent, cases right |
| q25 | whether the delayed part is separable (Reg 80 ¶1) | all 3 equivalent, cases right; the key's wording keeps both conditions and the authority's estimate |
| q38 | whether the authority caused the urgency (Reg 66 ¶3) | both equivalent, cases right |

These rulings are in `rulings.json`, which `score.py --rulings` reads.

## Sensitivity re-read of the lower-confidence key items

Beyond the protocol, the adjudicator also answered the seven key items marked medium or low
confidence on its own. It agreed with the key on all seven:

| Item | Key | Adjudicator | Alternative reading it judged defensible |
|---|---|---|---|
| q09 | both bonds | both bonds (high) | barely: none, reading «تقل عن مليون» as inclusive |
| q17 | no | no (high) | "yes", reading «تجاوز» as "reaches" |
| q26 | 35,000 | 35,000 (high) | 30,000 whole days only |
| q30 | no | no (medium-high) | yes, from Law 11 and Reg 25's reference to the announced period |
| q35 | 2027-03-14 | 2027-03-14 (high) | 2027-03-15 |
| q42 | 10 days | 10 days (high) | 10 working days |
| q43 | yes | yes (high) | none |

q30 stays low confidence in the key; the scorer reports it on its own line.
