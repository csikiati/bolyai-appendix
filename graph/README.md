# The dependency graph

| File | Contents |
|---|---|
| `appendix_data.py` | the 43 sections (page, figure, class, short title), their citations, and the concepts (Latin / Hungarian / English) |
| `appendix_axioms.py` | Layer 2: the axiom groups each section's own proof uses, with the Latin evidence; branch-aware citations; unstated cases; notes from the 1977 commentary |
| `appendix_lean.py` | the Lean theorems that prove each section, with what is left open |
| `appendix_text.py` | references without a § number ("per praec." etc.) and how each resolves; loads `../text/latin.md` |
| `build.py` | builds `bolyai.db` (SQLite) and `graph_data.json`, and prints the checks |
| `viewer_template.html` | the viewer page; `render_viewer.py` fills in the data and writes `../docs/index.html` |

## Edge kinds

| kind | meaning |
|---|---|
| `explicit` | a printed "§ n" citation |
| `errata_corrected` | a citation as corrected by Bolyai's Errata |
| `errata_added` | a dependency introduced by an Errata note (kept out of the ancestry: alternative proof) |
| `uncertain` | a printed citation whose target is doubtful |
| `defines`, `uses_concept` | section ↔ concept |
| `external` | a reference outside the Appendix (§39 → Euclid) |

## Tables in `bolyai.db`

`section` (with `latin_text`), `concept`, `edge`, `axiom_group`, `assumes` (own assumptions
with evidence), `footprint` (own + inherited, with the sections it comes from),
`uncited_ref`, `errata`.

Example — which sections inherit continuity (V.2) only through their citations:

```sql
SELECT section, inherited_from FROM footprint
WHERE axiom_group = 'V.2' AND own = 0;
```
