"""Build bolyai.db (SQLite) and graph_data.json from appendix_data.py, and print checks."""
import json, sqlite3, os, sys
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from appendix_data import SECTIONS, CONCEPTS, USES

OUT = sys.argv[1] if len(sys.argv) > 1 else "."
db_path = os.path.join(OUT, "bolyai.db")
if os.path.exists(db_path):
    os.remove(db_path)
con = sqlite3.connect(db_path)
con.executescript("""
CREATE TABLE section (id TEXT PRIMARY KEY, num INTEGER, figure TEXT, page INTEGER,
                      printed_class TEXT, errata_class TEXT, effective_class TEXT, title TEXT);
CREATE TABLE concept (id TEXT PRIMARY KEY, symbol TEXT, latin TEXT, hu TEXT, en TEXT, defined_in TEXT);
CREATE TABLE edge (src TEXT, dst TEXT, kind TEXT, note TEXT);
CREATE TABLE axiom (id TEXT PRIMARY KEY, name TEXT, statement TEXT);
""")
sid = lambda n: f"S{n:03d}"
for num, fig, page, pc, ec, title, refs in SECTIONS:
    con.execute("INSERT INTO section VALUES (?,?,?,?,?,?,?,?)",
                (sid(num), num, fig, page, pc, ec, ec or pc, title))
    for tgt, kind, note in refs:
        con.execute("INSERT INTO edge VALUES (?,?,?,?)", (sid(num), sid(tgt), kind, note))
for cid, sym, la, hu, en, d in CONCEPTS:
    con.execute("INSERT INTO concept VALUES (?,?,?,?,?,?)", (cid, sym, la, hu, en, "SIGNA" if d == 0 else sid(d)))
    con.execute("INSERT INTO edge VALUES (?,?,?,?)", ("SIGNA" if d == 0 else sid(d), cid, "defines", ""))
for s, cs in USES.items():
    for c in cs:
        con.execute("INSERT INTO edge VALUES (?,?,?,?)", (sid(s), c, "uses_concept", ""))
con.executemany("INSERT INTO axiom VALUES (?,?,?)", [
    ("AX11", "Axiom XI (Euclid's parallel postulate)", "assumed in Σ"),
    ("NOT_AX11", "negation of Axiom XI", "assumed in S"),
])
con.commit()

# ---- analysis: ancestry over proof edges -------------------------------------------------
cls = {num: (ec or pc) for num, _, _, pc, ec, _, _ in SECTIONS}
printed = {num: pc for num, _, _, pc, _, _, _ in SECTIONS}
titles = {num: t for num, *_, t, _ in SECTIONS}
proof_kinds = {"explicit", "errata_corrected", "uncertain"}   # errata_added = alternative proof, kept apart
deps = defaultdict(set)
for num, *_, refs in SECTIONS:
    for tgt, kind, _ in refs:
        if kind in proof_kinds:
            deps[num].add(tgt)

def ancestors(n, seen=None):
    seen = set() if seen is None else seen
    for d in deps[n]:
        if d not in seen:
            seen.add(d); ancestors(d, seen)
    return seen

report = []
conflicts = []
for num in sorted(cls):
    anc = ancestors(num)
    s_anc = sorted(a for a in anc if cls[a] == "S")
    if cls[num] == "absolute" and s_anc:
        conflicts.append((num, s_anc))

# forward references and cycles (including errata_added)
forward = [(num, tgt, kind) for num, *_, refs in SECTIONS for tgt, kind, _ in refs if tgt > num]
all_deps = defaultdict(set)
for num, *_, refs in SECTIONS:
    for tgt, kind, _ in refs:
        all_deps[num].add(tgt)
cycles = [(a, b) for a in all_deps for b in all_deps[a] if a in all_deps.get(b, ()) and a < b]

stats = {
    "sections": len(SECTIONS),
    "proof_edges": sum(len(v) for v in deps.values()),
    "by_class": {c: sum(1 for v in cls.values() if v == c) for c in sorted(set(cls.values()))},
    "most_cited": sorted(((sum(1 for n in deps if t in deps[n]), t) for t in cls), reverse=True)[:6],
    "no_citations": [n for n in sorted(cls) if not deps[n]],
}

graph = {
    "sections": [{"num": num, "fig": fig, "page": page, "printed": pc, "errata": ec,
                  "cls": ec or pc, "title": t,
                  "ancestors": sorted(ancestors(num)),
                  "refs": [{"to": tg, "kind": k, "note": nt} for tg, k, nt in refs]}
                 for num, fig, page, pc, ec, t, refs in SECTIONS],
    "concepts": [{"id": c, "sym": s, "la": la, "hu": hu, "en": en, "def": d} for c, s, la, hu, en, d in CONCEPTS],
    "uses": {str(k): v for k, v in USES.items()},
    "conflicts": [{"num": n, "s_ancestors": a} for n, a in conflicts],
    "forward": [{"from": a, "to": b, "kind": k} for a, b, k in forward],
    "cycles": cycles,
    "stats": stats,
}
with open(os.path.join(OUT, "graph_data.json"), "w", encoding="utf-8") as f:
    json.dump(graph, f, ensure_ascii=False, indent=1)

print(json.dumps(stats, ensure_ascii=False))
print("forward refs:", forward)
print("cycles:", cycles)
print("absolute sections with S-labelled ancestors:")
for n, a in conflicts:
    print(f"  §{n} ({titles[n][:50]}) <- S: {a}")

# ======================= Layer 2: axiom footprints =====================================
from appendix_axioms import AXIOM_GROUPS, OWN, STATEMENT_DIM, EDGE_PART, GAPS, BRANCH_EDGE_SCOPE, GAP_SEVERITY, COMMENTARY
con = sqlite3.connect(db_path)
con.executescript("""
DROP TABLE IF EXISTS axiom;
CREATE TABLE axiom_group (id TEXT PRIMARY KEY, short TEXT, name TEXT, note TEXT);
CREATE TABLE assumes (section TEXT, axiom_group TEXT, how TEXT, evidence TEXT);
CREATE TABLE footprint (section TEXT, axiom_group TEXT, own INTEGER, inherited_from TEXT);
""")
con.executemany("INSERT INTO axiom_group VALUES (?,?,?,?)", AXIOM_GROUPS)
for n, items in OWN.items():
    for g, how, ev in items:
        con.execute("INSERT INTO assumes VALUES (?,?,?,?)", (sid(n), g, how, ev))
groups = [g[0] for g in AXIOM_GROUPS]
own = {n: {g for g, _, _ in OWN.get(n, [])} for n in cls}
# Hypothesis propagation with branch selection: citing a branch section brings only the
# hypothesis of the branch used (default: its absolute part = what it inherits).
HYP = {"IV", "¬IV"}
_h = {}
def H(n, part=None):
    key = (n, part)
    if key in _h: return _h[key]
    inh = set()
    for d in deps[n]:
        sc = BRANCH_EDGE_SCOPE.get((n, d))
        if sc and sc != part:
            continue
        inh |= H(d, EDGE_PART.get((n, d)))
    ownh = {g for g in own[n] if g in HYP}
    if cls[n] == "branch":
        res = inh | ({"IV"} if part == "Σ" else {"¬IV"} if part == "S" else set())
        if part is None and n not in [k[1] for k in EDGE_PART]:  # self-view of a branch: both
            pass
    else:
        res = inh | ownh
        # an absolute result proved for both cases is established absolutely: it exports no hypothesis
        if cls[n] in ("absolute", "definition") and not ownh and HYP <= res:
            res = set()
    _h[key] = res
    return res
def H_self(n):
    if cls[n] == "branch":
        return H(n, None) | {g for g in own[n] if g in HYP}
    inh = set()
    for d in deps[n]:
        inh |= H(d, EDGE_PART.get((n, d)))
    return inh | {g for g in own[n] if g in HYP}
def hyp_status_n(n):
    h = H_self(n); a, b = "IV" in h, "¬IV" in h
    return "both cases" if a and b else "Σ only" if a else "S only" if b else "no hypothesis"

foot = {}
for n in sorted(cls):
    anc = ancestors(n)
    f = {}
    for g in groups:
        srcs = sorted(a for a in anc if g in own[a])
        if g in own[n] or srcs:
            f[g] = {"own": g in own[n], "from": srcs}
            con.execute("INSERT INTO footprint VALUES (?,?,?,?)",
                        (sid(n), g, int(g in own[n]), ",".join(map(str, srcs))))
    for g in HYP:
        if g in f and not f[g]["own"] and g not in H_self(n):
            del f[g]
    foot[n] = f
con.commit(); con.close()

layer2 = {"groups": [{"id": g, "short": s, "name": nm, "note": nt} for g, s, nm, nt in AXIOM_GROUPS],
          "own": {str(n): [{"g": g, "how": h, "ev": e} for g, h, e in OWN.get(n, [])] for n in cls},
          "foot": {str(n): f for n, f in foot.items()},
          "dim": {str(k): v for k, v in STATEMENT_DIM.items()}}

cont_free = [n for n in sorted(cls) if not ({"V.1", "V.2", "AN"} & set(foot[n]))]
plane_via_space = [n for n in sorted(cls) if STATEMENT_DIM.get(n) == "P" and "I.s" in foot[n]]
mismatch = []
for n in sorted(cls):
    st = hyp_status_n(n)
    if cls[n] == "absolute" and st in ("S only", "Σ only"):
        mismatch.append((n, st))
first_use = {g: min((n for n in cls if g in own[n]), default=None) for g in groups}
layer2["findings"] = {"continuity_free": cont_free, "plane_via_space": plane_via_space,
                      "hyp_mismatch": mismatch, "first_use": first_use,
                      "status": {str(n): hyp_status_n(n) for n in cls}, "gaps": {str(k): v for k, v in GAPS.items()},
                      "gap_severity": {str(k): v for k, v in GAP_SEVERITY.items()},
                      "commentary": {str(k): v for k, v in COMMENTARY.items()}}
graph["layer2"] = layer2
with open(os.path.join(OUT, "graph_data.json"), "w", encoding="utf-8") as f:
    json.dump(graph, f, ensure_ascii=False, indent=1)

print("\n--- Layer 2 ---")
print("first own use:", first_use)
print("continuity/analysis-free (incl. ancestors):", cont_free)
print("plane statements whose proof chain uses space axioms:", plane_via_space)
print("absolute sections with one-sided hypothesis:", mismatch)
for n in sorted(cls):
    print(f"§{n:2d} {cls[n]:10s} {hyp_status_n(n):13s}")

# ======================= Layer 1b: Latin text and uncited references ===================
from appendix_lean import LEAN
from appendix_text import UNCITED, load_latin
_here = os.path.dirname(os.path.abspath(__file__))
_latin_path = os.path.join(_here, "..", "text", "latin.md")
if not os.path.exists(_latin_path):
    _latin_path = os.path.join(_here, "latin.md")
latin, errata_lines = load_latin(_latin_path)
con = sqlite3.connect(db_path)
con.executescript("""
ALTER TABLE section ADD COLUMN latin_text TEXT;
CREATE TABLE uncited_ref (section TEXT, phrase TEXT, kind TEXT, resolves_to TEXT);
CREATE TABLE errata (line_no INTEGER, text TEXT);
""")
for n, t in latin.items():
    con.execute("UPDATE section SET latin_text=? WHERE num=?", (t, n))
con.executemany("INSERT INTO uncited_ref VALUES (?,?,?,?)", [(sid(n), p, k, r) for n, p, k, r in UNCITED])
con.executemany("INSERT INTO errata VALUES (?,?)", list(enumerate(errata_lines, 1)))
for n, p, k, r in UNCITED:
    if k == "external":
        con.execute("INSERT INTO edge VALUES (?,?,?,?)", (sid(n), "EUCLID", "external", p + " — " + r))
con.commit(); con.close()
graph["latin"] = {str(n): t for n, t in latin.items()}
graph["errata"] = errata_lines
graph["lean"] = {str(n): {"state": s, "files": [[f, t.split()] for f, t in fs], "note": k}
                 for n, (s, fs, k) in LEAN.items()}
graph["uncited"] = [{"num": n, "phrase": p, "kind": k, "note": r} for n, p, k, r in UNCITED]
with open(os.path.join(OUT, "graph_data.json"), "w", encoding="utf-8") as f:
    json.dump(graph, f, ensure_ascii=False, indent=1)
print("\n--- Layer 1b ---")
print("sections with text:", len(latin), "| words:", sum(len(t.split()) for t in latin.values()),
      "| errata lines:", len(errata_lines))
from collections import Counter
print("uncited references:", Counter(k for *_, k, _ in [(a, b, c, d) for a, b, c, d in UNCITED]))
