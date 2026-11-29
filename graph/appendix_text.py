"""
Layer 1b — the full Latin text (latin.md) and the references Bolyai makes WITHOUT a § number.

Every "per praec." / "pari ratione" / "eodem modo" / "per I." in the text was checked in context.
Result: all of them point inside the same section (to an earlier case or step of the same proof),
except one, which points outside the Appendix altogether (Euclid).

kind: internal  — refers to an earlier step/case of the same section (no new graph edge)
      external  — refers to a source outside the Appendix
      analogy   — "the same way as" a numbered section (already an explicit edge)
"""
import re, os

UNCITED = [
 (6,  "per praec.",           "internal", "the first half of §6 (if bn|||em then gn|||em), applied to fm|||bn"),
 (7,  "Eadem ratione",        "internal", "the same turning argument repeated for bcp"),
 (7,  "pari ratione",         "internal", "the same argument for br and bam"),
 (9,  "per hyp.",             "internal", "the hypothesis of §9 (angle < R)"),
 (10, "Pari modo",            "internal", "symmetric case gt|||cp"),
 (10, "per praec.",           "internal", "the first case of §10 (planes making an angle) used for the planar case"),
 (12, "eodem modo",           "internal", "the argument for L repeated for F"),
 (13, "per I.",               "internal", "case I of §13 used inside case II"),
 (24, "per praec.",           "internal", "the case y = nx, proved just before"),
 (25, "pari ratione",         "internal", "ced = cab by the same argument as cde = R"),
 (31, "per III.",             "internal", "equation III of §31"),
 (32, "uti in II.",           "internal", "the method of §32.II"),
 (32, "per praec",            "internal", "the methods of §32.II–III, for conic sections"),
 (32, "uti in III.",          "internal", "the method of §32.III, for the circle"),
 (32, "pari modo / simili modo", "internal", "volumes and surfaces by the same integration method"),
 (39, "uti apud Euclidem",    "external", "Euclid, Elements I.35–38 (equal parallelograms / triangles on the same base). "
                                          "Euclid's own proofs use parallelogram properties that depend on the parallel postulate; "
                                          "Bolyai means the same *method* applied to his quadrilaterals between equidistant lines."),
 (40, "modo simili … ut §4",  "analogy",  "already an explicit edge §40 → §4"),
 (41, "per praec.",           "internal", "the first half of §41 (equal triangles have equal angle sums)"),
 (42, "Eodem modo",           "internal", "the plane argument of §42 repeated on the sphere"),
 (43, "eodem modo",           "internal", "the F-circle squared the same way as the plane circle"),
]

def load_latin(path):
    s = open(path, encoding="utf-8").read()
    body, _, errata = s.partition("ERRATA.")
    parts = re.split(r"\n§(\d+)\. ", body)
    secs = {int(parts[i]): parts[i + 1].strip() for i in range(1, len(parts), 2)}
    # drop trailing page marker of the next page / blank lines at the end of each section
    secs = {n: re.sub(r"\n+\[p\.\d+[^\]]*\]\s*$", "", t).strip() for n, t in secs.items()}
    errata_lines = [l.strip() for l in errata.strip().splitlines() if l.strip()]
    return secs, errata_lines
