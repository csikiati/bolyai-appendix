# Bolyai's *Appendix* (1832) — text, dependency graph and Lean proofs

János Bolyai's *Appendix scientiam spatii absolute veram exhibens* (1832) is the
founding text of hyperbolic geometry: 26 pages, 43 numbered sections, in Latin.
This repository takes it apart and puts it back together in four ways:

| Folder | What it is |
|---|---|
| [`book/`](book/) | The Appendix as a book, in [Hungarian](book/appendix-hu.pdf) and [English](book/appendix-en.pdf): the Latin, a new translation, drawings, and the theorem that proves each section |
| [`text/`](text/) | A full transcription of the 1832 Latin, with the original Errata applied and the misprints marked |
| [`graph/`](graph/), [`docs/`](docs/) | A dependency graph of the 43 sections: every citation, every concept, and the axioms each proof relies on — viewable in the browser |
| [`Bolyai/`](Bolyai/) | Lean 4 + Mathlib proofs of the whole text from Tarski's axioms: every claim that we know of is proved, corrected or refuted ([`OPEN.md`](OPEN.md)) |
| [`HYPERBOLIC.md`](HYPERBOLIC.md) | Hyperbolic geometry for other work: the results as theorems on one object, a hyperbolic plane or space, without the sections of the Appendix |

**[Open the interactive graph →](https://csikiati.github.io/bolyai-appendix/)**

## How the proofs were made

The Lean proofs were written with Claude, an AI model made by Anthropic. The author of this repository chose what to prove
and which way to go, and checked every file by compiling it with Lean. No Lean expert has reviewed the code yet.

The books, the translations and the graph were also made with Claude.

## The graph

Each of the 43 sections is a node; each "§ n" citation is an edge (111 printed citations,
plus 4 introduced or corrected by Bolyai's own Errata and 1 marked uncertain). Every section is classified the
way Bolyai does it in §15:

* **absolute** — true whether or not Euclid's Axiom XI holds,
* **Σ** — Euclidean (Axiom XI true), **S** — hyperbolic (Axiom XI false),
* **branch** — sections that state separate Σ and S results.

On top of the citations, each section records which of **Hilbert's axiom groups** its own
proof uses (incidence in the plane / in space, order, congruence, Axiom XI or its negation,
Archimedes, continuity), plus the resources outside Hilbert's system that Bolyai relies on
(rigid motion, real analysis, Gauss's theory of constructible polygons), each with the Latin
phrase where it shows. The graph then computes what every section inherits through its
citations.

The 43 sections stand on a circle, and every citation is an arc perpendicular to it. In the disc
model of hyperbolic geometry such arcs are the straight lines, so the graph of the *Appendix* is
drawn with the straight lines of S. A switch puts the sections on a line instead, in reading order.

The viewer lets you click any section to see what it rests on, what rests on it, its
assumptions, its Latin text and the Lean theorems that prove it; colour the graph by any axiom group; and find
**routes** between two sections or notions — the shortest derivation, the deepest chain,
and routes that avoid a chosen axiom.

### What it shows

* **The full logical depth of the Appendix is 19 steps** — from §1 to §43 the longest chain
  runs through almost every major section in order.
* **§43 (squaring the circle in S) can also be reached through absolute steps only**,
  via the construction sections §34–37.
* **Continuity runs through almost everything**: §1 builds the limiting parallel by a
  continuity argument, and nearly every section cites §1.
* **18 plane theorems have proofs that pass through space** — Bolyai's characteristic route
  through the horosphere (F-surface).
* **§21 is a model construction before models existed**: Axiom XI is proved on the
  horosphere, the other Euclidean axioms on it are taken for granted. That F really is a
  Euclidean plane is now proved from the axioms (`bolyai_21_F` in `EuclidF.lean`).
* **One unstated case**: §25 (the absolute sine law) uses §18, an S-only result, for the
  Euclidean case too. In Σ the step is trivial — and this is now machine-checked (below), and §25 is proved from the
  axioms in both cases (`Sine.lean`).
* **Squaring the circle, machine-checked**: in S (i = 1) Bolyai's figure of eight triangles with
  angles R, ½R, ¼R has area π, and so has the disc of radius 2·log((1+√5)/2) — the golden ratio
  appears as the radius of the circle that can be squared.
* **No hidden links**: every "per praec.", "pari ratione", "eodem modo" in the text points
  inside its own section. The only reference outside the Appendix is §39's
  "uti apud Euclidem".

## The text

[`text/latin.md`](text/latin.md) is the 1832 text page by page. Bolyai's 26 Errata entries are listed at the end
and applied in the text; the printed reading stands beside them in square brackets. Misprints the Errata missed
are marked in the same way, for example:

* p. 9 — "○hh" for ○ha;
* p. 12 — "½v" for ½u in Z = 1 : sin ½u;
* p. 23 — "h" for k in §40.

One coefficient is left as printed, because it is more than a misprint of a letter: on p. 17 the volume of §32.III
has ½, and the correct value is ⅛ (machine-checked below).

The tildes follow the print: Bolyai writes the whole line, the ray, the plane and the half-plane differently, and so
does the transcription. Every page was compared with the facsimile for the book.

## The book

[`book/`](book/) has the Appendix in Hungarian and in English, section by section: the Latin, a translation made from
it for this edition, his figures redrawn and new ones true to scale, and a box that names the theorems that prove the
section and the axioms they use. Three places where the text itself must be corrected are marked in red (§32.III and
two sentences of §43). The PDFs are in the folder; `latexmk -xelatex appendix-en.tex` builds them.

A second volume, *The proofs in Lean* ([English](book/proofs-en.pdf), [Hungarian](book/proofs-hu.pdf)), describes the
proofs themselves: for each section the exact statement, the proof step by step with the names of the lemmas, where it
follows Bolyai and where it does not; before that, the way from Tarski's axioms to angles, lengths, arcs and areas.

## The Lean proofs

| File | Proves |
|---|---|
| [`Bolyai/Sec21Horosphere.lean`](Bolyai/Sec21Horosphere.lean) | §21 in the hyperboloid model of S: the F-surface (horosphere), with coordinates (p, q), is the Euclidean plane — chord = Euclidean distance, 2·sinh(d/2) = ρ, induced metric dp² + dq² |
| [`Bolyai/Sec29Parallel.lean`](Bolyai/Sec29Parallel.lean) | §29, the angle of parallelism, in the hyperboloid model: with a right angle at a, ab = y and bn ||| am, the angle u at b satisfies cot(u/2) = e^y — Bolyai's Y = cot ½u (i = 1) |
| [`Bolyai/Sec31RightTriangle.lean`](Bolyai/Sec31RightTriangle.lean) | §31, right triangles in S: I. sin α · sinh c = sinh a, II. cos α = cosh a · sin β, III. cosh c = cosh a · cosh b (hyperbolic Pythagoras), and cot α · cot β = cosh c (i = 1) |
| [`Bolyai/Sec43Area.lean`](Bolyai/Sec43Area.lean) | §43 and §32.IV: area element sinh t dt dθ; circle area π(e^x − 2 + e^(−x)); a right triangle's area equals its defect π − (angle sum); squaring the circle — eight triangles with angles R, ½R, ¼R and the disc of radius 2·log((1+√5)/2) both have area π (i = 1) |
| [`Bolyai/Sec25Sigma.lean`](Bolyai/Sec25Sigma.lean) | The Euclidean case of §25 that Bolyai leaves unstated: the F-surface through c meets the parallels at a and b themselves, and §25 reduces to the ordinary sine law |
| [`Bolyai/Sec30Limit.lean`](Bolyai/Sec30Limit.lean) | The limit of §30, 2y·I^(y/i)/(I^(2y/i) − 1) → i/log I, and Bolyai's conclusion I = e |
| [`Bolyai/Sec32Solid.lean`](Bolyai/Sec32Solid.lean) | The solid of §32.III is ⅛pi[e^(2q/i) − e^(−2q/i)] + ½pq; the printed ½ is wrong |

§21, §29, §31 and §43 are checked in the hyperboloid model of S (hyperbolic space as the sheet ⟨v, v⟩ = −1
of Minkowski space): they show the results are true in S, not Bolyai's synthetic derivation.

Every push re-checks all proofs on GitHub (see the *Actions* tab).

To check them locally (Lean 4 via [elan](https://github.com/leanprover/elan)):

```
lake exe cache get   # downloads prebuilt Mathlib
lake build
```

### Absolute geometry: the independence of Axiom XI

[`Bolyai/Absolute.lean`](Bolyai/Absolute.lean) states Tarski's axioms for plane geometry as a
Lean structure, each axiom separately, so that a theorem's hypotheses are its exact axiom
footprint. *Absolute* geometry (Bolyai's §15) is every axiom except Euclid's; Bolyai's Σ adds
Euclid's axiom, his S its negation. Two models are built against the same axioms:

* the Euclidean plane ℝ² — every absolute axiom and Euclid's axiom (`euclid_isSigma`);
* the hyperboloid model — every absolute axiom, and Euclid's axiom **fails**
  (`hyper_isS`): an explicit right angle with rational points, and a point inside it through
  which no segment meets both arms.

Continuity in the hyperboloid is transferred from ℝ² through the Klein projection, which maps
hyperbolic betweenness exactly onto segment betweenness in the unit disk.

Together: `axiomXI_not_provable` and `axiomXI_not_refutable` — Axiom XI can be neither proved
nor refuted from the absolute axioms. This is what Bolyai, in the last sentence of the Appendix,
"reserved for a more suitable occasion": *impossibilitatem decidendi, num Σ aut aliquod S sit*.
Machine-checked, no `sorry`.

**The reformulation route**: the same file re-derives the geometry from
the axioms alone, following Schwabhäuser–Szmielew–Tarski — chapters 2–11 (congruence,
betweenness, segment addition and uniqueness, the inner five-segment theorem, transfer of points,
collinearity, and Gupta's theorem 5.1 — the linear order of points on a line, once an axiom,
here derived from A1–A7; rays and lines, two lines meeting in at most one point; midpoints, point reflection as an
isometry, segment comparison, the Krippenlemma, right angles, dropping and raising perpendiculars, the existence of the midpoint of every
segment, the two sides of a line, reflection in a line as an isometry, and — with the upper-dimension axiom A9 — plane separation; equal angles, and the equality of all right angles — Euclid's fourth postulate, proved; and copying an angle onto a given ray on a given side), and now Bolyai's §1: his definition of the parallel ray, stated in Tarski's language,
with its first property proved, the existence (from Dedekind continuity) and uniqueness of the parallel, §2 (both cases), §3, §4, §5 (corresponding points: f on am with bfm = fbn), §6, §7 (two parallels to am are parallel, in the plane and in space), §8 (the perpendicular bisector between corresponding points is parallel too) and, in space (two explicitly named dimension-3 axioms, `Normal3` and `Upper3`, replacing the plane's A9, and checked in Euclidean space ℝ³), §9, §10 (corresponding points correspond to each other), §11 (Bolyai's surface F, the horosphere: exactly one point on each parallel) §12 (F is the same from any of its axes), §16 (in Σ the line L is straight, in S no three of its points are collinear), §13 and §14 (one pair of parallels with angle sum 2R, or < 2R, makes every pair so, in the plane and in space — Bolyai's repeated doubling replaced by Dedekind continuity), and in space §17 (in S a plane perpendicular to the axis cuts F in a circle), §18 (an oblique plane through three points of F meets F exactly in a circle), §19 (the perpendicular to an axis meets F nowhere else) and §20 (two points of F determine one L-line; the angle of two L-lines is the dihedral angle) — §19's second half (every other ray bq inside tbn meets L) is proved in S (`bolyai_19_S`): a perpendicular to bq that misses bn gives the point by the limiting perpendicular and a reflection (`perp_miss_corr`), and in S such a perpendicular exists by Legendre's defect argument (`perp_misses_S`: defects double, S gives a positive one, Archimedes for angles), on an angle-addition library built for it — so §17–§20 are complete, with §17's self-motions of F (`bolyai_17_turn`, `bolyai_17_slide`: a half-turn of space takes a to b and F onto F), §21 is proved here for interior angles that are not obtuse (`bolyai_21_right`, `bolyai_21_acute`, from §9 restated for any two parallels, `bolyai_9_gen`) and completely in `EuclidF.lean` (`bolyai_21_F`), §22 (`bolyai_22`: the path of c along L is L of cm) §23's equal steps (`bolyai_23`) and its fixed ratio of corresponding arcs (`bolyai_23_ratio`, in Measure.lean), all of §24 (`bolyai_24`: Y = X^(y/x); `bigX_sigma`, `bigX_S`: X = 1 in Σ, X > 1 in S), and the synthetic parts of §25 (`bolyai_25`: the figure of perpendicular planes and the right L-angle) and §39 (`bolyai_39`); §25's sine relation and §26's spherical sine law in S (`bolyai_25_circ`, `bolyai_26`, in Measure.lean); §27 (`bolyai_27`, and in Bolyai's sine form `bolyai_27_sin`, with the summit and chord bounds as hypotheses); §28 (`bolyai_28`: X = sin u : sin v) and §29 (`bolyai_29`: Y = cot ½u, by Bolyai's Fig. 14), both without those bounds; §30 (`bolyai_30`: the natural unit i, X = e^(x/i), r = i·tan z) and §31 (`bolyai_31`: the trigonometry of right triangles), with those bounds. In S these hypotheses are proved in `Free.lean`, and §32–§43 are in the files described below. Bolyai's sliding angle in §4 (`AngleCont`) is itself derived from Dedekind's axiom, through Saccheri–Legendre and Aristotle's axiom (`angle_cont`), and §5 is proved twice, by Bolyai's sliding angle and from the incenter of the asymptotic triangle; and no assumption remains: the step of §10 that Bolyai refers to §9 without stating §9's condition — that the two planes bisecting ab and ac meet even when the planes through am and b and through am and c are perpendicular (on F a right angle at a), where §9 cannot reach and Euclid's axiom on F (Bolyai's §21) would be circular — is proved by arguing from other points of F (`bisectMeetRight_holds`). §6 (corresponding points are symmetric: fm ∥ bn as well) needs no continuity at all. The Archimedean property is proved from Dedekind's axiom, and with it Saccheri–Legendre in Saccheri's form (the summit angles of a Saccheri quadrilateral are never obtuse), Aristotle's axiom (a ray at a positive angle to a line rises above every height), and the continuity of Bolyai's sliding angle. A proof that compiles without
warnings has an exact footprint: Lean flags any axiom hypothesis a proof does not use. Each theorem's hypotheses are its exact axiom footprint.

### Measure: real lengths

[`Bolyai/Measure.lean`](Bolyai/Measure.lean) gives segments real lengths, which Bolyai's
quantitative sections (§23–§43) need: from A1–A8 and Dedekind's axiom alone, a unit oe is halved
again and again, its dyadic multiples are laid off along a ray, and the length of ab is the
supremum of the dyadic numbers that fit within ab. The length is 1 on oe, equal exactly on
congruent segments, 0 exactly on null segments, additive along a line (len ac = len ab + len bc),
order-preserving, and takes every value x ≥ 0 (`len_surj`, by Dedekind's cut). Angles are
measured the same way, with the right angle as unit: a protractor of bisectors halves it again and
again, and the measure of an angle is the supremum of the dyadic numbers whose protractor angle fits
inside it. It is 1 on the right angle, equal exactly on equal angles, additive, order-preserving,
positive on proper angles, and takes every value between 0 and 2 (A1–A9 and Dedekind's axiom).

For arcs of L the file builds the dyadic structure of an L-line — arcs halved by the axis through
the chord's midpoint and laid off by reflecting in the axes — and proves §23 for dyadic arcs:
carrying L along the axes to a concentric L′ (§22) takes each level of the graduation to equal
steps on L′ and halvings to halvings (`bolyai_23_dyadic`). It then orders the points of L by
their chords from a (`order_cases`, `grad_le_iff`), gives arcs a real measure in the unit arc
(`alen`; positivity of arcs uses the explicit hypothesis `ArcCont`, the arc analogue of
`AngleCont`), and proves §23's ratio: carrying keeps the order of chords both ways
(`carry_le_iff`), so each arc of L′, measured in the carried unit arc, equals the corresponding
arc of L (`bolyai_23_ratio`) — one fixed ratio, with no continuity hypothesis. For §24 it shows
that carrying composes (`carry_comp`), lays a unit congruent to ae on L′ (`unit_copy`), defines
Bolyai's X = ab : cd as a real number (`bigX`), and proves that carrying never lengthens a chord
(`par_chord`: angle sum of parallels ≤ 2R and the hinge theorem). Hence X = 1 in Σ (`bigX_sigma`,
no continuity hypothesis) and X > 1 in S (`bigX_S`, with `ArcCont`). Finally it makes arc measure
additive along L (`alen_add`), proves equal division of an arc unique (`chain_unique`), builds the
translation along am (`translation_exists`) to show that X depends only on the distance
(`ratio_shift_invariant`), proves X multiplicative (`ratio_mul`), and concludes Bolyai's
**Y = X^(y/x)** (`bolyai_24`), the incommensurable case included — so §24 is complete.

For §25 in S the file reads Bolyai's surface F as a Euclidean plane without assuming it: it
builds the motions it needs from reflections (half-turns, the translation along am, rotations
about am, a point reflection and the reflection in a plane: `axial_translation`,
`axis_rotation`, `ray_rotation`, `frame_transport`, `plane_reflect`), shows that arc measure
moves with them (`alen_transport`, `ratio_transport`), and proves that two right L-triangles on
F with a common angle have proportional legs (`similar_legs`, from §24's scaling of concentric
L-lines; Euclid's parallel postulate on F is not used). So the sine of an angle — leg :
hypotenuse of a right L-triangle with that angle — is well defined (`sin_welldef`), and
**§25** follows (`bolyai_25_ratio`): in the figure of `bolyai_25` the circles ○ac and ○bc lie on
the F of cp as L-circles with L-radii ec and dc (§21), and dc : ec equals leg : hypotenuse of every
right L-triangle with angle cab, so ○ac : ○bc = 1 : sin cab. ○ is read through the L-radius
(Bolyai's step, §21); the circumference itself, as the limit of the inscribed polygons, is in `Sine.lean` and `Round.lean`. Hypotheses: S, and `ArcCont` for
every L-frame (one global hypothesis). The Σ case is in `Sec25Sigma.lean`. Bolyai's tacit step that ○ depends only on the radius is
proved (`circ_rot`: two circles about a through c with different axes have congruent L-radii,
by a rotation about ac that keeps parallels), so §25 holds for any right triangle and any circles
(`bolyai_25_circ`), and arcs in different frames compare by one factor (`chordAlen_scale`).
**§26** follows as Bolyai has it (`bolyai_26`): in the right spherical triangle, §25 in the
triangles ceo, cdo, ced gives sin bc = sin ac · sin a — spherical trigonometry without Axiom XI.
The feet e, d of Fig. 11 are taken as given here; `Sphere.lean` proves §26 for every spherical triangle, without them.

**Rectification and §27.** Curves are measured by inscribed chains, in [0, ∞] until shown
finite. The chords of the curve equidistant from ab are Saccheri summits; in space the summit is
fixed by base and legs (`sacc_summit_cong`) and subadditive in the base (`summitLen_add`). The
path over a base is the supremum of the dyadic chains (`equiPath`), a circle's ○ the supremum of
inscribed regular 4·2ⁿ-gons built by halving a right angle (`circ`). Bolyai's revolution is
proved: turning bacd about ac, b₁b₂d₂d₁ is a Saccheri quadrilateral and the angle at e is the
angle at a (`revol_pair`, `circ_revol`). With the summit bound S(t) ≤ K·t near 0 as an explicit
hypothesis (`SummitBound`, like `ArcCont`), S(t)/t → κ (`kappa_limit`), the path is κ·ab
(`equiPath_eq`) and ○ed = κ·○ab (`circ_kappa`), so **§27**: cd · ○ab = ab · ○ed (`bolyai_27`).
**§27 in sine form** (`bolyai_27_sin`): κ is the ratio of the L-radii of the two circles
(`kappa_ratio`) — the arcs of each F are measured in one L-frame, a small chord of ○ab is the chord
of its L-arc (`chord_arc`), the half-sides of the two polygons stand as their L-radii (§25 in the
half-triangles, the half-angle carried to e: `revol_half`, `poly_half`, `poly_ratio`), and with a
second named hypothesis, the chord bound (`ChordBound`: an L-chord grows at most linearly with
its arc), chord/arc → Γ > 0 on both sides. Then §25 in ade and adb gives Bolyai's statement,
cd : ab = sin u : sin v (u = dae, v = adb), sines as leg : hypotenuse of right L-triangles.

**§28 and §29.** §28 (`bolyai_28`): for bn ≏ am and c on am at the distance x = ac,
X = sin bca : sin cbn, from §25 in two right triangles whose circles lie in the F of b and of c
(the angle at c acute, as in Fig. 13); `bolyai_28_right` is the case X = 1 : sin v. §29
(`bolyai_29`): for ab ⊥ am, bn ∥ am and u = abn, **Y = cot ½u** in S, with cot ½u read as
sin (R − ½u) : sin ½u, as Bolyai uses it. The proof is his (Fig. 14, `fig14`): c is the mirror
image of b, the perpendicular ds ∥ cp to the bisector of pcq exists by §19 in S (`limit_perp3`),
the reflections in cd and be and §22 along bcq give de ≡ ab, and §28 at b and at c with §24
(Z = V·Y) finishes. Hypotheses: S and arc continuity only.

**§30** (`bolyai_30`), Bolyai's rectification of L: in S there is one length i > 0 such that
X = e^(x/i) for the ratio X of corresponding arcs of L at every distance x; the circle of radius y
has the L-radius r = i·½(Y − Y⁻¹), Y = e^(y/i), in length; and r = i·tan z, z the complement of the
angle of parallelism of y. The route is his: for finite p = ab, ○y·tan u = ○p : κ(p) by §25 and
§27, which does not involve y (`fig_step`); p → ∞ (`fig_limit`), so ○y : tan z is one constant j
for all figures in space (`fig_constant`). Then 2○y = j(Y − Y⁻¹) is read off §29's figure
(`two_rho`: the arcs fb, fc, cb), and the chord 2y of the arc 2○y fixes the unit (r : y → 1).
Hypotheses: S, arc continuity, and §27's summit and chord bounds.

**§31** (`bolyai_31`), the trigonometry of right triangles in S, from the axioms: with a, b the legs
and c the hypotenuse in units of i, sin α · sinh c = sinh a, cos α = cosh a · sin β,
cosh c = cosh a · cosh b, and cos α cos β = cosh c · sin α sin β (cot α · cot β = cosh c). I is §25
with §30; II is §27, once its κ(a) is known to be cosh a. For this Bolyai takes a limiting
triangle (§27, §29); here a half-turn about the midpoint of a segment 2c gives
cosh c = κ(b)·cosh a (`kappa_turn`), so κ = cosh and III at once. (`Sec31RightTriangle.lean` checks
the same equations in the hyperboloid model.)

### Area

[`Bolyai/Area.lean`](Bolyai/Area.lean) (on top of `Measure.lean`; plane geometry, A1–A9 and
Dedekind's A11) treats area by its properties. An **area** is any function on triangles that is
positive, equal on congruent triangles, independent of the order of the vertices, and additive when
a segment from a vertex cuts the triangle in two (`IsArea`). In S:

* every triangle has angle sum < 2R (`right_lt`, `defect_pos`), from §14;
* the defect 2R − (angle sum) is an area (`defect_isArea`);
* **§39** a triangle keeps its area when its vertex moves and the line through the midpoints of the
  two sides stays the same (`mshear`, `mslab`, `slide`);
* **§41** with its converse (`bolyai_42_iff`): two triangles have equal areas exactly when they have
  equal defects; the change of the longest side by a circle is Bolyai's (`change_side`);
* **§42** (`bolyai_42`): every area is k · defect with one k > 0, the incommensurable case included,
  so Δabc : Δdef = u : v, and the areas of all triangles have a common bound.

**§43** (`bolyai_43`) fixes k. The unit of area is set in the small: right triangles with short legs
x, y have the area ½xy, up to any relative error (`FlatSmall`, the surveyor's rule that a small plot
is flat). Then in every plane of S

  Δabc = z·i²,  z = π − (angle sum) in radians, i the length of §30 (X = e^(x/i)),

and z·i² is such an area, so the condition is not empty. Every triangle is smaller than πi². This
is not Bolyai's route: he compares the triangle with strips between L-lines (§32). Here §31 gives,
for a right triangle with legs a, b in units of i, sin z = sinh a · sinh b : (1 + cosh a · cosh b)
(`trig_defect`), hence z : ½ab → 1. On the way the sine of §25, a ratio of L-arcs, is shown to be
the sine of the measured angle (`trig_sin`). Hypotheses of §43: those of §31.

**§32.IV and the squaring of the circle** (`bolyai_43_circle`), from the axioms, with the same i and
the same hypotheses:

* the circle of radius r has the area πi²(e^(r/i) − 2 + e^(−r/i)). Its area is defined as Archimedes
  would: the number not less than any inscribed polygon and not greater than any circumscribed one
  (polygons are cut at the centre into triangles whose angles there make 4R); there is exactly one;
* triangles come as near as we please to □ = πi², and none reaches it;
* a triangle with the angles R, ½R, ¼R exists, eight of them make □, and the circle of radius
  2i·log ½(1 + √5) has the same area: "habeturque aut Axioma XI Euclidis verum, aut quadratura
  circuli geometrica".

The construction of both figures with ruler and compass is below (`bolyai_quadrature`). `Sec43Area.lean` checks the same formulas in the hyperboloid model.

### Ruler and compass

[`Bolyai/Construct.lean`](Bolyai/Construct.lean) (on top of `Area.lean`) says what a construction
is (`RC`): from given points, the common points of two lines, of a line and a circle, of two circles,
the lines through constructed points, the circles about constructed points with the distance of two
constructed points as radius. Euclid I.1, I.10, I.11 and I.12 follow in absolute geometry.

**§34** (`bolyai_34`): from a, n and d, ruler and compass give a point m with dm ∥ an, in the sense
of §1. It is not assumed whether space is Σ or S. In S it is Bolyai's figure: b the foot of d on the
line, ac ⊥ ab, de ⊥ ac, and the circle about a with radius de cuts bd in o; the angle aob is the
angle of the parallel at d. He shows this by §25 and §27; here by §31: sinh ed = cosh db · sinh ab and
sinh ab = sin aob · sinh ao, so ao = ed gives sin aob · cosh db = 1 (`fig12`, `par_of_sin`). In Σ the
parallel is the perpendicular at d. The hypotheses of §31 are needed only if space is S.

**§35** (`bolyai_35`): in S, from an acute angle nbq, ruler and compass give a point h of bq and a
line ho ⊥ bq with ho ∥ bn. The figure is Bolyai's Fig. 18: on both sides of a line am take b and c at
equal small distances, draw bn ∥ am and cp ∥ am (§34), lay the given angle at bn and at cp; the two
rays meet in d; take dg = dc on bd; the perpendicular in the middle h of bg is the line. The proof
(`fig18`): the image g of b in the line sought has g ≏ b, and c ≏ b, so g ≏ c by §10, and this puts
the point of bg equally far from g and c on the ray cd. The smallness Bolyai asks for is reached by
halving a segment finitely often. Hypotheses as in §31.

**The circle squared** (`bolyai_quadrature`): in S, from any two points, ruler and compass give a
triangle with the angles R, ½R, ¼R and a segment s, such that eight of the triangles have together
the area of the circle of radius s (both are πi²). With 1/sin written as cosh by §35:

* triangle: §35 gives u with cosh u = 1 : sin ¼R and v with cosh v = 1 : sin ½R; the right triangle
  with hypotenuse u and leg v has the other leg a with cosh a = cos ½R : sin ¼R, and by §31, II, a is
  the side between R and ¼R (`rc_triangle`);
* radius: sinh v = 1; the right triangle with two legs v has a hypotenuse w with cosh w = 2, so the
  parallel of §34 at the distance w makes the angle ⅓R; in the right triangle with hypotenuse v and
  angle ⅓R the leg opposite to it has sinh = ½, and s is its double (`rc_radius`).

This is a shorter way than Bolyai's, who carries Euclid's constructions over to F (§36–§38) and takes
s from the figure of §43. Hypotheses as in §31.

### The three assumptions removed

From §24 on, the theorems were first proved under up to three named hypotheses: arc continuity
(`ArcCont`), the summit bound (`SummitBound`) and the chord bound (`ChordBound`). [`Bolyai/Free.lean`](Bolyai/Free.lean) proves
them. One lemma does the work for all three (`fan_le`): a chain of equal chords, with a line through
each point at angles of at most R with the chords, is not longer than the piece of the tangent at the
first point that the last line cuts off. The perpendiculars at equal steps give the summit bound; the
axes of L give `halving_le` (2ⁿ chords of the n-th halving are at most the tangent), and from it arc
continuity (`arcCont_S`) and the chord bound (`chordBound_S`). In Σ the summit is as long as the base
(`sigma_summit`), so `summitBound` holds in both systems.

The results are then restated without the hypotheses. In S, from the axioms and S alone: `bolyai_25_*_S`,
`bolyai_26_S`, `bolyai_27_sin_S`, `bolyai_28*_S`, `bolyai_29_S`, `bolyai_30_S`, `bolyai_31_S`,
`bolyai_35_S`, `bolyai_43_S`, `bolyai_43_circle_S`, `bolyai_quadrature_S`. In absolute space, whether
Σ or S holds: `bolyai_24_abs`, `bolyai_27_abs`, `bolyai_34_abs`.

### Constructions in space and on F: §36, §37, §38

[`Bolyai/OnF.lean`](Bolyai/OnF.lean) (on top of `Free.lean`) carries ruler and compass from the plane into space and onto F.
`RC3` says what is constructible in space; a plane may be used only through three constructed points.

**§36**: the common point of a line and a plane (`bolyai_36_line`) and the common line of two planes
(`bolyai_36_planes`) are constructed, both with Bolyai's perpendiculars. `bolyai_36_meets` is his
condition "si haec in bcq cadat": the ray cp meets the plane exactly if it runs inside the angle bcq.

**§37**: on am ∥ bn the point f with fw ≏ bn is constructed (`corr37`). Bolyai does it with his Fig. 7
and a plane outside; here the mirror line of §5 is constructed, inside the plane. Then
`bolyai_37`, his "omnes constructiones geometricas, quae in Σ in plano fiunt, hoc modo in F … perfici
posse": F is taken as a geometry (`geomF`: its lines are the L-lines, its distances the chords), and
every point that ruler and compass construct on F is constructed in space, from a, m, the given points
and two auxiliary points outside. Lines of F are cut as planes; a circle of F lies in the plane
perpendicular to the axis of its centre. That F is itself a Euclidean plane is
proved in `EuclidF.lean` (below).

**§38**: for an acute angle nbq, ho ⊥ bq with ho ∥ bn, and jw ≏ bn on the line ho, the distance
x = jh has X = 1 : sin nbq (`bolyai_38`). With ⅓R ruler and compass give, from any two points, a
distance with X = 2 (`bolyai_38_two`). His remark that i can be approximated in this way is
proved in `Unit.lean`.

§36 and §37 hold whether space is Σ or S; §38 assumes S.

### F is Euclid's plane: §21

[`Bolyai/EuclidF.lean`](Bolyai/EuclidF.lean) (on top of `OnF.lean`) proves what Bolyai concludes at the end of §21: "Patet exhinc
Axioma XI. et omnia, quae in Geometria Trigonometriaque (plana) asseruntur, absolute constare in F,
rectarum vices lineis L subeuntibus".

`bolyai_21_F`: in absolute space, whether Σ or S holds, the surface F, with its L-lines as lines and
its chords as distances (`geomF`), satisfies all of Tarski's axioms of the plane, Axiom XI included.
Together with `bolyai_37`, every ruler-and-compass construction of Euclid's plane can be carried out
on F with ordinary ruler and compass.

* Order on F is the order in which the axes cross a chord (`cross`, `hit`); this carries Pasch's axiom
  and Dedekind's from space to F.
* Side–angle–side comes from an isometry of space that takes F to itself.
* Axiom XI: if F were an S, it would have three points on no line and on no circle (`no_circle_S`).
  But by §10 the planes bisecting two chords from a point always meet, so three points of F on no
  L-line lie on a circle of F (`F_circle`). So F is a Σ, and in Σ Axiom XI holds in Tarski's form
  (`a10_of_sigma`). Bolyai argues from §9 instead; that proof is `bolyai_21_right`, `bolyai_21_acute`.

### Areas bounded by curves: §32, III and V

[`Bolyai/Curves.lean`](Bolyai/Curves.lean) (on top of `EuclidF.lean`) proves two of the areas of §32 from the axioms, in S
(`bolyai_32_areas`), for every area that is flat in the small (§43):

* **§32.III**: the figure over a segment ab = p, up to the curve at the distance q from it, has the
  area s = ½pi(e^(q/i) − e^(−q/i)) (`equi_area`);
* **§32.V**: the strip between an arc ab = r of an L-line and the next L-line at the distance x has the
  area u = ri(1 − e^(−x/i)) (`strip_area`); as x grows, u → ri, Bolyai's *mabn* (`strip_limit`).

Bolyai integrates, and says it can also be done without ("absque integratione"). Here it is done
without, as for the circle: the area is the one number between the inscribed and the circumscribed
figures. For the curve these are quadrilaterals with three right angles (`lamb_area`); for the strip,
pieces between two axes, cut off by half chords and tangents (`strip_quad`, `tan_len`).

The solid of §32.III is in `Solid.lean`.

### The solid with the factor ⅛: §32, III

[`Bolyai/Solid.lean`](Bolyai/Solid.lean) (on top of `Curves.lean`) proves the solid of §32.III from the axioms, in S
(`bolyai_32_solid`). Over a triangle of area p:

* the surface at the distance x from the plane has the area t with
  t : p = ¼(e^(x/i) + e^(−x/i))² : 1 (`surf_eq`);
* the solid between p, this surface at the distance q, and the perpendiculars between them has the
  volume ⅛pi(e^(2q/i) − e^(−2q/i)) + ½pq (`vol_eq`).

The text of 1832 prints ½pi in place of ⅛pi; the same theorem shows that ½ is wrong for every triangle
and every q > 0.

Volume is taken by its properties, for columns only (`IsVol`): equal layers over congruent triangles are
equal, volumes add over the base and over the height, and a thin layer over a small right triangle is
nearly a prism. Such a volume exists (`vol_exists`) and has only this value. The area of the surface is
taken in the same way (`IsSurf`, `surf_exists`). Both sides of the formulas add, so they hold for every
figure made of triangles. No integral is used: thin layers are added up (`layers`).

The solid under a figure in F (V) is in `SolidF.lean`.

### The solid under a figure of F: §32, V

[`Bolyai/SolidF.lean`](Bolyai/SolidF.lean) (on top of `Solid.lean`) proves the end of §32.V from the axioms, in S (`bolyai_32_F`):
the solid under a figure of F. Over a triangle of area p on the surface F of a ray am:

* the parallel surface at the depth x, cut out by the axes, has the area e^(−2x/i) p (`surfF_eq`);
* the solid that the axes fill down to the depth q has the volume ½pi(1 − e^(−2q/i)) (`volF_eq`);
* as q grows this tends to ½pi, the space between p and its axes.

Volume is taken by its properties, as for the columns on a plane (`IsVolF`), and such a volume exists
(`volF_exists`). Small distances on F are measured by chords.

F is Euclid's plane (§21), so this needs the area of Σ, which is new here: half of side times height is
an area (`sigma_isArea`), and any two areas are proportional (`sigma_factor`). With `arc_chord` (the arc
of an L-line is 2i sinh of half its chord) and `F_arc_add` this gives the area on F (`F_area`).

The sphere and the solids of revolution (VI, VII) are in `Round.lean`.

### Equal triangles on one side: §39–§41

[`Bolyai/Midline.lean`](Bolyai/Midline.lean) (on top of `SolidF.lean`) proves §39–§41 as Bolyai states them, in the plane, in Σ and in
S, for every area. Let m, n be the midpoints of the sides ac, bc of a triangle, and pq the parallel
through c to mn, the line at equal distance from it (§27; `OnPar`).

* **§39** (`bolyai_39_area`): if d is on pq, then abc and abd have equal areas.
* **§40** (`bolyai_40`): if abc and abd, on one side of ab, have equal areas, then d is on pq, and the
  two triangles have equal angle sums. `bolyai_40_iff` states both directions together.
* **§41** (`bolyai_41`): triangles with equal areas have equal angle sums; in S the converse holds too
  (`bolyai_41_S`).

`mid_area` extends the midline argument of `Area.lean` from triangles on their longest side to all
triangles. `sigma_sum`: in Σ the angle sum is 2R.

### The sphere and the solids of revolution: §32, VI–VII

[`Bolyai/Round.lean`](Bolyai/Round.lean) (on top of `Midline.lean`) proves §32.VI–VII from the axioms, in S (`bolyai_32_round`). With
○r the circumference of the circle of radius r:

* ○r = πi(e^(r/i) − e^(−r/i)), as the limit of the inscribed regular polygons (`circ_value`);
* **VI** a segment of the sphere of radius x, up to the angle u from its pole, has the area
  (1 − cos u)·p² : 2π with p = ○x. This is π·fc², where fc is the arc of the L-line from the pole f to
  the edge, Bolyai's "z = ⊙fc in F". The whole sphere has the area p² : π;
* **VII** the ball has the volume ½πi³(e^(2x/i) − e^(−2x/i)) − 2πi²x;
* the line at the distance q from ab = p describes about ab the area ½πip(e^(2q/i) − e^(−2q/i)), and the
  figure between them the volume ¼πi²p(e^(q/i) − e^(−q/i))². This is the formula of Bolyai's Errata; the
  text of 1832 prints ½πi²p(Q² + Q⁻²).

Area and volume are taken by their properties. A surface of revolution is cut into bands (`IsBand`): bands
add up, and a narrow band is nearly its width times the circle it runs along. A solid is cut into rings
(`IsRing`): rings add up, and a thin ring is nearly its cross-section times its circle. Such areas and
volumes exist, and they are determined by these properties (`band_unique`, `ring_unique`). No integral is
used. The rule for thin rings is separate from the column volume of `Solid.lean`; that the two volumes
agree on a common solid is not proved.

The equation of L (II) is in `Sine.lean`.

## Sine.lean — the law of sines absolutely, circles in Σ and on F, the equation of L

`Sine.lean` (on top of `Round.lean`) proves from the axioms:

* **§25 as Bolyai states it** (`bolyai_25_abs`), whether Σ or S holds: in every triangle the
  circumferences with the sides as radii are as the sines of the opposite angles. ○ is the limit of the
  inscribed regular polygons and the sine is the real sine of the measured angle. The case of Σ, which
  Bolyai's proof leaves out, is proved here from the axioms;
* **§21, the end** (`bolyai_21_circle`): on F, ○r = 2πr and ⊙r = πr², for r measured along an L-line;
* **§32, the end: the equations of Σ** (`bolyai_32_sigma`): ○r = 2πr, sin α = a : c, α + β = R,
  c² = a² + b², ⊙r = πr²;
* **§32.II: the equation of L** (`bolyai_32_line`): Y = X + √(X² − 1), the arc z = i√(X² − 1) = i·cot cbn,
  and the converse, that a point satisfying the equation is on L;
* **§31**: the second equation for a, b, c, and cot α · cot β = ½(e^(c/i) + e^(−c/i)) (same theorem).

The general remarks of §32.I–III on any curve are in `Tangent.lean`.

Build `Round.lean` first (`lake build Bolyai.Round`), then `lake env lean Sine.lean`.

## Sphere.lean — spherical trigonometry in absolute space, §26

`Sphere.lean` (on top of `Sine.lean`) proves §26 for every spherical triangle, whether Σ or S holds
(`bolyai_26_abs`): the sines of the sides are as the sines of the opposite angles. Bolyai proves the case
of a right angle at b, which is `bolyai_26_right`. The feet of the perpendiculars, which `bolyai_26` of
`Measure.lean` took as given, are constructed (`plane_foot`, `edge_height`).

Build `Sine.lean` first (`lake build Bolyai.Sine`), then `lake env lean Sphere.lean`.

## Tangent.lean — any curve y = f(x): tangent, length and area, §32.I–III

`Tangent.lean` (on top of `Sphere.lean`) proves Bolyai's general remarks in S (`bolyai_32_curve`), for a
curve y = f(x) over an axis, with f > 0 and a limit of dy/dx at every x. Here
bh = ½(e^(y/i) + e^(−y/i))·dx is the arc on the line at the distance y from the axis:

* **I** the chord from a point b of the curve tends to the tangent bg, and tang hbg = lim dy/bh;
* **II** dz² : (dy² + bh²) → 1, for the chord dz and, where the slope is continuous, for the arc dz;
  "inde z integratione reperitur": a function with this slope gives the length by its increments;
* **III** du/dx → ½i(e^(y/i) − e^(−y/i)), "unde u integrando prodit": likewise for the area u;
* his example, the L-line (`bolyai_32_L`): dy/dx → X/√(X² − 1), dz/dx → X²/√(X² − 1), as the Errata have
  it, and the length z = i√(X² − 1), which agrees with the arc of §30.

The length is the least upper bound of the inscribed polygons (`ArcOf`), and the area is taken by its
properties (`AreaUnder`). No integral is used: `creep` passes from what holds near every point to the whole
interval. On the way the file proves the law of cosines of S (`law_cos`).

Build `Sphere.lean` first (`lake build Bolyai.Sphere`), then `lake env lean Tangent.lean`.

## Uniform.lean — the uniform lines of the plane, §32.V

`Uniform.lean` (on top of `Tangent.lean`) proves a remark for which Bolyai gives no proof ("facile ostendi
possit"): "praeter L, lineas circulares, ac rectae ||las, nullas in plano alias lineas uniformes dari". A
uniform line is one that can slide along itself (`Uniform`): a continuous γ(s), not a single point, for
which the points γ(s + h) are placed like the points γ(s) for every h. In every plane of S
(`bolyai_32_uniform`):

* a uniform line lies on a circle, on a line at a constant distance from a straight line (the straight line
  itself included), or on an L-line;
* each of these is uniform: a point runs through the whole of it, and it slides along itself.

The proof uses signed coordinates over an axis, in which cosh of the distance is aa′ − bb′ − cc′
(`coord_dist`, `Model`). Four points in equal steps lie in one plane of these coordinates (`Slide.four`);
halving the steps again and again, the whole line does (`Slide.plane`). The planes give the three kinds.

Build `Tangent.lean` first (`lake build Bolyai.Tangent`), then `lake env lean Uniform.lean`.

## Excess.lean — triangles on the sphere, the end of §42

`Excess.lean` (on top of `Uniform.lean`) proves the comparison at the end of §42, for which Bolyai says
only "eodem modo demonstratur": the triangles on a sphere are as the excess of their angle sum over 2R.
It holds in absolute space, whether Σ or S holds. An area of spherical triangles is given by its properties
(`IsSphArea`): the order of the vertices does not matter, triangles with equal chords have equal areas,
areas are positive, and an arc from a vertex to the opposite side cuts the area into two parts. With p the
circumference of the great circle (`bolyai_42_sphere`):

* any two triangles are as their excesses, and the excess is positive;
* if the eight triangles into which three great circles cut the sphere together make the surface p² : π of
  §32.VI, a triangle with the excess e has the area ep² : 4π²;
* with two right angles and the third angle z it is (z/2π)·(p²/2π);
* such an area exists, and these values determine it on every triangle.

The proof goes by lunes: a side of a lune may be moved along its half circle (`lune_slide`), so the area
of a lune is as its angle, the incommensurable case included (`lune_linear`), and the three lunes of a
triangle give its area (`sph_excess`). That the excess is itself an area rests on the law of cosines on the
sphere, cos a = cos b cos c + sin b sin c cos α (`sphere_cos`), proved here in absolute space.
The text writes z for e in the last formula, "est = zp²/4π²"; the excess e is meant.

Build `Uniform.lean` first (`lake build Bolyai.Uniform`), then `lake env lean Excess.lean`.

## Limit.lean — the formulas of S hold absolutely, the end of §32

`Limit.lean` (on top of `Excess.lean`) makes the end of §32 precise. Bolyai says how a formula with the
letter i is to be read: if S is real, i is the length for which I = e; if Σ is real, the limit for i → ∞
takes the place of the expression ("hoc sensu absolute valent, etsi prorsus ignotum sit, num Σ sit, aut non
sit"). This reading is the definition `HocSensu`.

* `bolyai_32_absolute`: without assuming Σ or S, in this sense the formulas hold for ○x, for the right
  triangle (I, II, the second equation of III, and that for α, β, c), for ⊙x, for the area, the surface and the
  solid of III, for the ball, and for the surface and the solid that a line at a constant distance describes.
  The theorems at the end of VI, the segment (1 − cos u)p² : 2π and the sphere p² : π, hold with no i at all.
* `bolyai_32_limits`: the limits themselves. The first equation of III "fit identica": both sides tend to 2.
  The solid of III tends to pq with the coefficient ⅛; with the ½ printed in 1832 it would tend to 5/2 pq.
* `bolyai_32_sigma_values`: the values in Σ, proved there directly from the same definitions as in S: area
  and solid of III = pq, ⊙x = πx², the ball 4/3 πx³, and so on.
* `sigma_unit`: in Σ too the rule for small plots (½ab, nearly) fixes the unit: every right triangle is ½ab.

"Omnis expressio" is proved for the expressions of this list, not as a statement about all formulas. The strip
between two L-lines (V) has its limit, ri(1 − e^(−x/i)) → rx, but is not compared with a figure of Σ.

Build `Excess.lean` first (`lake build Bolyai.Excess`), then `lake env lean Limit.lean`.

## Rings.lean — the sphere by triangles and by rings, §42 and §32.VI

`Excess.lean` had to assume that the whole sphere has the area p² : π. `Rings.lean` (on top of `Limit.lean`)
removes the assumption. The unit of area is fixed by small plots, as in the plane: small right triangles
on the sphere, with the chords d, d′ as legs, have nearly the area ½dd′ (`FlatSphere`). Then, in absolute
space (`bolyai_42_rings`):

* such an area exists, and it is ep² : 4π² for every triangle with the excess e, p the great circle;
* the eight triangles of three great circles make p² : π, the area of the sphere by the rings of §32.VI;
* for every segment of the sphere, of the angle u < π from its pole, n equal triangles around the pole have
  together an area that tends, as n grows, to the area of the segment by rings, (1 − cos u)p² : 2π.

The main step is the excess by two sides and the angle between them (`excess_half`), which follows from
the law of cosines on the sphere: tan ½e = sin a sin b sin γ : (1 + cos a + cos b + cos c).

Build `Limit.lean` first (`lake build Bolyai.Limit`), then `lake env lean Rings.lean`.

## Unit.lean — the unit i with ruler and compass, §38 and §33.III

§38 says that the angle nbq can be so computed "ut ja ab i quovis dato minus discrepet, cum nonnisi
sin nbq = 1/e esse debeat". `Unit.lean` (on top of `Rings.lean`) gives such a construction, by halving angles,
and so keeps the promise of §33.III, "quomodo ad usum saltem quam exactissime construi possit". In S, from any
two points of a plane, with ruler and compass alone (`bolyai_38_unit`; i is the length for which I = e):

* nbq = ¼R, two halvings of a right angle, gives a length between 0.96 i and 0.961 i;
* after n more halvings there are two constructed lengths jh ≤ i ≤ j′h′ with j′h′ − jh ≤ i : 2ⁿ;
* so a length can be constructed that differs from i by less than any given segment.

The angle with the sine 1/e lies between ⅛R and ¼R, and halving encloses it (`rc_enclose`). The relative error
of the length is at most that of the angle, because w cos w ≤ sin w (`enclose`). Bolyai does not say how the
angle is to be computed; the halving is our choice.

Build `Rings.lean` first (`lake build Bolyai.Rings`), then `lake env lean Unit.lean`.

## Gauss.lean — the circle and Gauss's polygons, §43

At the end of §43 Bolyai uses "theoriam polygonorum ill. GAUSS". `Gauss.lean` (on top of `Unit.lean`) proves what he
says can be done, Gauss's theorem included. In S let □ = πi² be the limit of the areas of triangles, and let
every prime factor of n be 2, or a prime 2ᵐ + 1 that occurs only once (`GaussForm`). From any two points of a
plane ruler and compass give (`bolyai_43_gauss`):

* every angle k · 4R : n;
* a circle of the area (m/n) □, for every m, and a triangle such that 8m of them are equal to this circle.

`gauss_root` is Gauss's theorem: for such n the n-th roots of unity are given by square roots; his periods are
halved again and again (`gauss_prime`). `rang_of_cos` carries it over to S: every angle whose cosine is given by
square roots can be constructed there. Sums, products and quotients of cosines are found with right triangles
and the parallels of §34 and §35. This is not Bolyai's way, which goes through the surface F (§37).

Build `Unit.lean` first (`lake build Bolyai.Unit`), then `lake env lean Gauss.lean`.

## Regular.lean — regular polygons equal to a figure, §43: not for n = 3

The last sentence of §43 on figures says that every rectilinear figure can be turned into a regular polygon of n
sides, geometrically, if n is of Gauss's form. For n = 3 this is not so (`bolyai_43_regular`, on top of
`Gauss.lean`). The triangle with the angles R, ⅙R, ⅙R has the area ⅓□. An equilateral triangle of the same area
exists, and its angles are 4/9 R = 40°; but no such triangle can be constructed from the given one.

* `rc_coord`: in the plane of S ruler and compass do not lead out of the coordinates given by square roots;
* `cos_forty`: cos 40° is not given by square roots; 2 cos 40° solves y³ − 3y + 1 = 0, which no square root helps
  to solve (`noRoot_adjoin`).

That the circle can be squared only in the cases of `Gauss.lean` ("et nonnisi pro talibus") is in `Only.lean`.

Build `Gauss.lean` first (`lake build Bolyai.Gauss`), then `lake env lean Regular.lean`.

## Only.lean — "et nonnisi", §43: the circle is squared only in Gauss's cases

Bolyai says that the circle can be squared for Gauss's values of tang² z "et nonnisi pro talibus", because the
section of 2R that it needs "ut ostendi potest" can be made only then. `Only.lean` (on top of `Regular.lean`)
proves this for every rational tang² z = m/n in its lowest terms (`bolyai_43_only`). Let the circle of radius uv
have the area (m/n) □. Then ruler and compass give, from u and v, a rectilinear figure of the same area **if and
only if** n is of Gauss's form.

* `gauss_only`: the converse of Gauss's theorem. If the n-th roots of unity are given by square roots, they lie in
  a field whose degree is a power of 2 (`pow2_cnum`), so φ(n) is a power of 2, and n is of Gauss's form;
* `defect_cis_sum`: the angles of a constructed figure are given by square roots, so a figure equal to the circle
  would give the angle 4R : n.

The figure is a finite number of triangles whose areas add up to that of the circle, and it is constructed from
the radius of the circle alone. An irrational tang² z is treated in `Nonnisi.lean`.

Build `Regular.lean` first (`lake build Bolyai.Regular`), then `lake env lean Only.lean`.

## Curvature.lean — the curvature of any curve, §32.III

Bolyai says that in S the curvature "aut ipsius L est, aut per radium circuli, aut distantiam curvae ad rectam
||lae ab hac recta, determinatur", because there are no other uniform lines. He gives neither a definition nor a
proof. `Curvature.lean` (on top of `Uniform.lean`) takes the uniform line through three points of the curve and
lets the points run together (`bolyai_32_curvature`):

* through three different points of the plane there is just one uniform line, and it has one number k:
  coth(r/i) for the circle of radius r, 1 for L, tanh(q/i) for the line at the distance q from a straight line,
  0 for the straight line itself;
* for a curve y = f(x) with a continuous second derivative k tends to
  κ = |sh (2f′² + bh²) − i bh f″| : (f′² + bh²)^{3/2}, with bh = ½(e^{y/i} + e^{−y/i}), sh = ½(e^{y/i} − e^{−y/i});
* if κ > 1, the curve is curved like a circle, and the radius tends to the ρ with coth(ρ/i) = κ;
* if κ < 1, it is curved like a line at the distance q from a straight line, with tanh(q/i) = κ;
* Bolyai's equation of the L-line (§32.II) gives κ = 1 everywhere.

In the coordinates of `Uniform.lean` the uniform lines are the plane sections (`plane_kind`, `curved_plane`), so
k is read from the plane through the three points (`bend`), and its limit from the second differences
(`second_diff`, by Rolle's theorem). Evolutes and evolvents are in `Evolute.lean`.

Build `Uniform.lean` first (`lake build Bolyai.Uniform`), then `lake env lean Curvature.lean`.

## Evolute.lean — evolutes and evolvents, §32.III

Bolyai only names them: "curvaturae, evolutae, evolventesque linearum qualiumvis". `Evolute.lean` (on top of
`Curvature.lean`) proves for a curve with three derivatives and κ > 1, one that is curved like circles
(`bolyai_32_evolute`):

* the centres of the circles through three points of the curve tend to a point E(x), at the distance ρ(x) with
  coth(ρ/i) = κ;
* E(x) lies on the normal of the curve;
* where the slope of ρ is not 0, the normal touches the evolute at E(x);
* while ρ grows, or while it falls, the arc of the evolute is the difference of the two radii.

So the curve is unwound from its evolute like the end of a thread: it is an evolvent of it. Where κ ≤ 1, as on the
L-line, there is no centre of curvature.

In the coordinates of `Uniform.lean` the centre is perpendicular to the first two derivatives of the curve. Hence
it can move only along the normal, and just as fast as the radius changes (`centre_deriv`).

Build `Curvature.lean` first (`lake build Bolyai.Curvature`), then `lake env lean Evolute.lean`.

## Space.lean — a space S, and Bolyai's last sentence

The theorems from §9 on are about space. `Space.lean` (on top of `Uniform.lean`) shows that a space S exists, and with
it the last sentence of the Appendix ("impossibilitatem … decidendi, num Σ, aut aliquod (et quodnam) S sit") in space.

* `hyper3_absolute3`: hyperbolic space, the upper sheet of −t² + x² + y² + z² = −1 in ℝ⁴, satisfies the axioms of
  absolute space (A1–A8, A11, `Normal3`, `Upper3`); `hyper3_S`: it is an S;
* `axiomXI_iff`: in space Axiom XI holds exactly if S does not;
* `sigma_or_S_undecidable`: from the axioms of absolute space neither S nor its negation follows, and neither Axiom XI
  nor its negation;
* `plane_S_iso`: every plane of every space S is, point by point, the plane of the hyperboloid model. So the planes of
  two spaces S cannot be told apart by "between" and "equally far" ("quodnam S").

Build `Uniform.lean` first (`lake build Bolyai.Uniform`), then `lake env lean Space.lean`.

## Figures.lean — the figures of §43

`Figures.lean` (on top of `Uniform.lean`) proves what §43 says about the figures between parallels, the circle,
Fig. 23 and the polygons (`bolyai_43_figures`). With the length i of §30 and □ = πi², in every plane of S and for
every area that is flat in the small:

* **§42 for polygons** ("facile ad quaelibet polygona extenso"): a convex polygon of N corners has the area
  i²((N − 2)·2R − the sum of its angles), angles in radians;
* **bacn = zi²**: cn ∥ ab, z = 2R − bac − acn. The triangles acx, x on ab, fill the figure; their areas stay below
  zi² and tend to it when x runs away;
* **bdcn : bacn = tang z : z** (Fig. 15): the arc cd of the L-line is r = i·tang z, and the strips on it tend to
  ri = i²·tang z;
* **three lines, parallel to each other in pairs, enclose □**: such lines exist, and πi² is the least number that no
  triangle between them exceeds;
* **⊙s = tang² z · □** for every circle, and it is πr², the circle of radius r on F ("⊙r in F");
* **Fig. 23**: ruler and compass give, from any two points, a quadrilateral with equal sides and four angles ½R, and
  its area is □.

The figures that run to infinity have no area of their own here; "area" means the limit, or the least upper bound,
of the triangles or strips inside.

Build `Uniform.lean` first (`lake build Bolyai.Uniform`), then `lake env lean Figures.lean`.

## Ratio.lean — tang² z as the ratio of two uniform lines, §43

Bolyai: "habebitur z; unde (per §37) tang z², radio Lformi ad lubitum pro unitate assumto, geometrice determinari
potest, per duas lineas uniformes ejusdem curvaturae". `Ratio.lean` (on top of `Gauss.lean` and `Figures.lean`)
proves this for every circle (`bolyai_43_tan`). In a plane of S let cd be the radius of the circle, and u, w any two
points, the ends of the unit. From c, d, u, w ruler and compass give

* cn ≏ db and the foot a of c on db, hence z = R − acn;
* the axes of an L-line through u and w, and on the same L-line a point t, with its axis, such that
  arc ut : arc uw = tang² z.

So the circle is to □ = πi² as the arc ut is to the arc uw.

The point t is not found as in §37, by similar triangles on F, but in the plane: the chord ut is given by
2 sinh ½ut = (2 sinh ½cd)² · 2 sinh ½uw (unit i), and 1 : cosh ut is then a rational function of 1 : cosh cd and
1 : cosh uw, which the arithmetic of angles of `Gauss.lean` constructs.

Build `Gauss.lean` and `Figures.lean` first (`lake build Bolyai.Gauss Bolyai.Figures`), then `lake env lean Ratio.lean`.

## Unknown.lean — what the numbers do not tell, §33.III

Bolyai: if S holds, a triangle cannot be solved "a priori" from two sides x, y and the angle between them, "nisi X, Y
determinentur, ad quod in concreto haberi aliquod a oporteret, cujus A notum esset". `Unknown.lean` (on top of
`Figures.lean`) proves this (`bolyai_33`, `bolyai_33_sigma`). A triangle abc is given by numbers: uv is the unit,
ab = x · uv, ac = y · uv, and θ is the angle at a.

* **In Σ** the ratio bc : uv and the angles at b and c are the same for every unit ("nihil … amplius incognitum").
* **In S the numbers are not enough**: whatever ratio or angles one names, there is a triangle with the same x, y, θ for
  which they are wrong. When the unit grows, the ratio bc : uv grows, the sum of the angles at b and c falls, and both
  angles become as small as one wants.
* **One known case fixes the system** ("per unicum vero casum notum … totum systema figeretur", II): if the ratio, or
  the sum of the angles, is equal for two units, the units are equal.
* **If A is known for one a**, the triangle is solved. With S = A^(s/a) for every length s:
  2(Z + Z⁻¹) = (X + X⁻¹)(Y + Y⁻¹) − (X − X⁻¹)(Y − Y⁻¹) cos α, and a like equation gives the other angles.

"Impossible" is meant in this sense: the same numbers belong to triangles of different shape. The proof that the ratio
grows (`third_side`) uses the derivative.

Build `Figures.lean` first (`lake build Bolyai.Figures`), then `lake env lean Unknown.lean`.

## Surface.lean — the surfaces of solids in general, §32.III

Bolyai: "Superficies quoque corporum in S determinari possunt". He gives no definition and no proof. `Surface.lean` (on
top of `Uniform.lean`) defines the area of any smooth surface and finds it by two integrations (`bolyai_32_surface`).

* **Three coordinates in space** ("pro coordinatis ⊥ribus"): z is the height over a plane, x and y are the abscissa and
  the ordinate of the foot. Every point has them, every x, y, z belongs to one point, and the distance of two points is
  given by them.
* **The definition** (`IsPatch`): the surface is covered by two families of lines, σ(u, v), like a survey grid. Cells add
  up, and a small cell is nearly a flat parallelogram, base times height: the error is as small as we please compared
  with du dv.
* **The theorem**: with C = cosh(z/i), D = cosh(y/i) and the slopes x₁, y₁, z₁ in u, x₂, y₂, z₂ in v, let
  E = z₁² + C²(y₁² + D²x₁²), G = z₂² + C²(y₂² + D²x₂²), F = z₁z₂ + C²(y₁y₂ + D²x₁x₂) and J = √(EG − F²). Two integrations
  of J, one in u and one in v, give the area. They can always be carried out, and no other area has the two properties.
* **A surface over the plane, z = f(x, y)**: J = C√(f₁² + D²(f₂² + C²)).
* **The surface at the distance q from the plane** has ¼(e^(q/i) + e^(−q/i))² times the area below it, Bolyai's formula,
  now from the general definition.

The slopes are taken to be continuous. A surface with edges is measured face by face. The sphere (§32.VI) and the tube
(§32.VII) keep their own proofs, by bands; that they agree with this definition is not stated.

The integrals of Mathlib are not used: that a continuous function is a slope is proved from the theorem of
Weierstrass (`primitive`).

Build `Uniform.lean` first (`lake build Bolyai.Uniform`), then `lake env lean Surface.lean`.

## Conic.lean — the circle, the straight line and the conic sections, §32.III

Bolyai: "Aequatione e. g. circuli (ex §31, III), rectae (ex §31, II), sectionis coni (per praec) expressis; poterunt
areae quoque his lineis clausae exprimi". `Conic.lean` (on top of `Excess.lean` and `Surface.lean`) gives the equations
and the areas (`bolyai_32_conic`). x and y are the abscissa and the ordinate on a line ab, in units of i:

* **the circle** about a with the radius r: cosh²y · cosh²x = cosh²r, and the equation for any other centre;
* **the straight line**: P cosh y cosh x + Q cosh y sinh x + R sinh y = 0 for every line; through a, at the angle α
  with ab: tang α · sinh x = tanh y;
* **the conic section**: the vertex of the cone stands at the height h over a, its axis makes the angle ψ with the
  perpendicular, and φ < R is the angle of the generating line with the axis. With k = sin ψ sinh x + cos ψ sinh h cosh x
  the section is k > 0, cosh²y (cos²φ cosh²h cosh²x − k²) = cos²φ;
* **the areas**: all three have the form cosh²y · Q(x) = κ², and the area between the curve and ab is the integral of
  √(κ²/Q − 1), times i². It can always be found, and no other area lies under the curve;
* **for the circle and the line the integral is written out**. For the circle it gives ⊙r of §32.IV, for the line the
  area of the right triangle.

For the conic sections in general the integral is not written out: its existence is proved, not a formula for it.

Build `Excess.lean` and `Surface.lean` first (`lake build Bolyai.Excess Bolyai.Surface`), then
`lake env lean Conic.lean`.

## Quodnam.lean — "et quodnam S": all spaces S are the same

The last sentence of the Appendix speaks of the "impossibilitatem … decidendi, num Σ, aut aliquod (et quodnam) S sit".
`Quodnam.lean` (on top of `Space.lean` and `Surface.lean`) proves the second half for whole spaces:

* `LFrame.space_S_iso`: every space S is, point by point, the hyperboloid −t² + x² + y² + z² = −1, t > 0, in ℝ⁴. The
  map keeps "equally far" and "between", and turns the length d into cosh(d/i), with the i of §30;
* `spaces_S_same`: between any two spaces S there is a one-to-one map that keeps "equally far" and "between".

So what is said in terms of "between" and "equally far" holds in all spaces S or in none. Which S it is can only mean how
long i is, compared with a given thing ("in concreto", §33.III).

Build `Space.lean` and `Surface.lean` first (`lake build Bolyai.Space Bolyai.Surface`), then
`lake env lean Quodnam.lean`.

## Corollaries.lean — five statements that follow from earlier theorems

`Corollaries.lean` (on top of `Conic.lean` and `Space.lean`) states five things that Bolyai says in passing:

* **§17** (`bolyai_17_axis`): in S a plane perpendicular to one axis of F, as the plane of a circle on F, is
  perpendicular to no other axis;
* **§24** (`bolyai_24_every`): in S the ratio X takes every value above 1. If eb is an arc longer than e′b′, any
  multiple of it, say, then the axes of e and b cut off, at the distance i · log(eb : e′b′), an arc cd as long as
  e′b′, with an equal chord. So a part of the wider strip is congruent to the narrower strip, "quod singulare quidem
  est";
* **§27** (`bolyai_27_sin_z`): cd : ab = 1 : sin z, where z is the angle of parallelism for bd;
* **§31** (`elimination`, `bolyai_31_all`): Bolyai's three equations of the right triangle, and the other seven, one
  for any three of the five parts, got from them by algebra alone;
* **§32, VI and VII** (`bolyai_32_round_patch`): the sphere and the tube are given by two parameters, every point once
  (but for the poles). Their areas by the general definition of `Surface.lean` are ○x²/π and
  ½πip(e^{2q/i} − e^{−2q/i}), the same as those found by bands in `Round.lean`.

Build `Conic.lean` and `Space.lean` first (`lake build Bolyai.Conic Bolyai.Space`), then
`lake env lean Corollaries.lean`.

## Sigma.lean — "num Σ": every space Σ is ℝ³, and an absolute space is one of exactly two

`Quodnam.lean` proves that every space S is the hyperboloid. `Sigma.lean` (on top of it) proves the other half:

* `space_Sigma_model`: every space Σ is, point by point, ℝ³, with the same "between" and the same "equally far". Three
  perpendicular units give the coordinates; Pythagoras and Stewart's theorem give the square of every length as a sum of
  three squares (`gap_zero`);
* `space_two`: a space with the axioms that Bolyai assumes is ℝ³ or the hyperboloid, and not both. Axiom XI alone says
  which: two such spaces are the same exactly if it holds in both or in neither.

So "num Σ, aut aliquod (et quodnam) S sit" has just one open choice, and in S the length of i ("in concreto").

Build `Quodnam.lean` first (`lake build Bolyai.Quodnam`), then `lake env lean Sigma.lean`.

## ByLimit.lean — §31, II, by Bolyai's own limit

`Measure.lean` proves cos α : sin β = ½(A + A⁻¹) by a half-turn. `ByLimit.lean` takes Bolyai's way: "Remoto ac a bd in
infinitum, manet cd : ab, adeoque etiam sin u : sin v constans; u vero → R (§1.), et si dm ||| bn sit, v → z":

* `cos_far`: as a goes away along the leg, the cosine of its angle tends to 1;
* `kappa_sin_limit`: the ray ba turns into the parallel bn, so the constant ratio of §27 is 1 : sin u. The proof uses
  §§23–30 and nothing of §31;
* `bolyai_31_II_limit`: cos α : sin β = 1 : sin u, by this limit, and then = ½(e^a + e^{−a}).

The last step, 1 : sin u = ½(A + A⁻¹), is read off from the earlier theorem of §31, not from §29 as in the text.

Run `lake env lean ByLimit.lean` (it needs `Sine.lean`: `lake build Bolyai.Sine`).

## FigSeven.lean — §37 by Bolyai's own Fig. 7

`OnF.lean` proves §37 with the mirror of the incenter. `FigSeven.lean` (on top of `Excess.lean` and `Sigma.lean`) takes
Bolyai's way. Let am ∥ bn, t outside their plane, gt ∥ bn, bg ⊥ gt, gc = gb, cp ∥ gt; let the half-plane tgd make with tgb
the angle that pca makes with pcb; let dq be the line of the planes tgd and nba, and ba ⊥ dq:

* `F_mid_cong`: on the surface F of bn, which is Euclid's plane, the midlines cut off an equal triangle ("ob Δlorum
  Llineorum in F … similitudinem");
* `F_dih`: equal triangles on F have equal angles between their axial planes;
* `bolyai_37_fig7`: such a half-plane tgd exists, and for each one the mirror image a of b in dq is on am, with am ≏ bn
  ("manifesto db = da, et am ≏ bn"). It holds in Σ and in S;
* `bolyai_37_fig7_rc`: once d is constructed, a is constructed with ruler and compass, by §36.

That the angle can be laid off at gt with ruler and compass is assumed here: d is given as a constructed point. `OwnWay.lean` constructs it.

Build `Excess.lean` and `Sigma.lean` first (`lake build Bolyai.Excess Bolyai.Sigma`), then `lake env lean FigSeven.lean`.

## OwnWay.lean — §31 II and Fig. 7 of §37, entirely in Bolyai's way

`ByLimit.lean` and `FigSeven.lean` each left one step open. `OwnWay.lean` (on top of both) closes them.

* `F_rect`: from n in a right angle acg let fall the perpendiculars nh, nk on its sides; the lines through c, h, k at right
  angles to the plane, and the parallels to them, cut out a rectangle on F;
* `rho_pyth`: so ○cn² = ○hn² + ○kn², that is sin² + cos² = 1, read on F, where Euclid's geometry holds;
* `sin_par`: with §30 this gives sin u · ½(A + A⁻¹) = 1, "ex §29";
* `LFrame.bolyai_31_II`: cos α : sin β = 1 : sin u = ½(e^a + e^{−a}). Its proof uses no equation of §31;
* `rc3_dih`: an angle of two half-planes is laid off at another edge with ruler and compass (Euclid I.23, in space);
* `bolyai_37_fig7_all`: every step of Fig. 7 is constructed, from a, m, b, n and one point t outside the plane.

Build `FigSeven.lean` and `ByLimit.lean` first, then `lake env lean OwnWay.lean`.

## Ending.lean — the end of the Appendix by Bolyai's own constructions

`Construct.lean` and `Ratio.lean` square the circle by another route. `Ending.lean` (on top of `OwnWay.lean` and
`Ratio.lean`) follows the text of §43. All constructions are made in space, from c, d, a third point of the plane and one
point outside it.

* `LFrame.tan_sq_37`: with cn ≏ db (§34), ca ⊥ db and cm ⊥ ca, the angle z = mcn is carried to the surface F (§37); on one
  L-line of F there are e, f, t with arc ft : arc ef = tang² z, by the third proportional;
* `root_angle`: on F ruler and compass give an angle with the sine s, where s + 1/s = 2√(2 + √2) ("per meras radices
  quadraticas");
* `LFrame.F_sinOf`, `LFrame.x_on_F`: this angle is read between the planes of space, and §38 turns it into the length x with
  X = 1 : s;
* `LFrame.bolyai_43_end`: x is the side bc of the triangle with abc = R, bac = ½R, acb = ¼R. Eight such triangles are
  □ = πi², and the circle of radius cd is (arc ft : arc ef) · □;
* `LFrame.bolyai_43_strips`: the unit of area by the strips of §32. Any area is κ(2R − angle sum), by §42. In Fig. 15 the
  triangles cab′ tend to bacn = κz, and the strip bdcn is κ tang z, so bdcn : bacn = tang z : z. Thin strips are r · dx
  ("du/dx → y") exactly if κ = i²; then bdcn = ri and Δ = zi². Thin strips and small triangles fix the same unit.

In `bolyai_43_strips` the two limits are computed with the trigonometry of §31; Bolyai calls them evident.

Build `OwnWay.lean` and `Ratio.lean` first, then `lake env lean Ending.lean`.

## Polygon.lean — regular polygons equal to a figure, §43: for which n

"Et potest quaevis figura rectilinea in polygonum regulare n laterum geometrice converti, siquidem n sub formam GAUSSianam
cadat." `Regular.lean` refutes this for n = 3. `Polygon.lean` (on top of `Only.lean`) gives the whole answer: the sentence is
true for n = 2ᵐ, and for no other n.

The figure is any finite number of triangles with constructed corners; z is the sum of their complements 2R − (angle sum). A
regular polygon has its corners on a circle, and neighbours are seen from the centre under the angle 4R : n; its sides and its
angles are proved equal. For n ≥ 3 (`LFrame.bolyai_43_polygon`):

* a regular polygon of n corners with the area of the figure exists exactly if z < 2(n − 2)R;
* if n is of Gauss's form, ruler and compass construct it exactly if they also construct the n-th part of the angle z;
* if n is a power of 2, this is always so, because an angle can be halved again and again;
* if n is not a power of 2, there is a right triangle with two equal angles that is not converted: with a prime q > 2 in n
  its complement z is 2R : q if q is a prime of Gauss, and ½R if not. The angle of the polygon would then need a circle
  divided into a number of parts that is not of Gauss's form.

`LFrame.bolyai_43_which` puts this in one line: every figure whose area a regular polygon of n corners can have is converted
into one, if and only if n = 2ᵐ.

Build `Only.lean` first (`lake build Bolyai.Only`), then `lake env lean Polygon.lean`.

## Nonnisi.lean — "et nonnisi", §43, for an irrational tang² z

`Only.lean` proves "et nonnisi pro talibus valoribus" for a rational tang² z. `Nonnisi.lean` (on top of `Only.lean` and
`Ratio.lean`) treats the irrational values. The figure is again constructed from the radius uv of the circle alone, and
T = tang² z, so that the circle is T · □.

* `LFrame.bolyai_43_algebraic`: if T is algebraic, the circle can be squared if and only if T = m : n with an n of Gauss's
  form. This rests on the theorem of Gelfond and Schneider (1934), which is a named hypothesis, `GelfondSchneider`, and is
  not proved here: a squared circle would make (−1)ᵀ algebraic, so T must be rational;
* `LFrame.bolyai_43_seven`: **for all z the claim is false**, and this needs no hypothesis. There is a circle that is equal
  to seven right triangles with both legs equal to its radius, and its T is irrational. T is the solution of
  tang (πT : 14) = T : (4 + T) between 0 and 1, about 0.4417; the radius is about 0.653 i. By Gelfond and Schneider this T
  is transcendental.

The seven triangles are greater than a small circle, because 7 : 2 > π, and smaller than a large one; for one radius between
them they are equal. Bolyai argues that the squaring needs a section of 2R; here the triangles give the section themselves.

Build `Only.lean` and `Ratio.lean` first (`lake build Bolyai.Only Bolyai.Ratio`), then `lake env lean Nonnisi.lean`.

## Hyperbolic geometry for other work

The files above follow Bolyai's sections. Four more files gather what they prove into two objects and state it in the usual
language; [`HYPERBOLIC.md`](HYPERBOLIC.md) lists the theorems, and says which are new. Lengths are in the unit i (curvature −1),
angles in radians.

* `Hyperbolic.lean`: `HypPlane`, a hyperbolic plane. It is a `MetricSpace` of Mathlib and isometric to Mathlib's upper
  half-plane; both laws of cosines, the law of sines, the triangle from its angles, the area;
* `HyperbolicCurves.lean`: parallels, circles, horocycles, lines at a constant distance, and their lengths (Mathlib's
  `eVariationOn`);
* `HyperbolicSpace.lean`: `HypSpace`, a hyperbolic space. Its planes are `HypPlane`s; the hyperboloid in ℝ⁴; the horosphere and
  its Euclidean geometry; the sphere, the ball and the tube;
* `Tiling.lean`: a test. A triangle with any three angles whose sum is less than π, the regular tile {p, q}, and the
  inscribed circle, proved from `Hyperbolic.lean` alone.

```lean
import Bolyai.Hyperbolic
open Bolyai

example {P : Type*} (H : HypPlane P) {A B C : P} (n : H.Tri A B C) :
    H.angle B A C + H.angle A B C + H.angle A C B < Real.pi := H.angle_sum_lt n
```

## What is not proved yet

Every claim of the Latin text that we know of has a theorem now, or is refuted, or is named in [`OPEN.md`](OPEN.md):
what is not true, and the one theorem that is used as a named hypothesis (Gelfond–Schneider).

## Rebuilding the graph

```
cd graph
python3 build.py .        # rebuilds bolyai.db and graph_data.json
python3 render_viewer.py  # rewrites ../docs/index.html
```

The data lives in four Python files: `appendix_data.py` (sections, citations, concepts),
`appendix_axioms.py` (axiom footprints with Latin evidence), `appendix_text.py`
(uncited references), `appendix_lean.py` (the theorems that prove each section). `bolyai.db` is a SQLite database of the same content.

## Sources

* The 1832 Latin text, read from the facsimile in the 1977 Hungarian edition
  Bolyai, János: Appendix - A tér tudománya; Akadémiai Kiadó, Budapest, 1973, 1977., ISBN 963 05 1512 1
* Notes that mention "the 1977 commentary" summarise that edition's commentary in our own
  words; its translation and commentary are not reproduced here.

## Licence

* The Latin text of 1832 is in the public domain; the transcription in `text/` is dedicated
  to the public domain under [CC0 1.0](text/LICENSE.md).
* Code, data and proofs: [MIT](LICENSE).
