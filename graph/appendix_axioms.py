"""
Layer 2 — axiom footprint of each section's OWN proof step (what is used in the
section itself, not inherited through citations; inheritance is computed in build.py).

Framework: Hilbert, Grundlagen der Geometrie, by axiom GROUPS, plus three
extra-axiomatic resources Bolyai uses that Hilbert's system does not provide
directly.

Each entry: (group, how, evidence)
  how:      stated   — Bolyai's text visibly performs the step
            implicit — the step is needed but passed over ("patet", "manifesto")
  evidence: Latin phrase from the 1832 text (or a short description)

This is a first-pass reading by Claude from the facsimile; it is meant to be
checked against the commentary of the 1977 edition.
"""

AXIOM_GROUPS = [
 # id, short, name, note
 ("I.p",  "I plane", "Incidence, plane (I.1–3)", "points, lines, planes in one plane"),
 ("I.s",  "I space", "Incidence, space (I.4–8)", "planes in space; needed whenever a proof leaves the plane"),
 ("II",   "II",      "Order (II.1–4, incl. Pasch)", "betweenness, sides of a line, 'secat'"),
 ("III",  "III",     "Congruence (III.1–5)", "equal segments/angles, congruent triangles"),
 ("IV",   "Ax. XI",  "Parallel axiom (Euclid's Axiom XI) — Σ", "assumed only in Σ"),
 ("¬IV",  "¬Ax. XI", "Negation of Axiom XI — S", "assumed only in S"),
 ("V.1",  "V.1",     "Archimedes' axiom", "'ita porro, usquequo … prima vice >'"),
 ("V.2",  "V.2",     "Continuity / completeness (Dedekind)", "first/last position, intermediate values, circle–line intersection"),
 ("MOT",  "motion",  "Rigid motion (rotation, sliding of figures)", "derivable from III in principle, but used as a primitive tool by Bolyai"),
 ("AN",   "analysis","Real analysis", "limits, sin/exp/log as functions, arc length, integration — outside Hilbert's axioms"),
 ("NT",   "Gauss",   "Gauss's theory of constructible polygons", "number theory, external result"),
]

OWN = {
 1: [("I.p","stated","Si rectam am non secet plani ejusdem recta bn — MACHINE-CHECKED (the definition): Bolyai/Absolute.lean states it from Tarski's axioms as BolyaiPar and proves bolyai_par_os — a parallel ray bn makes a proper angle abn and runs on am's side of ab (A1–A8, no continuity, no parallel axiom); it also proves uniqueness (bolyai_par_unique, A1–A9) and existence (bolyai_par_exists) of the parallel"),
     ("II","stated","bc ex am … exit"),
     ("V.2","stated","bc circa b mota, donec … primo non secat am (Errata) — first non-cutting position — MACHINE-CHECKED: Bolyai/Absolute.lean proves the existence of the parallel (bolyai_par_exists) from Tarski's Dedekind axiom A11, as the cut on a crossbar between the meeting and the non-meeting rays"),
     ("V.1","implicit","puncto c in am abeunte in infinitum … nbc → 0")],
 2: [("II","stated","bd secat am … adeoque et cd secat am — MACHINE-CHECKED for c on bn (bolyai_2a, A1–A8: the 'adeoque' is inner Pasch plus outer Pasch twice); the case c behind b is MACHINE-CHECKED too (bolyai_2b, A1–A9 and A11), by Bolyai's own bq ∥ cd")],
 3: [("II","stated","punctum d commune haberent … (contra hyp.) — MACHINE-CHECKED: bolyai_3 (A1–A9), via §2 and the uniqueness of the parallel")],
 4: [("III","stated","bcm = nam — MACHINE-CHECKED: Bolyai/Absolute.lean proves §4 (bolyai_4) and Bolyai's step 'datur per §1 bdm > nam' (bolyai_4_step, from the parallel and an isosceles triangle, A1–A9 and A11)"),
     ("V.2","stated","nam juxta am feratur … aliquando an per b transiisse — in the Lean proof this sliding is one explicitly named principle, AngleCont (the angle bXe passes through every intermediate value as X slides along am) — and the principle itself is MACHINE-CHECKED from A1–A9 and A11 (angle_cont: Saccheri–Legendre, then Aristotle's axiom, then a point of a ray at a given height by Dedekind — the angle is fixed and the distance varied)")],
 5: [("III","stated","fm ≏ bn; ce = cb — MACHINE-CHECKED: Bolyai/Absolute.lean proves §5 (bolyai_5: if bn ∥ am there is f on the line am with bn ∥ fw and bfw ≡ fbn), with Bolyai's two ends — c from §4 (par_far_point) and e with ce ≡ cb (par_near_point, the isosceles step); A1–A9, A11 and AngleCont. Also proved WITHOUT continuity (corr_point, corr_point_detail; A1–A9 and A11): the bisectors of the asymptotic triangle a b ω meet at o (incenter), o is equally far from am and bn, and the reflection in the perpendicular bisector of the two feet swaps the lines, taking b to its corresponding point f; all later sections use this proof"),
     ("V.2","stated","crescit vero u … continuo … datur itaque in ec tale f — intermediate value — MACHINE-CHECKED: u increases (u_increasing, the exterior-angle theorem) and v decreases (v_decreasing); f is the Dedekind cut of ec (bolyai_5_cut, A11), and AngleCont rules out a jump at f (bolyai_5_not_uv, bolyai_5_not_vu)")],
 6: [("III","stated","mfbn ≡ nbfm — MACHINE-CHECKED: Bolyai/Absolute.lean proves §6 (bolyai_6: if bn ∥ fw and bfw ≡ fbn then fw ∥ bn), by copying angles and SSS congruence, A1–A9 with no continuity")],
 7: [("I.s","stated","sunt vero am, bn, cp aut in plano, aut non"),
     ("II","stated","intra duas reliquas — MACHINE-CHECKED for the plane: Bolyai/Absolute.lean proves that one of three parallels lies between the other two (inside bolyai_7, from the symmetry bolyai_par_symm), and §7 in the plane (bolyai_7: bn ∥ am, cp ∥ am ⇒ bn ∥ cp; bolyai_7_mid when am is in the middle) — A1–A9 and A11; and in space (bolyai_7_space, three lines not in one plane) — A1–A8, A11, Upper3 and Normal3"),
     ("V.2","stated","Moto itaque bcd circa bc, donec ipsam am prima vice deserat — MACHINE-CHECKED without motion: Bolyai/Absolute.lean replaces the turning by two facts of space, two planes with a common point have a second one (planes_meet, from Normal3) and a plane has two sides (tsp_parity)")],
 8: [("III","stated","cum mabn ≡ macp — MACHINE-CHECKED: Bolyai/Absolute.lean proves §8 (bolyai_8: if bn ∥ cq with cbn ≡ bcq, the perpendicular am at the midpoint a of bc is parallel to bn); every point of am is equidistant from b and c (isosceles), A1–A9 with no continuity")],
 9: [("I.s","stated","sectio … abf et amp — a plane theorem proved through space"),
     ("MOT","stated","abf in abm ponatur (a et b manentibus) — MACHINE-CHECKED without motion: Bolyai/Absolute.lean proves §9 in a space geometry (bolyai_9: the half-plane through am perpendicular to mab meets the half-plane |nb|e when ace is acute); the turning of abf into abm is replaced by a congruent copy of the triangle abf (l11_15, SAS) — A1–A8 and the dimension-3 axioms Normal3, Upper3, no continuity"),
     ("II","stated","af intra bn terminari — MACHINE-CHECKED: af < ac (per_lt: a leg is shorter than the hypotenuse) and ac is the shortest distance to bn (per_le), so the copied ray bf' lies inside abn")],
 10: [("I.s","stated","mab et mac aut angulum efficiunt, aut in plano sunt"),
      ("III","stated","tbgn ≡ tgcp; fb = fa = fc — MACHINE-CHECKED: Bolyai/Absolute.lean proves §10 (bolyai_10: bn ≏ am, cq ≏ am ⇒ bn ≏ cq); fb = fa = fc gives the parallel in the plane bisecting bc (omega_in_plane), and tbgn ≡ tgcp is par_cong_angle — A1–A8, A11, Upper3 and Normal3"),
      ("V.2","stated","the bisecting planes qdf and ers meet, by §9 — the condition §9 needs is not stated; in the Lean proof this step is derived from §9, used twice (bisectMeet_of_right); of the two right-angle cases, where §9's acute angle is missing, one cannot occur (no_perp_bisect); the other — the planes am·b and am·c perpendicular, on F a right angle at a — is a real gap: no use of §9 reaches it, and on F it is Euclid's axiom, which §21 cannot supply (§21 rests on §12 and §20, hence on §10 itself). MACHINE-CHECKED without it: Bolyai/Absolute.lean proves bisectMeetRight_holds — the conclusion does not depend on the base point, and arguing from other points of F (planePerp_same, planePerp_apart, corr_off3) avoids the right angle; A1–A8, A11, Upper3 and Normal3")],
 11: [("I.s","stated","sectio … cum quovis plano rectam am complectente — MACHINE-CHECKED: Bolyai/Absolute.lean defines F (FSurf) and L (LCurve) and proves that each parallel to am carries exactly one point of F (bolyai_11; corr_unique, A1–A9 and A11)"),
      ("MOT","stated","per L circa am revolutum, F describi")],
 12: [("III","stated","inter omnes axes ipsius L, ≏ est — MACHINE-CHECKED: Bolyai/Absolute.lean proves §12 (bolyai_12, bolyai_12_L: F and L are the same from any axis bn), from §10 and §11")],
 13: [("III","stated","Δebg ≡ Δeaf — MACHINE-CHECKED: Bolyai/Absolute.lean proves §13 (bolyai_13) and §14 (bolyai_14) in the plane; Δebg ≡ Δeaf is strip_reflect, the copying of mfrs ≡ pcdq is par_cong — A1–A9 and A11 (§4 holds outright, by angle_cont); in space, for pairs in any planes (bolyai_13_space, bolyai_14_space: the pair is copied into the other plane by par_copy3, par_cong3) — A1–A8, A11, Upper3 and Normal3"),
      ("V.1","stated","ita porro, usquequo fk = vel prima vice > fr fiat — the Archimedean step; in the Lean proof replaced by Dedekind continuity A11 (strip_ray: strips narrow and double, so the cut point and its double are good)")],
 14: [],
 15: [("IV","stated","hypothesi veritatis Axiomatis Euclidei XI insistens dicatur Σ — MACHINE-CHECKED: Bolyai/Absolute.lean proves that ℝ² satisfies every absolute axiom (Tarski A1–A9, A11) and Axiom XI (euclid_isSigma): Σ has a model"),
      ("¬IV","stated","hypothesi contrariae superstructum sit S — MACHINE-CHECKED: Bolyai/Absolute.lean proves that the hyperboloid satisfies every absolute axiom and not Axiom XI (hyper_isS): S has a model; hence Axiom XI is independent (axiomXI_not_provable, axiomXI_not_refutable)")],
 16: [("IV","stated","erit in Σ bam + abn = 2bam = 2R — MACHINE-CHECKED in the plane: Bolyai/Absolute.lean proves bolyai_16_sigma (L is the perpendicular to am), via §13 and per_of_supp"),
      ("¬IV","stated","In S vero nulla 3 puncta … in recta sunt — MACHINE-CHECKED for L in the plane (bolyai_16_S, via §14 and §7); for F in space too (bolyai_16_S3, via §13–§14 in space)"),
      ("II","stated","aliquis axium … intra duos reliquos cadit")],
 17: [("I.s","stated","quodvis planum ad axem am … secat ipsum F in peripheria circuli — MACHINE-CHECKED in S: Bolyai/Absolute.lean proves bolyai_17 (points of F with one foot o on am are equally far from o) and its converse bolyai_17_conv, with foot_unique3 (one perpendicular ray holds at most one point of F, by §16-S in space)"),
      ("MOT","stated","Revolvatur F circa bn … ita sibi congruere poterit, ut a in b cadat — MACHINE-CHECKED: Bolyai/Absolute.lean proves bolyai_17_turn (F turns about any of its axes bn: a point of F turned about bn stays in F, via corr_copy3 and §12) and bolyai_17_slide ('a in b cadat': the half-turn about the perpendicular to ab at its midpoint in the plane of am and b — a motion of space, ReflectL — takes a to b and F onto F, via reflectL_corr and §12)")],
 18: [("¬IV","stated","sectio cum F in S peripheria circuli est (relies on §16, S part) — MACHINE-CHECKED: Bolyai/Absolute.lean proves bolyai_18 (a point of the plane is in F exactly when it is as far from h as a — h the foot of a on the common axis fs of the bisecting planes)"),
      ("I.s","stated","Plana … rectas ab, ac ⊥riter bisecantia se mutuo secant"),
      ("MOT","stated","revolvatur fah circa fs — replaced by §17 about the axis fs (§12)")],
 19: [("¬IV","stated","est in S tangens ipsius L"),
      ("II","stated","L in bt praeter b nullo puncto gaudet — MACHINE-CHECKED in S: Bolyai/Absolute.lean proves bolyai_19, bolyai_19_F (via §14 in space and per_not_lta3); that every other ray bq inside tbn meets L (Bolyai via §18) is MACHINE-CHECKED in the plane from one perpendicular to bq that misses bn (perp_miss_corr, A1–A9 and A11, no S: the limiting perpendicular limit_perp from Dedekind, then a reflection in it and §7); and in S such a perpendicular exists (perp_misses_S: Legendre's defect argument — defects double, defect_doubling; S gives a positive one, seed_defect via far_angle; Archimedes for angles, angle_dbl_bound), so bolyai_19_S proves the second half outright in S (A1–A9, A11)")],
 20: [("I.s","stated","Per quaevis 2 puncta in F linea L determinatur — MACHINE-CHECKED: Bolyai/Absolute.lean proves bolyai_20 (the plane through am and b holds bn, and every plane through a, m, b has the same points); the angle of two planes along their common line is the same at every point of it (dihedral_const), so the angle of two L-lines is the dihedral angle")],
 21: [("I.s","stated","amp, bnd secant se invicem … atque F secat eorundem sectionem — the planes are said to meet by §9, but §9 as stated needs one of them perpendicular to the plane mabn of the axes (map ⊥ mab); for two arbitrary L-lines the reduction to that case is not given. MACHINE-CHECKED, first for interior angles that are not obtuse: Bolyai/Absolute.lean proves bolyai_9_gen (§9 for any two parallels: par_start3, dihedral_move, perp_plane_char), bolyai_21_right (one angle right) and bolyai_21_acute (both acute: the plane of a's L-line separates b from the point c of the right case) — A1–A8, A11, Upper3, Normal3. The obtuse case comes with the next step, once F is known to be Euclid's plane (bolyai_21_F, Bolyai/EuclidF.lean)"),
      ("II","stated","summam internorum < 2R … se mutuo secant"),
      ("III","implicit","omnia, quae in Geometria Trigonometriaque (plana) asseruntur, absolute constare in F — F with L-lines must satisfy all plane axioms (a MODEL argument). Bolyai proves Axiom XI on F and leaves the other axioms unmentioned (1977 commentary agrees: not gone into in detail). MACHINE-CHECKED: Bolyai/EuclidF.lean proves that F, with its L-lines, satisfies all of Tarski's axioms of the plane, Axiom XI included (bolyai_21_F), from A1–A8, A11, Upper3 and Normal3. Before that, Bolyai/Sec21Horosphere.lean checked it in the hyperboloid model"),
      ("AN","stated","peripheria … = 2πr, ⊙r (in F) = πr²")],
 22: [("MOT","stated","feratur prius juxta ab, tum juxta ba semper porro in infinitum"),
      ("III","stated","bn ≏ am et ac = bd — MACHINE-CHECKED: Bolyai/Absolute.lean proves corr_shift (by the half-turn swapping a and b, corr_halfturn) and bolyai_22 (the path of c along L is exactly L of cm) — A1–A8, A11, Upper3, Normal3")],
 23: [("V.1","stated","si … ac al = n.cd, erit quoque ae = n.ef — the equal steps (ab = be ⇒ cd = df) are MACHINE-CHECKED: Bolyai/Absolute.lean proves bolyai_23 (the half-turn about bn takes a to e and c to f; the chord fixes the angle, corr_angle_eq); the ratio of any two arcs is bolyai_23_ratio in Bolyai/Measure.lean"),
      ("V.2","implicit","manifesto etiam pro ab, ae, dc incommensurabilibus")],
 24: [("AN","stated","X = Y^(x/y) — exponential function"),
      ("V.2","implicit","Idem ad casum incommensurabilitatis … facile extenditur"),
      ("IV","stated","in Σ … X = 1"),
      ("¬IV","stated","in S vero X > 1")],
 25: [("I.s","stated","Secet F ipsius cp rectas … et fascias — the figure is MACHINE-CHECKED: Bolyai/Absolute.lean proves bolyai_25 (cb ⊥ ambn, planes through cb ⊥ ambn so cde = R, F of cp meets bn and am, ced = cab) — A1–A8, A11, Upper3, Normal3"),
      ("AN","stated","○ac : ○bc = 1 : sin cab — sine as a function, circumference as a length — MACHINE-CHECKED for every triangle, in Σ and in S: bolyai_25_abs in Bolyai/Sine.lean")],
 26: [("I.s","stated","ced ⊥ ad sphaerae radium oa"),
      ("AN","stated","sin ac : sin bc = 1 : sin a")],
 27: [("MOT","stated","feratur cab juxta ab; Revoluto bacd circa ac"),
      ("AN","stated","Quovis laterum … ad limitem o tendente … ○ab — circumference as limit of polygons"),
      ("V.1","implicit","Remoto ac a bd in infinitum")],
 28: [("AN","stated","X = sin u : sin v")],
 29: [("¬IV","stated","erit in S, Y = cot ½u — MACHINE-CHECKED from the axioms, by Bolyai's Fig. 14: bolyai_29 in Bolyai/Measure.lean, bolyai_29_S in Bolyai/Free.lean; and in the hyperboloid model (Bolyai/Sec29Parallel.lean)"),
      ("AN","stated","Y = cot ½u")],
 30: [("¬IV","stated","resolutionem problematis Trigonometriae planae in S"),
      ("AN","stated","limitem esse i / log nat I … I = e = 2,7182818…"),
      ("V.2","implicit","Crescat iam p … in infinitum — existence of the limit")],
 31: [("¬IV","stated","omnium Δlorum rectangulorum … resolutionem … in S — MACHINE-CHECKED from the axioms: I, II, III are bolyai_31 in Bolyai/Measure.lean and bolyai_31_S in Bolyai/Free.lean, cot α cot β = cosh(c/i) is in bolyai_32_line (Bolyai/Sine.lean); and in the hyperboloid model (Bolyai/Sec31RightTriangle.lean)"),
      ("AN","stated","(e^(c/i) − e^(−c/i)) … hyperbolic functions")],
 32: [("¬IV","stated","modum problemata in S resolvendi"),
      ("AN","stated","dz, dx … limes … per integrationem"),
      ("I.s","stated","Superficies quoque corporum … soliditas sphaerae"),
      ("IV","stated","limitem, crescente i in infinitum, exprimere quantitatem plane pro Σ")],
 33: [],
 34: [("III","stated","○ed : ○ab = 1 : sin z"),
      ("V.2","stated","Descriptus igitur quadrans … gaudebit puncto aliquo b vel o cum bd communi — circle–line intersection")],
 35: [("¬IV","stated","Si fuerit S reipsa"),
      ("V.2","stated","ab = ac tam parvum (per §19), ut … abn > angulo dato"),
      ("II","stated","fr secat ep")],
 36: [("I.s","stated","sectio ipsius cp … cum mab; data duo plana pcq, mab")],
 37: [("I.s","stated","omnes constructiones … quae in Σ in plano fiunt, hoc modo in F absque XI. Axiomate perfici posse"),
      ("III","stated","db = da, et am ≏ bn")],
 38: [("¬IV","stated","fiat (per §35) in S"),
      ("AN","stated","sin nbq = 1/e")],
 39: [("II","stated","Sive in ag … ceciderit … sive non"),
      ("III","stated","Δdec ≡ Δbea … aequalitas eorum (uti apud Euclidem) — Δdec ≡ Δbea and ec = ea are MACHINE-CHECKED: Bolyai/Absolute.lean proves bolyai_39 (A1–A8); the equality of the areas is bolyai_39_area in Bolyai/Midline.lean")],
 40: [("II","stated","si vero bd ipsum mn non secuerit"),
      ("III","stated","Δabc = Δabf")],
 41: [("III","stated","Δabk = Δabc = Δdef"),
      ("¬IV","stated","In S converti quoque theorema potest")],
 42: [("V.1","stated","Δabc = mp, Δdef = np"),
      ("V.2","implicit","Ad casum incommensurabilitatis … extendi facile patet"),
      ("AN","stated","excessus … = z p² / 4π² (sphere)")],
 43: [("¬IV","stated","area Δli rectilinei in S — MACHINE-CHECKED from the axioms: Bolyai/Area.lean proves area = i² · defect for every triangle (bolyai_43), the circle area of §32.IV and that eight triangles (R, ½R, ¼R) are as large as a circle, both πi² (bolyai_43_circle); the construction is bolyai_quadrature_S in Bolyai/Free.lean. Also in the hyperboloid model (Bolyai/Sec43Area.lean)"),
      ("AN","stated","limes absolutus areae triangulorum … = πi²"),
      ("NT","stated","numerus primus formae 2^m + 1 … per theoriam polygonorum ill. GAUSS")],
}

# Is the STATEMENT of the section about the plane (P) or about space (Sp)?
# Used to find plane theorems whose proofs leave the plane.
STATEMENT_DIM = {
 1:"P",2:"P",3:"P",4:"P",5:"P",6:"P",7:"Sp",8:"P",9:"P",10:"Sp",11:"Sp",12:"Sp",13:"P",14:"P",
 15:"-",16:"Sp",17:"Sp",18:"Sp",19:"P",20:"Sp",21:"Sp",22:"P",23:"P",24:"P",25:"P",26:"Sp",
 27:"P",28:"P",29:"P",30:"P",31:"P",32:"Sp",33:"-",34:"P",35:"P",36:"Sp",37:"Sp",38:"P",
 39:"P",40:"P",41:"P",42:"P",43:"P",
}

# Which branch of a Σ/S branch section a citation uses ("Σ", "S"); default = its absolute part.
EDGE_PART = {
 (18, 16): "S",   # §18 uses "in S no 3 points of F collinear"
 (20, 16): "Σ",   # §20: "cum ex §§16 et 19 L ⊥ ad omnes suos axes" — §16 gives Σ, §19 gives S
}

# Places where one case is passed over in silence (found while checking the footprint).
# severity: "trivial-unstated" = one case omitted because it is trivial (not a logical error)
GAP_SEVERITY = {20: "trivial-unstated", 25: "trivial-unstated"}

GAPS = {
 20: "First claim ('Per quaevis 2 puncta in F linea L determinatur', citing §11 and §18) is argued only for S; "
     "in Σ, F is a plane (§16) and it is trivial. The second claim does cite both cases (§16 for Σ, §19 for S).",
 25: "Uses §18 (plane sections of F are circles — an S statement) for ○ec : ○dc = ○ac : ○bc; in Σ, F is a plane "
     "and the step is trivial (X = 1, ordinary sine law), but it is not said. The 1977 commentary sees no hidden assumption here. "
     "MACHINE-CHECKED (Lean 4 + Mathlib, Bolyai/Sec25Sigma.lean): in Σ the feet e, d of F are a, b, and §25 reduces to the Euclidean sine law. From the axioms, for Σ and S together: bolyai_25_abs in Bolyai/Sine.lean.",
}

# Inside a branch section: citations that serve only one branch (not its absolute part).
BRANCH_EDGE_SCOPE = {
 (41, 31): "S",   # §41: "In S converti quoque theorema potest … (ex §31)"
}

# Notes from the 1977 Hungarian edition's commentary, as summarised by the user (paraphrase).
COMMENTARY = {
 1:  "Reading of §1 confirmed: the boundary parallel is obtained by turning bc until it first stops meeting am (continuity).",
 21: "Euclidean geometry on the parasphere follows once every Euclidean axiom is checked in this model; the commentary does not go into every detail. (User: the 5th is the one Bolyai proves himself.)",
 25: "No hidden assumption pointed out.",
}
