import Bolyai.Solid

/-!
# The solid under a figure of F (§32, end of V)

`LFrame.bolyai_32_F`: in S, for a triangle of area p on the surface F of a ray am,
* the parallel surface at the depth x, cut out by the axes, has the area e^{−2x/i} p (`surfF_eq`);
* the solid that the axes fill down to the depth q has the volume ½pi(1 − e^{−2q/i}) (`volF_eq`);
* as q grows this tends to ½pi, the space between p and its axes.

Volume is taken by its properties, as for the columns on a plane (`IsVolF`, compare `IsVol`), and
such a volume exists (`volF_exists`).  Small distances on F are measured by chords.

F is Euclid's plane (§21), so this needs the area of Σ, which is new here:
* `hgt_lin`: over one arm of an acute angle the height is proportional to the hypotenuse;
* `side_hgt`, `sigma_isArea`: side times height is the same for the three sides of a triangle, and
  half of it is an area;
* `right_cut`, `sigma_factor`: any two areas are proportional.

* `arc_chord`: the arc of an L-line is 2i sinh of half its chord; `LFrame.F_arc_add`: arcs add
  along the lines of F.  Together they give the area on F (`F_area`).
* `under_chord`: sinh ½x′y′ = e^{−x/i} sinh ½xy (units of i) for x′, y′ at the depth x.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Σ: rectangles and right triangles -/

section SigmaArea

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) (F : G.Frame) (hS : ¬ G.SPar)
include ax h9 hS

/-- In Σ a quadrilateral with right angles at o, w and equal legs is a rectangle. -/
theorem rect {A O W B : P} (q : Quad G A O W B) : G.Cong A B O W ∧ G.Per O A B ∧ G.Per A B W := by
  have e := sigma_summit ax h9 hS q
  have d : G.Cong A W B O := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 q.pO (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q.pW) (by have := q.e; cg ax this) (ax.h1 _ _)
  exact ⟨e, per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 q.pO ⟨ax.h1 _ _, by cg ax d, by cg ax e⟩,
    per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 q.pW ⟨by cg ax e, by cg ax d, ax.h1 _ _⟩⟩

omit h9 hS in
/-- A leg of a given length, perpendicular to a line on a given side. -/
theorem leg {U V Z X Y : P} (n : ¬ G.Col U V Z) (hXY : X ≠ Y) :
    ∃ A, G.Per V U A ∧ G.Cong U A X Y ∧ G.OS U V Z A := by
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n
  have hQ : Q ≠ U := fun e => by
    obtain ⟨_, -, t⟩ := oQ; exact t.1 (by rw [e]; exact cll ax _ _)
  obtain ⟨A, oA, eA⟩ := LFrame.ray_pt ax hQ hXY
  exact ⟨A, per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ) hQ (by
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oA; cp ax this)), eA, os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ (cll ax _ _) (out_symm oA)⟩

omit h9 hS in
/-- The foot of a perpendicular is unique. -/
theorem foot_one {U V X H H' : P} (c1 : G.Col U V H) (c2 : G.Col U V H')
    (p1 : ∀ W, G.Col U V W → G.Per W H X) (p2 : ∀ W, G.Col U V W → G.Per W H' X) : H = H' := by
  exact per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p1 H' c2)) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p2 H c1))

omit h9 hS in
/-- One right angle at the foot gives all. -/
theorem foot_all {U V W X H : P} (hUV : U ≠ V) (cH : G.Col U V H) (cW : G.Col U V W) (hW : W ≠ H)
    (p : G.Per W H X) : ∀ Y, G.Col U V Y → G.Per Y H X := fun _ cY =>
  per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p hW (c3 ax hUV cH cW cY)

/-- Three right angles make a rectangle, in Σ. -/
theorem lambert_eq {A C D R : P} (p1 : G.Per A C D) (p2 : G.Per C D R) (p3 : G.Per D R A)
    (os : G.OS C D A R) : G.Cong C A D R := by
  obtain ⟨_, t1, t2⟩ := id os
  have hRD := (ncne ax t2.1).2.2.symm
  have hCA := (ncne ax t1.1).2.1
  obtain ⟨R', oR, eR⟩ := LFrame.ray_pt ax hRD hCA
  have cR := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oR
  have pR : G.Per C D R' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2) hRD (by cp ax cR))
  have q : Quad G A C D R' := ⟨p1, pR, cong_symm ax.h1 ax.h2 eR, os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os (crr ax _ _) (out_symm oR)⟩
  obtain ⟨-, -, p4⟩ := rect ax h9 hS q
  have e := foot_one ax (X := A) (crr ax _ _) (by cp ax cR)
    (foot_all ax hRD.symm (crr ax _ _) (cll ax _ _) hRD.symm p3)
    (foot_all ax hRD.symm (by cp ax cR) (cll ax _ _) oR.1.symm (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p4))
  rw [e]; exact cong_symm ax.h1 ax.h2 eR

/-- In Σ the acute angles of a right triangle make a right angle. -/
theorem right_sum {A H O : P} (n : ¬ G.Col A H O) (p : G.Per A H O) :
    ang ax Φ H A O + ang ax Φ A O H = 1 := by
  obtain ⟨B, pB, eB, os⟩ := leg ax (U := O) (V := H) (Z := A) (fun k => n (by cp ax k)) (ncne ax n).1.symm
  have q : Quad G A H O B := ⟨p, pB, cong_symm ax.h1 ax.h2 eB, os_swap ax.h3 ax.h4 ax.h6 ax.h7 os⟩
  obtain ⟨e, -, -⟩ := rect ax h9 hS q
  obtain ⟨-, n2, -, s, -⟩ := right_quad ax h9 Φ q.pO q.pW q.os
  have r := ang_cong ax Φ (X := H) (Y := A) (Z := O) (X' := B) (Y' := O) (Z' := A)
    (fun k => n (by cp ax k)) (by cg ax eB) (ax.h1 _ _) (by cg ax e)
  have c1 := ang_comm ax Φ (X := A) (Y := O) (Z := H) (fun k => n (by cp ax k))
  have c2 := ang_comm ax Φ (X := A) (Y := O) (Z := B) (fun k => n2 (by cp ax k))
  linarith

omit hS in
/-- Right triangles with equal hypotenuses and an equal angle have equal opposite legs. -/
theorem hyp_ang {X H Y X' H' Y' : P} (n : ¬ G.Col X H Y) (p : G.Per X H Y) (n' : ¬ G.Col X' H' Y')
    (p' : G.Per X' H' Y') (e : G.Cong X Y X' Y') (a : ang ax Φ H X Y = ang ax Φ H' X' Y') :
    G.Cong H Y H' Y' := by
  have hXH := (ncne ax n).1
  have hXH' := (ncne ax n').1
  obtain ⟨R, oR, eR⟩ := LFrame.ray_pt ax hXH'.symm hXH
  have cR := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oR
  have nR : ¬ G.Col X' R Y' := fun k => n' (c3 ax oR.1.symm (cll ax _ _) cR k)
  have a' := ang_out ax Φ (X := H') (Y := X') (Z := Y') (fun k => n' (by cp ax k)) oR
    (orefl ax (ncne ax n').2.1.symm)
  have g := sas ax h9 Φ (X := H) (Y := X) (Z := Y) (X' := R) (Y' := X') (Z' := Y')
    (fun k => n (by cp ax k)) nR (a.trans a') (cong_symm ax.h1 ax.h2 eR) e
  have pR : G.Per X' R Y' := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 p ⟨cong_symm ax.h1 ax.h2 eR, e, g⟩
  have q : R = H' := foot_one ax (X := Y') (by cp ax cR) (crr ax _ _)
    (foot_all ax hXH' (by cp ax cR) (cll ax _ _) oR.1.symm pR)
    (foot_all ax hXH' (crr ax _ _) (cll ax _ _) hXH' p')
  rw [← q]; exact g

/-! ### Σ: the height is proportional to the hypotenuse -/

open Classical in
omit h9 hS in
/-- The distance of x from the line uv. -/
noncomputable def hgt (X U V : P) : ℝ :=
  if q : ∃ H, G.Col U V H ∧ ∀ W, G.Col U V W → G.Per W H X then F.len ax (Classical.choose q) X else 0

omit h9 hS in
theorem hgt_eq {X U V H : P} (cH : G.Col U V H) (p : ∀ W, G.Col U V W → G.Per W H X) :
    hgt ax F X U V = F.len ax H X := by
  have q : ∃ H, G.Col U V H ∧ ∀ W, G.Col U V W → G.Per W H X := ⟨H, cH, p⟩
  unfold hgt
  split
  · rename_i q'
    rw [foot_one ax (Classical.choose_spec q').1 cH (Classical.choose_spec q').2 p]
  · exact absurd q ‹_›

omit h9 hS in
theorem foot_ex (X U V : P) : ∃ H, G.Col U V H ∧ ∀ W, G.Col U V W → G.Per W H X := by
  by_cases k : G.Col U V X
  · exact ⟨X, k, fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W X⟩
  · exact perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k

omit h9 hS in
/-- The distance depends on the line only. -/
theorem hgt_line {X U V U' V' : P} (hUV : U ≠ V) (hUV' : U' ≠ V') (c1 : G.Col U V U')
    (c2 : G.Col U V V') : hgt ax F X U V = hgt ax F X U' V' := by
  obtain ⟨H, cH, p⟩ := foot_ex ax X U V
  have back : ∀ W, G.Col U' V' W → G.Col U V W := fun W k =>
    c3 ax hUV' (c3 ax hUV c1 c2 (cll ax _ _)) (c3 ax hUV c1 c2 (crr ax _ _)) k
  rw [hgt_eq ax F cH p, hgt_eq ax F (c3 ax hUV c1 c2 cH) (fun W k => p W (back W k))]

omit h9 hS in
/-- Congruent figures have equal heights. -/
theorem hgt_congr {X U V X' U' V' : P} (hUV : U ≠ V) (e1 : G.Cong U V U' V') (e2 : G.Cong U X U' X')
    (e3 : G.Cong V X V' X') : hgt ax F X U V = hgt ax F X' U' V' := by
  obtain ⟨H, cH, p⟩ := foot_ex ax X U V
  have hUV' : U' ≠ V' := fun e => hUV (by rw [e] at e1; exact ax.h3 _ _ _ e1)
  obtain ⟨H', g⟩ := l4_14 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cH e1
  have k := l4_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cH g e2 e3 hUV
  have cH' := col_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cH g
  have p' : ∀ W, G.Col U' V' W → G.Per W H' X' := by
    by_cases h : U = H
    · have hV : V ≠ H := fun e => hUV (h.trans e.symm)
      have hV' : V' ≠ H' := fun e => hV (by
        have := g.2.2; rw [e] at this; exact ax.h3 _ _ _ this)
      exact foot_all ax hUV' cH' (crr ax _ _) hV' (per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (p V (crr ax _ _)) ⟨g.2.2, e3, k⟩)
    · have hU' : U' ≠ H' := fun e => h (by
        have := g.2.1; rw [e] at this; exact ax.h3 _ _ _ this)
      exact foot_all ax hUV' cH' (cll ax _ _) hU' (per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (p U (cll ax _ _)) ⟨g.2.1, e2, k⟩)
  rw [hgt_eq ax F cH p, hgt_eq ax F cH' p', F.len_cong ax k]

/-- Heights over one arm of an acute angle add up with the hypotenuses. -/
theorem hgt_add {A B X Y Z : P} (n : ¬ G.Col A B X) (lt : ang ax Φ X A B < 1) (b : G.Bet A X Y)
    (hXY : X ≠ Y) (oZ : G.Out A Z X) (eZ : G.Cong A Z X Y) :
    hgt ax F Y A B = hgt ax F X A B + hgt ax F Z A B := by
  obtain ⟨hAB, hAX, hBX⟩ := ncne ax n
  have cXY : G.Col A X Y := Or.inl b
  have hAY : A ≠ Y := fun e => hAX (by rw [← e] at b; exact ax.h6 _ _ b)
  have oY : G.Out A Y X := out_symm (obet ax b hAX.symm)
  have nY : ¬ G.Col A B Y := fun k => n (c3 ax hAY (cll ax _ _) (by cp ax k) (by cp ax cXY))
  have cZ := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oZ
  have nZ : ¬ G.Col A B Z := fun k => n (c3 ax oZ.1.symm (cll ax _ _) (by cp ax k) (by cp ax cZ))
  have hB := orefl ax hAB.symm
  have aY : ang ax Φ Y A B = ang ax Φ X A B := (ang_out ax Φ (fun k => n (by cp ax k)) oY hB).symm
  have aZ : ang ax Φ Z A B = ang ax Φ X A B := (ang_out ax Φ (fun k => n (by cp ax k)) oZ hB).symm
  obtain ⟨C, cC, pC⟩ := foot_ex ax X A B
  obtain ⟨D, cD, pD⟩ := foot_ex ax Y A B
  obtain ⟨E, cE, pE⟩ := foot_ex ax Z A B
  have oC := foot_out ax h9 Φ (fun k => n (by cp ax k)) lt cC pC
  have oD := foot_out ax h9 Φ (fun k => nY (by cp ax k)) (by rw [aY]; exact lt) cD pD
  have oE := foot_out ax h9 Φ (fun k => nZ (by cp ax k)) (by rw [aZ]; exact lt) cE pE
  have nC : ¬ G.Col A C X := fun k => n (c3 ax oC.1.symm (cll ax _ _) (by cp ax cC) k)
  have nD : ¬ G.Col A D Y := fun k => nY (c3 ax oD.1.symm (cll ax _ _) (by cp ax cD) k)
  have nE : ¬ G.Col A E Z := fun k => nZ (c3 ax oE.1.symm (cll ax _ _) (by cp ax cE) k)
  have hDY := (ncne ax nD).2.2
  have hCD : C ≠ D := fun e => by
    have q1 := pC A (cll ax _ _)
    have q2 := pD A (cll ax _ _)
    rw [← e] at q2
    have k := per_per_col ax.h1 ax.h2 ax.h3 ax.h5 ax.h6 h9 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q1) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q2) oC.1
    exact nC (c3 ax hXY (by cp ax cXY) (by cp ax k) (cll ax _ _))
  -- the right angle at d, cut by dx
  have nDX : ¬ G.Col D A X := fun k => n (c3 ax oD.1.symm (cll ax _ _) (by cp ax cD) (by cp ax k))
  have nADY : ¬ G.Col D A Y := fun k => nD (by cp ax k)
  have r1 := ang_right ax h9 Φ (pD A (cll ax _ _)) oD.1.symm hDY.symm
  have s1 := ang_split ax h9 Φ nADY b hAX.symm hXY
  have q1 := Φ.ameas_pos ax h9 nDX
  have nDXY : ¬ G.Col D X Y := fun k => nADY (by
    have := c3 ax hXY (by cp ax cXY) (by cp ax k) (crr ax X Y); cp ax this)
  have r2 := right_sum ax h9 Φ hS nD (pD A (cll ax _ _))
  have q2 := Φ.ameas_pos ax h9 nD
  have e1 := ang_out ax Φ (X := A) (Y := Y) (Z := D) (X' := X) (Z' := D) (fun k => nD (by cp ax k))
    (obet ax (bs ax b) hXY) (orefl ax hDY)
  simp only [ang] at *
  obtain ⟨R, bR, hRD, hRY, p1, p2⟩ := altitude ax h9 Φ (A := X) (B := D) (C := Y)
    (fun k => nDXY (by cp ax k)) (by simp only [ang]; linarith) (by simp only [ang]; linarith)
  have cR : G.Col D Y R := by cb ax bR
  have oR := obet ax bR hRD
  -- the rectangle c d r x
  have os : G.OS C D X R := by
    have o1 : G.OS A B X Y := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n) (cll ax _ _) (out_symm oY)
    exact os_sameline ax hAB hCD cC cD (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o1 cD (out_symm oR))
  have pCD : G.Per C D R := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pD C cC)) hDY.symm (by cp ax cR))
  have f1 := lambert_eq ax h9 hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pC D cD)) pCD p1 os
  -- the triangles x r y and a e z
  have nR : ¬ G.Col X R Y := fun k => nDXY (c3 ax hRY (by cp ax cR) (by cp ax k) (crr ax _ _))
  have r3 := right_sum ax h9 Φ hS nR (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2)
  have e2 := ang_out ax Φ (X := X) (Y := Y) (Z := D) (X' := X) (Z' := R) (fun k => nDXY (by cp ax k))
    (orefl ax hXY) (obet ax (bs ax bR) hRY)
  have e3 := ang_out ax Φ (X := Z) (Y := A) (Z := B) (X' := Z) (Z' := E) (fun k => nZ (by cp ax k))
    (orefl ax oZ.1) oE
  have e4 := ang_out ax Φ (X := Y) (Y := A) (Z := B) (X' := Y) (Z' := D) (fun k => nY (by cp ax k))
    (orefl ax hAY.symm) oD
  have c4 := ang_comm ax Φ (X := Y) (Y := A) (Z := D) (fun k => nD (by cp ax k))
  have c5 := ang_comm ax Φ (X := Z) (Y := A) (Z := E) (fun k => nE (by cp ax k))
  have f2 := hyp_ang ax h9 Φ nR (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2) nE (pE A (cll ax _ _)) (cong_symm ax.h1 ax.h2 eZ)
    (by simp only [ang] at *; linarith)
  rw [hgt_eq ax F cC pC, hgt_eq ax F cD pD, hgt_eq ax F cE pE, F.len_add ax bR,
    F.len_cong ax f1, F.len_cong ax f2]

omit h9 hS in
/-- The point of a ray at a given length. -/
theorem ray_len {A B : P} (hAB : A ≠ B) {t : ℝ} (ht : 0 < t) :
    ∃ X, G.Out A X B ∧ F.len ax A X = t := by
  obtain ⟨-, l0⟩ := LFrame.eqFoot_spec ax F ht.le
  have h : F.O ≠ LFrame.eqFoot ax F t := fun e => by rw [← e, F.len_self ax] at l0; linarith
  obtain ⟨X, oX, eX⟩ := LFrame.ray_pt ax hAB.symm h
  exact ⟨X, oX, (F.len_cong ax eX).trans l0⟩

omit h9 hS in
/-- On a ray the points are ordered by their lengths. -/
theorem ray_bet {A B X Y : P} (oX : G.Out A X B) (oY : G.Out A Y B)
    (h : F.len ax A X ≤ F.len ax A Y) : G.Bet A X Y := by
  rcases (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oX (out_symm oY)).2.2 with b | b
  · exact b
  · have a := F.len_add ax b
    have : Y = X := (F.len_eq_zero_iff ax).1 (_root_.le_antisymm (by linarith) (F.len_nonneg ax _ _))
    rw [this]; exact betr ax _ _

omit h9 hS in
theorem hgt_pos {X U V : P} (n : ¬ G.Col U V X) : 0 < hgt ax F X U V := by
  obtain ⟨H, cH, p⟩ := foot_ex ax X U V
  rw [hgt_eq ax F cH p]
  exact F.len_pos ax (fun e => n (by rw [← e]; exact cH))

/-- **In Σ the height over one arm of an acute angle is proportional to the hypotenuse.** -/
theorem hgt_lin {A B X Y : P} (n : ¬ G.Col A B X) (lt : ang ax Φ X A B < 1) (oY : G.Out A Y X) :
    hgt ax F Y A B * F.len ax A X = hgt ax F X A B * F.len ax A Y := by
  have hAX := (ncne ax n).2.1
  classical
  let pt : ℝ → P := fun t => if h : 0 < t then Classical.choose (ray_len ax F hAX h) else A
  have pts : ∀ {t : ℝ}, 0 < t → G.Out A (pt t) X ∧ F.len ax A (pt t) = t := fun {t} h => by
    have e : pt t = Classical.choose (ray_len ax F hAX h) := dite_eq_left h
    rw [e]; exact Classical.choose_spec (ray_len ax F hAX h)
  have pte : ∀ {Z : P}, G.Out A Z X → pt (F.len ax A Z) = Z := fun {Z} o => by
    have p := pts (F.len_pos ax o.1.symm)
    exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p.1 (out_symm o)) ((F.cong_iff_len_eq ax).2 p.2)
  have off : ∀ {Z : P}, G.Out A Z X → ¬ G.Col A B Z ∧ ang ax Φ Z A B < 1 := fun {Z} o => by
    have cZ := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    refine ⟨fun k => n (c3 ax o.1.symm (cll ax _ _) (by cp ax k) (by cp ax cZ)), ?_⟩
    rw [← ang_out ax Φ (fun k => n (by cp ax k)) o (orefl ax (ncne ax n).1.symm)]; exact lt
  obtain ⟨x, hx⟩ : ∃ x, x = max (F.len ax A X) (F.len ax A Y) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact lt_max_of_lt_left (F.len_pos ax hAX)
  have lin := fun {y : ℝ} (hy : 0 < y) (hyx : y ≤ x) =>
    additive_linear (h := fun t => hgt ax F (pt t) A B) x0
      (fun y hy _ => hgt_pos ax F (off (pts hy).1).1)
      (fun y z hy hz _ => by
        have p1 := pts hy
        have p2 := pts hz
        have p3 := pts (show 0 < y + z by linarith)
        have b := ray_bet ax F p1.1 p3.1 (by rw [p1.2, p3.2]; linarith)
        have a := F.len_add ax b
        rw [p1.2, p3.2] at a
        have e : F.len ax (pt y) (pt (y + z)) = z := by linarith
        exact hgt_add ax h9 Φ F hS (off p1.1).1 (off p1.1).2 b
          (fun k => by rw [← k, F.len_self ax] at e; linarith) (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p2.1 (out_symm p1.1))
          ((F.cong_iff_len_eq ax).2 (p2.2.trans e.symm))) hy hyx
  have a1 := lin (F.len_pos ax hAX) (by rw [hx]; exact le_max_left _ _)
  have a2 := lin (F.len_pos ax oY.1.symm) (by rw [hx]; exact le_max_right _ _)
  simp only [pte (orefl ax hAX.symm), pte oY] at a1 a2
  rw [a1, a2]; ring

/-- Side times height is the same for two sides of a triangle, in Σ: the acute case. -/
theorem side_hgt_acute {A B C : P} (n : ¬ G.Col C B A) (lt : ang ax Φ A C B < 1) :
    F.len ax C B * hgt ax F A C B = F.len ax C A * hgt ax F B C A := by
  obtain ⟨hCB, hCA, hBA⟩ := ncne ax n
  obtain ⟨A0, oA, eA⟩ := LFrame.ray_pt ax hCA.symm hCB
  have cA := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oA
  have k := hgt_lin ax h9 Φ F hS n lt oA
  have e1 : hgt ax F A0 C B = hgt ax F B C A0 :=
    hgt_congr ax F hCB (cong_symm ax.h1 ax.h2 eA) eA (ax.h1 _ _)
  have e2 : hgt ax F B C A0 = hgt ax F B C A :=
    hgt_line ax F oA.1.symm hCA (cll ax _ _) (by cp ax cA)
  rw [e1, e2, F.len_cong ax eA] at k
  linarith

/-- **Side times height is the same for all sides of a triangle**, in Σ. -/
theorem side_hgt {A B C : P} (n : ¬ G.Col C B A) :
    F.len ax C B * hgt ax F A C B = F.len ax C A * hgt ax F B C A := by
  obtain ⟨Φ⟩ := aframe_exists ax
  obtain ⟨hCB, hCA, hBA⟩ := ncne ax n
  rcases lt_trichotomy (ang ax Φ A C B) 1 with lt | e | gt
  · exact side_hgt_acute ax h9 Φ F hS n lt
  · have p : G.Per A C B := by
      obtain ⟨U, pU, eU, oU⟩ := leg ax (U := C) (V := A) (Z := B) (fun k => n (by cp ax k)) hCB
      have hU : U ≠ C := fun h => hCB (by rw [h] at eU; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eU))
      have r := ang_right ax h9 Φ pU hCA.symm hU
      have nU : ¬ G.Col C A U := by obtain ⟨_, -, t⟩ := oU; exact t.1
      have g := sas ax h9 Φ (X := A) (Y := C) (Z := U) (X' := A) (Y' := C) (Z' := B) nU
        (fun k => n (by cp ax k)) (by rw [r, e]) (cong_refl ax.h1 ax.h2 _ _) eU
      exact per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 pU ⟨cong_refl ax.h1 ax.h2 _ _, g, eU⟩
    rw [hgt_eq ax F (cll ax C B) (foot_all ax hCB (cll ax _ _) (crr ax _ _) hCB.symm (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)),
      hgt_eq ax F (cll ax C A) (foot_all ax hCA (cll ax _ _) (crr ax _ _) hCA.symm p)]
    ring
  · obtain ⟨B', mB⟩ := reflect_exists ax.h1 ax.h2 ax.h4 C B
    obtain ⟨A', mA⟩ := reflect_exists ax.h1 ax.h2 ax.h4 C A
    have hB' := half_ne ax mB hCB.symm
    have hA' := half_ne ax mA hCA.symm
    have cB : G.Col C B B' := by cb ax mB.1
    have cA : G.Col C A A' := by cb ax mA.1
    have n' : ¬ G.Col C B' A := fun k => n (c3 ax hB'.symm (cll ax _ _) (by cp ax cB) k)
    have s := Φ.ameas_supp ax h9 (A := B) (B := C) (C := A) (D := B') n mB.1 hB'
    have c1 := ang_comm ax Φ (X := A) (Y := C) (Z := B) (fun k => n (by cp ax k))
    have r := side_hgt_acute ax h9 Φ F hS n' (by simp only [ang] at *; linarith)
    rw [← hgt_line ax F hCB hB'.symm (cll ax _ _) cB, ← F.len_cong ax mB.2, F.len_comm ax B C,
      hgt_line ax F hCA hA'.symm (cll ax _ _) cA,
      ← hgt_congr ax F (X := B) (U := C) (V := A) hCA (by have := mA.2; cg ax this)
        (by have := mB.2; cg ax this) (half_cong ax mA mB)] at r
    exact r

/-- **Half of side times height is an area**, in Σ. -/
theorem sigma_isArea : IsArea G (fun A B C => F.len ax B C * hgt ax F A B C / 2) := by
  have sw : ∀ {A B C : P}, B ≠ C → F.len ax B C * hgt ax F A B C = F.len ax C B * hgt ax F A C B :=
    fun h => by rw [F.len_comm ax, hgt_line ax F h h.symm (crr ax _ _) (cll ax _ _)]
  have cy : ∀ {A B C : P}, ¬ G.Col A B C →
      F.len ax B C * hgt ax F A B C = F.len ax A C * hgt ax F B A C := fun {A B C} n => by
    rw [sw (ncne ax n).2.2, sw (ncne ax n).2.1]
    exact side_hgt ax h9 F hS (fun k => n (by cp ax k))
  refine ⟨fun {A B C} k => ?_, fun {A B C} n => ?_, fun {A B C A' B' C'} n e1 e2 e3 => ?_,
    fun {A B C} n => ?_, fun {A B C} n => ?_, fun {A B C D} n b h1 h2 => ?_⟩
  · rw [hgt_eq ax F (X := A) (U := B) (V := C) (H := A) (by cp ax k)
      (fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W A), F.len_self ax]; ring
  · have p1 := F.len_pos ax (ncne ax n).2.2
    have p2 := hgt_pos ax F (X := A) (U := B) (V := C) (fun k => n (by cp ax k))
    change 0 < F.len ax B C * hgt ax F A B C / 2
    positivity
  · have hBC := (ncne ax n).2.2
    simp only [F.len_cong ax e3, hgt_congr ax F (X := A) hBC e3 (by cg ax e1) (by cg ax e2)]
  · rw [cy n, sw (ncne ax n).2.1]
  · rw [cy n]
  · have cD : G.Col B C D := by cb ax b
    have hBC := (ncne ax n).2.2
    change _ / 2 = _ / 2 + _ / 2
    rw [F.len_add ax b, hgt_line ax F hBC h1.symm (cll ax _ _) cD, hgt_line ax F h1.symm h2
      (by cp ax (crr ax B D)) (by cp ax cD)]
    ring

omit h9 hS in
/-- For a right triangle it is half the product of the legs. -/
theorem sigma_right {A C B : P} (n : ¬ G.Col A C B) (p : G.Per A C B) :
    F.len ax C B * hgt ax F A C B / 2 = F.len ax B C * F.len ax A C / 2 := by
  have h := (ncne ax n).2.2
  rw [hgt_eq ax F (cll ax C B) (foot_all ax h (cll ax _ _) (crr ax _ _) h.symm (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)),
    F.len_comm ax C B, F.len_comm ax C A]

/-! ### Σ: any two areas are proportional -/

/-- A right triangle is cut from its vertex into two parts that are both right triangles' areas: the
second part ado is as large as a right triangle over do with the same height. -/
theorem right_cut {n : P → P → P → ℝ} (m : IsArea G n) {A H O D : P} (nc : ¬ G.Col A H O)
    (p : G.Per A H O) (b : G.Bet H D O) (h1 : D ≠ H) (h2 : D ≠ O) :
    ∃ A1, ¬ G.Col A1 D O ∧ G.Per A1 D O ∧ G.Cong A1 D A H ∧ n A H O = n A H D + n A1 D O := by
  obtain ⟨hAH, hAO, hHO⟩ := ncne ax nc
  have cD : G.Col H O D := by cb ax b
  have nHO : ¬ G.Col H O A := fun k => nc (by cp ax k)
  -- the points over d and o
  have up : ∀ {U V : P}, G.Col H O U → G.Col H O V → U ≠ V →
      ∃ A1, G.Per V U A1 ∧ G.Cong U A1 A H ∧ G.OS H O A A1 := fun {U V} cU cV h => by
    have nU : ¬ G.Col U V A := fun k => nHO (c3 ax h (c3 ax hHO cU cV (cll ax _ _))
      (c3 ax hHO cU cV (crr ax _ _)) k)
    obtain ⟨A1, a, b, d⟩ := leg ax nU hAH
    exact ⟨A1, a, b, os_sameline ax h hHO (c3 ax hHO cU cV (cll ax _ _)) (c3 ax hHO cU cV (crr ax _ _)) d⟩
  obtain ⟨A1, q1, e1, o1⟩ := up cD (crr ax _ _) h2
  obtain ⟨A2, q2, e2, o2⟩ := up (crr ax _ _) (cll ax _ _) hHO.symm
  have cH : G.Col H O H := cll ax _ _
  have cO : G.Col H O O := crr ax _ _
  have ad := foot_all ax hHO cD cO h2.symm q1
  have ao := foot_all ax hHO cO cH hHO q2
  have ah := foot_all ax hHO cH cO hHO.symm (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)
  have Q1 : Quad G A H D A1 := ⟨per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (ah D cD), ad H cH, by cg ax e1,
    os_sameline ax hHO h1.symm cH cD o1⟩
  have Q2 : Quad G A1 D O A2 := ⟨per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (ad O cO), ao D cD, by
      have := ctr ax e1 (cong_symm ax.h1 ax.h2 e2); cg ax this,
    os_sameline ax hHO h2 cD cO (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm o1) o2)⟩
  obtain ⟨f1, r1, r1'⟩ := rect ax h9 hS Q1
  obtain ⟨f2, r2, -⟩ := rect ax h9 hS Q2
  have n1 := Q1.nA
  have n1' := Q1.nB
  have hD1 : D ≠ A1 := (ncne ax n1').2.2
  have hA1 : A ≠ A1 := fun e => h1 (by rw [e] at f1; exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 f1)).symm)
  have cT := per_per_col ax.h1 ax.h2 ax.h3 ax.h5 ax.h6 h9 r1' (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 r2) hD1.symm
  -- the line da₁ separates a, h from o, a₂
  have off : ∀ {W : P}, G.Col H O W → W ≠ D → ¬ G.Col D A1 W := fun {W} cW hW k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (ad W cW) (by cp ax k) with e | e
    · exact hW e
    · exact hD1 e.symm
  have t0 : G.TS D A1 H O := ⟨off cH h1.symm, off cO h2.symm, D, cll ax _ _, b⟩
  have s1 : G.OS D A1 H A := by
    refine os_of_disjoint ax h9 (fun X k1 k2 => ?_) (off cH h1.symm) (fun k => ?_)
    · have u1 : G.Per H D X := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (ad H cH)) hD1.symm k1)
      have u2 : G.Per D H X := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (ah D cD)) hAH (by cp ax k2))
      exact h1 (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 u1) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 u2))
    · rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 r1' (by cp ax k) with e | e
      · exact hA1 e
      · exact hD1 e
  have s2 : G.OS D A1 O A2 := by
    refine os_of_disjoint ax h9 (fun X k1 k2 => ?_) (off cO h2.symm) (fun k => ?_)
    · have u1 : G.Per O D X := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (ad O cO)) hD1.symm k1)
      have u2 : G.Per D O X := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (ao D cD)) (fun e => hAH (by
        rw [e] at e2; exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 e2)))) (by cp ax k2))
      exact h2 (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 u1) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 u2))
    · rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 r2) (by cp ax k) with e | e
      · rw [e] at f2; exact h2 (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 f2))
      · exact hD1 e
  have tA := l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t0 s1
  have t2 := ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 tA) s2)
  have b2 : G.Bet A A1 A2 := by
    obtain ⟨-, n2, T, cT1, bT⟩ := t2
    have hA2 : A ≠ A2 := fun e => tA.1 (by
      exact absurd (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n2) (fun _ => by
        rw [← e] at bT; have := ax.h6 _ _ bT; rw [← this] at cT1; exact tA.1 cT1))
    have e : T = A1 := by
      by_contra h
      have k1 : G.Col T A1 A := c3 ax hA2 (by cb ax bT) (by cp ax cT) (cll ax _ _)
      exact tA.1 (c3 ax h (by cp ax cT1) (crr ax _ _) k1)
    rw [e] at bT; exact bT
  obtain ⟨-, nO, X, cX, bX⟩ := tA
  have hXO : X ≠ O := fun e => nO (by rw [← e]; exact cX)
  have hXA : X ≠ A := fun e => t2.1 (by rw [← e]; exact cX)
  have cDO : ∀ {Y : P}, G.Col D O Y → G.Col H O Y := fun k =>
    c3 ax h2 (c3 ax hHO cD cO cH) (crr ax _ _) k
  have hX1 : X ≠ A1 := fun e => by
    have k : G.Col A A1 O := by rw [e] at bX; cb ax bX
    have k2 : G.Col A2 A1 O := c3 ax hA1 (by cb ax b2) (crr ax _ _) k
    have u : G.Per O A1 D := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by have := r1'; exact per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 this)) hA1 (by cp ax k)
    exact hD1 (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (ad O cO) u)
  have b3 : G.Bet D X A1 := by
    have w1 : G.OS H O A X := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nHO) cO ⟨(fun e => hAO e), hXO, Or.inr (bs ax bX)⟩
    have w2 := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm o1) w1
    rcases cX with b | b | b
    · -- a₁ between d and x: the line aa₁ would separate d from o
      have nT : ¬ G.Col A A1 D := fun k => t2.1 (by cp ax k)
      have dj : G.OS A A1 D O := os_of_disjoint ax h9 (fun Y k1 k2 => by
        have u1 : G.Per H A Y := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 r1) hA1.symm k1)
        exact hAH (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 u1) (ah Y (cDO k2)))) nT
        (fun k => by
          have u1 : G.Per H A O := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 r1) hA1.symm k)
          exact hAH (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 u1) (ah O cO)))
      have t : G.TS A A1 D X := ⟨nT, fun k => nT (c3 ax hX1.symm (by cp ax k) (cll ax _ _) (by cb ax b)),
        A1, crr ax _ _, b⟩
      have nO' : ¬ G.Col A A1 O := by obtain ⟨_, -, z⟩ := dj; exact z.1
      have o : G.OS A A1 O X := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nO') (cll ax _ _) ⟨hAO.symm, hXA, Or.inr bX⟩
      exact absurd (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 dj o) (l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t)
    · exact bs ax b
    · exact absurd w2 (l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨by obtain ⟨_, z, -⟩ := w2; exact z.1, by obtain ⟨_, -, z⟩ := w2; exact z.1, D, cD, bs ax b⟩)
  -- the areas
  have g1 := mquad ax m (A := A) (B := D) (C := O) (D := A1) bX b3
  have g2 := madd ax m A b
  have g3 := madd ax m O b2
  have g4 : n A O A2 = n O A H := mcongr ax m (ax.h1 _ _) (by
      have s := seg_add ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 b2 b f1 f2
      cg ax s) (by cg ax e2)
  have g5 : n A1 O A2 = n O A1 D := mcongr ax m (ax.h1 _ _) (by cg ax f2) (by
      have := ctr ax e2 (cong_symm ax.h1 ax.h2 e1); cg ax this)
  have g6 : n A D A1 = n D A H := mcongr ax m (ax.h1 _ _) (by cg ax f1) (by cg ax e1)
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A O A2
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A O H
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A O A1
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A1 O A2
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A1 O D
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A D H
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A D O
  refine ⟨A1, fun k => off cO h2.symm (by cp ax k), per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (ad O cO), by cg ax e1, ?_⟩
  linarith

omit hS in
/-- Two areas that are proportional on right triangles are proportional. -/
theorem by_right {m n : P → P → P → ℝ} (hm : IsArea G m) (hn : IsArea G n) {k : ℝ}
    (right : ∀ {A H O : P}, ¬ G.Col A H O → G.Per A H O → n A H O = k * m A H O) (A B C : P) :
    n A B C = k * m A B C := by
  obtain ⟨Φ⟩ := aframe_exists ax
  have two : ∀ {A B C : P}, ¬ G.Col A B C → ang ax Φ A B C < 1 → ang ax Φ A C B < 1 →
      n A B C = k * m A B C := by
    intro A B C nc l1 l2
    obtain ⟨F, b, hB, hC, p1, p2⟩ := altitude ax h9 Φ nc l1 l2
    have n1 : ¬ G.Col A F B := fun k => nc (c3 ax hB.symm (by cp ax k) (cll ax _ _) (by cb ax b))
    have n2 : ¬ G.Col A F C := fun k => nc (c3 ax hC (by cp ax k) (by cb ax b) (crr ax _ _))
    rw [hn.add nc b hB hC, hm.add nc b hB hC, mflip ax hn A B F, mflip ax hm A B F,
      right n1 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1), right n2 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2)]
    ring
  by_cases nc : G.Col A B C
  · rw [hn.zero nc, hm.zero nc, mul_zero]
  have t1 := ang_two ax h9 Φ nc
  have t2 := ang_two ax h9 Φ (A := B) (B := A) (C := C) (fun k => nc (by cp ax k))
  have t3 := ang_two ax h9 Φ (A := C) (B := A) (C := B) (fun k => nc (by cp ax k))
  have e1 := ang_comm ax Φ (X := A) (Y := C) (Z := B) (fun k => nc (by cp ax k))
  have e2 := ang_comm ax Φ (X := A) (Y := B) (Z := C) (fun k => nc (by cp ax k))
  have e3 := ang_comm ax Φ (X := B) (Y := A) (Z := C) nc
  by_cases l1 : ang ax Φ A B C < 1
  · by_cases l2 : ang ax Φ A C B < 1
    · exact two nc l1 l2
    · rw [mrot2 ax hn A B C, mrot2 ax hm A B C]
      exact two (fun k => nc (by cp ax k)) (by linarith) (by linarith)
  · rw [mrot ax hn A B C, mrot ax hm A B C]
    exact two (fun k => nc (by cp ax k)) (by linarith) (by linarith [t1, t2, t3, e3])

omit h9 hS in
/-- Right triangles with any two legs. -/
theorem right_ab {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ A H O, ¬ G.Col A H O ∧ G.Per A H O ∧ F.len ax H O = a ∧ F.len ax A H = b := by
  obtain ⟨Φ⟩ := aframe_exists ax
  have n0 : ¬ G.Col Φ.A0 Φ.O Φ.E0 := fun k => Φ.nE (by cp ax k)
  obtain ⟨X, oX, lX⟩ := ray_len ax F (ncne ax n0).1.symm hb
  obtain ⟨Y, oY, lY⟩ := ray_len ax F (ncne ax n0).2.2 ha
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  have nX : ¬ G.Col X Φ.O Φ.E0 := fun k => n0 (c3 ax oX.1.symm cX (cll ax _ _) (by cp ax k))
  have n : ¬ G.Col X Φ.O Y := fun k => nX (c3 ax oY.1.symm (by cp ax k) (cll ax _ _) cY)
  have pX : G.Per X Φ.O Φ.E0 := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 Φ.per oX.2.1 (by cp ax cX)
  exact ⟨X, Φ.O, Y, n, per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX) oY.2.1 (by cp ax cY)), lY,
    by rw [F.len_comm ax]; exact lX⟩

/-- Every area is, on right triangles, a multiple of the product of the legs, in Σ. -/
theorem right_val {n : P → P → P → ℝ} (m : IsArea G n) :
    ∃ k : ℝ, 0 < k ∧ ∀ {A H O : P}, ¬ G.Col A H O → G.Per A H O →
      n A H O = k * (F.len ax H O * F.len ax A H) := by
  classical
  let r : ℝ → ℝ → ℝ := fun a b => if q : ∃ T : P × P × P, ¬ G.Col T.1 T.2.1 T.2.2 ∧
    G.Per T.1 T.2.1 T.2.2 ∧ F.len ax T.2.1 T.2.2 = a ∧ F.len ax T.1 T.2.1 = b then
      n (Classical.choose q).1 (Classical.choose q).2.1 (Classical.choose q).2.2 else 0
  have rv : ∀ {A H O : P}, ¬ G.Col A H O → G.Per A H O →
      n A H O = r (F.len ax H O) (F.len ax A H) := fun {A H O} k p => by
    have q : ∃ T : P × P × P, ¬ G.Col T.1 T.2.1 T.2.2 ∧ G.Per T.1 T.2.1 T.2.2 ∧
      F.len ax T.2.1 T.2.2 = F.len ax H O ∧ F.len ax T.1 T.2.1 = F.len ax A H := ⟨(A, H, O), k, p, rfl, rfl⟩
    change _ = if q : _ then _ else _
    split
    · rename_i q'
      obtain ⟨-, g2, g3, g4⟩ := Classical.choose_spec q'
      have e1 := (F.cong_iff_len_eq ax).2 g4.symm
      have e2 := (F.cong_iff_len_eq ax).2 g3.symm
      exact mcongr ax m e1 (l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p g2 e1 e2) e2
    · rename_i q'
      exact absurd q q'
  have rp : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < r a b := fun ha hb => by
    obtain ⟨A, H, O, k, p, e1, e2⟩ := right_ab ax F ha hb
    rw [← e1, ← e2, ← rv k p]; exact m.pos k
  have rs : ∀ {a b : ℝ}, 0 < a → 0 < b → r a b = r b a := fun ha hb => by
    obtain ⟨A, H, O, k, p, e1, e2⟩ := right_ab ax F ha hb
    have k' : ¬ G.Col O H A := fun h => k (by cp ax h)
    have v := rv k' (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)
    rw [F.len_comm ax H A, F.len_comm ax O H, e1, e2, (m6 ax m A H O).2.2.2.2, rv k p, e1, e2] at v
    exact v
  have ra : ∀ {a c b : ℝ}, 0 < a → 0 < c → 0 < b → r (a + c) b = r a b + r c b := fun {a c b} ha hc hb => by
    obtain ⟨A, H, O, k, p, e1, e2⟩ := right_ab ax F (show 0 < a + c by linarith) hb
    have hHO := (ncne ax k).2.2
    obtain ⟨D, oD, lD⟩ := ray_len ax F hHO ha
    have b := ray_bet ax F oD (orefl ax hHO.symm) (by rw [lD, e1]; linarith)
    have s := F.len_add ax b
    have lD' : F.len ax D O = c := by linarith
    have h2 : D ≠ O := fun e => by rw [e, F.len_self ax] at lD'; linarith
    obtain ⟨A1, n1, p1, e3, v⟩ := right_cut ax h9 hS m k p b oD.1 h2
    have cD : G.Col H D O := Or.inl b
    have n2 : ¬ G.Col A H D := fun h => k (c3 ax oD.1.symm (by cp ax h) (cll ax _ _) cD)
    rw [rv k p, rv n1 p1, rv n2 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hHO.symm (by cp ax cD))),
      e1, e2, lD, lD', F.len_cong ax e3, e2] at v
    exact v
  have rl : ∀ {a b : ℝ}, 0 < a → 0 < b → r a b = a * r 1 b := fun {a b} ha hb => by
    have x0 : 0 < a + 1 := by linarith
    have L := fun {y : ℝ} (hy : 0 < y) (hyx : y ≤ a + 1) => additive_linear (h := fun a => r a b) x0
      (fun y hy _ => rp hy hb) (fun y z hy hz _ => ra hy hz hb) hy hyx
    have L1 := L ha (by linarith)
    have L2 := L one_pos (by linarith)
    rw [L1, L2, one_mul]
  refine ⟨r 1 1, rp one_pos one_pos, fun {A H O} k p => ?_⟩
  have a0 := F.len_pos ax (ncne ax k).2.2
  have b0 := F.len_pos ax (ncne ax k).1
  rw [rv k p, rl a0 b0, rs one_pos b0, rl b0 one_pos]; ring

/-- **In Σ any two areas are proportional.** -/
theorem sigma_factor {m n : P → P → P → ℝ} (hm : IsArea G m) (hn : IsArea G n) :
    ∃ k : ℝ, 0 < k ∧ ∀ A B C : P, n A B C = k * m A B C := by
  obtain ⟨Φ⟩ := aframe_exists ax
  let F : G.Frame := ⟨Φ.Ap, Φ.O, Φ.A0, bs ax Φ.bA, Φ.hAp, (ncne ax Φ.nE).1⟩
  obtain ⟨a, ha, ea⟩ := right_val ax h9 F hS hm
  obtain ⟨b, hb, eb⟩ := right_val ax h9 F hS hn
  exact ⟨b / a, div_pos hb ha, by_right ax h9 hm hn (fun k p => by rw [ea k p, eb k p]; field_simp)⟩

omit h9 hS in
/-- Any length is a multiple of the length of the frame. -/
theorem len_prop {d : P → P → ℝ} (m : IsLen G d) :
    ∃ k : ℝ, 0 < k ∧ ∀ X Y : P, d X Y = k * F.len ax X Y := by
  let g : ℝ → ℝ := fun t => d (LFrame.eqFoot ax F 0) (LFrame.eqFoot ax F t)
  have gv : ∀ X Y : P, d X Y = g (F.len ax X Y) := fun X Y =>
    m.cong ((F.cong_iff_len_eq ax).2 (by
      rw [LFrame.eqFoot_len ax F le_rfl (F.len_nonneg ax X Y), sub_zero]))
  have gp : ∀ {t : ℝ}, 0 < t → 0 < g t := fun h => m.pos (V_ne ax F le_rfl h)
  have ga : ∀ {s t : ℝ}, 0 < s → 0 < t → g (s + t) = g s + g t := fun {s t} hs ht => by
    have b := V_bet ax F le_rfl hs.le (show s ≤ s + t by linarith)
    have a := m.add b
    have e := gv (LFrame.eqFoot ax F s) (LFrame.eqFoot ax F (s + t))
    rw [LFrame.eqFoot_len ax F hs.le (by linarith), add_sub_cancel_left] at e
    rw [e] at a; exact a
  refine ⟨g 1, gp one_pos, fun X Y => ?_⟩
  rcases eq_or_lt_of_le (F.len_nonneg ax X Y) with e | h
  · rw [(F.len_eq_zero_iff ax).1 e.symm, m.self, F.len_self ax, mul_zero]
  · have L := fun {y : ℝ} (hy : 0 < y) (hyx : y ≤ F.len ax X Y + 1) => additive_linear (h := g)
      (show 0 < F.len ax X Y + 1 by linarith) (fun y hy _ => gp hy) (fun y z hy hz _ => ga hy hz) hy hyx
    rw [gv X Y, L h (by linarith), L one_pos (by linarith)]; ring

/-- **In Σ there is an area with ½ab on right triangles**, for the legs a, b in any given length. -/
theorem sigma_area {d : P → P → ℝ} (m : IsLen G d) :
    ∃ μ : P → P → P → ℝ, IsArea G μ ∧ ∀ {A C B : P}, ¬ G.Col A C B → G.Per A C B →
      μ A C B = d B C * d A C / 2 := by
  obtain ⟨Φ⟩ := aframe_exists ax
  let F : G.Frame := ⟨Φ.Ap, Φ.O, Φ.A0, bs ax Φ.bA, Φ.hAp, (ncne ax Φ.nE).1⟩
  obtain ⟨k, hk, e⟩ := len_prop ax F m
  refine ⟨_, isArea_mul (sigma_isArea ax h9 F hS) (show 0 < k ^ 2 by positivity), fun {A C B} n p => ?_⟩
  rw [sigma_right ax F n p, e, e]; ring

end SigmaArea

/-! ### Real estimates for the layers over F -/

/-- `chord_near` for a factor K ≤ 1. -/
theorem chord_near1 {ε K a y : ℝ} (hε : 0 < ε) (hK : 0 < K) (hK1 : K ≤ 1) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (e : Real.sinh y = K * Real.sinh a) (h : a ≤ ε / (1 + ε)) : |y - K * a| ≤ ε * (K * a) := by
  have s0 := sinh_nn ha
  have ya : y ≤ a := by
    by_contra k
    have h1 := cosh_ge (y - a)
    have h2 : Real.sinh y = Real.sinh a * Real.cosh (y - a) + Real.cosh a * Real.sinh (y - a) := by
      rw [← Real.sinh_add]; ring_nf
    have h3 : 0 < Real.cosh a * Real.sinh (y - a) :=
      mul_pos (Real.cosh_pos a) (LFrame.sinh_pos_of_pos (by linarith))
    have h4 := mul_le_mul_of_nonneg_left h1 s0
    have h5 := mul_le_mul_of_nonneg_right hK1 s0
    linarith
  have c1 := mul_le_mul_of_nonneg_left (cosh_near hε ha h) ha
  have c2 := mul_le_mul_of_nonneg_left (cosh_near hε hy (_root_.le_trans ya h)) hy
  have b1 := mul_le_mul_of_nonneg_left (_root_.le_trans (sinh_le_mul_cosh ha) c1) hK.le
  have b2 := mul_le_mul_of_nonneg_left (self_le_sinh ha) hK.le
  have b3 := self_le_sinh hy
  have b4 := sinh_le_mul_cosh hy
  have Ka : 0 ≤ K * a := mul_nonneg hK.le ha
  have y3 : K * a - y ≤ ε * (K * a) := by
    rcases _root_.le_total y (K * a) with q | q
    · linarith [mul_le_mul_of_nonneg_right q hε.le]
    · linarith [mul_nonneg hε.le Ka]
  rw [abs_le]; constructor <;> linarith

/-- The antiderivative of e^{−2x/i}: the height of the solid over F over the unit of area. -/
noncomputable def solidG (i x : ℝ) : ℝ := i / 2 * (1 - Real.exp (-(2 * x / i)))

theorem solidG_zero (i : ℝ) : solidG i 0 = 0 := by simp [solidG]

theorem solidG_lt {i u v : ℝ} (hi : 0 < i) (huv : u < v) : 0 < solidG i v - solidG i u := by
  have h : 2 * u / i < 2 * v / i := div_lt_div_of_pos_right (by linarith) hi
  have h1 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg h)) (half_pos hi)
  unfold solidG; linarith

/-- A thin layer: nearly e^{−2u/i} times the thickness. -/
theorem solidG_near {i u v ε : ℝ} (hi : 0 < i) (huv : u ≤ v) (hε : 0 < ε)
    (h : 2 * ((v - u) / i) ≤ ε / (1 + ε)) :
    |solidG i v - solidG i u - Real.exp (-(u / i)) ^ 2 * (v - u)| ≤
      ε * (Real.exp (-(u / i)) ^ 2 * (v - u)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = (v - u) / i := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; exact div_nonneg (by linarith) hi.le
  have ev : v - u = i * w := by rw [hw]; field_simp
  rw [← hw] at h
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(u / i)) ^ 2 := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; positivity
  have e1 : Real.exp (-(2 * u / i)) = E := by
    rw [hE, pow_two, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(2 * v / i)) = E * Real.exp (-(2 * w)) := by
    rw [← e1, ← Real.exp_add]; congr 1; rw [hw]; ring
  have key : solidG i v - solidG i u = i / 2 * (E * (1 - Real.exp (-(2 * w)))) := by
    unfold solidG; rw [e1, e2]; ring
  have a1 := Real.add_one_le_exp (-(2 * w))
  have a2 : 2 * w * (1 - ε) ≤ 1 - Real.exp (-(2 * w)) := by
    have b1 := Real.add_one_le_exp (2 * w)
    have b2 := exp_near hε h
    have b3 := Real.exp_pos (-(2 * w))
    have b4 : Real.exp (2 * w) * Real.exp (-(2 * w)) = 1 := by rw [← Real.exp_add]; simp
    have b5 := mul_le_mul_of_nonneg_right b1 b3.le
    have b7 : 1 - ε ≤ Real.exp (-(2 * w)) := by
      rcases _root_.le_total 1 (Real.exp (-(2 * w))) with q | q
      · linarith
      · linarith [mul_le_mul_of_nonneg_left q hε.le]
    have b8 := mul_le_mul_of_nonneg_left b7 (show 0 ≤ 2 * w by linarith)
    linarith
  have iE : 0 ≤ i / 2 * E := by positivity
  have c1 := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(2 * w)) ≤ 2 * w by linarith) iE
  have c2 := mul_le_mul_of_nonneg_left a2 iE
  rw [key, ← hE, ev, abs_le]
  constructor <;> linarith

/-- What is near k in every small measure is k. -/
theorem eq_of_near {k c : ℝ} (hc : 0 < c)
    (N : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 → |k - c| ≤ 10 * ε * c) : k = c := by
  by_contra hne
  have p := abs_pos.2 (sub_ne_zero.2 hne)
  have h1 := N (min (1 / 10) (|k - c| / (20 * c))) (lt_min (by norm_num) (by positivity)) (min_le_left _ _)
  have h2 := min_le_right (1 / 10) (|k - c| / (20 * c))
  rw [le_div_iff₀ (by positivity)] at h2
  linarith

/-! ### The chords of F under the surface -/

section HalfChord

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i))
include ax h9 t

/-- **The arc and its chord**: the arc of an L-line over the chord eb is 2i sinh ½eb. -/
theorem arc_chord (hS : G.SPar) {σ : P → P → ℝ} (al : ArcLaw G l σ i) {E M B N : P}
    (c : G.Corr B N E M) : σ E B = 2 * i * Real.sinh (l E B / i / 2) := by
  obtain ⟨-, _, -, u⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c.1
  have nB : ¬ G.Col E M B := fun k => u.1 (by cp ax k)
  obtain ⟨K, cK, pK⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nB
  obtain ⟨oK, eK⟩ := corr_exp ax h9 Φ t hS c cK pK
  have cM := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oK
  have n : ¬ G.Col E K B := fun k => nB (c3 ax oK.1.symm (cll ax _ _) cM k)
  have py := t.pyth n (pK E (cll ax _ _))
  have hKB := (ncne ax n).2.2
  have s0 := LFrame.sinh_pos_of_pos (t.pos hKB)
  have eBK : l B K / i = l K B / i := t.cong (ax.h1 _ _)
  simp only [eBK] at py
  rw [Real.cosh_eq (l E K / i), Real.exp_neg, eK] at py
  have sq := Real.cosh_sq (l K B / i)
  have h1 : Real.cosh (l E B / i) = (Real.cosh (l K B / i) ^ 2 + 1) / 2 := by
    rw [py]; field_simp
  have h2 : Real.cosh (l E B / i) = 2 * Real.sinh (l E B / i / 2) ^ 2 + 1 := by
    have := Real.cosh_two_mul (l E B / i / 2)
    rw [show 2 * (l E B / i / 2) = l E B / i by ring, Real.cosh_sq] at this
    linarith
  have s1 := LFrame.sinh_pos_of_pos (half_pos (t.pos (ncne ax n).2.1))
  have h3 : (2 * Real.sinh (l E B / i / 2)) ^ 2 = Real.sinh (l K B / i) ^ 2 := by linarith
  have h4 := (pow_left_inj₀ (by positivity) s0.le two_ne_zero).1 h3
  rw [al.half c cK pK, ← h4]; ring

/-- Two points at the depth x on the axes of an L-line: sinh ½cd = e^{−x/i} sinh ½eb. -/
theorem chord_down (hi : 0 < i) (hS : G.SPar) {σ : P → P → ℝ} (al : ArcLaw G l σ i) {x : ℝ}
    (hx : 0 < x) {E M B N C D : P} (f : StripFig G l x E M B N C D) :
    Real.sinh (l C D / i / 2) = Real.exp (-(x / i)) * Real.sinh (l E B / i / 2) := by
  obtain ⟨⟨N', M', -, -, c⟩, e⟩ := al.down hx f
  rw [arc_chord ax h9 Φ t hS al c, arc_chord ax h9 Φ t hS al f.corr] at e
  have i2 : 0 < 2 * i := by linarith
  exact mul_left_cancel₀ i2.ne' (by linarith)

end HalfChord

/-- **x′ is at the depth x under x** on the surface F of am: on the axis of x, at the distance x. -/
def Under (G : Tarski P) (A M : P) (l : P → P → ℝ) (x : ℝ) (X X' : P) : Prop :=
  ∃ N, IsAxis G A M X N ∧ G.OnRay X N X' ∧ l X X' = x

/-- **The area of the surface at the depth x under F**, by its properties: τ A B C is the part cut out
by the axes of the triangle abc of F. -/
structure IsSurfF (G : Tarski P) (A M : P) (l : P → P → ℝ) (x : ℝ)
    (τ : {X : P // G.FSurf A M X} → {X : P // G.FSurf A M X} → {X : P // G.FSurf A M X} → ℝ) :
    Prop where
  area : IsArea (geomF G A M) τ
  flat : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {a b d : {X : P // G.FSurf A M X}} {a' b' d' : P},
    ¬ (geomF G A M).Col a d b → (geomF G A M).Per a d b → l b.1 d.1 < δ → l a.1 d.1 < δ →
    Under G A M l x a.1 a' → Under G A M l x b.1 b' → Under G A M l x d.1 d' →
      |τ a d b - l b' d' * l a' d' / 2| ≤ ε * (l b' d' * l a' d' / 2)

/-- **The volume of the solid of axes under F**, by its properties: V A B C u v is the part between the
depths u and v of the solid that the axes of the triangle abc of F fill.  As in `IsVol`: every layer is
an area of the base, layers add up, and a thin layer over a small right triangle is nearly a prism. -/
structure IsVolF (G : Tarski P) (A M : P) (l : P → P → ℝ)
    (V : {X : P // G.FSurf A M X} → {X : P // G.FSurf A M X} → {X : P // G.FSurf A M X} →
      ℝ → ℝ → ℝ) : Prop where
  area : ∀ {u v : ℝ}, 0 ≤ u → u < v → IsArea (geomF G A M) (fun a b d => V a b d u v)
  add : ∀ (a b d : {X : P // G.FSurf A M X}) {u v w : ℝ}, 0 ≤ u → u < v → v < w →
    V a b d u w = V a b d u v + V a b d v w
  flat : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {u v : ℝ}, 0 ≤ u → u < v → v - u < δ →
    ∀ {a b d : {X : P // G.FSurf A M X}} {a' b' d' : P},
    ¬ (geomF G A M).Col a d b → (geomF G A M).Per a d b → l b.1 d.1 < δ → l a.1 d.1 < δ →
    Under G A M l u a.1 a' → Under G A M l u b.1 b' → Under G A M l u d.1 d' →
      |V a d b u v - l b' d' * l a' d' / 2 * (v - u)| ≤ ε * (l b' d' * l a' d' / 2 * (v - u))

section SolidF

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  {σ : P → P → ℝ}
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) {u v w : {X : P // G.Cong X P0 X Q0}}
    (_ : ¬ (G.planeG P0 Q0).Col u v w), ∃ (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar ∧
      ArcLaw (G.planeG P0 Q0) (fun X Y => F.len ax X.1 Y.1) (fun X Y => σ X.1 Y.1) i)
  {A M : P} (hAM : A ≠ M)
include hup hn hi T3 hAM

/-- The chords under F: sinh ½x′y′ = e^{−x/i} sinh ½xy; and the arc is 2i sinh ½xy. -/
theorem under_chord {X Y X' Y' : P} {x : ℝ} (hXY : X ≠ Y) (hx : 0 ≤ x)
    (uX : Under G A M (F.len ax) x X X') (uY : Under G A M (F.len ax) x Y Y') :
    σ X Y = 2 * i * Real.sinh (F.len ax X Y / i / 2) ∧
    Real.sinh (F.len ax X' Y' / i / 2) = Real.exp (-(x / i)) * Real.sinh (F.len ax X Y / i / 2) := by
  obtain ⟨N, iX, rX, lX⟩ := uX
  obtain ⟨K, iY, rY, lY⟩ := uY
  have c := isAxis_corr ax hup hn iY iX hXY.symm
  have hXN := isAxis_ne hAM iX
  have hYK := isAxis_ne hAM iY
  obtain ⟨P0, Q0, hPQ, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn X N Y
  have h4 := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h1 h2 h3 c.1
  have nT : ¬ (G.planeG P0 Q0).Col ⟨X, h1⟩ ⟨N, h2⟩ ⟨Y, h3⟩ := fun k => c.1.1 (by
    have k' : G.Col X N Y := k
    cp ax k')
  obtain ⟨axT, h9, Φ, t, hT, al⟩ := T3 hPQ nT
  have cT : (G.planeG P0 Q0).Corr ⟨Y, h3⟩ ⟨K, h4⟩ ⟨X, h1⟩ ⟨N, h2⟩ :=
    ⟨par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 c.1, (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 c.2⟩
  refine ⟨arc_chord axT h9 Φ t hT al cT, ?_⟩
  rcases eq_or_lt_of_le hx with e | hx
  · rw [← e] at lX lY
    rw [← (F.len_eq_zero_iff ax).1 lX, ← (F.len_eq_zero_iff ax).1 lY, ← e]; simp
  · have out : ∀ {Z W Z' : P}, G.OnRay Z W Z' → F.len ax Z Z' = x → G.Out Z Z' W := fun r l =>
      r.resolve_left (fun e => by rw [e, F.len_self ax] at l; linarith)
    have oX := out rX lX
    have oY := out rY lY
    have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
    have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
    have hX' := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col X N X' by cp ax cX) hXN h1 h2
    have hY' := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col Y K Y' by cp ax cY) hYK h3 h4
    exact chord_down axT h9 Φ t hi hT al hx (E := ⟨X, h1⟩) (M := ⟨N, h2⟩) (B := ⟨Y, h3⟩) (N := ⟨K, h4⟩)
      (C := ⟨X', hX'⟩) (D := ⟨Y', hY'⟩) ⟨cT, out_T.2 oX, lX, out_T.2 oY, lY⟩

omit hup hn hi T3 in
theorem under_exists (X : {X : P // G.FSurf A M X}) {x : ℝ} (hx : 0 ≤ x) :
    ∃ X', Under G A M (F.len ax) x X.1 X' := by
  obtain ⟨N, iX⟩ := isAxis_exists X.2
  rcases eq_or_lt_of_le hx with e | h
  · exact ⟨X.1, N, iX, Or.inl rfl, by rw [F.len_self ax, e]⟩
  · obtain ⟨X', o, l⟩ := ray_len ax F (isAxis_ne hAM iX) h
    exact ⟨X', N, iX, Or.inr o, l⟩

/-- The chord x′y′ is nearly e^{−x/i} · xy in the small. -/
theorem under_near {X Y X' Y' : P} {x ε : ℝ} (hXY : X ≠ Y) (hx : 0 ≤ x)
    (uX : Under G A M (F.len ax) x X X') (uY : Under G A M (F.len ax) x Y Y') (hε : 0 < ε)
    (h : F.len ax X Y ≤ i * (ε / (1 + ε))) :
    |F.len ax X' Y' - Real.exp (-(x / i)) * F.len ax X Y| ≤
      ε * (Real.exp (-(x / i)) * F.len ax X Y) := by
  have k := (under_chord ax hup hn F hi T3 hAM hXY hx uX uY).2
  have l1 := F.len_nonneg ax X Y
  have l2 := F.len_nonneg ax X' Y'
  have K1 : Real.exp (-(x / i)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ x / i := by positivity
    linarith)
  have q : F.len ax X Y / i ≤ ε / (1 + ε) := by rw [div_le_iff₀ hi]; linarith
  have q0 : 0 ≤ F.len ax X Y / i := by positivity
  have r := chord_near1 hε (Real.exp_pos _) K1 (by positivity) (by positivity) k (by linarith)
  have i2 : 0 < 2 * i := by linarith
  have e1 : F.len ax X' Y' - Real.exp (-(x / i)) * F.len ax X Y =
      2 * i * (F.len ax X' Y' / i / 2 - Real.exp (-(x / i)) * (F.len ax X Y / i / 2)) := by field_simp
  have e2 : ε * (Real.exp (-(x / i)) * F.len ax X Y) =
      2 * i * (ε * (Real.exp (-(x / i)) * (F.len ax X Y / i / 2))) := by field_simp
  rw [e1, abs_mul, abs_of_pos i2, e2]
  exact mul_le_mul_of_nonneg_left r i2.le

/-! ### Area on F -/

omit hup hn hi T3 hAM in
/-- F has points at every distance. -/
theorem F_chord (L : G.LFrame) (hup : G.Upper3) (hn : G.Normal3) (hA : L.A = A) (hM : L.M = M) {s : ℝ}
    (hs : 0 < s) : ∃ x y : {X : P // G.FSurf A M X}, x ≠ y ∧ F.len ax x.1 y.1 = s := by
  obtain ⟨-, l0⟩ := LFrame.eqFoot_spec ax F hs.le
  obtain ⟨X, sX, eX⟩ := L.side_at ax hup hn (C := F.O) (D := LFrame.eqFoot ax F s)
  have fX := sX.1.1
  have l := (F.len_cong ax eX).trans l0
  rw [hA] at l
  rw [hA, hM] at fX
  exact ⟨⟨A, Or.inl rfl⟩, ⟨X, fX⟩, fun e => by
    rw [← show A = X from congrArg Subtype.val e, F.len_self ax] at l; linarith, l⟩

/-- **The arcs of L-lines are lengths on F**: 2i sinh ½xy is additive along the lines of F. -/
theorem F_isLen (hF : (geomF G A M).Abs)
    (Fadd : ∀ {x y z : {X : P // G.FSurf A M X}}, (geomF G A M).Bet x y z → y ≠ x → y ≠ z →
      σ x.1 z.1 = σ x.1 y.1 + σ y.1 z.1) :
    IsLen (geomF G A M) (fun x y => 2 * i * Real.sinh (F.len ax x.1 y.1 / i / 2)) := by
  have self : ∀ x : {X : P // G.FSurf A M X}, 2 * i * Real.sinh (F.len ax x.1 x.1 / i / 2) = 0 :=
    fun x => by rw [F.len_self ax]; simp
  have ne : ∀ {x y : {X : P // G.FSurf A M X}}, x ≠ y → x.1 ≠ y.1 := fun h e => h (Subtype.ext e)
  have val : ∀ {x y : {X : P // G.FSurf A M X}}, x ≠ y →
      σ x.1 y.1 = 2 * i * Real.sinh (F.len ax x.1 y.1 / i / 2) := fun {x y} h => by
    obtain ⟨x', ux⟩ := under_exists ax F hAM x le_rfl
    obtain ⟨y', uy⟩ := under_exists ax F hAM y le_rfl
    exact (under_chord ax hup hn F hi T3 hAM (ne h) le_rfl ux uy).1
  refine ⟨fun {x y z} b => ?_, fun {x y z w} e => ?_, fun {x y} h => ?_, self⟩
  · by_cases h1 : y = x
    · rw [h1, self, zero_add]
    by_cases h2 : y = z
    · rw [h2, self, add_zero]
    have h3 : x ≠ z := fun e => h1 (by rw [← e] at b; exact (hF.h6 _ _ b).symm)
    rw [← val h3, ← val (Ne.symm h1), ← val h2]
    exact Fadd b h1 h2
  · have e' : G.Cong x.1 y.1 z.1 w.1 := e
    simp only [F.len_cong ax e']
  · have p := F.len_pos ax (ne h)
    have := LFrame.sinh_pos_of_pos (show 0 < F.len ax x.1 y.1 / i / 2 by positivity)
    positivity

/-- **There is an area on F**, flat in the small (½ab for the arcs a, b as legs). -/
theorem F_area (hF : (geomF G A M).Abs) (F9 : (geomF G A M).A9) (Fσ : ¬ (geomF G A M).SPar)
    (Fadd : ∀ {x y z : {X : P // G.FSurf A M X}}, (geomF G A M).Bet x y z → y ≠ x → y ≠ z →
      σ x.1 z.1 = σ x.1 y.1 + σ y.1 z.1) :
    ∃ μ, IsArea (geomF G A M) μ ∧ FlatSmall (geomF G A M) μ (fun x y => F.len ax x.1 y.1) := by
  obtain ⟨μ, m, r⟩ := sigma_area hF F9 Fσ (F_isLen ax hup hn F hi T3 hAM hF Fadd)
  refine ⟨μ, m, fun ε hε => ?_⟩
  obtain ⟨ε1, e0, e1, e2⟩ : ∃ ε1 : ℝ, 0 < ε1 ∧ ε1 ≤ 1 ∧ ε1 ≤ ε :=
    ⟨min 1 ε, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨η, hη⟩ : ∃ η, η = ε1 / 10 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have near : ∀ {c : ℝ}, 0 ≤ c → c < i * (η / (1 + η)) →
      |c - 2 * i * Real.sinh (c / i / 2)| ≤ η * (2 * i * Real.sinh (c / i / 2)) := fun {z} h0 h => by
    have q0 : 0 ≤ z / i / 2 := by positivity
    have q1 : z / i ≤ η / (1 + η) := by rw [div_le_iff₀ hi]; linarith
    have a1 := self_le_sinh q0
    have a2 := sinh_le_mul_cosh q0
    have a3 := mul_le_mul_of_nonneg_left (cosh_near η0 q0 (by linarith)) q0
    have i2 : 0 ≤ 2 * i := by linarith
    have b1 := mul_le_mul_of_nonneg_left a1 i2
    have b2 := mul_le_mul_of_nonneg_left (_root_.le_trans a2 a3) i2
    have e : 2 * i * (z / i / 2) = z := by field_simp
    have b3 := mul_le_mul_of_nonneg_left b1 η0.le
    have b4 : 2 * i * (z / i / 2 * (1 + η)) = z * (1 + η) := by field_simp
    rw [e] at b1 b3
    rw [b4] at b2
    rw [abs_le]; constructor <;> linarith
  refine ⟨i * (η / (1 + η)), by positivity, fun {a b d} n p h1 h2 => ?_⟩
  have l1 := F.len_nonneg ax b.1 d.1
  have l2 := F.len_nonneg ax a.1 d.1
  have n1 := near l1 h1
  have n2 := near l2 h2
  rw [hη] at n1 n2
  have s1 := sinh_nn (show 0 ≤ F.len ax b.1 d.1 / i / 2 by positivity)
  have s2 := sinh_nn (show 0 ≤ F.len ax a.1 d.1 / i / 2 by positivity)
  have c1 : 0 ≤ 2 * i * Real.sinh (F.len ax b.1 d.1 / i / 2) := by positivity
  have c2 : 0 ≤ 2 * i * Real.sinh (F.len ax a.1 d.1 / i / 2) := by positivity
  have R := prism_near (m := 1) (m' := 1) (f := μ a d b) (f' := μ a d b) (k := 1 / 2) e0 e1
    zero_le_one (m.pos n).le c1 c2 (by rw [sub_self, abs_zero]; positivity)
    (by rw [sub_self, abs_zero]; have := (m.pos n).le; positivity) n1 n2 (by norm_num)
    (by rw [r n p]; ring)
  have r2 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ F.len ax b.1 d.1 * F.len ax a.1 d.1 / 2 by positivity)
  rw [one_mul] at R
  change |μ a d b - F.len ax b.1 d.1 * F.len ax a.1 d.1 / 2| ≤
    ε * (F.len ax b.1 d.1 * F.len ax a.1 d.1 / 2)
  rw [show F.len ax b.1 d.1 * F.len ax a.1 d.1 / 2 = 1 / 2 * (F.len ax b.1 d.1 * F.len ax a.1 d.1) by ring]
    at r2 ⊢
  exact _root_.le_trans R r2

variable {μ : {X : P // G.FSurf A M X} → {X : P // G.FSurf A M X} → {X : P // G.FSurf A M X} → ℝ}
  (hf : FlatSmall (geomF G A M) μ (fun x y => F.len ax x.1 y.1))
include hf

/-- From the small right triangles of F to the factor. -/
theorem factorF_near (hF : (geomF G A M).Abs)
    (hs : ∀ {s : ℝ}, 0 < s → ∃ x y : {X : P // G.FSurf A M X}, x ≠ y ∧ F.len ax x.1 y.1 = s)
    {u w k ε : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (hk : 0 < k) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (H : ∃ δ : ℝ, 0 < δ ∧ ∀ {a b d : {X : P // G.FSurf A M X}} {a' b' d' : P},
      ¬ (geomF G A M).Col a d b → (geomF G A M).Per a d b →
      F.len ax b.1 d.1 < δ → F.len ax a.1 d.1 < δ →
      Under G A M (F.len ax) u a.1 a' → Under G A M (F.len ax) u b.1 b' →
      Under G A M (F.len ax) u d.1 d' →
        |k * μ a d b - F.len ax b' d' * F.len ax a' d' / 2 * w| ≤
          ε * (F.len ax b' d' * F.len ax a' d' / 2 * w)) :
    |k - Real.exp (-(u / i)) ^ 2 * w| ≤ 10 * ε * (Real.exp (-(u / i)) ^ 2 * w) := by
  obtain ⟨δ, d0, H⟩ := H
  obtain ⟨δ1, d1, H1⟩ := hf ε hε
  obtain ⟨Φ⟩ := aframe_exists hF
  obtain ⟨s, s0, s1, s2, s3⟩ : ∃ s : ℝ, 0 < s ∧ s < δ ∧ s < δ1 ∧ s ≤ i * (ε / (1 + ε)) := by
    refine ⟨min (min (δ / 2) (δ1 / 2)) (i * (ε / (1 + ε))), by positivity, ?_, ?_, min_le_right _ _⟩
    · have a := min_le_left (min (δ / 2) (δ1 / 2)) (i * (ε / (1 + ε)))
      have b := min_le_left (δ / 2) (δ1 / 2)
      linarith
    · have a := min_le_left (min (δ / 2) (δ1 / 2)) (i * (ε / (1 + ε)))
      have b := min_le_right (δ / 2) (δ1 / 2)
      linarith
  -- a right triangle on F with the legs s
  obtain ⟨x, y, hxy, lxy⟩ := hs s0
  have hEO := (ncne hF Φ.nE).2.1.symm
  obtain ⟨b, ob, eb⟩ := LFrame.ray_pt hF hEO hxy
  have nb : ¬ (geomF G A M).Col Φ.O b Φ.A0 := fun k => Φ.nE (by
    have cb := col_of_out hF.h3 hF.h4 hF.h6 hF.h7 ob
    exact c3 hF ob.1.symm (cll hF _ _) k (by cp hF cb))
  have pA : (geomF G A M).Per b Φ.O Φ.A0 := per_col hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7
    (per_symm hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 Φ.per) hEO (by
      have cb := col_of_out hF.h3 hF.h4 hF.h6 hF.h7 ob; cp hF cb)
  have hAO := (ncne hF Φ.nE).1.symm
  obtain ⟨a, oa, ea⟩ := LFrame.ray_pt hF hAO hxy
  have ca := col_of_out hF.h3 hF.h4 hF.h6 hF.h7 oa
  have n : ¬ (geomF G A M).Col a Φ.O b := fun k => nb (by
    exact c3 hF oa.1.symm (cll hF _ _) (by cp hF k) (by cp hF ca))
  have p : (geomF G A M).Per a Φ.O b := per_col hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7
    (per_symm hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 pA) hAO (by cp hF ca)
  have lA : F.len ax a.1 Φ.O.1 = s := by
    rw [F.len_comm ax]; exact (F.len_cong ax (show G.Cong Φ.O.1 a.1 x.1 y.1 from ea)).trans lxy
  have lB : F.len ax b.1 Φ.O.1 = s := by
    rw [F.len_comm ax]; exact (F.len_cong ax (show G.Cong Φ.O.1 b.1 x.1 y.1 from eb)).trans lxy
  obtain ⟨a', ua⟩ := under_exists ax F hAM a hu
  obtain ⟨b', ub⟩ := under_exists ax F hAM b hu
  obtain ⟨d', ud⟩ := under_exists ax F hAM Φ.O hu
  have E := H n p (by rw [lB]; exact s1) (by rw [lA]; exact s1) ua ub ud
  have E1 : |μ a Φ.O b - F.len ax b.1 Φ.O.1 * F.len ax a.1 Φ.O.1 / 2| ≤
      ε * (F.len ax b.1 Φ.O.1 * F.len ax a.1 Φ.O.1 / 2) := H1 n p (lB.trans_lt s2) (lA.trans_lt s2)
  have a1 := under_near ax hup hn F hi T3 hAM (fun e => oa.1 (Subtype.ext e)) hu ua ud hε
    (by rw [lA]; exact s3)
  have b1 := under_near ax hup hn F hi T3 hAM (fun e => ob.1 (Subtype.ext e)) hu ub ud hε
    (by rw [lB]; exact s3)
  rw [lA] at a1 E1
  rw [lB] at b1 E1
  exact prism_back hε hε1 (by positivity) (by positivity) (by positivity) hw hk.le E E1 b1 a1
    (by positivity) (by ring)

variable (hF : (geomF G A M).Abs) (F9 : (geomF G A M).A9) (Fσ : ¬ (geomF G A M).SPar)
  (m : IsArea (geomF G A M) μ)
include m

include hF F9 Fσ in
/-- The surface at the depth x: t = e^{−2x/i} p. -/
theorem surfF_eq
    (hs : ∀ {s : ℝ}, 0 < s → ∃ x y : {X : P // G.FSurf A M X}, x ≠ y ∧ F.len ax x.1 y.1 = s)
    {x : ℝ} (hx : 0 ≤ x)
    {τ : {X : P // G.FSurf A M X} → {X : P // G.FSurf A M X} → {X : P // G.FSurf A M X} → ℝ}
    (s : IsSurfF G A M (F.len ax) x τ) (a b d : {X : P // G.FSurf A M X}) :
    τ a b d = Real.exp (-(x / i)) ^ 2 * μ a b d := by
  obtain ⟨k, hk, e⟩ := sigma_factor hF F9 Fσ m s.area
  rw [e, eq_of_near (k := k) (c := Real.exp (-(x / i)) ^ 2) (by positivity) (fun ε hε hε1 => by
    have := factorF_near ax hup hn F hi T3 hAM hf hF hs hx (w := 1) zero_le_one hk hε hε1 (by
      obtain ⟨δ, d0, H⟩ := s.flat ε hε
      refine ⟨δ, d0, fun n p h1 h2 oA oB oC => ?_⟩
      have := H n p h1 h2 oA oB oC
      rw [e] at this
      simpa only [mul_one] using this)
    simpa only [mul_one] using this)]

include hF F9 Fσ in
/-- The solid of axes from F down to the depth q: ½pi(1 − e^{−2q/i}). -/
theorem volF_eq
    (hs : ∀ {s : ℝ}, 0 < s → ∃ x y : {X : P // G.FSurf A M X}, x ≠ y ∧ F.len ax x.1 y.1 = s)
    {V : {X : P // G.FSurf A M X} → {X : P // G.FSurf A M X} → {X : P // G.FSurf A M X} → ℝ → ℝ → ℝ}
    (s : IsVolF G A M (F.len ax) V) (a b d : {X : P // G.FSurf A M X}) {q : ℝ} (hq : 0 < q) :
    V a b d 0 q = μ a b d * solidG i q := by
  obtain ⟨Φ⟩ := aframe_exists hF
  have m0 := m.pos Φ.nE
  have K : ∀ {u v : ℝ}, 0 ≤ u → u < v → 0 < V Φ.O Φ.A0 Φ.E0 u v / μ Φ.O Φ.A0 Φ.E0 ∧
      ∀ x y z, V x y z u v = V Φ.O Φ.A0 Φ.E0 u v / μ Φ.O Φ.A0 Φ.E0 * μ x y z := fun {u v} hu huv => by
    obtain ⟨k, hk, e⟩ := sigma_factor hF F9 Fσ m (s.area hu huv)
    have ek : V Φ.O Φ.A0 Φ.E0 u v / μ Φ.O Φ.A0 Φ.E0 = k := by
      rw [e, mul_div_assoc, div_self m0.ne', mul_one]
    rw [ek]; exact ⟨hk, e⟩
  have L := layers (c := fun u v => V Φ.O Φ.A0 Φ.E0 u v / μ Φ.O Φ.A0 Φ.E0) (F := solidG i) hq
    (fun hu h1 h2 => by simp only [s.add _ _ _ hu h1 h2, add_div]) (fun ε hε => by
      obtain ⟨η, η0, η1, η2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ∧ 11 * η ≤ ε := by
        refine ⟨min (1 / 10) (ε / 11), by positivity, min_le_left _ _, ?_⟩
        have := min_le_right (1 / 10) (ε / 11)
        linarith
      obtain ⟨δ, d0, H⟩ := s.flat η η0
      refine ⟨min δ (i * (η / (1 + η)) / 2), by positivity, fun {u v} hu huv _ hd => ?_⟩
      obtain ⟨k0, e⟩ := K hu huv
      have w0 : 0 < v - u := by linarith
      have a := factorF_near ax hup hn F hi T3 hAM hf hF hs hu (w := v - u) w0.le k0 η0 η1
        ⟨δ, d0, fun n p h1 h2 oA oB oC => by
          have := H hu huv (_root_.lt_of_lt_of_le hd (min_le_left _ _)) n p h1 h2 oA oB oC
          rw [e] at this; exact this⟩
      have b := solidG_near hi huv.le η0 (by
        have := _root_.lt_of_lt_of_le hd (min_le_right _ _)
        rw [← mul_div_assoc, div_le_iff₀ hi]; linarith)
      have cM : Real.exp (-(u / i)) ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by
        have : 0 ≤ u / i := by positivity
        linarith))
      have g1 := mul_le_mul_of_nonneg_right cM w0.le
      have g2 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 11 * η by linarith)
      have g3 := mul_le_mul_of_nonneg_right η2 w0.le
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1, a.2, b.1, b.2])
  rw [(K le_rfl hq).2 a b d]
  simp only [solidG_zero, sub_zero] at L
  rw [L]; ring

/-- Such an area of the lower surface exists. -/
theorem surfF_exists {x : ℝ} (hx : 0 ≤ x) :
    IsSurfF G A M (F.len ax) x (fun a b d => μ a b d * Real.exp (-(x / i)) ^ 2) := by
  refine ⟨isArea_mul m (by positivity), fun ε hε => ?_⟩
  obtain ⟨ε1, e0, e1, e2⟩ : ∃ ε1 : ℝ, 0 < ε1 ∧ ε1 ≤ 1 ∧ ε1 ≤ ε :=
    ⟨min 1 ε, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, d0, H⟩ := hf (ε1 / 10) (by positivity)
  refine ⟨min δ (i * (ε1 / 10 / (1 + ε1 / 10))), by positivity,
    fun {a b d a' b' d'} n p h1 h2 oA oB oC => ?_⟩
  have hF1 := lt_min_iff.1 h1
  have hF2 := lt_min_iff.1 h2
  have ne1 : a.1 ≠ d.1 := fun e => n (by rw [Subtype.ext e]; exact Or.inl (Or.inl rfl))
  have ne2 : b.1 ≠ d.1 := fun e => n (by rw [Subtype.ext e]; exact Or.inl (Or.inr (Or.inl rfl)))
  have a1 := under_near ax hup hn F hi T3 hAM ne1 hx oA oC (show 0 < ε1 / 10 by positivity) hF2.2.le
  have b1 := under_near ax hup hn F hi T3 hAM ne2 hx oB oC (show 0 < ε1 / 10 by positivity) hF1.2.le
  have g := H n p hF1.1 hF2.1
  have lA := F.len_nonneg ax a.1 d.1
  have lB := F.len_nonneg ax b.1 d.1
  have lA' := F.len_nonneg ax a' d'
  have lB' := F.len_nonneg ax b' d'
  have r := prism_near (f := Real.exp (-(x / i)) ^ 2) (f' := Real.exp (-(x / i)) ^ 2) e0 e1
    (by positivity) (by positivity) (by positivity) (by positivity) g
    (by rw [sub_self, abs_zero]; positivity) b1 a1 (k := 1 / 2) (by norm_num) (by ring)
  have r2 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ F.len ax b' d' * F.len ax a' d' / 2 by positivity)
  rw [show F.len ax b' d' * F.len ax a' d' / 2 = 1 / 2 * (F.len ax b' d' * F.len ax a' d') by ring] at r2 ⊢
  exact _root_.le_trans r r2

/-- Such a volume exists. -/
theorem volF_exists :
    IsVolF G A M (F.len ax) (fun a b d u v => μ a b d * (solidG i v - solidG i u)) := by
  refine ⟨fun {u v} _ huv => isArea_mul m (solidG_lt hi huv),
    fun a b d u v w _ _ _ => by ring, fun ε hε => ?_⟩
  obtain ⟨ε1, e0, e1, e2⟩ : ∃ ε1 : ℝ, 0 < ε1 ∧ ε1 ≤ 1 ∧ ε1 ≤ ε :=
    ⟨min 1 ε, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, d0, H⟩ := hf (ε1 / 10) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r, r = i * (ε1 / 10 / (1 + ε1 / 10)) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  refine ⟨min δ (r / 2), by positivity,
    fun {u v} hu huv hd {a b d a' b' d'} n p h1 h2 oA oB oC => ?_⟩
  have hF1 := lt_min_iff.1 h1
  have hF2 := lt_min_iff.1 h2
  have ne1 : a.1 ≠ d.1 := fun e => n (by rw [Subtype.ext e]; exact Or.inl (Or.inl rfl))
  have ne2 : b.1 ≠ d.1 := fun e => n (by rw [Subtype.ext e]; exact Or.inl (Or.inr (Or.inl rfl)))
  have a1 := under_near ax hup hn F hi T3 hAM ne1 hu oA oC (show 0 < ε1 / 10 by positivity)
    (by rw [← hr]; linarith [hF2.2])
  have b1 := under_near ax hup hn F hi T3 hAM ne2 hu oB oC (show 0 < ε1 / 10 by positivity)
    (by rw [← hr]; linarith [hF1.2])
  have g := H n p hF1.1 hF2.1
  have f := solidG_near hi huv.le (show 0 < ε1 / 10 by positivity) (by
    have := (lt_min_iff.1 hd).2
    rw [hr] at this
    rw [← mul_div_assoc, div_le_iff₀ hi]; linarith)
  have lA := F.len_nonneg ax a.1 d.1
  have lB := F.len_nonneg ax b.1 d.1
  have lA' := F.len_nonneg ax a' d'
  have lB' := F.len_nonneg ax b' d'
  have R := prism_near e0 e1 (by positivity) (by positivity) (by positivity) (by positivity) g f b1 a1
    (k := (v - u) / 2) (by linarith) (by ring)
  have r2 := mul_le_mul_of_nonneg_right e2
    (show 0 ≤ F.len ax b' d' * F.len ax a' d' / 2 * (v - u) by positivity)
  rw [show F.len ax b' d' * F.len ax a' d' / 2 * (v - u) =
    (v - u) / 2 * (F.len ax b' d' * F.len ax a' d') by ring] at r2 ⊢
  exact _root_.le_trans R r2

end SolidF

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- On an L-line of F the chords grow: if y is between x and z on F then xy ≤ xz. -/
theorem F_chord_le {A M : P} (hAM : A ≠ M) {x y z : {X : P // G.FSurf A M X}}
    (b : (geomF G A M).Bet x y z) (h1 : y ≠ x) (h2 : y ≠ z) :
    ∃ L' : G.LFrame, L'.A = x.1 ∧ L'.E = z.1 ∧ L'.Side y.1 ∧ G.Le x.1 y.1 x.1 z.1 := by
  have F := bolyai_21_F ax hup hn hAM
  have h3 : x ≠ z := fun e => h1 (by rw [← e] at b; exact (F.1.a6 _ _ b).symm)
  obtain ⟨N, iN⟩ := isAxis_exists x.2
  have hXN := isAxis_ne hAM iN
  obtain ⟨P0, Q0, hPQ, hx, hN, hz⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn x.1 N z.1
  have a := axial_of hx hN iN
  have hy : G.Cong y.1 P0 y.1 Q0 :=
    plane_of_colF ax hup hn hAM hPQ a h3 (Or.inr (Or.inl (fbet_symm ax b))) hx hz
  have cur : ∀ w : {X : P // G.FSurf A M X}, G.Cong w.1 P0 w.1 Q0 → G.LCurve x.1 N P0 Q0 w.1 :=
    fun w hw => ⟨(F_base ax hup hn iN).1 w.2, hw⟩
  let L' : G.LFrame := ⟨x.1, N, P0, Q0, z.1, hPQ, hXN, hx, hN, cur z hz,
    fun k => h3 (Subtype.ext k.symm)⟩
  have sy : L'.Side y.1 := by
    rcases L'.side_or_opp_L ax hup hn (cur y hy) with s | o
    · exact s
    · -- x would be between z and y
      have b' : (geomF G A M).Bet z x y := Or.inr (Or.inr ⟨N, iN, o.2⟩)
      exact absurd (bet_antisymm F.1.a6 F.1.a7 b (fbet_symm ax b')) (Ne.symm h1)
  refine ⟨L', rfl, rfl, sy, ?_⟩
  rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 x.1 y.1 x.1 z.1 with l | l
  · exact l
  by_cases e : G.Cong x.1 z.1 x.1 y.1
  · exact ⟨z.1, betr ax _ _, cong_symm ax.h1 ax.h2 e⟩
  -- otherwise z would be between x and y
  exfalso
  have sA : L'.Side L'.A := ⟨L'.A_L, Or.inl rfl⟩
  have l0 : G.Lt L'.A L'.A L'.A z.1 := ⟨le_zero ax.h3 ax.h4 ax.h6 ax.h7 _ _ _, fun k =>
    h3 (Subtype.ext (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 k)))⟩
  have w := L'.lbet_of_lt ax hup hn sA (L'.E_side ax) sy l0 ⟨l, e⟩
  obtain ⟨-, cz, -, e | e | t⟩ := w
  · exact h3 (Subtype.ext e.symm)
  · exact h2 (Subtype.ext e.symm)
  · have b' : (geomF G A M).Bet x z y := by
      refine Or.inr (Or.inr ?_)
      rcases (L'.axis_spec ax cz).1 with ⟨e1, -⟩ | c
      · exact absurd (Subtype.ext e1.symm) h3
      · obtain ⟨K', i, o⟩ := isAxis_trans ax hup hn iN c
        exact ⟨K', i, ts_sameline ax o.1.symm o.2.1.symm (cll ax _ _) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o) t⟩
    exact h2 (bet_antisymm F.1.a6 F.1.a7 (fbet_symm ax b') (fbet_symm ax b))

/-- **Arcs add along the lines of F.** -/
theorem F_arc_add (hS : G.SPar) {A M : P} (hAM : A ≠ M) {x y z : {X : P // G.FSurf A M X}}
    (b : (geomF G A M).Bet x y z) (h1 : y ≠ x) (h2 : y ≠ z) :
    L.arcLen ax hup hn x.1 z.1 = L.arcLen ax hup hn x.1 y.1 + L.arcLen ax hup hn y.1 z.1 := by
  have hArc := fun L' : G.LFrame => L'.arcCont_S ax hup hn hS
  obtain ⟨L', eA, eE, sy, l1⟩ := F_chord_le ax hup hn hAM b h1 h2
  obtain ⟨-, -, -, -, l2⟩ := F_chord_le ax hup hn hAM (fbet_symm ax b) h2 h1
  have l2' : G.Le y.1 z.1 L'.A L'.E := by
    rw [eA, eE]
    exact le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l2 (ax.h1 _ _) (ax.h1 _ _)
  rw [← eA, ← eE] at l1
  rw [← eE] at l2'
  obtain ⟨sR, cR⟩ := L'.chordPt_spec ax hup hn y.1 L'.E
  have a := L'.alen_add ax hup hn sy (L'.E_side ax) sR (by rw [eA, eE] at *; exact l1)
    (cong_symm ax.h1 ax.h2 cR) (le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _)
  have g1 := L'.arc_unit ax hup hn hArc (show G.Le L'.A L'.E L'.A L'.E from
    le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _)
  have g2 := L'.arc_unit ax hup hn hArc (show G.Le L'.A y.1 L'.A L'.E by rw [eA, eE] at *; exact l1)
  have g3 := L'.arc_unit ax hup hn hArc l2'
  rw [L'.alen_chord ax hup hn L' (cong_refl ax.h1 ax.h2 _ _) (L'.E_side ax),
    L'.alen_chord ax hup hn L' (cong_refl ax.h1 ax.h2 _ _) sy] at a
  change _ = _ + L'.chordAlen ax hup hn y.1 L'.E at a
  rw [← g1, ← g2, ← g3, L.arc_base ax hup hn hArc L', L.arc_base ax hup hn hArc L' L'.A y.1,
    L.arc_base ax hup hn hArc L' y.1 L'.E, ← mul_add] at a
  have k := mul_left_cancel₀ (L'.arc_pos ax hup hn hArc (Ne.symm L.hEA)).ne' a
  rw [eA, eE] at k
  unfold arcLen
  rw [k]; ring

/-- **Bolyai, Appendix §32, V (end): the solid under a figure of F**, "sine integratione".  "Simili
modo invenitur, quod si p sit figura in F: spatium a p et complexu axium e terminis ipsius p ductorum
clausum = ½pi sit."  In S let i be the length of §30, F the surface of any ray am, p the area of a
triangle abc of F, for an area on F that is flat in the small (one exists).
1. The part of the parallel surface at the depth x cut out by the axes of abc has the area
   t = e^{−2x/i} p.
2. The solid that the axes fill from F down to the depth q has the volume ½pi(1 − e^{−2q/i}).
3. As q grows this tends to ½pi, the whole space between p and its axes.
An area of the lower surface and a volume with the stated properties exist, and every one has this
value. -/
theorem bolyai_32_F (hS : G.SPar) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      ∀ {A M : P}, A ≠ M →
        (∃ μ, IsArea (geomF G A M) μ ∧
          FlatSmall (geomF G A M) μ (fun x y => (L.amFrame ax).len ax x.1 y.1)) ∧
        ∀ {μ}, IsArea (geomF G A M) μ →
          FlatSmall (geomF G A M) μ (fun x y => (L.amFrame ax).len ax x.1 y.1) →
          (∀ {x : ℝ}, 0 ≤ x → (∃ τ, IsSurfF G A M ((L.amFrame ax).len ax) x τ) ∧
            ∀ {τ}, IsSurfF G A M ((L.amFrame ax).len ax) x τ → ∀ a b d,
              τ a b d = Real.exp (-(2 * x / i)) * μ a b d) ∧
          (∃ V, IsVolF G A M ((L.amFrame ax).len ax) V) ∧
          ∀ {V}, IsVolF G A M ((L.amFrame ax).len ax) V → ∀ a b d,
            (∀ {q : ℝ}, 0 < q → V a b d 0 q = 1 / 2 * μ a b d * i * (1 - Real.exp (-(2 * q / i)))) ∧
            Filter.Tendsto (fun q => V a b d 0 q) Filter.atTop (nhds (1 / 2 * μ a b d * i)) := by
  obtain ⟨i, hi, hX, hR, -⟩ := L.bolyai_30_S ax hup hn hS
  obtain ⟨j, hj, hY, h31⟩ := L.bolyai_31_S ax hup hn hS
  -- both theorems speak of the same i
  have hij : i = j := by
    obtain ⟨C, mC⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A L.M
    have h1 : C ≠ L.A := fun e => L.hAM (by
      rw [e] at mC; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mC.2))
    have h2 : C ≠ L.M := fun e => L.hAM (by rw [e] at mC; exact ax.h3 _ _ _ mC.2)
    have e := Real.exp_injective ((hX L mC.1 h1 h2).symm.trans (hY L mC.1 h1 h2))
    have p := (L.amFrame ax).len_pos ax (Ne.symm h1)
    rw [div_eq_div_iff hi.ne' hj.ne'] at e
    exact (mul_left_cancel₀ p.ne' e).symm
  rw [← hij] at h31
  refine ⟨i, hi, hX, fun {A M} hAM => ?_⟩
  have T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) {u v w : {X : P // G.Cong X P0 X Q0}}
      (_ : ¬ (G.planeG P0 Q0).Col u v w), ∃ (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame),
      Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i) ∧
        (G.planeG P0 Q0).SPar ∧ ArcLaw (G.planeG P0 Q0) (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
          (fun X Y => L.arcLen ax hup hn X.1 Y.1) i := fun {_ _} hPQ {_ _ _} n => by
    obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ n
    obtain ⟨Φ⟩ := aframe_exists axT
    have t := L.plane_trig ax hup hn axT h9 Φ hi h31
    exact ⟨axT, h9, Φ, t, plane_S ax hup hn hS hPQ n, L.arcLaw ax hup hn hS hX hR hPQ axT h9 Φ t⟩
  -- F is Euclid's plane
  obtain ⟨g, -⟩ := bolyai_21_F ax hup hn hAM
  have hF : (geomF G A M).Abs := ⟨g.a1, g.a2, g.a3, g.a4, g.a5, g.a6, g.a7, g.a8, g.a11⟩
  have Fσ : ¬ (geomF G A M).SPar := fun h => by
    obtain ⟨x, y, z, n, no⟩ := no_circle_S hF g.a9 h
    exact no (F_circle ax hup hn hAM n)
  have hs : ∀ {s : ℝ}, 0 < s → ∃ x y : {X : P // G.FSurf A M X}, x ≠ y ∧
      (L.amFrame ax).len ax x.1 y.1 = s := fun h => by
    obtain ⟨y, hy⟩ := F_other ax hup hn hAM (⟨A, Or.inl rfl⟩ : {X : P // G.FSurf A M X})
    obtain ⟨L1, e1, e2, -⟩ := frame_of ax hup hn hAM (X := A) (N := M) (Or.inl ⟨rfl, rfl⟩) y.2
      (fun e => hy (Subtype.ext e.symm))
    exact F_chord ax _ L1 hup hn e1 e2 h
  refine ⟨F_area ax hup hn _ hi T3 hAM hF g.a9 Fσ (L.F_arc_add ax hup hn hS hAM),
    fun {μ} m hf => ⟨fun {x} hx => ⟨⟨_, surfF_exists ax hup hn _ hi T3 hAM hf m hx⟩,
      fun {τ} s a b d => ?_⟩, ⟨_, volF_exists ax hup hn _ hi T3 hAM hf m⟩, fun {V} s a b d => ?_⟩⟩
  · rw [surfF_eq ax hup hn _ hi T3 hAM hf hF g.a9 Fσ m hs hx s, pow_two, ← Real.exp_add]
    congr 2; ring
  · have e : ∀ {q : ℝ}, 0 < q →
        V a b d 0 q = 1 / 2 * μ a b d * i * (1 - Real.exp (-(2 * q / i))) := fun hq => by
      rw [volF_eq ax hup hn _ hi T3 hAM hf hF g.a9 Fσ m hs s a b d hq, solidG]; ring
    refine ⟨e, ?_⟩
    have l := (strip_limit (r := 1 / 2 * μ a b d) hi).comp
      (Filter.tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
    refine l.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with q hq
    rw [e hq]; rfl

end LFrame

end Tarski
end Bolyai.Absolute
