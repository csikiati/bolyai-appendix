import Bolyai.Sine

/-!
# Spherical trigonometry in absolute space (§26)

* `bolyai_26_abs`: in every spherical triangle the sines of the sides are as the sines of the
  opposite angles, whether Σ or S holds.  The triangle need not have a right angle, and no foot of
  a perpendicular is assumed.
* `bolyai_26_right`: the case of Bolyai's proof, the angle at b right.

The sine of an angle of space (`IsSin`) is that of its measure in a plane through its points; it
exists and is unique (`isSin_exists`, `isSin_unique`).  The angle of a spherical triangle is that
of two planes, measured by perpendiculars to the edge (`EdgeSin`).

* `isSin_circ`: §25 for a height, on either side of the vertex;
* `plane_foot`: a point off a plane has a foot in it;
* `edge_height`: the height over a face is sin a times the height over the edge.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### The sine of an angle in space -/

section SpaceSine

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)

/-- **s is the sine of the angle xyz** of space: the sine of its measure in a plane through x, y, z. -/
def IsSin (X Y Z : P) (s : ℝ) : Prop :=
  ∃ (P0 Q0 : P) (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame) (x y z : {X : P // G.Cong X P0 X Q0}),
    x.1 = X ∧ y.1 = Y ∧ z.1 = Z ∧ s = Real.sin (Real.pi / 2 * ang axT Φ x y z)

include ax hup hn

open Classical in
omit ax hup hn in
/-- The circumference depends on the length of the radius only. -/
theorem girth_congr (ax : G.Abs) (F : G.Frame) {X Y X' Y' : P} (e : G.Cong X Y X' Y') :
    LFrame.girth ax F X Y = LFrame.girth ax F X' Y' := by
  have c : ∀ A B, G.Cong A B X Y = G.Cong A B X' Y' := fun A B => propext
    ⟨fun h => cong_trans ax.h1 ax.h2 h e, fun h => cong_trans ax.h1 ax.h2 h (cong_symm ax.h1 ax.h2 e)⟩
  have i : ∀ n, LFrame.circChord ax F X Y n = LFrame.circChord ax F X' Y' n := fun n => by
    unfold LFrame.circChord LFrame.isoBase
    have q : ∀ p q : ℝ → Prop, p = q → (if h : ∃ s, p s then Classical.choose h else 0) =
        if h : ∃ s, q s then Classical.choose h else 0 := fun p q e => by subst e; rfl
    exact q _ _ (funext fun s => by simp only [c])
  unfold LFrame.girth LFrame.circ LFrame.circPer
  simp only [i]

/-- Every angle has a sine. -/
theorem isSin_exists {X Y Z : P} (n : ¬ G.Col Y X Z) : ∃ s, IsSin (G := G) X Y Z s := by
  obtain ⟨P0, Q0, hPQ, hX, hY, hZ⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn X Y Z
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨Y, hY⟩ ⟨X, hX⟩ ⟨Z, hZ⟩ from n)
  obtain ⟨Φ⟩ := aframe_exists axT
  exact ⟨_, P0, Q0, hPQ, axT, h9, Φ, ⟨X, hX⟩, ⟨Y, hY⟩, ⟨Z, hZ⟩, rfl, rfl, rfl, rfl⟩

omit hup hn in
/-- The sine does not change when the arm is replaced by the foot of the height, on either side. -/
theorem sin_foot (h9 : G.A9) (Φ : G.AFrame) {A B C H : P} (n : ¬ G.Col A B C) (cH : G.Col A B H)
    (hHA : H ≠ A) : Real.sin (Real.pi / 2 * ang ax Φ B A C) =
      Real.sin (Real.pi / 2 * ang ax Φ H A C) := by
  have hAB := (ncne ax n).1
  have nH : ¬ G.Col A H C := fun k => n (c3 ax (Ne.symm hHA) (cll ax _ _) (by cp ax cH) k)
  by_cases b : G.Bet H A B
  · have s : ang ax Φ H A C + ang ax Φ C A B = 2 :=
      Φ.ameas_supp ax h9 (A := H) (B := A) (C := C) (D := B) nH b hAB.symm
    have c := ang_comm ax Φ (X := C) (Y := A) (Z := B) (fun k => n (by cp ax k))
    rw [show ang ax Φ B A C = 2 - ang ax Φ H A C by linarith,
      show Real.pi / 2 * (2 - ang ax Φ H A C) = Real.pi - Real.pi / 2 * ang ax Φ H A C by ring,
      Real.sin_pi_sub]
  · have o : G.Out A H B := by
      rcases cH with k | k | k
      · exact ⟨hHA, hAB.symm, Or.inr k⟩
      · exact ⟨hHA, hAB.symm, Or.inl (bs ax k)⟩
      · exact absurd k b
    rw [ang_out ax Φ (X := B) (Y := A) (Z := C) (X' := H) (Z' := C) (fun k => n (by cp ax k)) o
      (orefl ax (ncne ax n).2.1.symm)]

/-- **§25 for a height**: with h the foot of z on the line yx, ○hz = sin xyz · ○yz. -/
theorem isSin_circ (F : G.Frame) {X Y Z H : P} {s : ℝ} (hs : IsSin (G := G) X Y Z s) (n : ¬ G.Col Y X Z)
    (cH : G.Col Y X H) (p : ∀ W, G.Col Y X W → G.Per W H Z) :
    LFrame.girth ax F H Z = s * LFrame.girth ax F Y Z ∧ 0 < LFrame.girth ax F Y Z := by
  obtain ⟨P0, Q0, hPQ, axT, h9, Φ, x, y, z, ex, ey, ez, e⟩ := hs
  subst ex ey ez
  have nT : ¬ (G.planeG P0 Q0).Col y x z := n
  have b := LFrame.bolyai_25_abs ax hup hn F hPQ axT h9 Φ (A := x) (B := y) (C := z)
    (fun k => nT (by cp axT k))
  have hYX := (ncne ax n).1
  by_cases hHY : H = y.1
  · subst hHY
    have a : ang axT Φ x y z = 1 := ang_right axT h9 Φ
      (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p x.1 (crr ax _ _)))
      (fun k => hYX (congrArg Subtype.val k).symm) (fun k => (ncne ax n).2.1 (congrArg Subtype.val k).symm)
    rw [e, a, mul_one, Real.sin_pi_div_two, one_mul]
    exact ⟨rfl, b.1⟩
  have hH := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cH hYX y.2 x.2
  have hHZ : z.1 ≠ H := fun k => n (by rw [k]; exact cH)
  have nH : ¬ (G.planeG P0 Q0).Col y ⟨H, hH⟩ z := fun k => by
    have k' : G.Col y.1 H z.1 := k
    exact n (c3 ax (Ne.symm hHY) (cll ax _ _) (by cp ax cH) k')
  have q := (LFrame.bolyai_25_abs ax hup hn F hPQ axT h9 Φ (A := y) (B := ⟨H, hH⟩) (C := z) nH)
  have a : ang axT Φ y ⟨H, hH⟩ z = 1 := ang_right axT h9 Φ
    (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p y.1 (cll ax _ _)))
    (fun k => hHY (congrArg Subtype.val k).symm) (fun k => hHZ (congrArg Subtype.val k))
  obtain ⟨-, q2, -, -, q5⟩ := q
  rw [a, mul_one, Real.sin_pi_div_two, div_one, div_eq_iff q2.ne'] at q5
  have c : LFrame.girth ax F z.1 y.1 = LFrame.girth ax F y.1 z.1 := girth_congr ax F (ax.h1 _ _)
  rw [c] at q5 q2
  refine ⟨?_, q2⟩
  rw [q5, e, sin_foot axT h9 Φ (A := y) (B := x) (C := z) (H := ⟨H, hH⟩) nT cH
    (fun k => hHY (congrArg Subtype.val k))]

/-- The sine of an angle is one number, and it is positive. -/
theorem isSin_unique {X Y Z : P} {s s' : ℝ} (n : ¬ G.Col Y X Z) (h : IsSin (G := G) X Y Z s)
    (h' : IsSin (G := G) X Y Z s') : s = s' ∧ 0 < s := by
  obtain ⟨Φ⟩ := aframe_exists ax
  let F : G.Frame := ⟨Φ.Ap, Φ.O, Φ.A0, bs ax Φ.bA, Φ.hAp, (ncne ax Φ.nE).1⟩
  obtain ⟨H, cH, p⟩ := foot_ex ax Z Y X
  obtain ⟨a, g⟩ := isSin_circ ax hup hn F h n cH p
  obtain ⟨b, -⟩ := isSin_circ ax hup hn F h' n cH p
  refine ⟨mul_right_cancel₀ g.ne' (a.symm.trans b), ?_⟩
  obtain ⟨P0, Q0, -, axT, h9, Φ, x, y, z, ex, ey, ez, e⟩ := h
  subst ex ey ez
  have pi0 := Real.pi_pos
  have nT : ¬ (G.planeG P0 Q0).Col y x z := n
  rw [e]
  refine Real.sin_pos_of_mem_Ioo ⟨mul_pos (half_pos pi0) (Φ.ameas_pos axT h9 nT), ?_⟩
  have := mul_lt_mul_of_pos_left (Φ.ameas_lt_two axT h9 nT) (half_pos pi0)
  linarith

omit hup hn in
/-- The sine depends on the arms as rays. -/
theorem isSin_out {X Y Z Z' : P} {s : ℝ} (h : IsSin (G := G) X Y Z s) (n : ¬ G.Col Y X Z)
    (o : G.Out Y Z' Z) : IsSin (G := G) X Y Z' s := by
  obtain ⟨P0, Q0, hPQ, axT, h9, Φ, x, y, z, ex, ey, ez, e⟩ := h
  subst ex ey ez
  have nT : ¬ (G.planeG P0 Q0).Col y x z := n
  have cZ := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
  have hZ := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col y.1 z.1 Z' by cp ax cZ) o.2.1.symm y.2 z.2
  exact ⟨P0, Q0, hPQ, axT, h9, Φ, x, y, ⟨Z', hZ⟩, rfl, rfl, rfl, by
    rw [e, ang_out axT Φ (X' := x) (Z' := ⟨Z', hZ⟩) nT (orefl axT (ncne axT nT).1.symm) (out_T.2 o)]⟩

end SpaceSine

/-! ### The spherical triangle -/

section Sphere

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)

/-- **The angle of a spherical triangle at a**, on a sphere about o: the angle of the planes oab, oac.
At a point e of the edge oa let eu ⊥ oa on b's side in the plane oab, and ev ⊥ oa on c's side in the
plane oac; s is the sine of uev. -/
def EdgeSin (G : Tarski P) (O A B C : P) (s : ℝ) : Prop :=
  ∃ E U V, G.Col O A E ∧ (∀ W, G.Col O A W → G.Per W E U) ∧ (∀ W, G.Col O A W → G.Per W E V) ∧
    G.OS O A B U ∧ G.OS O A C V ∧ IsSin (G := G) U E V s

include ax hup hn

omit hup hn in
/-- Congruent angles have congruent heights. -/
theorem foot_cong {X Y Z X' Y' Z' H H' : P} (g : G.CongA X Y Z X' Y' Z') (e : G.Cong Y Z Y' Z')
    (cH : G.Col Y X H) (p : ∀ W, G.Col Y X W → G.Per W H Z)
    (cH' : G.Col Y' X' H') (p' : ∀ W, G.Col Y' X' W → G.Per W H' Z') : G.Cong H Z H' Z' := by
  obtain ⟨hX, hZ, hX', hZ', k⟩ := id g
  obtain ⟨X1, o1, e1⟩ := LFrame.ray_pt ax hX' hX.symm
  have k1 := k X Z X1 Z' (orefl ax hX) (orefl ax hZ) o1 (orefl ax hZ') (cong_symm ax.h1 ax.h2 e1) e
  have c1 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o1
  obtain ⟨H1, c3H⟩ := l4_14 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (A := Y) (B := X) (C := H) cH (cong_symm ax.h1 ax.h2 e1)
  have c4 : G.Col Y' X1 H1 := col_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cH c3H
  have k2 := l4_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cH c3H e k1 hX.symm
  have cc : ∀ W, G.Col Y' X' W → G.Col Y' X1 W := fun W h => c3 ax hX'.symm (cll ax _ _) (by cp ax c1) h
  have c5 : G.Col Y' X' H1 := c3 ax o1.1.symm (cll ax _ _) (by cp ax c1) c4
  have : H1 = H' := by
    by_cases h : H1 = Y'
    · have hHY : H = Y := by
        have := c3H.2.1; rw [h] at this; exact (ax.h3 _ _ _ this).symm
      have q : G.Per X1 H1 Z' := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (p X (crr ax _ _))
        ⟨by have := c3H.2.2; cg ax this, k1, k2⟩
      exact foot_one ax c5 cH' (foot_all ax hX'.symm c5 (by cp ax c1)
        (fun e => o1.1 (e.trans h)) q) p'
    · have q : G.Per Y' H1 Z' := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (p Y (cll ax _ _))
        ⟨by have := c3H.2.1; cg ax this, e, k2⟩
      exact foot_one ax c5 cH' (foot_all ax hX'.symm c5 (cll ax _ _) (Ne.symm h) q) p'
  rw [← this]; exact k2

/-- A point off a plane has a foot in it. -/
theorem plane_foot {P0 Q0 O A B C : P} (hPQ : P0 ≠ Q0) (hO : G.Cong O P0 O Q0)
    (hA : G.Cong A P0 A Q0) (hB : G.Cong B P0 B Q0) (nB : ¬ G.Col O A B) (nC : ¬ G.Cong C P0 C Q0) :
    ∃ D, G.Cong D P0 D Q0 ∧ ∀ W, G.Cong W P0 W Q0 → G.Per W D C := by
  have hOA := (ncne ax nB).1
  have ps : ∀ {X Y Z : P}, G.Per X Y Z → G.Per Z Y X := fun h => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h
  -- e the foot on oa, k another point of oa, eu ⊥ oa in the plane
  obtain ⟨E, cE, pE⟩ := foot_ex ax C O A
  have hE := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cE hOA hO hA
  obtain ⟨K, cK, hKE⟩ : ∃ K, G.Col O A K ∧ E ≠ K := by
    by_cases h : O = E
    · exact ⟨A, crr ax _ _, fun k => hOA (h.trans k)⟩
    · exact ⟨O, cll ax _ _, Ne.symm h⟩
  have hK := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cK hOA hO hA
  have nK : ¬ G.Col E K B := fun k => nB (c3 ax hKE (c3 ax hOA cE cK (cll ax _ _))
    (c3 ax hOA cE cK (crr ax _ _)) k)
  obtain ⟨U, hU, q, hUE, osU⟩ := perp_at_side ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hKE hE hK hB nK
  have nU : ¬ G.Col E K U := by obtain ⟨_, -, t⟩ := osU; exact t.1
  -- d the foot on eu
  obtain ⟨D, cD, pD⟩ := foot_ex ax C E U
  have hD := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cD hUE.symm hE hU
  have hCD : C ≠ D := fun k => nC (by rw [k]; exact hD)
  refine ⟨D, hD, fun W hW => ?_⟩
  -- cd ⊥ dk
  have pK : G.Per K D C := by
    obtain ⟨C2, m, e⟩ := pD E (cll ax _ _)
    have kC : G.Per K E C := pE K cK
    have pKD : G.Per K E D := by
      by_cases h : D = E
      · rw [h]; exact per_trivial ax.h1 ax.h2 ax.h3 ax.h4 K E
      · exact ps (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (ps (q K (crr ax _ _))) hUE cD)
    by_cases h : D = E
    · rw [h]; exact kC
    · -- k e ⊥ the plane d e c, so k e ⊥ e c₂
      obtain ⟨P1, Q1, hP, g1, g2, g3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn D E C
      have nT : ¬ G.Col D E C := fun k => by
        have := c3 ax h (cll ax _ _) (crr ax _ _) k
        exact nC (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 this h hD hE)
      have g4 : G.Cong C2 P1 C2 Q1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col C D C2 from Or.inl m.1) hCD g3 g1
      have k2 := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hP g2 g1 g3 nT hKE.symm pKD kC C2 g4
      exact ⟨C2, m, l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 kC k2 (cong_refl ax.h1 ax.h2 _ _) e⟩
  by_cases h : D = E
  · exact ps (normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hD hK hU (by rw [h]; exact fun k => nU (by cp ax k)) hCD (ps pK)
      (ps (pD U (crr ax _ _))) W hW)
  · refine ps (normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hD hK hE (fun k => ?_) hCD (ps pK) (ps (pD E (cll ax _ _))) W hW)
    exact nU (by have := c3 ax (Ne.symm h) (cll ax _ _) (by cp ax k) (by cp ax cD); exact this)

/-- **The height over a face, seen from an edge**: c is off the plane oab, d its foot in that plane, e
its foot on oa.  Then ○dc = sin a · ○ec, a the angle of the planes at oa. -/
theorem edge_height (F : G.Frame) {P0 Q0 O A B C D E : P} {s : ℝ} (hPQ : P0 ≠ Q0) (hO : G.Cong O P0 O Q0)
    (hA : G.Cong A P0 A Q0) (hB : G.Cong B P0 B Q0) (nB : ¬ G.Col O A B) (nC : ¬ G.Cong C P0 C Q0)
    (hD : G.Cong D P0 D Q0) (pD : ∀ W, G.Cong W P0 W Q0 → G.Per W D C) (cE : G.Col O A E)
    (pE : ∀ W, G.Col O A W → G.Per W E C) (hs : EdgeSin G O A B C s) :
    LFrame.girth ax F D C = s * LFrame.girth ax F E C := by
  obtain ⟨E1, U, V, c1, pU, pV, sU, sV, hsin⟩ := hs
  have hOA := (ncne ax nB).1
  have inP : ∀ {W}, G.Col O A W → G.Cong W P0 W Q0 := fun k =>
    plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hOA hO hA
  have hE := inP cE
  have nCl : ¬ G.Col O A C := fun k => nC (inP k)
  have hCE : C ≠ E := fun k => nC (by rw [k]; exact hE)
  -- the perpendicular at e, in the plane oab
  obtain ⟨K, cK, hKE⟩ : ∃ K, G.Col O A K ∧ E ≠ K := by
    by_cases h : O = E
    · exact ⟨A, crr ax _ _, fun k => hOA (h.trans k)⟩
    · exact ⟨O, cll ax _ _, Ne.symm h⟩
  have nK : ¬ G.Col E K B := fun k => nB (c3 ax hKE (c3 ax hOA cE cK (cll ax _ _))
    (c3 ax hOA cE cK (crr ax _ _)) k)
  obtain ⟨U0, hU0, q0, hUE, os0⟩ := perp_at_side ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hKE hE (inP cK) hB nK
  have line : ∀ {W}, G.Col O A W → G.Col E K W := fun k => c3 ax hOA cE cK k
  have pU0 : ∀ W, G.Col O A W → G.Per W E U0 := fun W h => q0 W (line h)
  have os1 : G.OS O A B U0 := os_sameline ax hKE hOA (c3 ax hOA cE cK (cll ax _ _))
    (c3 ax hOA cE cK (crr ax _ _)) os0
  -- the angle does not change along the edge
  have hU : U ≠ E1 := fun k => by obtain ⟨_, -, t⟩ := sU; exact t.1 (by rw [k]; exact c1)
  have hV : V ≠ E1 := fun k => by obtain ⟨_, -, t⟩ := sV; exact t.1 (by rw [k]; exact c1)
  have g : G.CongA U E1 V U0 E C := dihedral_move ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hOA c1 cE pU pV pU0 pE hU hV hUE hCE
    (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm sU) os1) (os_symm sV)
  -- d is on the line e u₀
  have pED : ∀ W, G.Col O A W → G.Per W E D := by
    obtain ⟨E2, c2, p2⟩ := foot_ex ax D O A
    have : E2 = E := by
      refine foot_one ax c2 cE (fun W hW => ?_) pE
      obtain ⟨W', m, e⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p2 W hW)
      have hW' : G.Cong W' P0 W' Q0 := by
        by_cases h : W = E2
        · have : W' = W := by
            rw [h] at m; rw [h]; exact (ax.h3 _ _ _ (by have := m.2; cg ax this)).symm
          rw [this]; exact inP hW
        · exact inP (c3 ax h |> fun f => by
            have a := f (cll ax W E2) (crr ax W E2) (Or.inl m.1)
            exact c3 ax h (c3 ax hOA hW c2 (cll ax _ _)) (c3 ax hOA hW c2 (crr ax _ _)) a)
      have x := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pD W (inP hW)))
        (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pD W' hW')) (cong_refl ax.h1 ax.h2 _ _) e
      exact per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ⟨W', m, x⟩
    rw [← this]; exact p2
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨O, hO⟩ ⟨A, hA⟩ ⟨B, hB⟩ from nB)
  have cD : G.Col E U0 D := by
    have := per_per_col axT.h1 axT.h2 axT.h3 axT.h5 axT.h6 h9 (A := ⟨U0, hU0⟩) (B := ⟨D, hD⟩)
      (X := ⟨E, hE⟩) (C := ⟨K, inP cK⟩)
      (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pU0 K cK))) (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pED K cK)))
      (fun k => hKE (congrArg Subtype.val k))
    have this' : G.Col U0 D E := this
    cp ax this'
  have pD' : ∀ W, G.Col E U0 W → G.Per W D C := fun W h =>
    pD W (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h hUE.symm hE hU0)
  -- the height over the angle u e₁ v
  have nCU : ¬ G.Col E U0 C := fun k => nC (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hUE.symm hE hU0)
  have nUV : ¬ G.Col E1 U V := fun k =>
    ncol_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g (fun h => nCU (by cp ax h)) (by cp ax k)
  obtain ⟨V', oV, eV⟩ := LFrame.ray_pt ax hV hCE.symm
  have cV := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oV
  have nUV' : ¬ G.Col E1 U V' := fun k => nUV (by
    have := c3 ax oV.1.symm (cll ax _ _) (by cp ax k) (by cp ax cV); cp ax this)
  have g' : G.CongA U E1 V' U0 E C := conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g (orefl ax hU) oV (orefl ax hUE) (orefl ax hCE)
  obtain ⟨H', cH', pH'⟩ := foot_ex ax V' E1 U
  have r := (isSin_circ ax hup hn F (isSin_out ax hsin nUV oV) nUV' cH' pH').1
  have k := foot_cong ax g' eV cH' pH' cD pD'
  rw [← girth_congr ax F k, r, girth_congr ax F eV]

/-- **Bolyai, Appendix §26, in absolute space**: "In quovis sphaerico Δlo sunt sinus laterum, uti sinus
∠lorum iisdem oppositorum."  On a sphere about o let abc be a spherical triangle: oab is a plane, c is
off it.  Then sin bc : sin a = sin ac : sin b, whether Σ or S holds.  The side bc is the angle boc,
and the angle at a is that of the planes oab, oac (`EdgeSin`).  "E quo promanans Trigonometria
sphaerica, ab Axiomate XI independenter stabilita est."  No foot of a perpendicular is assumed, and
the triangle need not have a right angle. -/
theorem bolyai_26_abs {P0 Q0 O A B C : P} {sac sbc sa sb : ℝ} (hPQ : P0 ≠ Q0) (hO : G.Cong O P0 O Q0)
    (hA : G.Cong A P0 A Q0) (hB : G.Cong B P0 B Q0) (nB : ¬ G.Col O A B) (nC : ¬ G.Cong C P0 C Q0)
    (hac : IsSin (G := G) A O C sac) (hbc : IsSin (G := G) B O C sbc) (ha : EdgeSin G O A B C sa)
    (hb : EdgeSin G O B A C sb) : sbc * sb = sac * sa := by
  obtain ⟨Φ⟩ := aframe_exists ax
  let F : G.Frame := ⟨Φ.Ap, Φ.O, Φ.A0, bs ax Φ.bA, Φ.hAp, (ncne ax Φ.nE).1⟩
  obtain ⟨hOA, hOB, -⟩ := ncne ax nB
  have nB' : ¬ G.Col O B A := fun k => nB (by cp ax k)
  have n1 : ¬ G.Col O A C := fun k => nC (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hOA hO hA)
  have n2 : ¬ G.Col O B C := fun k => nC (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hOB hO hB)
  obtain ⟨D, hD, pD⟩ := plane_foot ax hup hn hPQ hO hA hB nB nC
  obtain ⟨E, cE, pE⟩ := foot_ex ax C O A
  obtain ⟨K, cK, pK⟩ := foot_ex ax C O B
  have r1 := edge_height ax hup hn F hPQ hO hA hB nB nC hD pD cE pE ha
  have r2 := edge_height ax hup hn F hPQ hO hB hA nB' nC hD pD cK pK hb
  obtain ⟨r3, g⟩ := isSin_circ ax hup hn F hac n1 cE pE
  obtain ⟨r4, -⟩ := isSin_circ ax hup hn F hbc n2 cK pK
  refine mul_right_cancel₀ g.ne' ?_
  rw [r3] at r1
  rw [r4] at r2
  linarith

/-- The case of Bolyai's proof, the angle at b right: sin ac : sin bc = 1 : sin a. -/
theorem bolyai_26_right {P0 Q0 O A B C E U V : P} {sac sbc sa : ℝ} (hPQ : P0 ≠ Q0) (hO : G.Cong O P0 O Q0)
    (hA : G.Cong A P0 A Q0) (hB : G.Cong B P0 B Q0) (nB : ¬ G.Col O A B) (nC : ¬ G.Cong C P0 C Q0)
    (cE : G.Col O B E) (pU : ∀ W, G.Col O B W → G.Per W E U) (pV : ∀ W, G.Col O B W → G.Per W E V)
    (sU : G.OS O B A U) (sV : G.OS O B C V) (right : G.Per U E V)
    (hac : IsSin (G := G) A O C sac) (hbc : IsSin (G := G) B O C sbc) (ha : EdgeSin G O A B C sa) :
    sbc = sac * sa := by
  have hU : U ≠ E := fun k => by obtain ⟨_, -, t⟩ := sU; exact t.1 (by rw [k]; exact cE)
  have hV : V ≠ E := fun k => by obtain ⟨_, -, t⟩ := sV; exact t.1 (by rw [k]; exact cE)
  have n : ¬ G.Col E U V := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 right (by cp ax k)).elim hU hV
  have one : IsSin (G := G) U E V 1 := by
    obtain ⟨s, P1, Q1, hP, axT, h9, Φ, x, y, z, ex, ey, ez, e⟩ := isSin_exists ax hup hn n
    subst ex ey ez
    have a : ang axT Φ x y z = 1 := ang_right axT h9 Φ (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 right)
      (fun k => hU (congrArg Subtype.val k)) (fun k => hV (congrArg Subtype.val k))
    exact ⟨P1, Q1, hP, axT, h9, Φ, x, y, z, rfl, rfl, rfl, by
      rw [a, mul_one, Real.sin_pi_div_two]⟩
  have := bolyai_26_abs ax hup hn hPQ hO hA hB nB nC hac hbc ha ⟨E, U, V, cE, pU, pV, sU, sV, one⟩
  linarith

/-- The angles of a spherical triangle have sines. -/
theorem edgeSin_exists {P0 Q0 O A B C : P} (hO : G.Cong O P0 O Q0) (hA : G.Cong A P0 A Q0)
    (hB : G.Cong B P0 B Q0) (nB : ¬ G.Col O A B) (nC : ¬ G.Cong C P0 C Q0) :
    ∃ s, EdgeSin G O A B C s := by
  have hOA := (ncne ax nB).1
  have n1 : ¬ G.Col O A C := fun k => nC (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hOA hO hA)
  obtain ⟨P1, Q1, -, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O A C
  obtain ⟨U, hU, pU, hUO, sU⟩ := perp_at_side ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hOA hO hA hB nB
  obtain ⟨V, hV, pV, hVO, sV⟩ := perp_at_side ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hOA h1 h2 h3 n1
  have n : ¬ G.Col O U V := fun k => by
    have : G.Cong V P0 V Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hUO.symm hO hU
    have := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA hO hA this sV
    exact nC this
  obtain ⟨s, hs⟩ := isSin_exists ax hup hn n
  exact ⟨s, O, U, V, cll ax _ _, pU, pV, sU, sV, hs⟩

end Sphere

end Tarski
end Bolyai.Absolute
