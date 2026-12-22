import Bolyai.SolidF

/-!
# Equal triangles on one side (§39–§41)

Plane geometry (A1–A9, A11), for every area (`IsArea`), in Σ and in S.  Let m, n be the midpoints of
the sides ac, bc of a triangle, and pq the parallel through c to the line mn, that is the line at
equal distance from it (§27; `OnPar`).

* `bolyai_39_area` (§39): if d is on pq then abc and abd have equal areas.
* `bolyai_40` (§40): if abc and abd, on one side of ab, have equal areas, then d is on pq, and the
  two triangles have equal angle sums.  `bolyai_40_iff` states both directions together.
* `bolyai_41` (§41): any two triangles with equal areas have equal angle sums; `bolyai_41_S`: in S
  the converse holds as well.

On the way: `mid_area`, the triangle and the quadrilateral over the feet of a and b on mn, for every
triangle (`midline` in `Area.lean` needs ab to be the longest side); `quad_same`, such a
quadrilateral is given by its summit and its area; `sigma_sum`, the angle sum in Σ is 2R.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

section Midline

variable (ax : G.Abs) (h9 : G.A9)
include ax

/-! ### The line through the midpoints -/

/-- **d is on the line pq through c, parallel (at equal distance, §27) to the line uv**: on c's side of
uv, and at c's distance from it. -/
def OnPar (T : Tarski P) (U V C D : P) : Prop :=
  T.OS U V C D ∧ ∃ H K, (T.Col U V H ∧ ∀ W, T.Col U V W → T.Per W H C) ∧
    (T.Col U V K ∧ ∀ W, T.Col U V W → T.Per W K D) ∧ T.Cong H C K D

/-- Two right angles and equal legs: the base line and the summit line do not meet. -/
theorem quad_apart {A O W B : P} (q : Quad G A O W B) :
    ∀ X, G.Col A B X → ¬ G.Col O W X := by
  have s : G.Saccheri O W B A := ⟨q.pO, q.pW, q.e, os_symm q.os⟩
  obtain ⟨hOW, hAO, hBW, hBA, nB, nA⟩ := sacc_ne ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 s
  obtain ⟨M, mM⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 O W
  obtain ⟨N, mN⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A B
  obtain ⟨p1, p2⟩ := sacc_mid ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 s mM mN
  have hMO : M ≠ O := fun k => hOW (by rw [k] at mM; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mM.2))
  have hNA : N ≠ A := fun k => hBA (by rw [k] at mN; exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mN.2)).symm)
  have cM : G.Col O W M := by cb ax mM.1
  have cN : G.Col A B N := by cb ax mN.1
  have hMN : M ≠ N := fun k => by
    refine l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨nA, nB, M, cM, ?_⟩ q.os
    rw [k]; exact mN.1
  intro X k1 k2
  have pM := foot_all ax hOW cM (cll ax _ _) hMO.symm p1 X k2
  have pN := foot_all ax hBA.symm cN (cll ax _ _) hNA.symm (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2) X k1
  exact hMN (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pM pN)

/-- The feet of a and b on the line of the midpoints of ac and bc: they are the images of the foot of c
in the half-turns about the midpoints. -/
theorem mid_feet {A B C D E : P} (n : ¬ G.Col A B C) (mD : G.Midpoint D A C) (mE : G.Midpoint E B C) :
    ∃ X O W, ¬ G.Col D E C ∧ (G.Col D E X ∧ ∀ U, G.Col D E U → G.Per U X C) ∧
      (G.Col D E O ∧ ∀ U, G.Col D E U → G.Per U O A) ∧
      (G.Col D E W ∧ ∀ U, G.Col D E U → G.Per U W B) ∧
      G.Midpoint D X O ∧ G.Midpoint E X W ∧ O ≠ W ∧ G.Cong X C O A ∧ Quad G A O W B := by
  have hAC := (ncne ax n).2.1
  have hBC := (ncne ax n).2.2
  have hEC : E ≠ C := fun e => hBC (by rw [e] at mE; exact ax.h3 _ _ _ mE.2)
  have hDC : D ≠ C := fun e => hAC (by rw [e] at mD; exact ax.h3 _ _ _ mD.2)
  have nEA : ¬ G.Col E C A := fun k => n (c3 ax hEC (by cp ax k) (by cb ax mE.1) (crr ax _ _))
  have nT : ¬ G.Col D E C := fun k => nEA (c3 ax hDC (by cp ax k) (crr ax _ _) (by cb ax mD.1))
  have hDE := (ncne ax nT).1
  have mD' : G.Midpoint D C A := ⟨bs ax mD.1, by cg ax (mD.2)⟩
  have mE' : G.Midpoint E C B := ⟨bs ax mE.1, by cg ax (mE.2)⟩
  obtain ⟨X, cX, pX⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nT
  obtain ⟨O, mO⟩ := reflect_exists ax.h1 ax.h2 ax.h4 D X
  obtain ⟨W, mW⟩ := reflect_exists ax.h1 ax.h2 ax.h4 E X
  have cO := half_col ax hDE (cll ax _ _) cX mO
  have cW := half_col ax hDE (crr ax _ _) cX mW
  have pO : ∀ U, G.Col D E U → G.Per U O A := fun U cU => by
    obtain ⟨U', mU⟩ := reflect_exists ax.h1 ax.h2 ax.h4 D U
    exact half_per ax ⟨bs ax mU.1, by cg ax (mU.2)⟩ mO mD' (pX U' (half_col ax hDE (cll ax _ _) cU mU))
  have pW : ∀ U, G.Col D E U → G.Per U W B := fun U cU => by
    obtain ⟨U', mU⟩ := reflect_exists ax.h1 ax.h2 ax.h4 E U
    exact half_per ax ⟨bs ax mU.1, by cg ax (mU.2)⟩ mW mE' (pX U' (half_col ax hDE (crr ax _ _) cU mU))
  have hOW : O ≠ W := fun e => hDE (by
    rw [← e] at mW
    exact l7_17 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 mO mW)
  have g1 := half_cong ax mO mD'
  have g2 := half_cong ax mW mE'
  have t1 := half_ts ax hDE nT (cll ax _ _) mD'
  have t2 := half_ts ax hDE nT (crr ax _ _) mE'
  have os : G.OS D E A B := l9_8_1 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t1) (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t2)
  exact ⟨X, O, W, nT, ⟨cX, pX⟩, ⟨cO, pO⟩, ⟨cW, pW⟩, mO, mW, hOW, g1,
    ⟨per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pO W cW), pW O cO, ctr ax (cong_symm ax.h1 ax.h2 g1) g2, os_sameline ax hDE hOW cO cW os⟩⟩

include h9

/-- **§39 for every triangle**: abc has the area of the quadrilateral over the feet of a and b on the line
of the midpoints of ac and bc, whatever the place of c on its parallel. -/
theorem mid_area {A B C D E O W : P} (n : ¬ G.Col A B C) (mD : G.Midpoint D A C)
    (mE : G.Midpoint E B C) (fO : G.Col D E O ∧ ∀ U, G.Col D E U → G.Per U O A)
    (fW : G.Col D E W ∧ ∀ U, G.Col D E U → G.Per U W B) {μ : P → P → P → ℝ} (m : IsArea G μ) :
    μ A B C = qarea μ A O W B := by
  obtain ⟨X, O', W', nT, fX, fO', fW', mO, mW, hOW, -, q⟩ := mid_feet ax n mD mE
  have e1 : O' = O := foot_one ax fO'.1 fO.1 fO'.2 fO.2
  have e2 : W' = W := foot_one ax fW'.1 fW.1 fW'.2 fW.2
  rw [e1] at mO hOW q
  rw [e2] at mW hOW q
  have hDE := (ncne ax nT).1
  -- the ray from the foot of the first vertex towards the foot of the second
  have key : ∀ {A B C D E O W : P}, G.Midpoint D A C → O ≠ W → Quad G A O W B →
      (D = O ∨ G.Out O D W) → μ A B C = qarea μ A O W B := by
    intro A B C D E O W mD hOW q r
    obtain ⟨Q, bQ, hQ⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 W O
    let F : G.Frame := ⟨Q, O, W, bs ax bQ, hQ.symm, hOW⟩
    have bD : G.Bet Q O D := by
      rcases r with e | ⟨h1, -, b | b⟩
      · rw [e]; exact betr ax _ _
      · exact bs ax (bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 (bs ax b) bQ)
      · exact bs ax (bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (bs ax b) bQ hOW.symm)
    have vD := V_ray ax F (X := D) bD
    have vW := V_ray ax F (X := W) (bs ax bQ)
    have s0 : 0 < F.len ax O W / 2 := half_pos (F.len_pos ax hOW)
    have eW : 2 * (F.len ax O W / 2) = F.len ax F.O W := by
      change _ = F.len ax O W; ring
    have ov : Over ax F (F.len ax O W / 2) A B := by
      refine ⟨s0, foot_all ax hOW (cll ax _ _) (crr ax _ _) hOW.symm (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q.pO), ?_, ?_, q.os⟩
      · rw [eW, vW]; exact foot_all ax hOW (crr ax _ _) (cll ax _ _) hOW q.pW
      · rw [eW, vW]; exact q.e
    obtain ⟨N, hN⟩ := exists_nat_gt (F.len ax O D / (F.len ax O W / 2))
    rw [div_lt_iff₀ s0] at hN
    have r := slide ax h9 F m ov N (F.len_nonneg ax O D) (by linarith) (by rw [vD]; exact mD)
    rw [eW, vW] at r
    exact r
  have two : (D = O ∨ G.Out O D W) ∨ (E = W ∨ G.Out W E O) := by
    by_cases h1 : D = O
    · exact Or.inl (Or.inl h1)
    by_cases h2 : E = W
    · exact Or.inr (Or.inl h2)
    have o1 : G.Out O D X := obet ax (bs ax mO.1) h1
    have o2 : G.Out W E X := obet ax (bs ax mW.1) h2
    have hXO := o1.2.1
    have k : G.Col X O W := c3 ax hDE fX.1 fO.1 fW.1
    rcases k with b | b | b
    · exact Or.inr (Or.inr (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o2 (out_symm (obet ax (bs ax b) hOW))))
    · exact Or.inl (Or.inr (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o1 (out_symm (obet ax b hOW.symm))))
    · exact Or.inl (Or.inr (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o1 (obet ax (bs ax b) hXO)))
  rcases two with r | r
  · exact key (E := E) mD hOW q r
  · have q' : Quad G B W O A := ⟨per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q.pW, per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q.pO, cong_symm ax.h1 ax.h2 q.e,
      os_symm (os_swap ax.h3 ax.h4 ax.h6 ax.h7 q.os)⟩
    have e := key (E := D) mE hOW.symm q' r
    obtain ⟨X1, x1, x2, -⟩ := sacc_cross ax h9 q.pO q.pW q.os
    have d := mquad ax m (A := A) (B := O) (C := W) (D := B) x1 x2
    rw [← mswap ax m A B C] at e
    rw [e]
    unfold qarea
    obtain ⟨_, _, _, _, _⟩ := m6 ax m B W O
    obtain ⟨_, _, _, _, _⟩ := m6 ax m B O A
    obtain ⟨_, _, _, _, _⟩ := m6 ax m A O B
    obtain ⟨_, _, _, _, _⟩ := m6 ax m O W B
    linarith

/-- If a and d are on two sides of a line at equal distances, the midpoint of ad is on it. -/
theorem mid_on {U V A D O K : P} (ts : G.TS U V A D) (fO : G.Col U V O ∧ ∀ W, G.Col U V W → G.Per W O A)
    (fK : G.Col U V K ∧ ∀ W, G.Col U V W → G.Per W K D) (e : G.Cong O A K D) :
    ∃ M, G.Col U V M ∧ G.Midpoint M A D := by
  have hUV := (ncne ax ts.1).1
  obtain ⟨M, mM⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 O K
  obtain ⟨D', mD⟩ := reflect_exists ax.h1 ax.h2 ax.h4 M A
  have cM : G.Col U V M := by
    by_cases h : O = K
    · have b := mM.1
      rw [← h] at b
      rw [← ax.h6 _ _ b]; exact fO.1
    · exact c3 ax h (c3 ax hUV fO.1 fK.1 (cll ax _ _)) (c3 ax hUV fO.1 fK.1 (crr ax _ _)) (by cb ax mM.1)
  have p : ∀ W, G.Col U V W → G.Per W K D' := fun W cW => by
    obtain ⟨W', mW⟩ := reflect_exists ax.h1 ax.h2 ax.h4 M W
    exact half_per ax ⟨bs ax mW.1, by cg ax (mW.2)⟩ mM mD (fO.2 W' (half_col ax hUV cM cW mW))
  have os : G.OS U V D D' := l9_8_1 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 ts) (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (half_ts ax hUV ts.1 cM mD))
  obtain ⟨W, cW, hW⟩ : ∃ W, G.Col U V W ∧ W ≠ K := by
    by_cases h : U = K
    · exact ⟨V, crr ax _ _, fun k => hUV (h.trans k.symm)⟩
    · exact ⟨U, cll ax _ _, h⟩
  have g := half_cong ax mM mD
  have q := perp_unique ax h9 (fK.2 W cW) (p W cW) (ctr ax (cong_symm ax.h1 ax.h2 e) g)
    (os_sameline ax hUV hW cW fK.1 os)
  rw [← q] at mD
  exact ⟨M, cM, mD⟩

/-- The line of the midpoints lies on c's side of ab. -/
theorem mid_side {A B C M N O W : P} (mM : G.Midpoint M A C)
    (hMN : M ≠ N) (cO : G.Col M N O) (cW : G.Col M N W) (q : Quad G A O W B) :
    ∀ Y, G.Col M N Y → G.OS A B C Y := by
  have ap := quad_apart ax q
  have onOW : ∀ {Y : P}, G.Col M N Y → G.Col O W Y := fun k => c3 ax hMN cO cW k
  have off : ∀ {Y : P}, G.Col M N Y → ¬ G.Col A B Y := fun k k' => ap _ k' (onOW k)
  have hMA : M ≠ A := fun e => off (cll ax M N) (by rw [e]; exact cll ax _ _)
  have oC : G.OS A B C M := os_symm (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (off (cll ax _ _))) (cll ax _ _)
    (obet ax mM.1 hMA))
  intro Y cY
  by_cases h : M = Y
  · rw [← h]; exact oC
  · refine os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oC (os_of_disjoint ax h9 (fun Z k1 k2 => ap Z k1 ?_) (off (cll ax _ _)) (off cY))
    exact onOW (c3 ax h (c3 ax hMN (cll ax _ _) cY (cll ax _ _)) (c3 ax hMN (cll ax _ _) cY (crr ax _ _)) k2)

/-- **Bolyai, Appendix §39**: "Δlorum agc, agh … verticesque in pq~ habentium aequalitas".  If d is on the
parallel through c to the line mn of the midpoints of ac and bc, then d is on c's side of ab, the
midpoints of ad and bd are on mn too, and abc and abd have equal areas, whatever the area. -/
theorem bolyai_39_area {A B C D M N : P} (n : ¬ G.Col A B C) (mM : G.Midpoint M A C)
    (mN : G.Midpoint N B C) (h : OnPar G M N C D) :
    ¬ G.Col A B D ∧ G.OS A B C D ∧
      (∃ M' N', G.Midpoint M' A D ∧ G.Midpoint N' B D ∧ G.Col M N M' ∧ G.Col M N N') ∧
      ∀ μ, IsArea G μ → μ A B C = μ A B D := by
  obtain ⟨X, O, W, nC, fX, fO, fW, -, -, hOW, e, q⟩ := mid_feet ax n mM mN
  obtain ⟨os, H, K, fH, fK, eH⟩ := h
  have hMN := (ncne ax nC).1
  have eX : H = X := foot_one ax fH.1 fX.1 fH.2 fX.2
  rw [eX] at eH
  have mM' : G.Midpoint M C A := ⟨bs ax mM.1, by cg ax (mM.2)⟩
  have mN' : G.Midpoint N C B := ⟨bs ax mN.1, by cg ax (mN.2)⟩
  have t1 := ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (half_ts ax hMN nC (cll ax _ _) mM') os)
  have t2 := ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (half_ts ax hMN nC (crr ax _ _) mN') os)
  obtain ⟨M', cM, m1⟩ := mid_on ax h9 t1 fO fK (ctr ax (cong_symm ax.h1 ax.h2 e) eH)
  obtain ⟨N', cN, m2⟩ := mid_on ax h9 t2 fW fK (ctr ax (cong_symm ax.h1 ax.h2 q.e) (ctr ax (cong_symm ax.h1 ax.h2 e) eH))
  have ap := quad_apart ax q
  have onOW : ∀ {Y : P}, G.Col M N Y → G.Col O W Y := fun k => c3 ax hMN fO.1 fW.1 k
  have off : ∀ {Y : P}, G.Col M N Y → ¬ G.Col A B Y := fun k k' => ap _ k' (onOW k)
  have nD : ¬ G.Col A B D := fun k => by
    have hAD : A ≠ D := fun e => off cM (by
      rw [← e] at m1; rw [← ax.h6 _ _ m1.1]; exact cll ax _ _)
    exact off cM (c3 ax hAD (cll ax _ _) (by cp ax k) (by cb ax m1.1))
  have side := mid_side ax h9 mM hMN fO.1 fW.1 q
  have hM'A : M' ≠ A := fun e => off cM (by rw [e]; exact cll ax _ _)
  have oD : G.OS A B M' D := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (off cM)) (cll ax _ _) (obet ax m1.1 hM'A)
  -- the same feet for abd
  obtain ⟨-, -, -, nC', -⟩ := mid_feet ax nD m1 m2
  have hMN' := (ncne ax nC').1
  have up : ∀ {Y : P}, G.Col M N Y → G.Col M' N' Y := fun k => c3 ax hMN cM cN k
  have fr : ∀ {Y : P}, G.Col M' N' Y → G.Col M N Y := fun k =>
    c3 ax hMN' (up (cll ax _ _)) (up (crr ax _ _)) k
  refine ⟨nD, os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (side M' cM) oD, ⟨M', N', m1, m2, cM, cN⟩, fun μ m => ?_⟩
  rw [mid_area ax h9 n mM mN fO fW m, mid_area ax h9 nD m1 m2 ⟨up fO.1, fun U k => fO.2 U (fr k)⟩
    ⟨up fW.1, fun U k => fW.2 U (fr k)⟩ m]

/-! ### Angle sums, in Σ and in S -/

/-- The angle sum of a triangle, in right angles. -/
noncomputable def angSum (Φ : G.AFrame) (A B C : P) : ℝ :=
  ang ax Φ B A C + ang ax Φ A B C + ang ax Φ A C B

/-- In Σ it is 2R. -/
theorem sigma_sum (hS : ¬ G.SPar) (Φ : G.AFrame) {A B C : P} (n : ¬ G.Col A B C) :
    angSum ax Φ A B C = 2 := by
  have two : ∀ {A B C : P}, ¬ G.Col A B C → ang ax Φ A B C < 1 → ang ax Φ A C B < 1 →
      ang ax Φ B A C + ang ax Φ A B C + ang ax Φ A C B = 2 := by
    intro A B C n l1 l2
    obtain ⟨F, b, hB, hC, p1, p2⟩ := altitude ax h9 Φ n l1 l2
    obtain ⟨hAB, hAC, hBC⟩ := ncne ax n
    have n1 : ¬ G.Col A F B := fun k => n (c3 ax hB.symm (by cp ax k) (cll ax _ _) (by cb ax b))
    have n2 : ¬ G.Col A F C := fun k => n (c3 ax hC (by cp ax k) (by cb ax b) (crr ax _ _))
    have s := ang_split ax h9 Φ n b hB hC
    have r1 := right_sum ax h9 Φ hS n1 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1)
    have r2 := right_sum ax h9 Φ hS n2 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2)
    have o1 := ang_out ax Φ (X := A) (Y := B) (Z := C) (X' := A) (Z' := F) (fun k => n (by cp ax k))
      (orefl ax hAB) (obet ax b hB)
    have o2 := ang_out ax Φ (X := A) (Y := C) (Z := B) (X' := A) (Z' := F) (fun k => n (by cp ax k))
      (orefl ax hAC) (obet ax (bs ax b) hC)
    have c1 := ang_comm ax Φ (X := F) (Y := A) (Z := B) n1
    linarith
  unfold angSum
  have t1 := ang_two ax h9 Φ n
  have t2 := ang_two ax h9 Φ (A := B) (B := A) (C := C) (fun k => n (by cp ax k))
  have t3 := ang_two ax h9 Φ (A := C) (B := A) (C := B) (fun k => n (by cp ax k))
  have e1 := ang_comm ax Φ (X := A) (Y := C) (Z := B) (fun k => n (by cp ax k))
  have e2 := ang_comm ax Φ (X := A) (Y := B) (Z := C) (fun k => n (by cp ax k))
  have e3 := ang_comm ax Φ (X := B) (Y := A) (Z := C) n
  by_cases l1 : ang ax Φ A B C < 1
  · by_cases l2 : ang ax Φ A C B < 1
    · exact two n l1 l2
    · linarith [two (A := C) (B := A) (C := B) (fun k => n (by cp ax k)) (by linarith) (by linarith)]
  · linarith [two (A := B) (B := C) (C := A) (fun k => n (by cp ax k)) (by linarith) (by linarith)]

/-- **Bolyai, Appendix §41**: "Aequalia ΔΔ abc, def, aequalibus ∠lorum summis gaudent" — absolutely, in
Σ and in S. -/
theorem bolyai_41 (Φ : G.AFrame) {μ : P → P → P → ℝ} (m : IsArea G μ) {A B C D E F : P}
    (n : ¬ G.Col A B C) (n' : ¬ G.Col D E F) (e : μ A B C = μ D E F) :
    angSum ax Φ A B C = angSum ax Φ D E F := by
  by_cases hS : G.SPar
  · obtain ⟨k, hk, v⟩ := bolyai_42 ax h9 Φ hS m
    rw [v, v] at e
    have e' := mul_left_cancel₀ hk.ne' e
    rw [defect_nc ax Φ n, defect_nc ax Φ n'] at e'
    unfold angSum
    linarith
  · rw [sigma_sum ax h9 hS Φ n, sigma_sum ax h9 hS Φ n']

/-- **§41, the converse**: "In S converti quoque theorema potest." -/
theorem bolyai_41_S (hS : G.SPar) (Φ : G.AFrame) {μ : P → P → P → ℝ} (m : IsArea G μ)
    {A B C D E F : P} (n : ¬ G.Col A B C) (n' : ¬ G.Col D E F) :
    μ A B C = μ D E F ↔ angSum ax Φ A B C = angSum ax Φ D E F := by
  refine ⟨bolyai_41 ax h9 Φ m n n', fun e => equal_area ax h9 Φ hS m n n' ?_⟩
  rw [defect_nc ax Φ n, defect_nc ax Φ n']
  unfold angSum at e
  linarith

/-- Two quadrilaterals on one summit, on one side of it, with equal areas, are the same. -/
theorem quad_same {μ : P → P → P → ℝ} (m : IsArea G μ) {A O W B O1 W1 : P} (q : Quad G A O W B)
    (q1 : Quad G A O1 W1 B) (e : qarea μ A O W B = qarea μ A O1 W1 B) (sO : G.OS A B O O1)
    (sW : G.OS A B W W1) : O = O1 ∧ W = W1 := by
  obtain ⟨Φ⟩ := aframe_exists ax
  obtain ⟨n, n2, s⟩ := quad_summit ax h9 Φ q
  obtain ⟨n1, n3, s1⟩ := quad_summit ax h9 Φ q1
  have hAB := (ncne ax n).2.1
  have a : ang ax Φ O A B = ang ax Φ O1 A B := by
    by_cases hS : G.SPar
    · obtain ⟨k, hk, v⟩ := bolyai_42 ax h9 Φ hS m
      have d := quad_defect ax h9 Φ q
      have d1 := quad_defect ax h9 Φ q1
      unfold qarea at e d d1
      rw [v, v, v, v, ← mul_add, ← mul_add] at e
      have e' := mul_left_cancel₀ hk.ne' e
      linarith
    · obtain ⟨-, p, -⟩ := rect ax h9 hS q
      obtain ⟨-, p1, -⟩ := rect ax h9 hS q1
      rw [ang_right ax h9 Φ p (ncne ax n).1.symm hAB.symm,
        ang_right ax h9 Φ p1 (ncne ax n1).1.symm hAB.symm]
  have cO : G.Cong A O A O1 := by
    have r := cong_refl ax.h1 ax.h2 A B
    rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A O A O1 with l | l
    · exact (quad_le ax h9 Φ m q q1 r a l).2.1 e
    · exact cong_symm ax.h1 ax.h2 ((quad_le ax h9 Φ m q1 q r a.symm l).2.1 e.symm)
  have cW : G.Cong B W B W1 := by
    have h1 := q.e
    have h2 := q1.e
    have h3 := ctr ax (cong_symm ax.h1 ax.h2 h1) (ctr ax (show G.Cong O A O1 A by cg ax cO) h2)
    cg ax h3
  have k1 : G.CongA B A O B A O1 := (Φ.conga_iff_ameas_eq ax h9
    (fun k => n (by cp ax k)) (fun k => n1 (by cp ax k))).2 (by
      have c1 := ang_comm ax Φ (X := O) (Y := A) (Z := B) n
      have c2 := ang_comm ax Φ (X := O1) (Y := A) (Z := B) n1
      simp only [ang] at *; linarith)
  have k2 : G.CongA A B W A B W1 := (Φ.conga_iff_ameas_eq ax h9
    (fun k => n2 (by cp ax k)) (fun k => n3 (by cp ax k))).2 (by
      have c1 := ang_comm ax Φ (X := W) (Y := B) (Z := A) n2
      have c2 := ang_comm ax Φ (X := W1) (Y := B) (Z := A) n3
      simp only [ang] at *; linarith)
  exact ⟨out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 k1 sO) cO,
    out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 k2 (os_swap ax.h3 ax.h4 ax.h6 ax.h7 sW)) cW⟩

/-- **Bolyai, Appendix §40**: "Aequalia Δla abc, abd uno latere aequali gaudentia, summas ∠lorum aequales
habent … cadet d in pq~".  Let mn be the line of the midpoints of ac and bc.  If abc and abd, on one
side of ab, have equal areas, then d is on the parallel pq through c to mn, and the angle sums are
equal. -/
theorem bolyai_40 (Φ : G.AFrame) {μ : P → P → P → ℝ} (m : IsArea G μ) {A B C D M N : P}
    (n : ¬ G.Col A B C) (n' : ¬ G.Col A B D) (os : G.OS A B C D) (mM : G.Midpoint M A C)
    (mN : G.Midpoint N B C) (e : μ A B C = μ A B D) :
    OnPar G M N C D ∧ angSum ax Φ A B C = angSum ax Φ A B D := by
  refine ⟨?_, bolyai_41 ax h9 Φ m n n' e⟩
  obtain ⟨M', m1⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A D
  obtain ⟨N', m2⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 B D
  obtain ⟨X, O, W, nC, fX, fO, fW, -, -, hOW, e1, q⟩ := mid_feet ax n mM mN
  obtain ⟨K, O1, W1, nD, fK, fO1, fW1, -, -, hOW1, e2, q1⟩ := mid_feet ax n' m1 m2
  have hMN := (ncne ax nC).1
  have hMN' := (ncne ax nD).1
  rw [mid_area ax h9 n mM mN fO fW m, mid_area ax h9 n' m1 m2 fO1 fW1 m] at e
  have s := mid_side ax h9 mM hMN fO.1 fW.1 q
  have s1 := mid_side ax h9 m1 hMN' fO1.1 fW1.1 q1
  obtain ⟨h1, h2⟩ := quad_same ax h9 m q q1 e
    (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm (s O fO.1)) (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os (s1 O1 fO1.1)))
    (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm (s W fW.1)) (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os (s1 W1 fW1.1)))
  rw [← h1] at fO1 e2
  rw [← h2] at fW1
  -- one line
  have up : ∀ {Y : P}, G.Col M' N' Y → G.Col M N Y := fun k =>
    c3 ax hOW (c3 ax hMN fO.1 fW.1 (cll ax _ _)) (c3 ax hMN fO.1 fW.1 (crr ax _ _)) (c3 ax hMN' fO1.1 fW1.1 k)
  have fr : ∀ {Y : P}, G.Col M N Y → G.Col M' N' Y := fun k =>
    c3 ax hOW (c3 ax hMN' fO1.1 fW1.1 (cll ax _ _)) (c3 ax hMN' fO1.1 fW1.1 (crr ax _ _)) (c3 ax hMN fO.1 fW.1 k)
  have t1 := half_ts ax hMN nC (cll ax _ _) ⟨bs ax mM.1, by have := mM.2; cg ax this⟩
  have t2 := half_ts ax hMN (fun k => nD (fr k)) (up (cll ax _ _)) ⟨bs ax m1.1, by have := m1.2; cg ax this⟩
  exact ⟨l9_8_1 t1 t2, X, K, fX, ⟨up fK.1, fun U k => fK.2 U (fr k)⟩, ctr ax e1 (cong_symm ax.h1 ax.h2 e2)⟩

/-- **§39 and §40 together**: on one side of ab the triangles equal to abc are those with the vertex on
the parallel through c to the line of the midpoints. -/
theorem bolyai_40_iff {μ : P → P → P → ℝ} (m : IsArea G μ) {A B C D M N : P}
    (n : ¬ G.Col A B C) (mM : G.Midpoint M A C) (mN : G.Midpoint N B C) :
    (¬ G.Col A B D ∧ G.OS A B C D ∧ μ A B C = μ A B D) ↔ OnPar G M N C D := by
  obtain ⟨Φ⟩ := aframe_exists ax
  constructor
  · rintro ⟨n', os, e⟩
    exact (bolyai_40 ax h9 Φ m n n' os mM mN e).1
  · intro h
    obtain ⟨a, b, -, e⟩ := bolyai_39_area ax h9 n mM mN h
    exact ⟨a, b, e μ m⟩

end Midline

end Tarski
end Bolyai.Absolute
