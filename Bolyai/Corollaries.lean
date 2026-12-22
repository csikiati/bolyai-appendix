import Bolyai.Conic
import Bolyai.Space

/-!
# Five statements of the Appendix that follow from earlier theorems

* §17, `bolyai_17_axis`: a plane perpendicular to an axis of F is perpendicular to no other axis;
* §24, `LFrame.bolyai_24_every`: in S, X takes every value above 1, and an arc cd between the axes
  of a longer arc can be as long as any given arc;
* §27, `LFrame.bolyai_27_sin_z`: cd : ab = 1 : sin z;
* §31, `elimination`, `LFrame.bolyai_31_all`: the other equations of the right triangle, by
  elimination from the first three;
* §32, VI and VII, `LFrame.bolyai_32_round_patch`: the sphere and the tube, by the area of any
  surface (`law_area`), agree with the bands of `Round.lean`.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### §17: the plane of a circle on F -/

section Axes

/-- The line am may be read from any of its points: bn is parallel to it from there as well. -/
theorem par_at (ax : G.Abs) (h9 : G.A9) {A M B N C : P} (h : G.BolyaiPar B N A M) (cC : G.Col A M C) :
    ∃ M', G.BolyaiPar B N C M' ∧ G.Col A M M' := by
  by_cases hCA : C = A
  · exact ⟨M, by rw [hCA]; exact h, crr ax _ _⟩
  have hAM : A ≠ M := (ncne ax h.1).1
  by_cases b : G.Bet C A M
  · exact ⟨M, bolyai_par_back ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h b hCA, crr ax _ _⟩
  · have o : G.Out A C M := by
      refine ⟨hCA, hAM.symm, ?_⟩
      rcases cC with k | k | k
      · exact Or.inr k
      · exact Or.inl (bs ax k)
      · exact absurd k b
    obtain ⟨M', h', bM, hM⟩ := par_from_foot ax h9 h o
    have c1 : G.Col A C M := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o; cp ax this
    exact ⟨M', h', c3 ax (Ne.symm hCA) (cll ax _ _) c1 (Or.inl bM)⟩

/-- **Bolyai, Appendix §17**: the plane of the circle, "cujus planum (per §14.) ad nullum alium axem bn ⊥re est".
In S let bn ∥ am, and let a plane be perpendicular to am, at the point c.  Then it is not perpendicular to bn. -/
theorem bolyai_17_axis (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (hS : G.SPar) {A M B N C D P0 Q0 : P}
    (h : G.BolyaiPar B N A M) (cC : G.Col A M C) (hC : G.Cong C P0 C Q0)
    (pC : ∀ W, G.Cong W P0 W Q0 → ∀ U, G.Col A M U → G.Per U C W) (cD : G.Col B N D) (hD : G.Cong D P0 D Q0) :
    ¬ ∀ W, G.Cong W P0 W Q0 → ∀ U, G.Col B N U → G.Per U D W := by
  intro pD
  -- the plane of the two axes
  obtain ⟨R, S, hRS, rA, rM, rB⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M B
  have rN := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 rA rM rB h
  have hAM : A ≠ M := (ncne ax h.1).1
  have rC := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cC hAM rA rM
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hRS (u := ⟨A, rA⟩) (v := ⟨M, rM⟩) (w := ⟨B, rB⟩) h.1
  have hT := LFrame.plane_S ax hup hn hS hRS (u := ⟨A, rA⟩) (v := ⟨M, rM⟩) (w := ⟨B, rB⟩) h.1
  obtain ⟨Φ⟩ := aframe_exists axT
  have hBN : B ≠ N := by
    have := par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (b := ⟨B, rB⟩) (n := ⟨N, rN⟩) (a := ⟨A, rA⟩) (m := ⟨M, rM⟩) h
    exact fun e => this.2.1 (Subtype.ext e.symm)
  have rD := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cD hBN rB rN
  have h1 : (G.planeG R S).BolyaiPar ⟨B, rB⟩ ⟨N, rN⟩ ⟨A, rA⟩ ⟨M, rM⟩ := par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h
  obtain ⟨M', h2, cM⟩ := par_at axT h9 h1 (C := ⟨C, rC⟩) cC
  have h3 := bolyai_par_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 axT.h11 h2
  obtain ⟨N', h4, cN⟩ := par_at axT h9 h3 (C := ⟨D, rD⟩) cD
  have n4 := h4.1
  have e1 := ang_right axT h9 Φ (X := ⟨C, rC⟩) (Y := ⟨D, rD⟩) (Z := N')
    (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pD C hC N'.1 cN))) (ncne axT n4).2.1.symm (ncne axT n4).1.symm
  have e2 := ang_right axT h9 Φ (X := ⟨D, rD⟩) (Y := ⟨C, rC⟩) (Z := M')
    (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pC D hD M'.1 cM))) (ncne axT n4).2.1 (ncne axT (bolyai_par_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 axT.h11 h4).1).1.symm
  have := par_sum_lt axT h9 Φ hT h4
  linarith

end Axes

/-! ### §24: X takes every value above 1 -/

section Every

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i))
include ax h9 t

/-- **An arc next to a longer one, as long as any shorter one.**  Let eb and e′b′ be arcs of L-lines, eb longer.  On the
axes em, bn of the first there are c and d, at the same distance x = i log (eb : e′b′), and the arc cd is as long as e′b′,
and cut off by the same chord. -/
theorem arc_like (hi : 0 < i) (hS : G.SPar) {σ : P → P → ℝ} (al : ArcLaw G l σ i) {E M B N E' M' B' N' : P}
    (c : G.Corr B N E M) (c' : G.Corr B' N' E' M') (lt : σ E' B' < σ E B) :
    ∃ C D, StripFig G l (i * Real.log (σ E B / σ E' B')) E M B N C D ∧ 0 < Real.log (σ E B / σ E' B') ∧
      (∃ N1 M1, G.Bet B D N1 ∧ G.Bet E C M1 ∧ G.Corr D N1 C M1) ∧ σ C D = σ E' B' ∧ G.Cong C D E' B' := by
  have p : ∀ {E M B N : P}, G.Corr B N E M → 0 < σ E B := fun {E M B N} c => by
    rw [arc_chord ax h9 Φ t hS al c]
    have := LFrame.sinh_pos_of_pos (half_pos (t.pos (ncne ax c.1.1).2.1))
    positivity
  have p1 := p c
  have p2 := p c'
  have q : 1 < σ E B / σ E' B' := (one_lt_div p2).2 lt
  have x0 := Real.log_pos q
  have hEM := (ncne ax c.1.1).1
  obtain ⟨C, oC, eC⟩ := t.lay hEM x0
  obtain ⟨D, oD, eD⟩ := t.lay c.1.2.1.symm x0
  rw [div_eq_iff hi.ne', mul_comm] at eC eD
  have s : StripFig G l (i * Real.log (σ E B / σ E' B')) E M B N C D := ⟨c, oC, eC, oD, eD⟩
  obtain ⟨⟨N1, M1, b1, b2, k⟩, e⟩ := al.down (mul_pos hi x0) s
  have e : σ C D = σ E' B' := by
    rw [e, mul_div_cancel_left₀ _ hi.ne', ← Real.log_inv, Real.exp_log (by positivity)]
    field_simp
  refine ⟨C, D, s, x0, ⟨N1, M1, b1, b2, k⟩, e, t.eq ?_⟩
  rw [arc_chord ax h9 Φ t hS al k, arc_chord ax h9 Φ t hS al c'] at e
  have := sinh_inj (mul_left_cancel₀ (by positivity) e)
  linarith

end Every

/-- **X takes every value above 1.** -/
theorem LFrame.every_X (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
    (hX : ∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp (F.len ax Lg.A C / i)) {Y : ℝ} (hY : 1 < Y) :
    ∃ (Lg : G.LFrame) (C : P) (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Y := by
  obtain ⟨A, B, N, n1, n2, n3⟩ := ax.h8
  have n : ¬ G.Col A B N := fun k => by
    rcases k with k | k | k
    · exact n1 k
    · exact n2 k
    · exact n3 k
  obtain ⟨P0, Q0, hPQ, hA, hB, hN⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B N
  obtain ⟨C, oC, eC⟩ := ray_len ax F (ncne ax n).1 (mul_pos hi (Real.log_pos hY))
  obtain ⟨M, bM, hM⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 A C
  have hAM : A ≠ M := fun e => oC.1 (by rw [← e] at bM; exact (ax.h6 _ _ bM).symm)
  have cC : G.Col A B C := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oC; cp ax this
  have cM : G.Col A B M := c3 ax oC.1.symm (cll ax _ _) (by cp ax cC) (Or.inl bM)
  have rM := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cM (ncne ax n).1 hA hB
  have nd : ¬ G.Col A M N := fun k => n (c3 ax hAM (cll ax _ _) (by cp ax cM) k)
  obtain ⟨X, h0, os, ⟨N', c⟩, e⟩ := chord_point ax hup hn hA rM hN nd hAM
  let Lg : G.LFrame := ⟨A, M, P0, Q0, X, hPQ, hAM, hA, rM, ⟨Or.inr ⟨N', c⟩, h0⟩,
    fun k => c.1.1 (by rw [k]; exact cll ax _ _)⟩
  refine ⟨Lg, C, bM, oC.1, hM, ?_⟩
  rw [hX Lg bM oC.1 hM]
  change Real.exp (F.len ax A C / i) = Y
  rw [eC, mul_div_cancel_left₀ _ hi.ne', Real.exp_log (by linarith)]

/-! ### §27: cd : ab = 1 : sin z -/

section Path

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar)
include hup hn hi T3

/-- **The path of c**: while ab is run through by b, the end d of the perpendicular bd describes ab · cosh(bd/i). -/
theorem path_cosh {A B D : P} (hAB : A ≠ B) (hBD : B ≠ D) (p : G.Per A B D) :
    LFrame.equiPath ax F B D (F.len ax A B) = ENNReal.ofReal (F.len ax A B * Real.cosh (F.len ax B D / i)) := by
  have n : ¬ G.Col A B D := fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p k with e | e
    · exact hAB e
    · exact hBD e.symm
  obtain ⟨P0, Q0, hPQ, rA, rB, rD⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B D
  have nT : ¬ (G.planeG P0 Q0).Col ⟨A, rA⟩ ⟨B, rB⟩ ⟨D, rD⟩ := n
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ nT
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨t, hS⟩ := T3 hPQ axT h9 Φ
  -- the perpendicular am, on the side of d
  obtain ⟨M, H, cH, fH, k1, k2⟩ := coord_surj axT Φ t nT 0 1
  have eH : H = ⟨A, rA⟩ := by
    rcases k1 with ⟨-, -, e⟩ | ⟨e, -⟩
    · by_contra k
      exact (t.pos (Ne.symm k)).ne' e
    · linarith
  rw [eH] at fH k2
  have os : (G.planeG P0 Q0).OS ⟨A, rA⟩ ⟨B, rB⟩ ⟨D, rD⟩ M := by
    rcases k2 with ⟨e, -⟩ | ⟨-, os, -⟩ | ⟨e, -⟩
    · linarith
    · exact os
    · linarith
  have pM : (G.planeG P0 Q0).Per M ⟨A, rA⟩ ⟨B, rB⟩ := per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 (fH _ (crr axT _ _))
  have nM : ¬ (G.planeG P0 Q0).Col ⟨A, rA⟩ ⟨B, rB⟩ M := by obtain ⟨_, -, u⟩ := os; exact u.1
  have hAM : (⟨A, rA⟩ : {X : P // G.Cong X P0 X Q0}) ≠ M := (ncne axT nM).2.1
  -- the foot e of d on am
  obtain ⟨E, cE, fE⟩ := foot_ex ax D A M.1
  have hAM' : A ≠ M.1 := fun e => hAM (Subtype.ext e)
  have rE := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cE hAM' rA M.2
  have pT : (G.planeG P0 Q0).Per ⟨A, rA⟩ ⟨B, rB⟩ ⟨D, rD⟩ := per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
  -- the angles at a
  have osT : (G.planeG P0 Q0).OS ⟨B, rB⟩ ⟨A, rA⟩ ⟨D, rD⟩ M := os_swap axT.h3 axT.h4 axT.h6 axT.h7 os
  obtain ⟨-, n2, -, s, -⟩ := right_quad axT h9 Φ (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 pT) (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 pM) osT
  have hAB' : (⟨A, rA⟩ : {X : P // G.Cong X P0 X Q0}) ≠ ⟨B, rB⟩ := (ncne axT nT).1
  have n0 : ¬ (G.planeG P0 Q0).Col ⟨A, rA⟩ ⟨B, rB⟩ ⟨D, rD⟩ := nT
  have r1 := right_range axT h9 Φ hS n0 pT
  have cm := ang_comm axT Φ (X := ⟨B, rB⟩) (Y := ⟨A, rA⟩) (Z := ⟨D, rD⟩) nT
  have lt : ang axT Φ ⟨D, rD⟩ ⟨A, rA⟩ M < 1 := by linarith [r1.1, r1.2.1]
  have n3 : ¬ (G.planeG P0 Q0).Col ⟨A, rA⟩ ⟨D, rD⟩ M := fun k => n2 (by cp axT k)
  have fT : ∀ U, (G.planeG P0 Q0).Col ⟨A, rA⟩ M U → (G.planeG P0 Q0).Per U ⟨E, rE⟩ ⟨D, rD⟩ := fun U k =>
    per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (fE U.1 k)
  have oE := foot_out axT h9 Φ n3 lt (H := ⟨E, rE⟩) cE fT
  have a := ang_out axT Φ (X := ⟨D, rD⟩) (Y := ⟨A, rA⟩) (Z := M) n3 (orefl axT (ncne axT nT).2.1.symm) oE
  have n4 : ¬ (G.planeG P0 Q0).Col ⟨A, rA⟩ ⟨E, rE⟩ ⟨D, rD⟩ := fun k => n3 (by
    have := c3 axT oE.1.symm (cll axT _ _) k (by have := col_of_out axT.h3 axT.h4 axT.h6 axT.h7 oE; cp axT this)
    exact this)
  have s1 := trig_sin axT h9 Φ t hS n4 (fT _ (cll axT _ _))
  have s2 := trig_cos axT h9 Φ t hS n0 pT
  beta_reduce at s1 s2
  have key : Real.sinh (F.len ax E D / i) = Real.cosh (F.len ax B D / i) * Real.sinh (F.len ax A B / i) := by
    rw [F.len_comm ax B D, F.len_comm ax E D, ← s2, s1, ← a,
      show ang axT Φ ⟨D, rD⟩ ⟨A, rA⟩ M = 1 - ang axT Φ ⟨D, rD⟩ ⟨A, rA⟩ ⟨B, rB⟩ by linarith, mul_sub, mul_one, Real.sin_pi_div_two_sub]
  -- §27
  have h27 := LFrame.bolyai_27_abs ax hup hn F (A := A) (M := M.1) (B1 := B) (D1 := D) (E := E) hAM' (per_of_T pM)
    hAB.symm p (os_symm (LFrame.os_of_T os)) cE fE
  have cv := fun U V : P => circ_value ax hup hn F hi (fun {_ _} hPQ {_ _ _} n => by
    obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ n
    obtain ⟨Φ⟩ := aframe_exists axT
    exact ⟨axT, h9, Φ, T3 hPQ axT h9 Φ⟩) U V
  have l0 := F.len_pos ax hAB
  have c0 : 0 < 2 * Real.pi * i * Real.sinh (F.len ax A B / i) := by
    have := LFrame.sinh_pos_of_pos (div_pos l0 hi)
    have := Real.pi_pos
    positivity
  rw [cv, cv, ← ENNReal.ofReal_mul l0.le] at h27
  refine (ENNReal.mul_left_inj (ENNReal.ofReal_pos.2 c0).ne' ENNReal.ofReal_ne_top).1 ?_
  rw [h27, ← ENNReal.ofReal_mul (mul_nonneg l0.le (Real.cosh_pos _).le), key]
  congr 1
  ring

/-- **cd : ab = 1 : sin z**, where dm ∥ bn, and z is the angle mdb. -/
theorem path_sin {P0 Q0 : P} (hPQ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (h9 : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame) {A B D M N : {X : P // G.Cong X P0 X Q0}} (hAB : A ≠ B)
    (p : (G.planeG P0 Q0).Per A B D) (pN : (G.planeG P0 Q0).Per D B N) (h : (G.planeG P0 Q0).BolyaiPar D M B N) :
    LFrame.equiPath ax F B.1 D.1 (F.len ax A.1 B.1) =
      ENNReal.ofReal (F.len ax A.1 B.1 * (1 / Real.sin (Real.pi / 2 * ang axT Φ M D B))) := by
  obtain ⟨t, hS⟩ := T3 hPQ axT h9 Φ
  have k := (par_pi axT h9 Φ t hS h pN).2
  have hBD : B ≠ D := (ncne axT h.1).2.1
  rw [path_cosh ax hup hn F hi T3 (fun e => hAB (Subtype.ext e)) (fun e => hBD (Subtype.ext e)) (per_of_T p),
    F.len_comm ax B.1 D.1]
  beta_reduce at k
  rw [eq_div_of_mul_eq (fun e => by rw [e, mul_zero] at k; exact zero_ne_one k) k]

end Path

/-! ### §31: "ex his reliquae per eliminationem prodeunt" -/

/-- **The elimination of §31.**  From the three equations between a, b, α, between a, α, β, and between a, b, c, for
positive sides and acute angles, follow the other seven between any three of the five parts. -/
theorem elimination {a b c α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (α0 : 0 < α) (α1 : α < Real.pi / 2)
    (β0 : 0 < β) (β1 : β < Real.pi / 2) (e1 : Real.tanh a = Real.sinh b * Real.tan α)
    (e2 : Real.cos α = Real.cosh a * Real.sin β) (e3 : Real.cosh c = Real.cosh a * Real.cosh b) :
    Real.sinh a = Real.sin α * Real.sinh c ∧ Real.sinh b = Real.sin β * Real.sinh c ∧
      Real.tanh b = Real.cos α * Real.tanh c ∧ Real.tanh a = Real.cos β * Real.tanh c ∧
      Real.tanh b = Real.sinh a * Real.tan β ∧ Real.cos β = Real.cosh b * Real.sin α ∧
      Real.cosh c * Real.tan α * Real.tan β = 1 := by
  have A := LFrame.sinh_pos_of_pos ha
  have B := LFrame.sinh_pos_of_pos hb
  have C := LFrame.sinh_pos_of_pos hc
  have A' := Real.cosh_pos a
  have B' := Real.cosh_pos b
  have C' := Real.cosh_pos c
  have sα := Real.sin_pos_of_pos_of_lt_pi α0 (by linarith)
  have cα := Real.cos_pos_of_mem_Ioo ⟨by linarith, α1⟩
  have cβ := Real.cos_pos_of_mem_Ioo ⟨by linarith, β1⟩
  have qa := Real.cosh_sq a
  have qb := Real.cosh_sq b
  have qc := Real.cosh_sq c
  have pα := Real.sin_sq_add_cos_sq α
  have pβ := Real.sin_sq_add_cos_sq β
  rw [Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos] at e1
  simp only [Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos]
  generalize Real.sinh a = a1 at *
  generalize Real.sinh b = b1 at *
  generalize Real.sinh c = c1 at *
  generalize Real.cosh a = a2 at *
  generalize Real.cosh b = b2 at *
  generalize Real.cosh c = c2 at *
  generalize Real.sin α = s at *
  generalize Real.cos α = k at *
  generalize Real.sin β = u at *
  generalize Real.cos β = v at *
  field_simp at e1
  -- a, c, α
  have f1 : a1 = s * c1 := by
    refine (sq_eq_sq₀ A.le (mul_pos sα C).le).1 ?_
    have : (a1 * k) ^ 2 = (a2 * b1 * s) ^ 2 := by rw [e1]
    have q : c1 ^ 2 = a2 ^ 2 * b2 ^ 2 - 1 := by rw [← mul_pow, ← e3]; linarith
    rw [mul_pow, q, qb, mul_add, mul_one]
    linear_combination this - a1 ^ 2 * pα - s ^ 2 * qa
  -- b, c, α
  have f2 : k * c1 = a2 * b1 := by
    refine mul_left_cancel₀ sα.ne' ?_
    linear_combination e1 - k * f1
  have f3 : b1 = u * c1 := by
    refine mul_left_cancel₀ A'.ne' ?_
    linear_combination -f2 + c1 * e2
  have f4 : v * c1 = b2 * a1 := by
    refine (sq_eq_sq₀ (mul_pos cβ C).le (mul_pos B' A).le).1 ?_
    have q : c1 ^ 2 = a2 ^ 2 * b2 ^ 2 - 1 := by rw [← mul_pow, ← e3]; linarith
    have q' : b1 ^ 2 = u ^ 2 * c1 ^ 2 := by rw [f3]; ring
    linear_combination c1 ^ 2 * pβ + q' + q + b2 ^ 2 * qa + qb
  have f5 : v = b2 * s := by
    refine mul_right_cancel₀ C.ne' ?_
    linear_combination f4 + b2 * f1
  refine ⟨f1, f3, ?_, ?_, ?_, f5, ?_⟩
  · field_simp; rw [e3]; linear_combination -b2 * f2
  · field_simp; rw [e3]; linear_combination -a2 * f4
  · field_simp; refine mul_right_cancel₀ C.ne' ?_; linear_combination b1 * f4 + b2 * a1 * f3
  · field_simp; rw [e3, e2, f5]; ring

/-! ### §32, VI and VII: the sphere and the tube, by the general area -/

/-- A product f(u) · g(v) has the slopes f′(u) g(v) and f(u) g′(v). -/
theorem smooth_mul {f f' g g' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u) (hg : ∀ v, HasDerivAt g (g' v) v)
    (cf : Continuous f') (cg : Continuous g') (a b c d : ℝ) :
    Smooth (fun u v => f u * g v) (fun u v => f' u * g v) (fun u v => f u * g' v) a b c d := by
  have kf : Continuous f := continuous_iff_continuousAt.2 fun u => (hf u).continuousAt
  have kg : Continuous g := continuous_iff_continuousAt.2 fun v => (hg v).continuousAt
  exact ⟨((kf.comp continuous_fst).mul (kg.comp continuous_snd)).continuousOn,
    ((cf.comp continuous_fst).mul (kg.comp continuous_snd)).continuousOn,
    ((kf.comp continuous_fst).mul (cg.comp continuous_snd)).continuousOn,
    fun u v _ _ _ _ => slope_of_deriv ((hf u).mul_const (g v)), fun u v _ _ _ _ => slope_of_deriv ((hg v).const_mul (f u))⟩

section Law

open Filter Topology

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar)
include hup hn hi T3

/-- **The area of a surface given in four coordinates**: cosh (distance) = pp′ − qq′ − rr′ − ss′. -/
theorem law_area {p p₁ p₂ q q₁ q₂ r r₁ r₂ s s₁ s₂ J W1 W : ℝ → ℝ → ℝ} {a b c d : ℝ} (hp : Smooth p p₁ p₂ a b c d)
    (hq : Smooth q q₁ q₂ a b c d) (hr : Smooth r r₁ r₂ a b c d) (hs : Smooth s s₁ s₂ a b c d)
    (one : ∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d → pr4 p q r s u v u v = 1) {σ : ℝ → ℝ → P}
    (dist : ∀ u v u' v', Real.cosh (F.len ax (σ u v) (σ u' v') / i) = pr4 p q r s u v u' v')
    (hJ : ∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d → J u v = i ^ 2 * √((-p₁ u v ^ 2 + q₁ u v ^ 2 + r₁ u v ^ 2 + s₁ u v ^ 2) *
        (-p₂ u v ^ 2 + q₂ u v ^ 2 + r₂ u v ^ 2 + s₂ u v ^ 2) -
        (-(p₁ u v * p₂ u v) + q₁ u v * q₂ u v + r₁ u v * r₂ u v + s₁ u v * s₂ u v) ^ 2))
    (cJ : ContinuousOn (fun p : ℝ × ℝ => J p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) (h : TwoInt J W1 W a b c d) :
    IsPatch G (F.len ax) σ a b c d (cell W) := by
  refine ⟨cell_add W a b c d, fun u₀ v₀ h1 h2 h3 h4 ε hε => near_iff.2 ?_⟩
  have lim := gram_limit hp hq hr hs one h1 h2 h3 h4 rfl rfl rfl
  have thin := cell_finish ax hup hn F hi T3 (σ := σ) lim (Eventually.of_forall fun z => ⟨(dist _ _ _ _).symm, (dist _ _ _ _).symm, (dist _ _ _ _).symm⟩)
    (hJ u₀ v₀ h1 h2 h3 h4) (half_pos hε)
  filter_upwards [near_iff.1 (cell_near h cJ h1 h2 h3 h4 (half_pos hε)), near_iff.1 thin] with w k1 k2 H f
  have a1 := abs_le.1 k1
  have a2 := abs_le.1 (k2 H f)
  exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩

/-- **The sphere.**  R = x/i; u is the angle from the pole, v the angle around the axis. -/
theorem sphere_patch {R : ℝ} {σ : ℝ → ℝ → P} (dist : ∀ u v u' v', Real.cosh (F.len ax (σ u v) (σ u' v') / i) =
      Real.cosh R ^ 2 - Real.sinh R ^ 2 * (Real.cos u * Real.cos u' + Real.sin u * Real.sin u' * Real.cos (v - v'))) :
    IsPatch G (F.len ax) σ 0 Real.pi 0 (2 * Real.pi)
      (fun u u' v v' => i ^ 2 * Real.sinh R ^ 2 * (Real.cos u - Real.cos u') * (v' - v)) := by
  have dc := fun u : ℝ => Real.hasDerivAt_cos u
  have ds := fun u : ℝ => Real.hasDerivAt_sin u
  have k1 := fun u : ℝ => hasDerivAt_const u (1 : ℝ)
  have c0 : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have cs : Continuous (fun u : ℝ => -Real.sin u) := Real.continuous_sin.neg
  have hp := smooth_mul (fun u => hasDerivAt_const u (Real.cosh R)) k1 c0 c0 0 Real.pi 0 (2 * Real.pi)
  have hq := smooth_mul (fun u => (dc u).const_mul (Real.sinh R)) k1 (continuous_const.mul cs) c0 0 Real.pi 0 (2 * Real.pi)
  have hr := smooth_mul (fun u => (ds u).const_mul (Real.sinh R)) dc (continuous_const.mul Real.continuous_cos) cs
    0 Real.pi 0 (2 * Real.pi)
  have hs := smooth_mul (fun u => (ds u).const_mul (Real.sinh R)) ds (continuous_const.mul Real.continuous_cos)
    Real.continuous_cos 0 Real.pi 0 (2 * Real.pi)
  have h := law_area ax hup hn F hi T3 hp hq hr hs (σ := σ) (J := fun u _ => i ^ 2 * Real.sinh R ^ 2 * Real.sin u)
    (W1 := fun u _ => -(i ^ 2 * Real.sinh R ^ 2) * Real.cos u) (W := fun u v => -(i ^ 2 * Real.sinh R ^ 2) * Real.cos u * v)
    (fun u v _ _ _ _ => by
      simp only [pr4]
      linear_combination Real.cosh_sq R - Real.sinh R ^ 2 * Real.sin_sq_add_cos_sq u -
        Real.sinh R ^ 2 * Real.sin u ^ 2 * Real.sin_sq_add_cos_sq v)
    (fun u v u' v' => by rw [dist, Real.cos_sub]; simp only [pr4]; ring)
    (fun u v h0 h1 _ _ => by
      have e : ∀ X Y : ℝ, X = Y ^ 2 → 0 ≤ Y → √X = Y := fun X Y h h' => by rw [h, Real.sqrt_sq h']
      rw [e _ (Real.sinh R ^ 2 * Real.sin u) ?_ (mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)), mul_assoc]
      have a1 := Real.sin_sq_add_cos_sq u
      have a2 := Real.sin_sq_add_cos_sq v
      generalize Real.sin u = A at *
      generalize Real.cos u = B at *
      generalize Real.sin v = C at *
      generalize Real.cos v = D at *
      have a3 : D ^ 2 = 1 - C ^ 2 := by linarith
      have a4 : B ^ 2 = 1 - A ^ 2 := by linarith
      ring_nf
      have a5 : D ^ 4 = (1 - C ^ 2) ^ 2 := by rw [← a3]; ring
      rw [a5, a3, a4]
      ring)
    (by fun_prop)
    (fun u v _ _ _ _ => ⟨slope_of_deriv (by convert (dc u).const_mul (-(i ^ 2 * Real.sinh R ^ 2)) using 1; ring),
      slope_of_deriv (by convert (hasDerivAt_id' v).const_mul (-(i ^ 2 * Real.sinh R ^ 2) * Real.cos u) using 1; ring)⟩)
  have e : cell (fun u v => -(i ^ 2 * Real.sinh R ^ 2) * Real.cos u * v) =
      (fun u u' v v' => i ^ 2 * Real.sinh R ^ 2 * (Real.cos u - Real.cos u') * (v' - v)) := by
    funext u u' v v'; simp only [cell]; ring
  rwa [e] at h

/-- **The tube.**  Q = q/i; u is the distance along the axis, v the angle around it. -/
theorem tube_patch {Q p : ℝ} (hQ : 0 ≤ Q) {σ : ℝ → ℝ → P} (dist : ∀ u v u' v', Real.cosh (F.len ax (σ u v) (σ u' v') / i) =
      Real.cosh Q ^ 2 * Real.cosh (u / i - u' / i) - Real.sinh Q ^ 2 * Real.cos (v - v')) :
    IsPatch G (F.len ax) σ 0 p 0 (2 * Real.pi)
      (fun u u' v v' => i * Real.sinh Q * Real.cosh Q * (u' - u) * (v' - v)) := by
  have dc := fun u : ℝ => Real.hasDerivAt_cos u
  have ds := fun u : ℝ => Real.hasDerivAt_sin u
  have k1 := fun u : ℝ => hasDerivAt_const u (1 : ℝ)
  have c0 : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have cs : Continuous (fun u : ℝ => -Real.sin u) := Real.continuous_sin.neg
  have hc : ∀ u : ℝ, HasDerivAt (fun u => Real.cosh Q * Real.cosh (u / i)) (Real.cosh Q * (Real.sinh (u / i) * (1 / i))) u :=
    fun u => (((hasDerivAt_id u).div_const i).cosh).const_mul _
  have hh : ∀ u : ℝ, HasDerivAt (fun u => Real.cosh Q * Real.sinh (u / i)) (Real.cosh Q * (Real.cosh (u / i) * (1 / i))) u :=
    fun u => (((hasDerivAt_id u).div_const i).sinh).const_mul _
  have q1 : Continuous fun u : ℝ => Real.cosh Q * (Real.sinh (u / i) * (1 / i)) := by fun_prop
  have q2 : Continuous fun u : ℝ => Real.cosh Q * (Real.cosh (u / i) * (1 / i)) := by fun_prop
  have hp := smooth_mul hc k1 q1 c0 0 p 0 (2 * Real.pi)
  have hq := smooth_mul hh k1 q2 c0 0 p 0 (2 * Real.pi)
  have hr := smooth_mul (fun u => hasDerivAt_const u (Real.sinh Q)) dc c0 cs 0 p 0 (2 * Real.pi)
  have hs := smooth_mul (fun u => hasDerivAt_const u (Real.sinh Q)) ds c0 Real.continuous_cos 0 p 0 (2 * Real.pi)
  have h := law_area ax hup hn F hi T3 hp hq hr hs (σ := σ) (J := fun _ _ => i * Real.sinh Q * Real.cosh Q)
    (W1 := fun u _ => i * Real.sinh Q * Real.cosh Q * u) (W := fun u v => i * Real.sinh Q * Real.cosh Q * u * v)
    (fun u v _ _ _ _ => by
      simp only [pr4]
      linear_combination Real.cosh_sq Q + Real.cosh Q ^ 2 * Real.cosh_sq (u / i) - Real.sinh Q ^ 2 * Real.sin_sq_add_cos_sq v)
    (fun u v u' v' => by rw [dist, Real.cos_sub, Real.cosh_sub]; simp only [pr4]; ring)
    (fun u v _ _ _ _ => by
      have e : ∀ X Y : ℝ, X = Y ^ 2 → 0 ≤ Y → √X = Y := fun X Y h h' => by rw [h, Real.sqrt_sq h']
      have := Real.cosh_pos Q
      have := Real.sinh_nonneg_iff.2 hQ
      rw [e _ (Real.sinh Q * Real.cosh Q / i) ?_ (by positivity)]
      · field_simp
      have a1 := Real.cosh_sq (u / i)
      have a2 := Real.sin_sq_add_cos_sq v
      have a3 : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith
      generalize Real.cosh (u / i) = X at *
      generalize Real.sinh (u / i) = Y at *
      field_simp
      ring_nf
      rw [a1, a3]
      ring)
    (by fun_prop)
    (fun u v _ _ _ _ => ⟨slope_of_deriv (by simpa using (hasDerivAt_id u).const_mul (i * Real.sinh Q * Real.cosh Q)),
      slope_of_deriv (by simpa using (hasDerivAt_id v).const_mul (i * Real.sinh Q * Real.cosh Q * u))⟩)
  have e : cell (fun u v => i * Real.sinh Q * Real.cosh Q * u * v) =
      (fun u u' v v' => i * Real.sinh Q * Real.cosh Q * (u' - u) * (v' - v)) := by
    funext u u' v v'; simp only [cell]; ring
  rwa [e] at h

end Law

section FourAxes

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar)

/-- A point of the sheet with given coordinates. -/
theorem sheet_pt {p q r s : ℝ} (h : p ^ 2 = 1 + q ^ 2 + r ^ 2 + s ^ 2) (h0 : 0 < p) : ∃ w : HP3, w.1 = (p, q, r, s) :=
  ⟨⟨(p, q, r, s), by simp only [mq]; linarith, h0⟩, rfl⟩

include hup hn hi T3

/-- **Four coordinates with a given origin a and a given axis ab.** -/
theorem sheet_at {A B : P} (hAB : A ≠ B) : ∃ ψ : P → HP3, Function.Bijective ψ ∧
    (∀ X Y, Real.cosh (F.len ax X Y / i) = -mq (ψ X).1 (ψ Y).1) ∧ (ψ A).1 = (1, 0, 0, 0) ∧
      (ψ B).1 = (Real.cosh (F.len ax A B / i), Real.sinh (F.len ax A B / i), 0, 0) := by
  obtain ⟨N, n⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAB
  obtain ⟨P0, Q0, hPQ, hA, hB, hN⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B N
  have nT : ¬ (G.planeG P0 Q0).Col ⟨A, hA⟩ ⟨B, hB⟩ ⟨N, hN⟩ := n
  have nN : ¬ G.Cong P0 P0 P0 Q0 := fun k => hPQ (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 k))
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ nT
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨t, -⟩ := T3 hPQ axT h9 Φ
  obtain ⟨c1, c2⟩ := coord3_all ax hup hn F hi T3 hPQ nT nN
  choose x y z hc using c1
  have ex : ∀ a b c : ℝ, ∃ w : HP3, w.1 = (Real.cosh c * (Real.cosh b * Real.cosh a), Real.cosh c * (Real.cosh b * Real.sinh a),
      Real.cosh c * Real.sinh b, Real.sinh c) := fun a b c => sheet_pt (by
    linear_combination Real.cosh c ^ 2 * Real.cosh b ^ 2 * Real.cosh_sq a + Real.cosh c ^ 2 * Real.cosh_sq b + Real.cosh_sq c) (by
    have := Real.cosh_pos a; have := Real.cosh_pos b; have := Real.cosh_pos c; positivity)
  choose w hw using ex
  let ψ : P → HP3 := fun X => w (x X / i) (y X / i) (z X / i)
  have dist : ∀ X Y, Real.cosh (F.len ax X Y / i) = -mq (ψ X).1 (ψ Y).1 := fun X Y => by
    rw [coord3_dist ax hup hn F hi T3 hPQ nT nN (hc X) (hc Y), Real.cosh_sub]
    simp only [ψ, hw, mq]; ring
  -- two systems of coordinates of one point give the same place on the sheet
  have val : ∀ {X a b c}, HasCoord3 G P0 Q0 P0 (F.len ax) ⟨A, hA⟩ ⟨B, hB⟩ ⟨N, hN⟩ X a b c → ψ X = w (a / i) (b / i) (c / i) :=
    fun {X a b c} hX => by
      have k := coord3_dist ax hup hn F hi T3 hPQ nT nN (hc X) hX
      rw [F.len_self ax, zero_div, Real.cosh_zero, Real.cosh_sub] at k
      refine (one_le_mq _ _).2 ?_
      simp only [ψ, hw, mq]
      linear_combination k
  have flat : ∀ {X a} (hX : G.Cong X P0 X Q0), HasCoord (G.planeG P0 Q0) (fun X Y => F.len ax X.1 Y.1) ⟨A, hA⟩ ⟨B, hB⟩ ⟨N, hN⟩ ⟨X, hX⟩ a 0 →
      (ψ X).1 = (Real.cosh (a / i), Real.sinh (a / i), 0, 0) := fun {X a} hX h => by
    rw [val (a := a) (b := 0) (c := 0) ⟨⟨X, hX⟩, h, hX, fun W _ => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W X), Or.inl ⟨rfl, rfl⟩⟩, hw]
    simp
  obtain ⟨u1, u2⟩ := coord_axis (N := ⟨N, hN⟩) axT Φ t (ncne axT nT).1 hi
  refine ⟨ψ, ⟨fun X Y h => ?_, fun p => ?_⟩, dist, by rw [flat hA u1]; simp, flat hB u2⟩
  · by_contra k
    have a := dist X Y
    rw [h, (ψ Y).2.1] at a
    linarith [one_lt_cosh (div_pos (F.len_pos ax k) hi)]
  obtain ⟨c, ec⟩ := sinh_onto p.1.2.2.2
  obtain ⟨b, eb⟩ := sinh_onto (p.1.2.2.1 / Real.cosh c)
  obtain ⟨a, ea⟩ := sinh_onto (p.1.2.1 / (Real.cosh c * Real.cosh b))
  have c0 := Real.cosh_pos c
  have b0 := Real.cosh_pos b
  rw [eq_div_iff c0.ne'] at eb
  rw [eq_div_iff (mul_pos c0 b0).ne'] at ea
  obtain ⟨X, hX, -⟩ := c2 (i * a) (i * b) (i * c)
  refine ⟨X, ?_⟩
  rw [val hX, mul_div_cancel_left₀ _ hi.ne', mul_div_cancel_left₀ _ hi.ne', mul_div_cancel_left₀ _ hi.ne']
  have e : Real.cosh c * (Real.cosh b * Real.cosh a) = p.1.1 := by
    refine (sq_eq_sq₀ (by positivity) p.2.2.le).1 ?_
    have o := (w a b c).2.1
    have k := p.2.1
    rw [hw] at o
    simp only [mq] at k o
    rw [ec, show Real.cosh c * Real.sinh b = p.1.2.2.1 by linarith,
      show Real.cosh c * (Real.cosh b * Real.sinh a) = p.1.2.1 by linarith] at o
    linear_combination k - o
  refine Subtype.ext ?_
  rw [hw]
  exact Prod.ext e (Prod.ext (by change Real.cosh c * (Real.cosh b * Real.sinh a) = _; linarith)
    (Prod.ext (by change Real.cosh c * Real.sinh b = _; linarith) ec))

end FourAxes

/-- An angle v, 0 ≤ v < 2π, with a given cosine and sine. -/
theorem angle_round {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ∃ v, 0 ≤ v ∧ v < 2 * Real.pi ∧ Real.cos v = x ∧ Real.sin v = y := by
  obtain ⟨θ, h1, h2⟩ := angle_exists h
  have p : 0 < 2 * Real.pi := by have := Real.pi_pos; linarith
  have a := Int.floor_le (θ / (2 * Real.pi))
  have b := Int.lt_floor_add_one (θ / (2 * Real.pi))
  rw [le_div_iff₀ p] at a
  rw [div_lt_iff₀ p] at b
  exact ⟨θ - ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi), by linarith, by linarith,
    by rw [Real.cos_sub_int_mul_two_pi, h1], by rw [Real.sin_sub_int_mul_two_pi, h2]⟩

/-- Two angles of a round with the cosine 1 of their difference are the same. -/
theorem round_eq {v v' : ℝ} (h0 : 0 ≤ v) (h1 : v < 2 * Real.pi) (h0' : 0 ≤ v') (h1' : v' < 2 * Real.pi)
    (h : Real.cos (v - v') = 1) : v = v' := by
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h
  linarith

/-- Polar angles of a point of the sphere of radius S. -/
theorem polar_angles {q r s S : ℝ} (r0 : 0 < S) (e2 : q ^ 2 + r ^ 2 + s ^ 2 = S ^ 2) : ∃ u v, 0 ≤ u ∧ u ≤ Real.pi ∧ 0 ≤ v ∧
    v < 2 * Real.pi ∧ S * Real.cos u = q ∧ S * Real.sin u * Real.cos v = r ∧ S * Real.sin u * Real.sin v = s := by
  obtain ⟨u, u0, u1, cu⟩ : ∃ u, 0 ≤ u ∧ u ≤ Real.pi ∧ S * Real.cos u = q := by
    have a := abs_le.1 (abs_le_of_sq_le_sq (show q ^ 2 ≤ S ^ 2 by nlinarith [sq_nonneg r, sq_nonneg s]) r0.le)
    refine ⟨Real.arccos (q / S), Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
    rw [Real.cos_arccos (by rw [le_div_iff₀ r0]; linarith [a.1]) (by rw [div_le_iff₀ r0]; linarith [a.2])]
    field_simp
  have pu := Real.sin_sq_add_cos_sq u
  have e3 : r ^ 2 + s ^ 2 = (S * Real.sin u) ^ 2 := by rw [← cu] at e2; linear_combination e2 - S ^ 2 * pu
  obtain ⟨v, v0, v1, cv, sv⟩ : ∃ v, 0 ≤ v ∧ v < 2 * Real.pi ∧ S * Real.sin u * Real.cos v = r ∧ S * Real.sin u * Real.sin v = s := by
    by_cases z : S * Real.sin u = 0
    · rw [z] at e3
      have r1 : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
      have s1 : s = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
      exact ⟨0, le_rfl, by linarith [Real.pi_pos], by rw [z, r1, zero_mul], by rw [z, s1, zero_mul]⟩
    · obtain ⟨v, v0, v1, a, b⟩ := angle_round (x := r / (S * Real.sin u)) (y := s / (S * Real.sin u)) (by
        rw [div_pow, div_pow, ← add_div, e3, div_self (pow_ne_zero 2 z)])
      exact ⟨v, v0, v1, by rw [a, mul_div_cancel₀ _ z], by rw [b, mul_div_cancel₀ _ z]⟩
  exact ⟨u, v, u0, u1, v0, v1, cu, cv, sv⟩

/-- The polar angles are determined, except at the poles. -/
theorem polar_once {u v u' v' : ℝ} (u0 : 0 < u) (u1 : u < Real.pi) (v0 : 0 ≤ v) (v1 : v < 2 * Real.pi) (u0' : 0 ≤ u')
    (u1' : u' ≤ Real.pi) (v0' : 0 ≤ v') (v1' : v' < 2 * Real.pi)
    (k1 : Real.cos u * Real.cos u' + Real.sin u * Real.sin u' * Real.cos (v - v') = 1) : u = u' ∧ v = v' := by
  have su := Real.sin_pos_of_pos_of_lt_pi u0 u1
  have su' := Real.sin_nonneg_of_nonneg_of_le_pi u0' u1'
  have k2 : Real.cos (u - u') = 1 := by
    refine _root_.le_antisymm (Real.cos_le_one _) ?_
    rw [Real.cos_sub]
    nlinarith [mul_nonneg su.le su', Real.cos_le_one (v - v')]
  have e := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 k2
  have e : u = u' := by linarith
  refine ⟨e, round_eq v0 v1 v0' v1' ?_⟩
  rw [← e] at k1
  refine mul_left_cancel₀ (mul_pos su su).ne' ?_
  linear_combination k1 - Real.sin_sq_add_cos_sq u

section Maps

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar)
  {A B : P} {ψ : P → HP3} (dist : ∀ X Y, Real.cosh (F.len ax X Y / i) = -mq (ψ X).1 (ψ Y).1)
  (eA : (ψ A).1 = (1, 0, 0, 0)) (eB : (ψ B).1 = (Real.cosh (F.len ax A B / i), Real.sinh (F.len ax A B / i), 0, 0))
include hi dist eA eB

/-- The place on the sheet of a point w at the distances |m| and |m − ab| from a and b. -/
theorem axis_at (hAB : A ≠ B) {W : P} {m : ℝ} (h1 : Real.cosh (F.len ax A W / i) = Real.cosh m)
    (h2 : Real.cosh (F.len ax B W / i) = Real.cosh (m - F.len ax A B / i)) : (ψ W).1 = (Real.cosh m, Real.sinh m, 0, 0) := by
  have k0 := (ψ W).2.1
  rw [dist, eA] at h1
  rw [dist, eB, Real.cosh_sub] at h2
  have t0 := LFrame.sinh_pos_of_pos (div_pos (F.len_pos ax hAB) hi)
  rcases hw : (ψ W).1 with ⟨p, q, r, s⟩
  rw [hw] at k0 h1 h2
  simp only [mq] at k0 h1 h2
  have e1 : p = Real.cosh m := by linarith
  have e2 : q = Real.sinh m := mul_right_cancel₀ t0.ne' (by rw [e1] at h2; linarith)
  have e3 : r ^ 2 + s ^ 2 = 0 := by
    rw [e1, e2] at k0
    linarith [Real.cosh_sq m]
  have r0 : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
  have s0 : s = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
  rw [e1, e2, r0, s0]

/-- The points of the ray ab. -/
theorem axis_ray (hAB : A ≠ B) {W : P} (h : G.OnRay A B W) :
    (ψ W).1 = (Real.cosh (F.len ax A W / i), Real.sinh (F.len ax A W / i), 0, 0) := by
  refine axis_at ax F hi dist eA eB hAB rfl ?_
  rcases h with rfl | o
  · rw [F.len_self ax, zero_div, zero_sub, Real.cosh_neg, F.len_comm ax B]
  rcases o.2.2 with b | b
  · rw [F.len_comm ax B W, ← Real.cosh_neg (_ - _), F.len_add ax b, ← sub_div]
    congr 1; ring
  · rw [F.len_add ax b, ← sub_div]
    congr 1; ring

omit eB in
/-- The points beyond a. -/
theorem axis_opp (hAB : A ≠ B) (eB : (ψ B).1 = (Real.cosh (F.len ax A B / i), Real.sinh (F.len ax A B / i), 0, 0)) {W : P}
    (h : G.Bet W A B) : (ψ W).1 = (Real.cosh (F.len ax A W / i), -Real.sinh (F.len ax A W / i), 0, 0) := by
  have k := axis_at ax F hi dist eA eB hAB (W := W) (m := -(F.len ax A W / i)) (Real.cosh_neg _).symm (by
    rw [F.len_comm ax B W, F.len_add ax h, ← Real.cosh_neg (_ - _), F.len_comm ax W A, add_div]
    congr 1; ring)
  rw [k, Real.cosh_neg, Real.sinh_neg]

end Maps

section Sphere

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar)
include hup hn hi T3

/-- **The angle from the law of cosines**, in space. -/
theorem ang_of_law {O U X : P} {R u : ℝ} (hOU : O ≠ U) (hR : 0 < R) (eR : F.len ax O X / i = R) (u0 : 0 < u) (u1 : u < Real.pi)
    (h : Real.cosh (F.len ax U X / i) = Real.cosh (F.len ax O U / i) * Real.cosh R -
      Real.sinh (F.len ax O U / i) * Real.sinh R * Real.cos u) : ¬ G.Col O U X ∧ IsAng (G := G) U O X (2 / Real.pi * u) := by
  have t0 := LFrame.sinh_pos_of_pos (div_pos (F.len_pos ax hOU) hi)
  have r0 := LFrame.sinh_pos_of_pos hR
  have c1 : Real.cos u < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl u1.le u0
    rwa [Real.cos_zero] at this
  have c2 : -1 < Real.cos u := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi u0.le le_rfl u1
    rwa [Real.cos_pi] at this
  have tr := mul_pos t0 r0
  have n : ¬ G.Col O U X := fun k => by
    rcases k with b | b | b
    · have e := F.len_add ax b
      rw [show F.len ax U X / i = R - F.len ax O U / i by rw [← eR, e]; ring, Real.cosh_sub] at h
      nlinarith
    · have e := F.len_add ax b
      rw [F.len_comm ax X O, F.len_comm ax U O] at e
      rw [show F.len ax U X / i = F.len ax O U / i - R by rw [← eR, e]; ring, Real.cosh_sub] at h
      nlinarith
    · have e := F.len_add ax b
      rw [F.len_comm ax X O, F.len_comm ax X U] at e
      rw [show F.len ax U X / i = R + F.len ax O U / i by rw [← eR, e]; ring, Real.cosh_add] at h
      nlinarith
  refine ⟨n, ?_⟩
  obtain ⟨P0, Q0, hPQ, hO, hU, hX⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O U X
  have nT : ¬ (G.planeG P0 Q0).Col ⟨O, hO⟩ ⟨U, hU⟩ ⟨X, hX⟩ := n
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ nT
  obtain ⟨Φ⟩ := aframe_exists axT
  have a : IsAng (G := G) U O X (ang axT Φ ⟨U, hU⟩ ⟨O, hO⟩ ⟨X, hX⟩) := ⟨P0, Q0, hPQ, axT, h9, Φ, _, _, _, rfl, rfl, rfl, rfl⟩
  have k := space_law ax F T3 n a (orefl ax (ncne ax n).2.1.symm)
  rw [h, eR] at k
  have e : Real.cos u = Real.cos (Real.pi / 2 * ang axT Φ ⟨U, hU⟩ ⟨O, hO⟩ ⟨X, hX⟩) := by
    refine mul_left_cancel₀ tr.ne' ?_
    linarith
  have a0 := Φ.ameas_pos axT h9 (A := ⟨U, hU⟩) (B := ⟨O, hO⟩) (C := ⟨X, hX⟩) nT
  have a2 : ang axT Φ ⟨U, hU⟩ ⟨O, hO⟩ ⟨X, hX⟩ < 2 := Φ.ameas_lt_two axT h9 nT
  have e' := Real.injOn_cos ⟨u0.le, u1.le⟩ ⟨by positivity, by nlinarith⟩ e
  rw [show 2 / Real.pi * u = ang axT Φ ⟨U, hU⟩ ⟨O, hO⟩ ⟨X, hX⟩ by nth_rewrite 1 [e']; field_simp]
  exact a

/-- **The sphere about o, covered once.** -/
theorem sphere_map {O U : P} (hOU : O ≠ U) {x : ℝ} (hx : 0 < x) : ∃ σ : ℝ → ℝ → P,
    (∀ u v u' v', Real.cosh (F.len ax (σ u v) (σ u' v') / i) = Real.cosh (x / i) ^ 2 -
      Real.sinh (x / i) ^ 2 * (Real.cos u * Real.cos u' + Real.sin u * Real.sin u' * Real.cos (v - v'))) ∧
    (∀ X, F.len ax O X = x ↔ ∃ u v, 0 ≤ u ∧ u ≤ Real.pi ∧ 0 ≤ v ∧ v < 2 * Real.pi ∧ X = σ u v) ∧
    (∀ {u v u' v'}, 0 < u → u < Real.pi → 0 ≤ v → v < 2 * Real.pi → 0 ≤ u' → u' ≤ Real.pi → 0 ≤ v' → v' < 2 * Real.pi →
      σ u v = σ u' v' → u = u' ∧ v = v') ∧
    (∀ u v, 0 < u → u < Real.pi → ¬ G.Col O U (σ u v) ∧ IsAng (G := G) U O (σ u v) (2 / Real.pi * u)) ∧
    ∀ v, G.Out O (σ 0 v) U ∧ G.Bet (σ Real.pi v) O U := by
  obtain ⟨ψ, bij, dist, eO, eU⟩ := sheet_at ax hup hn F hi T3 hOU
  have hR := div_pos hx hi
  have r0 := LFrame.sinh_pos_of_pos hR
  have qR := Real.cosh_sq (x / i)
  have ex : ∀ u v, ∃ X, (ψ X).1 = (Real.cosh (x / i), Real.sinh (x / i) * Real.cos u, Real.sinh (x / i) * Real.sin u * Real.cos v,
      Real.sinh (x / i) * Real.sin u * Real.sin v) := fun u v => by
    obtain ⟨w, hw⟩ := sheet_pt (p := Real.cosh (x / i)) (q := Real.sinh (x / i) * Real.cos u)
      (r := Real.sinh (x / i) * Real.sin u * Real.cos v) (s := Real.sinh (x / i) * Real.sin u * Real.sin v) (by
        linear_combination qR - Real.sinh (x / i) ^ 2 * Real.sin_sq_add_cos_sq u -
          Real.sinh (x / i) ^ 2 * Real.sin u ^ 2 * Real.sin_sq_add_cos_sq v) (Real.cosh_pos _)
    obtain ⟨X, hX⟩ := bij.2 w
    exact ⟨X, by rw [hX, hw]⟩
  choose σ hσ using ex
  have law : ∀ u v u' v', Real.cosh (F.len ax (σ u v) (σ u' v') / i) = Real.cosh (x / i) ^ 2 -
      Real.sinh (x / i) ^ 2 * (Real.cos u * Real.cos u' + Real.sin u * Real.sin u' * Real.cos (v - v')) := fun u v u' v' => by
    rw [dist, hσ, hσ, Real.cos_sub]; simp only [mq]; ring
  have rad : ∀ u v, F.len ax O (σ u v) = x := fun u v => by
    have k := dist O (σ u v)
    rw [eO, hσ] at k
    simp only [mq] at k
    have k : Real.cosh (F.len ax O (σ u v) / i) = Real.cosh (x / i) := by linarith
    have hne : O ≠ σ u v := fun e => by
      rw [← e, F.len_self ax, zero_div, Real.cosh_zero] at k
      linarith [one_lt_cosh hR]
    exact (div_left_inj₀ hi.ne').1 (cosh_inj (div_pos (F.len_pos ax hne) hi) hR k)
  have inj : ∀ {X Y}, (ψ X).1 = (ψ Y).1 → X = Y := fun h => bij.1 (Subtype.ext h)
  refine ⟨σ, law, fun X => ⟨fun h => ?_, ?_⟩, ?_, fun u v u0 u1 => ang_of_law ax hup hn F hi T3 hOU hR (by rw [rad]) u0 u1 (by
    rw [dist, eU, hσ]; simp only [mq]; ring), fun v => ⟨?_, ?_⟩⟩
  · have k := dist O X
    have k0 := (ψ X).2.1
    rcases hw : (ψ X).1 with ⟨p, q, r, s⟩
    rw [h, eO, hw] at k
    rw [hw] at k0
    simp only [mq] at k k0
    have e1 : p = Real.cosh (x / i) := by linarith
    have e2 : q ^ 2 + r ^ 2 + s ^ 2 = Real.sinh (x / i) ^ 2 := by rw [e1] at k0; linarith
    generalize hS : Real.sinh (x / i) = S at *
    obtain ⟨u, v, u0, u1, v0, v1, cu, cv, sv⟩ := polar_angles r0 e2
    exact ⟨u, v, u0, u1, v0, v1, inj (by rw [hw, hσ, e1, cu, cv, sv])⟩
  · rintro ⟨u, v, -, -, -, -, rfl⟩
    exact rad u v
  · intro u v u' v' u0 u1 v0 v1 u0' u1' v0' v1' h
    have k := law u v u' v'
    rw [h, F.len_self ax, zero_div, Real.cosh_zero] at k
    have k1 : Real.cos u * Real.cos u' + Real.sin u * Real.sin u' * Real.cos (v - v') = 1 := by
      refine mul_left_cancel₀ (pow_pos r0 2).ne' ?_
      linarith
    exact polar_once u0 u1 v0 v1 u0' u1' v0' v1' k1
  · obtain ⟨W, oW, lW⟩ := ray_len ax F hOU hx
    have e : σ 0 v = W := inj (by rw [hσ, axis_ray ax F hi dist eO eU hOU (Or.inr oW), lW]; simp)
    rw [e]; exact oW
  · obtain ⟨V, bV, hV⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 U O
    obtain ⟨W, oW, lW⟩ := ray_len ax F hV hx
    have bW : G.Bet W O U := bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm oW) (bs ax bV)
    have e : σ Real.pi v = W := inj (by rw [hσ, axis_opp ax F hi dist eO hOU eU bW, lW]; simp)
    rw [e]; exact bW

end Sphere

section Tube

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar)
include hup hn hi T3

/-- **The tube about ab, covered once.** -/
theorem tube_map {A B : P} (hAB : A ≠ B) {q : ℝ} (hq : 0 < q) : ∃ σ : ℝ → ℝ → P,
    (∀ u v u' v', Real.cosh (F.len ax (σ u v) (σ u' v') / i) = Real.cosh (q / i) ^ 2 * Real.cosh (u / i - u' / i) -
      Real.sinh (q / i) ^ 2 * Real.cos (v - v')) ∧
    (∀ u, 0 ≤ u → ∀ X, (∃ K, G.OnRay A B K ∧ F.len ax A K = u ∧ IsFoot G A B K X ∧ F.len ax K X = q) ↔
      ∃ v, 0 ≤ v ∧ v < 2 * Real.pi ∧ X = σ u v) ∧
    ∀ {u v v'}, 0 ≤ v → v < 2 * Real.pi → 0 ≤ v' → v' < 2 * Real.pi → σ u v = σ u v' → v = v' := by
  obtain ⟨ψ, bij, dist, eA, eB⟩ := sheet_at ax hup hn F hi T3 hAB
  have hQ := div_pos hq hi
  have s0 := LFrame.sinh_pos_of_pos hQ
  have t0 := LFrame.sinh_pos_of_pos (div_pos (F.len_pos ax hAB) hi)
  have c0 := Real.cosh_pos (q / i)
  have qQ := Real.cosh_sq (q / i)
  have ex : ∀ u v, ∃ X, (ψ X).1 = (Real.cosh (q / i) * Real.cosh (u / i), Real.cosh (q / i) * Real.sinh (u / i),
      Real.sinh (q / i) * Real.cos v, Real.sinh (q / i) * Real.sin v) := fun u v => by
    obtain ⟨w, hw⟩ := sheet_pt (p := Real.cosh (q / i) * Real.cosh (u / i)) (q := Real.cosh (q / i) * Real.sinh (u / i))
      (r := Real.sinh (q / i) * Real.cos v) (s := Real.sinh (q / i) * Real.sin v) (by
        linear_combination qQ + Real.cosh (q / i) ^ 2 * Real.cosh_sq (u / i) - Real.sinh (q / i) ^ 2 * Real.sin_sq_add_cos_sq v)
      (mul_pos c0 (Real.cosh_pos _))
    obtain ⟨X, hX⟩ := bij.2 w
    exact ⟨X, by rw [hX, hw]⟩
  choose σ hσ using ex
  have law : ∀ u v u' v', Real.cosh (F.len ax (σ u v) (σ u' v') / i) = Real.cosh (q / i) ^ 2 * Real.cosh (u / i - u' / i) -
      Real.sinh (q / i) ^ 2 * Real.cos (v - v') := fun u v u' v' => by
    rw [dist, hσ, hσ, Real.cos_sub, Real.cosh_sub]; simp only [mq]; ring
  have inj : ∀ {X Y}, (ψ X).1 = (ψ Y).1 → X = Y := fun h => bij.1 (Subtype.ext h)
  -- the points of the line ab
  have line : ∀ {W}, G.Col A B W → ∃ m, (ψ W).1 = (Real.cosh m, Real.sinh m, 0, 0) := fun {W} k => by
    by_cases b : G.Bet W A B
    · exact ⟨-(F.len ax A W / i), by rw [axis_opp ax F hi dist eA hAB eB b, Real.cosh_neg, Real.sinh_neg]⟩
    · refine ⟨_, axis_ray ax F hi dist eA eB hAB ?_⟩
      by_cases e : W = A
      · exact Or.inl e
      · refine Or.inr ⟨e, hAB.symm, ?_⟩
        rcases k with k | k | k
        · exact Or.inr k
        · exact Or.inl (bs ax k)
        · exact absurd k b
  -- the product with a and b, for a point with a given foot
  have foot : ∀ {K X m}, (ψ K).1 = (Real.cosh m, Real.sinh m, 0, 0) → IsFoot G A B K X →
      (ψ X).1.1 = Real.cosh (F.len ax K X / i) * Real.cosh m ∧ (ψ X).1.2.1 = Real.cosh (F.len ax K X / i) * Real.sinh m := by
    intro K X m eK f
    have k1 := pyth3 ax hup hn F T3 (f.2 A (cll ax _ _))
    have k2 := pyth3 ax hup hn F T3 (f.2 B (crr ax _ _))
    rw [dist A X, dist A K, eA, eK] at k1
    rw [dist B X, dist B K, eB, eK] at k2
    simp only [mq] at k1 k2
    have e1 : (ψ X).1.1 = Real.cosh (F.len ax K X / i) * Real.cosh m := by linarith
    refine ⟨e1, mul_left_cancel₀ t0.ne' ?_⟩
    rw [e1] at k2
    linarith
  refine ⟨σ, law, fun u hu X => ⟨?_, ?_⟩, fun {u v v'} h0 h1 h0' h1' h => ?_⟩
  · rintro ⟨K, rK, lK, f, lX⟩
    have eK := axis_ray ax F hi dist eA eB hAB rK
    rw [lK] at eK
    obtain ⟨e1, e2⟩ := foot eK f
    rw [lX] at e1 e2
    have k0 := (ψ X).2.1
    rcases hw : (ψ X).1 with ⟨p, y, r, s⟩
    rw [hw] at k0 e1 e2
    simp only [mq] at k0 e1 e2
    have e3 : r ^ 2 + s ^ 2 = Real.sinh (q / i) ^ 2 := by
      rw [e1, e2] at k0
      linear_combination k0 + Real.cosh (q / i) ^ 2 * Real.cosh_sq (u / i) + qQ
    obtain ⟨v, v0, v1, a, b⟩ := angle_round (x := r / Real.sinh (q / i)) (y := s / Real.sinh (q / i)) (by
      rw [div_pow, div_pow, ← add_div, e3, div_self (pow_ne_zero 2 s0.ne')])
    exact ⟨v, v0, v1, inj (by rw [hw, hσ, e1, e2, a, b, mul_div_cancel₀ _ s0.ne', mul_div_cancel₀ _ s0.ne'])⟩
  · rintro ⟨v, -, -, rfl⟩
    obtain ⟨K, rK, lK⟩ : ∃ K, G.OnRay A B K ∧ F.len ax A K = u := by
      rcases hu.eq_or_lt with e | e
      · exact ⟨A, Or.inl rfl, by rw [F.len_self ax, e]⟩
      · obtain ⟨K, o, l⟩ := ray_len ax F hAB e
        exact ⟨K, Or.inr o, l⟩
    have eK := axis_ray ax F hi dist eA eB hAB rK
    rw [lK] at eK
    -- the foot of σ is k
    obtain ⟨H, cH, fH⟩ := foot_ex ax (σ u v) A B
    obtain ⟨m, eH⟩ := line cH
    obtain ⟨e1, e2⟩ := foot eH ⟨cH, fH⟩
    rw [hσ] at e1 e2
    have e3 : Real.sinh (u / i - m) = 0 := by
      refine (mul_eq_zero.1 (?_ : Real.cosh (q / i) * Real.sinh (u / i - m) = 0)).resolve_left c0.ne'
      rw [Real.sinh_sub]
      linear_combination Real.cosh m * e2 - Real.sinh m * e1
    have em : m = u / i := by have := Real.sinh_eq_zero.1 e3; linarith
    rw [em] at eH e1
    have eHK : H = K := inj (by rw [eH, eK])
    rw [eHK] at cH fH e1
    refine ⟨K, rK, lK, ⟨cH, fH⟩, ?_⟩
    have k := mul_right_cancel₀ (Real.cosh_pos (u / i)).ne' e1
    have hne : K ≠ σ u v := fun e => by
      rw [← e, F.len_self ax, zero_div, Real.cosh_zero] at k
      linarith [one_lt_cosh hQ]
    exact (div_left_inj₀ hi.ne').1 (cosh_inj (div_pos (F.len_pos ax hne) hi) hQ k.symm)
  · have k := law u v u v'
    rw [h, F.len_self ax, zero_div, Real.cosh_zero, sub_self, Real.cosh_zero] at k
    refine round_eq h0 h1 h0' h1' (mul_left_cancel₀ (pow_pos s0 2).ne' ?_)
    linarith

end Tube

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Bolyai, Appendix §24**: "in S vero X > 1 esse, atque pro quibusvis ab, abe dari tale cdf ||| abe, ut sit cdf = ab,
unde ambn ≡ amep erit, etsi hoc illius qualevis multiplum sit".  Let i be the length of §30.
1. X takes every value above 1.
2. In every plane: let eb and e′b′ be arcs of L-lines with the axes em, bn and e′m′, b′n′, and eb the longer one, any
   multiple of e′b′, say.  Then on em, bn, at the same distance x > 0 from e and b, there are c and d with the arc cd as
   long as e′b′, and cut off by an equal chord, between axes that correspond (≏): so the strip over cd, a part of the
   strip over eb, is congruent to the strip over e′b′; and x = i log (eb : e′b′). -/
theorem bolyai_24_every (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    (∀ {Y : ℝ}, 1 < Y → ∃ (Lg : G.LFrame) (C : P) (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Y) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) {l σ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
      (_ : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1) (_ : σ = fun X Y => L.arcLen ax hup hn X.1 Y.1)
      {E M B N E' M' B' N' : {X : P // G.Cong X P0 X Q0}}, (G.planeG P0 Q0).Corr B N E M →
      (G.planeG P0 Q0).Corr B' N' E' M' → σ E' B' < σ E B →
      ∃ C D x, 0 < x ∧ x = i * Real.log (σ E B / σ E' B') ∧ (G.planeG P0 Q0).Out E C M ∧ (G.planeG P0 Q0).Out B D N ∧
        l E C = x ∧ l B D = x ∧
        (∃ N1 M1, (G.planeG P0 Q0).Bet B D N1 ∧ (G.planeG P0 Q0).Bet E C M1 ∧ (G.planeG P0 Q0).Corr D N1 C M1) ∧
        σ C D = σ E' B' ∧ (G.planeG P0 Q0).Cong C D E' B' := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun hY => every_X ax hup hn (L.amFrame ax) hi hX hY,
    fun {P0 Q0} hPQ {l σ} hl hσ {E M B N E' M' B' N'} c c' lt => ?_⟩
  subst hl hσ
  obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ c.1.1
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨t, hT, al⟩ := H hPQ axT h9 Φ
  obtain ⟨C, D, s, x0, k, e, e'⟩ := arc_like axT h9 Φ t hi hT al c c' lt
  exact ⟨C, D, _, mul_pos hi x0, rfl, s.oC, s.oD, s.lC, s.lD, k, e, e'⟩

/-- **Bolyai, Appendix §27**: "si dm ||| bn sit, v → z; unde fit cd : ab = 1 : sin z".  In S let bd ⊥ ab, and let the
right angle abd move along ab, so that b runs through ab; the path of d is cd.  If n lies on the line ab, dm ∥ bn, and z
is the angle mdb, then cd : ab = 1 : sin z; and also cd = ab · ½(e^{bd/i} + e^{−bd/i}). -/
theorem bolyai_27_sin_z (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
      {A B D M N : {X : P // G.Cong X P0 X Q0}}, A ≠ B → (G.planeG P0 Q0).Col A B N → (G.planeG P0 Q0).Per A B D →
      (G.planeG P0 Q0).BolyaiPar D M B N → ∀ {ab bd cd : ℝ}, ab = (L.amFrame ax).len ax A.1 B.1 →
      bd = (L.amFrame ax).len ax B.1 D.1 → ENNReal.ofReal cd = equiPath ax (L.amFrame ax) B.1 D.1 ab → 0 ≤ cd →
      cd / ab = 1 / Real.sin (Real.pi / 2 * ang axT Φ M D B) ∧ cd = ab * (1 / 2 * (Real.exp (bd / i) + Real.exp (-(bd / i)))) := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ {A B D M N} hAB cN p h {ab bd cd} h1 h2 h3 h4 => ?_⟩
  subst h1 h2
  have T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame), Trig (G.planeG P0 Q0) (ang axT Φ)
        (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar := fun h axT h9 Φ =>
    ⟨(H h axT h9 Φ).1, (H h axT h9 Φ).2.1⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ h.1
  have pN : (G.planeG P0 Q0).Per D B N := per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 (per_col axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 p hAB (by cp axT cN))
  have hBD : B ≠ D := (ncne axT h.1).2.1
  have l0 := (L.amFrame ax).len_pos ax (fun e => hAB (Subtype.ext e))
  have a := path_sin ax hup hn (L.amFrame ax) hi T3 hPQ axT h9 Φ hAB p pN h
  have b := path_cosh ax hup hn (L.amFrame ax) hi T3 (fun e => hAB (Subtype.ext e)) (fun e => hBD (Subtype.ext e)) (per_of_T p)
  have k0 := (mul_pos l0 (Real.cosh_pos ((L.amFrame ax).len ax B.1 D.1 / i))).le
  have eb := (ENNReal.ofReal_eq_ofReal_iff h4 k0).1 (h3.trans b)
  have ab' := a.symm.trans b
  obtain ⟨-, z⟩ := par_pi axT h9 Φ (T3 hPQ axT h9 Φ).1 (T3 hPQ axT h9 Φ).2 h pN
  have s0 : 0 ≤ (L.amFrame ax).len ax A.1 B.1 * (1 / Real.sin (Real.pi / 2 * ang axT Φ M D B)) := by
    have := Real.cosh_pos ((L.amFrame ax).len ax D.1 B.1 / i)
    have s1 : 0 ≤ Real.sin (Real.pi / 2 * ang axT Φ M D B) := by
      by_contra k
      push Not at k
      have := mul_neg_of_pos_of_neg this k
      linarith
    positivity
  have ea := (ENNReal.ofReal_eq_ofReal_iff s0 k0).1 ab'
  refine ⟨?_, by rw [eb, Real.cosh_eq]; ring⟩
  rw [eb, ← ea, mul_div_cancel_left₀ _ l0.ne']

/-- **Bolyai, Appendix §31**: "3 aequationes sufficiunt: nempe … 1mo inter a, b, α; 2do inter a, α, β; 3tio inter a, b, c;
nimirum ex his reliquae 3 per eliminationem prodeunt".  In every plane of S let abc be a triangle with the right angle at c,
a, b, c its sides in units of i, and α, β its angles.  First Bolyai's three equations, then the others: with those got by
changing a, α with b, β there is one for any three of the five parts.  They come by elimination alone (`elimination`). -/
theorem bolyai_31_all (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
      {A B C : {X : P // G.Cong X P0 X Q0}}, ¬ (G.planeG P0 Q0).Col A C B → (G.planeG P0 Q0).Per A C B →
      ∀ {a b c α β : ℝ}, a = (L.amFrame ax).len ax B.1 C.1 / i → b = (L.amFrame ax).len ax A.1 C.1 / i →
      c = (L.amFrame ax).len ax A.1 B.1 / i → α = Real.pi / 2 * ang axT Φ B A C → β = Real.pi / 2 * ang axT Φ A B C →
      (Real.tanh a = Real.sinh b * Real.tan α ∧ Real.cos α = Real.cosh a * Real.sin β ∧
        Real.cosh c = Real.cosh a * Real.cosh b) ∧
      Real.sinh a = Real.sin α * Real.sinh c ∧ Real.sinh b = Real.sin β * Real.sinh c ∧
      Real.tanh b = Real.cos α * Real.tanh c ∧ Real.tanh a = Real.cos β * Real.tanh c ∧
      Real.tanh b = Real.sinh a * Real.tan β ∧ Real.cos β = Real.cosh b * Real.sin α ∧
      Real.cosh c * Real.tan α * Real.tan β = 1 := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ {A B C} n p {a b c α β} ha hb hc hα hβ => ?_⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ n
  obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
  have pi0 := half_pos Real.pi_pos
  have n' : ¬ (G.planeG P0 Q0).Col B C A := fun k => n (by cp axT k)
  have p' : (G.planeG P0 Q0).Per B C A := per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 p
  obtain ⟨r1, r2, r3⟩ := right_range axT h9 Φ hT n p
  have s1 := trig_sin axT h9 Φ t hT n p
  have s2 := trig_cos axT h9 Φ t hT n p
  have s3 := trig_sin axT h9 Φ t hT n' p'
  have s4 := t.pyth n p
  beta_reduce at s1 s2 s3 s4
  rw [(L.amFrame ax).len_comm ax B.1 A.1] at s3
  rw [← ha, ← hc, ← hα] at s1
  rw [← ha, ← hb, ← hc, ← hα] at s2
  rw [← hb, ← hc, ← hβ] at s3
  rw [← ha, ← hb, ← hc] at s4
  have a0 : 0 < a := by rw [ha]; exact t.pos (ncne axT n).2.2.symm
  have b0 : 0 < b := by rw [hb]; exact t.pos (ncne axT n).1
  have c0 : 0 < c := by rw [hc]; exact t.pos (ncne axT n).2.1
  have α0 : 0 < α := by rw [hα]; exact mul_pos pi0 r1
  have β0 : 0 < β := by rw [hβ]; exact mul_pos pi0 r2
  have α1 : α < Real.pi / 2 := by rw [hα]; nlinarith
  have β1 : β < Real.pi / 2 := by rw [hβ]; nlinarith
  have cα := Real.cos_pos_of_mem_Ioo ⟨by linarith, α1⟩
  have C0 := sinh_pos_of_pos c0
  have e1 : Real.tanh a = Real.sinh b * Real.tan α := by
    have := Real.cosh_pos a
    rw [Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination Real.cos α * s1 + Real.sin α * s2
  have e2 : Real.cos α = Real.cosh a * Real.sin β := by
    refine mul_right_cancel₀ C0.ne' ?_
    rw [s2, s3]; ring
  exact ⟨⟨e1, e2, s4⟩, elimination a0 b0 c0 α0 α1 β0 β1 e1 e2 s4⟩

/-- **Bolyai, Appendix §32, VI and VII, by the area of any surface.**  Let i be the length of §30, and ○ the circumference
of a circle.  The area is the one of `bolyai_32_surface` (`IsPatch`): cells add up, and a small cell is nearly its base
times its height.
1. **The sphere** of radius x about o.  There is a map σ(u, v), 0 ≤ u ≤ π, 0 ≤ v < 2π, onto the sphere, one-to-one but for
   the two poles, where u is the angle uo-σ from the axis ou, and v turns around it: cosh of the distance of two points is
   cosh²(x/i) − sinh²(x/i) (cos u cos u′ + sin u sin u′ cos(v − v′)).  Its cells have the area
   i² sinh²(x/i) (cos u − cos u′)(v′ − v), and no other; the whole sphere has ○x²/π, and the zone from the pole to u the
   same area as the bands of `bolyai_32_round`.
2. **The tube** at the distance q from ab, from a to the distance p: σ(u, v) has its foot on ab at the distance u from a, and v
   turns around ab.  The whole has the area ½πip (e^{2q/i} − e^{−2q/i}), the same as by the bands. -/
theorem bolyai_32_round_patch (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {l o : P → P → ℝ} (_ : l = (L.amFrame ax).len ax) (_ : o = girth ax (L.amFrame ax)),
      -- 1. the sphere
      (∀ {O U : P}, O ≠ U → ∀ {x : ℝ}, 0 < x → ∃ σ : ℝ → ℝ → P,
        (∀ X, l O X = x ↔ ∃ u v, 0 ≤ u ∧ u ≤ Real.pi ∧ 0 ≤ v ∧ v < 2 * Real.pi ∧ X = σ u v) ∧
        (∀ {u v u' v'}, 0 < u → u < Real.pi → 0 ≤ v → v < 2 * Real.pi → 0 ≤ u' → u' ≤ Real.pi → 0 ≤ v' →
          v' < 2 * Real.pi → σ u v = σ u' v' → u = u' ∧ v = v') ∧
        (∀ u v, 0 < u → u < Real.pi → ¬ G.Col O U (σ u v) ∧ IsAng (G := G) U O (σ u v) (2 / Real.pi * u)) ∧
        (∀ v, G.Out O (σ 0 v) U ∧ G.Bet (σ Real.pi v) O U) ∧
        (∀ u v u' v', Real.cosh (l (σ u v) (σ u' v') / i) = Real.cosh (x / i) ^ 2 -
          Real.sinh (x / i) ^ 2 * (Real.cos u * Real.cos u' + Real.sin u * Real.sin u' * Real.cos (v - v'))) ∧
        (∃ S, IsPatch G l σ 0 Real.pi 0 (2 * Real.pi) S) ∧
        ∀ {S}, IsPatch G l σ 0 Real.pi 0 (2 * Real.pi) S →
          (∀ {u u' v v'}, 0 ≤ u → u < u' → u' ≤ Real.pi → 0 ≤ v → v < v' → v' ≤ 2 * Real.pi →
            S u u' v v' = i ^ 2 * Real.sinh (x / i) ^ 2 * (Real.cos u - Real.cos u') * (v' - v)) ∧
          (∀ {X}, l O X = x → S 0 Real.pi 0 (2 * Real.pi) = o O X ^ 2 / Real.pi) ∧
          ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
            {A V N : {X : P // G.Cong X P0 X Q0}}, ¬ (G.planeG P0 Q0).Col A V N → ∀ {B},
            SphereArea (G.planeG P0 Q0) (ang axT Φ) (fun X Y => l X.1 Y.1) (fun X Y => o X.1 Y.1) A V N x B →
            ∀ {u}, 0 < u → u ≤ Real.pi → S 0 u 0 (2 * Real.pi) = B 0 u) ∧
      -- 2. the tube
      ∀ {A B : P}, A ≠ B → ∀ {p q : ℝ}, 0 < p → 0 < q → ∃ σ : ℝ → ℝ → P,
        (∀ u, 0 ≤ u → ∀ X, (∃ K, G.OnRay A B K ∧ l A K = u ∧ IsFoot G A B K X ∧ l K X = q) ↔
          ∃ v, 0 ≤ v ∧ v < 2 * Real.pi ∧ X = σ u v) ∧
        (∀ {u v v'}, 0 ≤ v → v < 2 * Real.pi → 0 ≤ v' → v' < 2 * Real.pi → σ u v = σ u v' → v = v') ∧
        (∀ u v u' v', Real.cosh (l (σ u v) (σ u' v') / i) = Real.cosh (q / i) ^ 2 * Real.cosh (u / i - u' / i) -
          Real.sinh (q / i) ^ 2 * Real.cos (v - v')) ∧
        (∃ S, IsPatch G l σ 0 p 0 (2 * Real.pi) S) ∧
        ∀ {S}, IsPatch G l σ 0 p 0 (2 * Real.pi) S →
          (∀ {u u' v v'}, 0 ≤ u → u < u' → u' ≤ p → 0 ≤ v → v < v' → v' ≤ 2 * Real.pi →
            S u u' v v' = i * Real.sinh (q / i) * Real.cosh (q / i) * (u' - u) * (v' - v)) ∧
          S 0 p 0 (2 * Real.pi) = 1 / 2 * Real.pi * i * p * (Real.exp (2 * q / i) - Real.exp (-(2 * q / i))) ∧
          ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) {A V N : {X : P // G.Cong X P0 X Q0}}, ¬ (G.planeG P0 Q0).Col A V N → ∀ {B},
            TubeArea (G.planeG P0 Q0) (fun X Y => l X.1 Y.1) (fun X Y => o X.1 Y.1) A V N p q B →
            S 0 p 0 (2 * Real.pi) = B 0 p := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {l o} hl ho => ?_⟩
  subst hl ho
  have pi0 := Real.pi_pos
  have two0 : 0 < 2 * Real.pi := by linarith
  have T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame), Trig (G.planeG P0 Q0) (ang axT Φ)
        (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar := fun h axT h9 Φ =>
    ⟨(H h axT h9 Φ).1, (H h axT h9 Φ).2.1⟩
  have gv : ∀ H X : P, girth ax (L.amFrame ax) H X =
      2 * Real.pi * i * Real.sinh ((L.amFrame ax).len ax H X / i) := fun H X => by
    unfold girth
    rw [circ_value ax hup hn (L.amFrame ax) hi (fun {_ _} hPQ {_ _ _} n => by
      obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ n
      obtain ⟨Φ⟩ := aframe_exists axT
      exact ⟨axT, h9, Φ, T3 hPQ axT h9 Φ⟩) H X]
    refine ENNReal.toReal_ofReal ?_
    have := Real.sinh_nonneg_iff.2 (div_nonneg ((L.amFrame ax).len_nonneg ax H X) hi.le)
    positivity
  refine ⟨fun {O U} hOU {x} hx => ?_, fun {A B} hAB {p q} hp hq => ?_⟩
  · obtain ⟨σ, law, cov, inj, an, pol⟩ := sphere_map ax hup hn (L.amFrame ax) hi T3 hOU hx
    have pt := sphere_patch ax hup hn (L.amFrame ax) hi T3 law
    refine ⟨σ, cov, inj, an, pol, law, ⟨_, pt⟩, fun {S} hs => ?_⟩
    have v : ∀ {u u' v v'}, 0 ≤ u → u < u' → u' ≤ Real.pi → 0 ≤ v → v < v' → v' ≤ 2 * Real.pi →
        S u u' v v' = i ^ 2 * Real.sinh (x / i) ^ 2 * (Real.cos u - Real.cos u') * (v' - v) :=
      fun h1 h2 h3 h4 h5 h6 => patch_unique ax hs pt h1 h2 h3 h4 h5 h6
    refine ⟨v, fun {X} h => ?_, fun {P0 Q0} hPQ axT Φ {A V N} n {B} b {u} u0 u1 => ?_⟩
    · rw [v le_rfl pi0 le_rfl le_rfl two0 le_rfl, gv, h, Real.cos_zero, Real.cos_pi]
      field_simp; ring
    · obtain ⟨-, h9⟩ := plane_abs ax hup hPQ n
      obtain ⟨t, hT⟩ := T3 hPQ axT h9 Φ
      rw [v le_rfl u0 u1 le_rfl two0 le_rfl,
        band_unique axT (fun h0 h1 => pol_exists axT h9 Φ hi t n hx.le h0 h1) b
          (sphere_band axT h9 Φ hi t hT (fun X Y => gv X.1 Y.1) (N := N) (ncne axT n).1 hx.le) u0 u1]
      ring
  · obtain ⟨σ, law, cov, inj⟩ := tube_map ax hup hn (L.amFrame ax) hi T3 hAB hq
    have pt := tube_patch (p := p) ax hup hn (L.amFrame ax) hi T3 (div_pos hq hi).le law
    refine ⟨σ, cov, inj, law, ⟨_, pt⟩, fun {S} hs => ?_⟩
    have v : ∀ {u u' v v'}, 0 ≤ u → u < u' → u' ≤ p → 0 ≤ v → v < v' → v' ≤ 2 * Real.pi →
        S u u' v v' = i * Real.sinh (q / i) * Real.cosh (q / i) * (u' - u) * (v' - v) :=
      fun h1 h2 h3 h4 h5 h6 => patch_unique ax hs pt h1 h2 h3 h4 h5 h6
    refine ⟨v, ?_, fun {P0 Q0} hPQ {A V N} n {B} b => ?_⟩
    · rw [v le_rfl hp le_rfl le_rfl two0 le_rfl]
      have e := Real.sinh_two_mul (q / i)
      rw [show 2 * (q / i) = 2 * q / i by ring, Real.sinh_eq (2 * q / i)] at e
      linear_combination (-(Real.pi * i * p)) * e
    · obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ n
      obtain ⟨Φ⟩ := aframe_exists axT
      obtain ⟨t, -⟩ := T3 hPQ axT h9 Φ
      rw [v le_rfl hp le_rfl le_rfl two0 le_rfl,
        band_unique axT (fun h0 _ => tube_exists axT Φ hi t n hq.le h0) b
          (tube_band axT h9 Φ hi t (fun X Y => gv X.1 Y.1) (N := N) (ncne axT n).1 hq.le) hp le_rfl]
      ring

end LFrame

end Tarski
end Bolyai.Absolute
