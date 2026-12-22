import Bolyai.Sine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# §31, II, by Bolyai's own limit

"Remoto ac a bd in infinitum, manet cd : ab, adeoque etiam sin u : sin v constans; u vero → R
(§1.), et si dm ||| bn sit, v → z" (§27), and "Ex §27. sequitur … cos α : sin β = 1 : sin u" (§31).

* `pair_of_t`, `pair_of_a`, `pair_mono`: the ray ba turns into the parallel bn as a goes away;
* `LFrame.cos_far`: then the cosine of the angle at a tends to 1;
* `LFrame.kappa_sin_limit`: the limit, from §25, §27 and §30 only;
* `LFrame.bolyai_31_II_limit`: the equation of §31, II.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### §31, II, by Bolyai's limit -/

section Pairs

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax

/-- A line meets a ray from a point off it once. -/
theorem meet_one {U V B X Y Z : P} (hUV : U ≠ V) (nB : ¬ G.Col U V B) (cX : G.Col U V X) (cY : G.Col U V Y)
    (oX : G.Out B X Z) (oY : G.Out B Y Z) : X = Y := by
  by_contra h
  have k := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oX (out_symm oY))
  exact nB (c3 ax h (c3 ax hUV cX cY (cll ax _ _)) (c3 ax hUV cX cY (crr ax _ _)) (by cp ax k))

/-- Let bn ∥ cm, and let h be on the ray bc.  A ray from b through a point t inside hn meets cm. -/
theorem pair_of_t {B N C M H T : P} (h : G.BolyaiPar B N C M) (oH : G.Out B H C) (bT : G.Bet H T N) (hT : T ≠ H) (hT' : T ≠ N) :
    ∃ A, G.Out C A M ∧ G.Out B T A := by
  have nC := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h).1
  have cH := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH
  have nH : ¬ G.Col B H N := fun k => nC (by
    have := c3 ax oH.1.symm (cll ax _ _) (by cp ax cH) k
    cp ax this)
  have hBT : T ≠ B := fun e => nH (by rw [e] at bT; cb ax bT)
  have i : G.InAngle T C B N := inangle_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nH (by cp ax k)) ⟨oH.1.symm.symm, (ncne ax nH).2.1.symm, hBT, T, bT, Or.inr (orefl ax hBT)⟩ oH
  have no : ¬ G.Out B T N := fun o => nH (by
    have c := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    have := c3 ax hT' (by cb ax bT : G.Col T N H) (by cp ax c) (crr ax _ _)
    cp ax this)
  obtain ⟨X, r1, r2⟩ := h.2.2.2 T i no
  have o1 : G.Out B X T := r1.resolve_left fun e => by
    rw [e] at r2
    rcases r2 with e | o
    · exact (ncne ax nC).1 e.symm
    · exact h.1 (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o; cp ax this)
  have hXC : X ≠ C := fun e => by
    rw [e] at o1
    have c1 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oH o1)
    exact nH (by
      have := c3 ax hT.symm (cll ax _ _) (by cp ax c1 : G.Col H T B) (by cb ax bT)
      cp ax this)
  exact ⟨X, r2.resolve_left hXC, out_symm o1⟩

include hup hn in
/-- The converse: ba meets hn, for every a on the ray cm. -/
theorem pair_of_a {B N C M H A : P} (h : G.BolyaiPar B N C M) (oH : G.Out B H C) (oA : G.Out C A M) :
    ∃ T, G.Bet H T N ∧ T ≠ H ∧ T ≠ N ∧ G.Out B T A := by
  have nC := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h).1
  have cH := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH
  have cA := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oA
  have nA : ¬ G.Col C B A := fun k => h.1 (by
    have := c3 ax oA.1.symm (cll ax _ _) (by cp ax cA) (by cp ax k)
    cp ax this)
  have i := inangle_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nC (by cp ax k)) (LFrame.par_inangle3 ax hup hn h oA) (out_symm oH)
  obtain ⟨-, -, -, T, bT, e | o⟩ := i
  · exact absurd (by
      rw [e] at bT
      have : G.Col B H N := by cb ax bT
      have := c3 ax oH.1.symm (cll ax _ _) (by cp ax cH) this
      cp ax this) nC
  · refine ⟨T, bT, fun e => ?_, fun e => ?_, o⟩
    · rw [e] at o
      have k := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
      exact nA (by
        have := c3 ax oH.1.symm (cll ax _ _) (by cp ax cH) (by cp ax k)
        cp ax this)
    · rw [e] at o
      exact h.2.2.1 ⟨A, Or.inr (out_symm o), Or.inr oA⟩

/-- If a goes on along cm, t goes on along hn. -/
theorem pair_mono {B N C H A A' T T' : P} (nC : ¬ G.Col B H N) (nA : ¬ G.Col C B A) (oH : G.Out B H C)
    (b : G.Bet C A' A) (bT : G.Bet H T N) (bT' : G.Bet H T' N)
    (hT : T ≠ H) (o : G.Out B T A) (o' : G.Out B T' A') : G.Bet H T' T := by
  have hHN := (ncne ax nC).2.2
  have hAB := (ncne ax nA).2.2.symm
  have i : G.InAngle A' C B A := ⟨(ncne ax nA).1, hAB, o'.2.1, A', b, Or.inr (orefl ax o'.2.1)⟩
  have i1 := inangle_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nA (by cp ax k)) i (out_symm oH)
  have cT : G.Col H N T := by cb ax bT
  have nHA : ¬ G.Col B H A := fun k => nA (by
    have cH := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH
    have := c3 ax oH.1.symm (cll ax _ _) (by cp ax cH) k
    cp ax this)
  have i2 := inangle_out_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nHA (by cp ax k)) i1 (out_symm o)
  obtain ⟨-, -, -, X, bX, e | oX⟩ := i2
  · rw [e] at bX
    exact absurd (by have := c3 ax hT.symm (cll ax _ _) (by cb ax bX : G.Col H T B) (by cp ax cT); cp ax this) nC
  · have cX : G.Col H N X := c3 ax hT.symm (cll ax _ _) (by cp ax cT) (by cb ax bX)
    have : X = T' := meet_one ax hHN (fun k => nC (by cp ax k)) cX (by cb ax bT') oX o'
    rwa [this] at bX

end Pairs

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **"u → R"**: the cosine of the angle at a tends to 1, as a goes far from a given leg cb. -/
theorem cos_far (hS : G.SPar) {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) : ∃ R : ℝ, 0 < R ∧ ∀ {A B C : P}, G.Per A C B → A ≠ C → B ≠ C →
    (L.amFrame ax).len ax C B = a → R < (L.amFrame ax).len ax A B → ∀ {k}, L.CosOf ax hup hn B A C k → 1 - ε < k := by
  have hArc := fun L' : G.LFrame => L'.arcCont_S ax hup hn hS
  have hcb := fun L' : G.LFrame => L'.chordBound_S ax hup hn hS
  have hsb := fun U V : P => summitBound ax hup hn (L.amFrame ax) U V
  obtain ⟨i, j, i0, j0, -, hρ⟩ := L.rho_sinh ax hup hn hS hArc hcb hsb
  set Fr := L.amFrame ax with hFr
  -- a length d < 1 with sinh((1 − d)/i) > (1 − ε) sinh(1/i)
  have s1 := sinh_pos_of_pos (div_pos one_pos i0)
  obtain ⟨d, d0, d1, hd⟩ : ∃ d : ℝ, 0 < d ∧ d < 1 ∧ (1 - ε) * Real.sinh (1 / i) < Real.sinh ((1 - d) / i) := by
    have c : ContinuousAt (fun d : ℝ => Real.sinh ((1 - d) / i)) 0 := by fun_prop
    have h := c.tendsto
    simp only [sub_zero] at h
    have ev := h.eventually (lt_mem_nhds (show (1 - ε) * Real.sinh (1 / i) < Real.sinh (1 / i) by nlinarith))
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
    refine ⟨min (δ / 2) (1 / 2), by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num), hδ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith [min_le_left (δ / 2) (1 / 2 : ℝ)]
  -- far enough for sin α < sinh(d/i)/sinh(1/i)
  obtain ⟨r, r0, hr⟩ := sinh_surj_pos (S := Real.sinh (a / i) * Real.sinh (1 / i) / Real.sinh (d / i)) (by positivity)
  refine ⟨max 1 (r * i), by positivity, fun {A B C} p hAC hBC eB hR {k} hk => ?_⟩
  have hAB : A ≠ B := fun e => by
    rw [e, Fr.len_self ax] at hR
    linarith [le_max_left 1 (r * i)]
  -- d on ab at the distance 1, e its foot on ac
  obtain ⟨D, oD, lD⟩ := ray_len ax Fr hAB one_pos
  have n : ¬ G.Col A C B := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p k).elim hAC hBC
  have cD := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oD
  have nD : ¬ G.Col A C D := fun k => n (c3 ax oD.1.symm (cll ax _ _) (by cp ax k) (by cp ax cD))
  have p' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
  have ac : G.Acute C A B := ⟨B, C, A, p', hBC, hAC, lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAC.symm hAB.symm) (per_acute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p' hBC hAC)⟩
  obtain ⟨E, oE, fE⟩ := foot_ray3 ax hup hn nD (acute_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (acute_swap ax ac hAC.symm hAB.symm) oD hAC.symm)
  have cE := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oE
  have pE : G.Per A E D := fE A (cll ax _ _)
  have hDE : D ≠ E := fun e => nD (by rw [e]; cp ax cE)
  -- sin
  have s := L.rho_sin ax hup hn hS hArc p hAC hBC pE oE.1.symm hDE
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAB.symm hAC.symm) (orefl ax hAB.symm) (orefl ax hAC.symm) oD oE)
  rw [hρ hDE.symm, hρ hAB, hρ hBC.symm, hρ oD.1.symm, lD, eB] at s
  have s' : Real.sinh (Fr.len ax E D / i) * Real.sinh (Fr.len ax A B / i) = Real.sinh (a / i) * Real.sinh (1 / i) := by
    have : 0 < j * j := mul_pos j0 j0
    exact mul_left_cancel₀ this.ne' (by linear_combination s)
  have big : Real.sinh r < Real.sinh (Fr.len ax A B / i) := by
    refine Real.sinh_lt_sinh.2 ((lt_div_iff₀ i0).2 (lt_of_le_of_lt (le_max_right _ _) hR))
  have small : Fr.len ax E D < d := by
    have p0 := sinh_pos_of_pos (div_pos (Fr.len_pos ax hDE.symm) i0)
    have q : Real.sinh (Fr.len ax E D / i) * Real.sinh r < Real.sinh (a / i) * Real.sinh (1 / i) := by
      rw [← s']; exact mul_lt_mul_of_pos_left big p0
    have e : Real.sinh (a / i) * Real.sinh (1 / i) = Real.sinh (d / i) * Real.sinh r := by rw [hr]; field_simp
    rw [e] at q
    have := Real.sinh_lt_sinh.1 (lt_of_mul_lt_mul_right q (sinh_pos_of_pos r0).le)
    exact (div_lt_div_iff_of_pos_right i0).1 this
  -- cos
  obtain ⟨G', pG, hG, os, w⟩ := hk
  have hk' : L.CosOf ax hup hn D A E k := by
    obtain ⟨A', M', P0', Q0', P1', V1', C', D', Y', Z', t, g, e⟩ := w
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY, hZ, -⟩ := id t
    exact ⟨G', per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG hAC.symm (by cp ax cE), hG,
      os_symm (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm (os_sameline ax hAC oE.1.symm (cll ax _ _) (by cp ax cE) os)) (cll ax _ _) (out_symm oD)),
      A', M', P0', Q0', P1', V1', C', D', Y', Z', t, conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g oD (orefl ax hG) (orefl ax hY) (orefl ax hZ), e⟩
  have c := L.cosOf_rho ax hup hn hS hArc hcb hsb pE oE.1.symm hDE hk'
  have κ1 := one_le_kappa ax hup hn Fr hDE.symm (hsb E D)
  rw [← hFr, hρ oD.1.symm, hρ oE.1.symm, lD] at c
  have tr := len_tri ax hup hn Fr A E D
  rw [lD] at tr
  have g : Real.sinh ((1 - d) / i) < Real.sinh (Fr.len ax A E / i) :=
    Real.sinh_lt_sinh.2 ((div_lt_div_iff_of_pos_right i0).2 (by linarith))
  have sE := sinh_pos_of_pos (div_pos (Fr.len_pos ax oE.1.symm) i0)
  have c' : k * Real.sinh (1 / i) = kappa ax Fr E D * Real.sinh (Fr.len ax A E / i) :=
    mul_left_cancel₀ j0.ne' (by linear_combination c)
  refine lt_of_mul_lt_mul_right (a := Real.sinh (1 / i)) ?_ s1.le
  rw [c']
  nlinarith

/-- A cosine is at most 1: a leg is not longer than the hypotenuse. -/
theorem cos_le (hS : G.SPar) {A B C : P} (p : G.Per A C B) (hAC : A ≠ C) (hBC : B ≠ C) {k : ℝ}
    (hk : L.CosOf ax hup hn B A C k) : k ≤ 1 := by
  have hArc := fun L' : G.LFrame => L'.arcCont_S ax hup hn hS
  have hcb := fun L' : G.LFrame => L'.chordBound_S ax hup hn hS
  have hsb := fun U V : P => summitBound ax hup hn (L.amFrame ax) U V
  obtain ⟨i, j, i0, j0, -, hρ⟩ := L.rho_sinh ax hup hn hS hArc hcb hsb
  have hAB : A ≠ B := fun e => hAC (by rw [← e] at p; exact per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)
  have c := L.cosOf_rho ax hup hn hS hArc hcb hsb p hAC hBC hk
  obtain ⟨G', pG, hG, os, -⟩ := hk
  obtain ⟨E, oE, pE, hBE, e⟩ := L.compl_foot ax hup hn hS hArc hcb hsb p hAC hBC pG hG os
  rw [e, hρ hAB, hρ hBE.symm] at c
  have l : (L.amFrame ax).len ax E B ≤ (L.amFrame ax).len ax A B := by
    obtain ⟨P0, Q0, hPQ, rA, rE, rB⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A E B
    have nT : ¬ (G.planeG P0 Q0).Col ⟨A, rA⟩ ⟨E, rE⟩ ⟨B, rB⟩ := fun k => by
      rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pE k with e | e
      · exact oE.1 e.symm
      · exact hBE e
    obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ nT
    have q := per_le axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨A, rA⟩) (b := ⟨E, rE⟩) (c := ⟨B, rB⟩) pE))
    rw [(L.amFrame ax).len_comm ax E B, (L.amFrame ax).len_comm ax A B]
    obtain ⟨X, b, e⟩ := q
    exact (L.amFrame ax).len_le_of_le ax ⟨X.1, b, e⟩
  have s := sinh_pos_of_pos (div_pos ((L.amFrame ax).len_pos ax hAB) i0)
  have m := Real.sinh_le_sinh.2 (div_le_div_of_nonneg_right l i0.le)
  refine le_of_mul_le_mul_right (a := j * Real.sinh ((L.amFrame ax).len ax A B / i)) ?_ (mul_pos j0 s)
  rw [c, one_mul]
  exact mul_le_mul_of_nonneg_left m j0.le

/-- **Bolyai, Appendix §31, II, by his limit** (with §27: "Remoto ac a bd in infinitum, manet cd : ab, adeoque etiam
sin u : sin v constans; u vero → R (§1.), et si dm ||| bn sit, v → z; unde fit cd : ab = 1 : sin z").
In S let bn ∥ cm, bc ⊥ cm, and let u be the angle cbn.  Then κ · sin u = 1, for the ratio κ of the path of b to that of c,
when bc is moved along cm (§27).
Proof: for a on cm the triangle acb has cos α : sin β = κ, whatever a is (§25, §27: `cosOf_rho`, `sinOf_rho`).  Let a go
to infinity: cos α → 1 (`cos_far`), and the ray ba turns into bn, so sin β → sin u.  Nothing of §31 is used. -/
theorem kappa_sin_limit (hS : G.SPar) {B N C M : P} (h : G.BolyaiPar B N C M) (p : G.Per B C M) {u : ℝ}
    (hu : L.SinOf ax hup hn N B C u) : kappa ax (L.amFrame ax) C B * u = 1 := by
  have hArc := fun L' : G.LFrame => L'.arcCont_S ax hup hn hS
  have hcb := fun L' : G.LFrame => L'.chordBound_S ax hup hn hS
  have hsb := fun U V : P => summitBound ax hup hn (L.amFrame ax) U V
  set Fr := L.amFrame ax with hFr
  have nC := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h).1
  have hCM := (ncne ax h.1).1
  have hBC := (ncne ax nC).1.symm
  have hNB := (ncne ax nC).2.2.symm
  have ac := par_acute ax hup hn hS p h
  obtain ⟨H, oH, fH⟩ := foot_ray3 ax hup hn (A := B) (M := C) (B := N) (fun k => nC (by cp ax k)) (acute_swap ax ac hBC.symm hNB)
  have cH := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH
  have nH : ¬ G.Col B H N := fun k => nC (by
    have := c3 ax oH.1.symm (cll ax _ _) (by cp ax cH) k
    cp ax this)
  have hHN := (ncne ax nH).2.2
  have pH : ∀ {T}, G.Bet H T N → G.Per B H T := fun {T} b =>
    per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (fH B (cll ax _ _))) hHN.symm (by cb ax b))
  set κ := kappa ax Fr C B with hκ
  have κ1 : 1 ≤ κ := one_le_kappa ax hup hn Fr hBC.symm (hsb C B)
  -- sin u from the triangle bhn
  have e0 : u * L.rho ax hup hn B N = L.rho ax hup hn H N := by
    obtain ⟨A', M', P0', Q0', P1', V1', C', D', Y', Z', t, g, e⟩ := hu
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY, hZ, -⟩ := id t
    exact L.sinOf_rho ax hup hn hS hArc (pH (betr ax _ _)) oH.1.symm hHN.symm ⟨A', M', P0', Q0', P1', V1', C', D', Y', Z', t,
      conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g (orefl ax hNB) oH (orefl ax hY) (orefl ax hZ), e⟩
  have rN := L.rho_pos ax hup hn hArc hNB.symm
  -- cos α : sin β = κ, read in the triangle bht
  have main : ∀ {A T}, G.Out C A M → G.Bet H T N → T ≠ H → G.Out B T A → G.Per A C B ∧ A ≠ C ∧
      ∃ k, L.CosOf ax hup hn B A C k ∧ k * L.rho ax hup hn B T = κ * L.rho ax hup hn H T := by
    intro A T oA bT hT oT
    have cA := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oA
    have pA : G.Per A C B := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hCM.symm (by cp ax cA)
    obtain ⟨k, hk⟩ := L.cosOf_exists ax hup hn hS hArc hcb hsb pA oA.1 hBC
    have c := L.cosOf_rho ax hup hn hS hArc hcb hsb pA oA.1 hBC hk
    have hAB : A ≠ B := oT.2.1
    have s := L.rho_sin ax hup hn hS hArc (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA) hBC oA.1 (pH bT) oH.1.symm hT
      (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAB hBC.symm) (orefl ax hAB) (orefl ax hBC.symm) oT oH)
    have a1 : L.rho ax hup hn A B = L.rho ax hup hn B A := L.rho_congr ax hup hn hArc (ax.h1 _ _)
    have a2 : L.rho ax hup hn A C = L.rho ax hup hn C A := L.rho_congr ax hup hn hArc (ax.h1 _ _)
    rw [a1, a2] at c
    refine ⟨pA, oA.1, k, hk, mul_right_cancel₀ (L.rho_pos ax hup hn hArc hAB.symm).ne' ?_⟩
    linear_combination L.rho ax hup hn B T * c - κ * s
  -- points t near n
  have near : ∀ {δ : ℝ}, 0 < δ → ∃ T, G.Bet H T N ∧ T ≠ H ∧ T ≠ N ∧ Fr.len ax T N < δ := fun {δ} hδ => by
    have l0 := Fr.len_pos ax hHN
    obtain ⟨T, oT, lT⟩ := ray_len ax Fr hHN.symm (show 0 < min (δ / 2) (Fr.len ax H N / 2) by positivity)
    have a1 := min_le_left (δ / 2) (Fr.len ax H N / 2)
    have a2 := min_le_right (δ / 2) (Fr.len ax H N / 2)
    have b : G.Bet N T H := by
      rcases oT.2.2 with b | b
      · exact b
      · have := Fr.len_add ax b
        rw [Fr.len_comm ax N H, lT] at this
        linarith [Fr.len_nonneg ax H T]
    refine ⟨T, bs ax b, fun e => ?_, oT.1, by rw [Fr.len_comm ax T N, lT]; linarith⟩
    rw [e, Fr.len_comm ax N H] at lT
    linarith
  have key : ∀ {ε : ℝ}, 0 < ε → |κ * L.rho ax hup hn H N - L.rho ax hup hn B N| ≤ ε := by
    intro ε hε
    set b := L.rho ax hup hn B N with hb
    set g := L.rho ax hup hn H N with hg
    obtain ⟨η, η0, η1, η2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η * (1 + b + κ) ≤ ε :=
      ⟨min 1 (ε / (1 + b + κ)), by positivity, min_le_left _ _, by
        have := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (1 + b + κ))) (show 0 ≤ 1 + b + κ by positivity)
        rwa [div_mul_cancel₀ _ (show (1 + b + κ) ≠ 0 by positivity)] at this⟩
    obtain ⟨δ1, d1, c1⟩ := L.rho_cont ax hup hn hArc Fr hNB.symm η0
    obtain ⟨δ2, d2, c2⟩ := L.rho_cont ax hup hn hArc Fr hHN η0
    -- the values at a point t near n
    have at_t : ∀ {T}, Fr.len ax T N < min δ1 δ2 → |L.rho ax hup hn B T - b| < η ∧ |L.rho ax hup hn H T - g| < η := fun {T} l => by
      have v : ∀ X, |Fr.len ax X T - Fr.len ax X N| ≤ Fr.len ax T N := fun X => by
        have t1 := len_tri ax hup hn Fr X T N
        have t2 := len_tri ax hup hn Fr X N T
        rw [Fr.len_comm ax N T] at t2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      exact ⟨c1 _ _ (lt_of_le_of_lt (v B) (lt_of_lt_of_le l (min_le_left _ _))),
        c2 _ _ (lt_of_le_of_lt (v H) (lt_of_lt_of_le l (min_le_right _ _)))⟩
    obtain ⟨T', bT', hT', hTN', l'⟩ := near (lt_min d1 d2)
    obtain ⟨A', oA', oT'⟩ := pair_of_t ax h oH bT' hT' hTN'
    have up : κ * g - b ≤ η * (1 + κ) := by
      obtain ⟨pA, hAC, k, hk, e⟩ := main oA' bT' hT' oT'
      have k1 := L.cos_le ax hup hn hS pA hAC hBC hk
      obtain ⟨q1, q2⟩ := at_t l'
      have p1 := abs_lt.1 q1
      have p2 := abs_lt.1 q2
      have r0 := L.rho_pos ax hup hn hArc oT'.1.symm
      nlinarith
    have lo : b - κ * g ≤ η * (1 + b + κ) := by
      obtain ⟨R, R0, far⟩ := L.cos_far ax hup hn hS η0 (Fr.len_pos ax hBC.symm)
      obtain ⟨A, oA, lA⟩ := ray_len ax Fr hCM (show 0 < R + Fr.len ax C B + Fr.len ax C A' by
        linarith [Fr.len_nonneg ax C B, Fr.len_nonneg ax C A'])
      have bA : G.Bet C A' A := by
        rcases (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oA' (out_symm oA)).2.2 with x | x
        · exact x
        · have := Fr.len_add ax x
          linarith [Fr.len_nonneg ax C B, Fr.len_nonneg ax A A']
      obtain ⟨T, bT, hT, -, oT⟩ := pair_of_a ax hup hn h oH oA
      have cA := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oA
      have nA : ¬ G.Col C B A := fun k => h.1 (by
        have := c3 ax oA.1.symm (cll ax _ _) (by cp ax cA) (by cp ax k)
        cp ax this)
      have m := pair_mono ax nH nA oH bA bT bT' hT oT oT'
      have m' := Fr.len_add ax (bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 m bT)
      obtain ⟨pA, hAC, k, hk, e⟩ := main oA bT hT oT
      have tr := len_tri ax hup hn Fr C B A
      rw [Fr.len_comm ax B A] at tr
      have k1 := far pA hAC hBC rfl (by linarith [Fr.len_pos ax oA'.1.symm]) hk
      obtain ⟨q1, q2⟩ := at_t (T := T) (by linarith [Fr.len_nonneg ax T' T])
      have p1 := abs_lt.1 q1
      have p2 := abs_lt.1 q2
      have r0 := L.rho_pos ax hup hn hArc oT.1.symm
      nlinarith [sq_nonneg η]
    have b0 : 0 < b := rN
    exact abs_le.2 ⟨by linarith, by nlinarith [mul_pos η0 b0]⟩
  have e1 : κ * L.rho ax hup hn H N = L.rho ax hup hn B N := by
    by_contra k
    have := key (half_pos (abs_pos.2 (sub_ne_zero.2 k)))
    linarith [abs_pos.2 (sub_ne_zero.2 k)]
  rw [← e0, ← mul_assoc] at e1
  exact mul_right_cancel₀ rN.ne' (by rw [e1, one_mul])

/-- **Bolyai, Appendix §31, II, by his own way**: "Ex §27. sequitur (si βm ||| γn sit) cos α : sin β = 1 : sin u; ex §29
autem fit 1 : sin u = ½(A + A⁻¹); itaque cos α : sin β = ½(A + A⁻¹)".  In S let abc have the right angle at c, let the ray
bn be parallel to ca, u the angle nbc, and a = bc/i.  Then
1. cos α : sin β = 1 : sin u, by the limit of §27 (`kappa_sin_limit`), without any equation of §31;
2. 1 : sin u = ½(e^a + e^{−a}), so cos α : sin β = ½(e^a + e^{−a}).  (Here the second step is read off from `bolyai_31`; it is
   the formula of §29 with sin² + cos² = 1.) -/
theorem bolyai_31_II_limit (hS : G.SPar) {A B C N : P} (p : G.Per A C B) (hAC : A ≠ C) (hBC : B ≠ C)
    (h : G.BolyaiPar B N C A) :
    (∃ u cα sβ, L.SinOf ax hup hn N B C u ∧ L.CosOf ax hup hn B A C cα ∧ L.SinOf ax hup hn A B C sβ) ∧
    (∀ {u cα sβ : ℝ}, L.SinOf ax hup hn N B C u → L.CosOf ax hup hn B A C cα → L.SinOf ax hup hn A B C sβ →
      0 < u ∧ cα * u = sβ) ∧
    ∃ i : ℝ, 0 < i ∧ (∀ (Lg : G.LFrame) {D : P} (bD : G.Bet Lg.A D Lg.M) (_ : D ≠ Lg.A) (hDM : D ≠ Lg.M),
      Lg.bigX ax hup hn D bD hDM = Real.exp ((L.amFrame ax).len ax Lg.A D / i)) ∧
      ∀ {a u cα sβ : ℝ}, a = (L.amFrame ax).len ax B C / i → L.SinOf ax hup hn N B C u → L.CosOf ax hup hn B A C cα →
        L.SinOf ax hup hn A B C sβ → 1 / u = 1 / 2 * (Real.exp a + Real.exp (-a)) ∧
          cα = 1 / 2 * (Real.exp a + Real.exp (-a)) * sβ := by
  have hArc := fun L' : G.LFrame => L'.arcCont_S ax hup hn hS
  have hcb := fun L' : G.LFrame => L'.chordBound_S ax hup hn hS
  have hsb := fun U V : P => summitBound ax hup hn (L.amFrame ax) U V
  have p' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
  have hAB : A ≠ B := fun e => hAC (by rw [← e] at p; exact per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)
  -- the limit
  have lim : ∀ {u cα sβ : ℝ}, L.SinOf ax hup hn N B C u → L.CosOf ax hup hn B A C cα → L.SinOf ax hup hn A B C sβ →
      0 < u ∧ cα * u = sβ := by
    intro u cα sβ h1 h2 h3
    have k := L.kappa_sin_limit ax hup hn hS h p' h1
    have κ1 := one_le_kappa ax hup hn (L.amFrame ax) hBC.symm (hsb C B)
    have c := L.cosOf_rho ax hup hn hS hArc hcb hsb p hAC hBC h2
    have s := L.sinOf_rho ax hup hn hS hArc p' hBC hAC h3
    have a1 : L.rho ax hup hn A B = L.rho ax hup hn B A := L.rho_congr ax hup hn hArc (ax.h1 _ _)
    have a2 : L.rho ax hup hn A C = L.rho ax hup hn C A := L.rho_congr ax hup hn hArc (ax.h1 _ _)
    rw [a1, a2] at c
    refine ⟨?_, mul_right_cancel₀ (L.rho_pos ax hup hn hArc hAB.symm).ne' ?_⟩
    · by_contra q
      push Not at q
      nlinarith
    · linear_combination u * c - s + L.rho ax hup hn C A * k
  -- the figures have sines and cosines
  have ex : ∃ u, L.SinOf ax hup hn N B C u := by
    have nC := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h).1
    have ac := par_acute ax hup hn hS p' h
    have hNB := (ncne ax nC).2.2.symm
    obtain ⟨H, oH, fH⟩ := foot_ray3 ax hup hn (A := B) (M := C) (B := N) (fun k => nC (by cp ax k)) (acute_swap ax ac hBC.symm hNB)
    have cH := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH
    obtain ⟨u, A', M', P0', Q0', P1', V1', C', D', Y', Z', t, g, e⟩ := L.sinOf_exists ax hup hn hS hArc (fH B (cll ax _ _)) oH.1.symm
      (fun e : N = H => nC (by rw [e]; cp ax cH))
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY, hZ, -⟩ := id t
    exact ⟨u, A', M', P0', Q0', P1', V1', C', D', Y', Z', t, conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g (orefl ax hNB) (out_symm oH) (orefl ax hY) (orefl ax hZ), e⟩
  obtain ⟨u0, hu0⟩ := ex
  obtain ⟨c0, hc0⟩ := L.cosOf_exists ax hup hn hS hArc hcb hsb p hAC hBC
  obtain ⟨s0, hs0⟩ := L.sinOf_exists ax hup hn hS hArc p' hBC hAC
  refine ⟨⟨u0, c0, s0, hu0, hc0, hs0⟩, lim, ?_⟩
  obtain ⟨i, hi, hX, h31⟩ := L.bolyai_31_S ax hup hn hS
  refine ⟨i, hi, hX, fun {a u cα sβ} ha h1 h2 h3 => ?_⟩
  obtain ⟨-, ⟨sα, -, -, cβ, k1, -, -, k4⟩, H⟩ := h31 p hAC hBC ha rfl rfl
  obtain ⟨⟨-, I2⟩, ⟨II, -⟩, -⟩ := H k1 h2 h3 k4
  obtain ⟨u1, l⟩ := lim h1 h2 h3
  have sb := sinh_pos_of_pos (div_pos ((L.amFrame ax).len_pos ax hAC) hi)
  have s1 : sβ ≠ 0 := fun e => by rw [e, zero_mul] at I2; exact sb.ne I2
  have e : 1 / 2 * (Real.exp a + Real.exp (-a)) = Real.cosh a := by rw [Real.cosh_eq]; ring
  rw [e]
  refine ⟨?_, II⟩
  rw [div_eq_iff u1.ne']
  refine mul_right_cancel₀ s1 ?_
  rw [II] at l
  linear_combination -l

end LFrame

end Tarski
end Bolyai.Absolute
