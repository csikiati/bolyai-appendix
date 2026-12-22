import Bolyai.Rings

/-!
# The unit i, as nearly as we please, with ruler and compass (§38 and §33, III)

"Et potest nbq ita computari, ut ja ab i quovis dato minus discrepet, cum nonnisi sin nbq = 1/e esse
debeat."  Here nbq is found by halving angles.

* `sin_encloses`: the angle with the sine 1/e lies between ⅛R and ¼R;
* `rc_bisect`: the bisector of an angle cuts the segment between its sides in a constructed point;
* `rc_enclose`: after n halvings the angle is enclosed up to ⅛R : 2ⁿ;
* `enclose`: the error of the length is at most i times the relative error of the angle;
* `quarter_number`: for nbq = ¼R the length is i up to 4 percent;
* `LFrame.bolyai_38_unit`: the construction.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### The numbers -/

section Numbers

/-- e² lies between 1 : sin² ¼R and 1 : sin² ⅛R: sin ⅛R < 1/e < sin ¼R. -/
theorem sin_encloses : Real.sin (Real.pi / 2 * (1 / 8)) < Real.exp (-1) ∧
    Real.exp (-1) < Real.sin (Real.pi / 2 * (1 / 4)) := by
  have e1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have a0 := Real.exp_pos (-1)
  constructor
  · have h := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    have s := sin_le_self (show 0 ≤ Real.pi / 2 * (1 / 8) by positivity)
    have k := Real.pi_le_four
    have := mul_le_mul_of_nonneg_right h a0.le
    linarith
  · have h := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    rw [show Real.pi / 2 * (1 / 4) = Real.pi / 8 by ring, Real.sin_pi_div_eight]
    have r2 : √(2:ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have r1 : √(2:ℝ) < 1.415 := by
      by_contra k; push Not at k
      have := pow_le_pow_left₀ (by norm_num) k 2
      rw [r2] at this; norm_num at this
    have k : 0.76 < √(2 - √2) := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
    have := mul_le_mul_of_nonneg_right h a0.le
    linarith

/-- **¼R gives i up to 4 percent**: if e^y sin ¼R = 1, then 0.96 < y < 0.961. -/
theorem quarter_number {y : ℝ} (h : Real.exp y * Real.sin (Real.pi / 2 * (1 / 4)) = 1) :
    0.96 < y ∧ y < 0.961 := by
  rw [show Real.pi / 2 * (1 / 4) = Real.pi / 8 by ring, Real.sin_pi_div_eight] at h
  have r2 : √(2:ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have r1 : √(2:ℝ) < 1.41422 := by
    by_contra k; push Not at k
    have := pow_le_pow_left₀ (by norm_num) k 2
    rw [r2] at this; norm_num at this
  have r3 : 1.41421 < √(2:ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s1 : 0.76536 < √(2 - √2) := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have s2 : √(2 - √2) < 0.76538 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
  have y0 := Real.exp_pos y
  have up : Real.exp y < 2.61316 := by
    by_contra k; push Not at k
    have := mul_le_mul k s1.le (by norm_num) y0.le
    norm_num at this; linarith
  have lo : 2.613 < Real.exp y := by
    by_contra k; push Not at k
    have := mul_le_mul k s2.le (by linarith) (by norm_num)
    norm_num at this; linarith
  constructor
  · by_contra k; push Not at k
    have a := Real.exp_le_exp.2 k
    have b := Real.exp_bound' (x := 0.96) (by norm_num) (by norm_num) (n := 9) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b
    norm_num at b
    rw [show (0.96:ℝ) = 24 / 25 by norm_num] at a
    linarith
  · by_contra k; push Not at k
    have a := Real.exp_le_exp.2 k
    have b := Real.sum_le_exp_of_nonneg (x := 0.961) (by norm_num) 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b
    norm_num at b
    rw [show (0.961:ℝ) = 961 / 1000 by norm_num] at a
    linarith

/-- **From the angles to the lengths**: angles a ≤ b enclosing the angle with the sine 1/e give numbers
y ≤ 1 ≤ x, and x − y is at most (b − a) : a. -/
theorem enclose {a b x y : ℝ} (a0 : 0 < a) (ab : a ≤ b) (hb : b < Real.pi / 2)
    (h1 : Real.sin a ≤ Real.exp (-1)) (h2 : Real.exp (-1) ≤ Real.sin b)
    (hx : Real.exp x * Real.sin a = 1) (hy : Real.exp y * Real.sin b = 1) :
    y ≤ 1 ∧ 1 ≤ x ∧ x - y ≤ (b - a) / a := by
  have sa := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have sb := Real.sin_pos_of_pos_of_lt_pi (show 0 < b by linarith) (by linarith)
  have e1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  refine ⟨?_, ?_, ?_⟩
  · refine Real.exp_le_exp.1 ?_
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
    exact le_of_mul_le_mul_right (by linarith) sb
  · refine Real.exp_le_exp.1 ?_
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
    exact le_of_mul_le_mul_right (by linarith) sa
  · obtain ⟨d, hd⟩ : ∃ d, d = b - a := ⟨_, rfl⟩
    have d0 : 0 ≤ d := by linarith
    have ca := (Real.cos_pos_of_mem_Ioo (x := a) ⟨by linarith, by linarith⟩).le
    have s1 : Real.sin b ≤ Real.sin a + Real.cos a * d := by
      rw [show b = a + d by rw [hd]; ring, Real.sin_add]
      have := mul_le_mul_of_nonneg_left (Real.cos_le_one d) sa.le
      have := mul_le_mul_of_nonneg_left (sin_le_self d0) ca
      linarith
    have s2 := mul_cos_le_sin a0.le (by linarith [Real.pi_le_four])
    have s3 : Real.sin b ≤ Real.sin a * (1 + d / a) := by
      have h := mul_le_mul_of_nonneg_right s2 (div_nonneg d0 a0.le)
      have e : a * Real.cos a * (d / a) = Real.cos a * d := by field_simp
      rw [e] at h; linarith
    have ex : Real.exp (x - y) = Real.sin b / Real.sin a := by
      rw [Real.exp_sub, eq_div_of_mul_eq sa.ne' hx, eq_div_of_mul_eq sb.ne' hy]; field_simp
    have k := Real.add_one_le_exp (x - y)
    rw [ex] at k
    have : Real.sin b / Real.sin a ≤ 1 + d / a := by rw [div_le_iff₀ sa]; linarith
    rw [← hd]; linarith

end Numbers

/-! ### Halving angles with ruler and compass -/

section Halving38

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) {S : Set P}
include ax h9

/-- **The bisector of zow meets the segment zw in a constructed point.** -/
theorem rc_bisect (hS : G.SPar) {O Z W : P} (o : RC G S O) (z : RC G S Z) (w : RC G S W)
    (n : ¬ G.Col Z O W) : ∃ M, RC G S M ∧ G.Bet Z M W ∧ M ≠ Z ∧ M ≠ W ∧
      ang ax Φ Z O M = ang ax Φ Z O W / 2 ∧ ang ax Φ M O W = ang ax Φ Z O W / 2 := by
  obtain ⟨hZO, hZW, hOW⟩ := ncne ax n
  obtain ⟨W', w', oW, eW⟩ := rc_ray ax o w o z hOW hZO.symm
  have cW := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oW
  have n' : ¬ G.Col Z O W' := fun k => n (by
    have k' := c3 ax oW.1.symm (by cp ax k : G.Col O W' Z) (cll ax _ _) cW
    cp ax k')
  obtain ⟨M, m, nM, pM, a⟩ := rc_half ax h9 Φ hS z w' n' (by cg ax eW)
  -- the midpoint lies on the segment zw′
  obtain ⟨M0, mM0⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 Z W'
  have hZW' := (ncne ax n').2.1
  have hM0Z : M0 ≠ Z := fun e => hZW' (by rw [e] at mM0; exact ax.h3 _ _ _ (by have := mM0.2; cg ax this))
  have m0 := rc_mid ax h9 z w' mM0
  have nM0 : ¬ G.Col O Z M0 := fun k => n' (by
    have k' := c3 ax hM0Z.symm (cll ax _ _) (by cp ax k : G.Col Z M0 O) (by have := mM0.1; cb ax this)
    exact k')
  obtain ⟨M1, b1, o1⟩ := cross_segment ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (A := Z) (B := O) (Z := W) (x := W') (y := M0) n mM0.1 oW
  have c1 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o1
  have h1 : M1 ≠ Z := fun e => nM0 (by rw [e] at c1; exact c1)
  have e1 : ang ax Φ Z O M1 = ang ax Φ Z O W / 2 := by
    obtain ⟨-, a1, -⟩ := iso_of_right ax h9 Φ (defect_isArea ax h9 Φ hS) (A := O) (B := Z) (C := M0)
      (fun k => nM0 (c3 ax hM0Z (by cp ax k) (crr ax _ _) (cll ax _ _))) mM0 (by cg ax eW)
    have a2 := ang_out ax Φ (X := Z) (Y := O) (Z := W) (X' := Z) (Z' := W') (fun k => n (by cp ax k))
      (orefl ax hZO) oW
    have a3 := ang_out ax Φ (X := Z) (Y := O) (Z := M0) (X' := Z) (Z' := M1) nM0 (orefl ax hZO) o1
    linarith
  have s0 := Φ.ameas_pos ax h9 (A := Z) (B := O) (C := W) (fun k => n (by cp ax k))
  have h2 : M1 ≠ W := fun e => by
    rw [e] at e1; simp only [ang] at e1; linarith
  have sp := ang_split ax h9 Φ (A := O) (B := Z) (C := W) (fun k => n (by cp ax k)) b1 h1 h2
  exact ⟨M1, .ll z w o m0 hZW (fun e => nM0 (by rw [← e]; exact cll ax _ _)) (fun ⟨k, _⟩ => n (by cp ax k))
    (by cb ax b1) (by cp ax c1), b1, h1, h2, e1, by linarith⟩

/-- **Any angle between ⅛R and ¼R is enclosed by halving**: after n more halvings between two constructed
angles that differ by ⅛R : 2ⁿ. -/
theorem rc_enclose (hS : G.SPar) {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) {θ : ℝ}
    (h1 : 1 / 8 ≤ θ) (h2 : θ ≤ 1 / 4) (n : ℕ) : ∃ Z W, RC G S Z ∧ RC G S W ∧ G.Bet E Z W ∧ Z ≠ E ∧ Z ≠ W ∧
      ¬ G.Col O E W ∧ 1 / 8 ≤ ang ax Φ E O Z ∧ ang ax Φ E O Z ≤ θ ∧ θ ≤ ang ax Φ E O W ∧
      ang ax Φ E O W ≤ 1 / 4 ∧ ang ax Φ E O W - ang ax Φ E O Z = 1 / 8 / 2 ^ n := by
  induction n with
  | zero =>
    obtain ⟨-, -, W, -, -, w, -, -, -, nW, -, a⟩ := rc_angles ax h9 Φ hS o e hOE
    obtain ⟨M, m, b, hM, hM', a1, -⟩ := rc_bisect ax h9 Φ hS o e w (fun k => nW (by cp ax k))
    exact ⟨M, W, m, w, b, hM, hM', fun k => nW (by cp ax k), by linarith, by linarith, by linarith, a.le, by
      rw [a1, a]; norm_num⟩
  | succ n ih =>
    obtain ⟨Z, W, z, w, b, hZE, hZW, nW, a1, a2, a3, a4, a5⟩ := ih
    have nZ : ¬ G.Col Z O W := fun k => nW (by
      have k' := c3 ax hZW (by cp ax k : G.Col Z W O) (by cb ax b : G.Col Z W E) (crr ax _ _)
      exact k')
    obtain ⟨M, m, bM, hMZ, hMW, m1, m2⟩ := rc_bisect ax h9 Φ hS o z w nZ
    have bE : G.Bet E M W := bs ax (bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (bs ax bM) (bs ax b))
    have bZ : G.Bet E Z M := bet_inner_trans ax.h3 ax.h4 ax.h6 ax.h7 b bM
    have hME : M ≠ E := fun k => hZE (by rw [k] at bZ; exact (ax.h6 _ _ bZ).symm)
    have s1 := ang_split ax h9 Φ (A := O) (B := E) (C := W) nW b hZE hZW
    have s2 := ang_split ax h9 Φ (A := O) (B := E) (C := W) nW bE hME hMW
    have h : (1:ℝ) / 8 / 2 ^ (n + 1) = 1 / 8 / 2 ^ n / 2 := by rw [pow_succ]; field_simp
    by_cases k : ang ax Φ E O M ≤ θ
    · exact ⟨M, W, m, w, bE, hME, hMW, nW, by linarith, k, a3, a4, by rw [h]; linarith⟩
    · push Not at k
      have nM : ¬ G.Col O E M := fun k => nW (c3 ax hME.symm (by cp ax k) (cll ax _ _) (by cb ax bE))
      exact ⟨Z, M, z, m, bZ, hZE, hMZ.symm, nM, a1, a2, k.le, by linarith, by rw [h]; linarith⟩

end Halving38

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Bolyai, Appendix §38, the unit i, as nearly as we please**: "Et potest nbq ita computari, ut ja ab i
quovis dato minus discrepet, cum nonnisi sin nbq = 1/e esse debeat."  This keeps the promise of §33:
"Si existentia hujus i constiterit; quomodo ad usum saltem quam exactissime construi possit, ostendetur."

In S let i be the length for which I = e, and d ≠ e any two points of a plane.  With ruler and compass,
from d and e alone:
1. nbq = ¼R, two halvings of a right angle, gives a length between 0.96 i and 0.961 i;
2. after n more halvings we have two lengths jh ≤ i ≤ j′h′ whose difference is at most i : 2ⁿ;
3. so a length can be constructed that differs from i by less than any given segment uv. -/
theorem bolyai_38_unit (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp 1 ↔ (L.amFrame ax).len ax Lg.A C = i) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) {d e z : {X : P // G.Cong X P0 X Q0}}
      (_ : ¬ (G.planeG P0 Q0).Col d e z),
      (∃ j h, RC (G.planeG P0 Q0) {d, e} j ∧ RC (G.planeG P0 Q0) {d, e} h ∧
        0.96 * i < (L.amFrame ax).len ax j.1 h.1 ∧ (L.amFrame ax).len ax j.1 h.1 < 0.961 * i) ∧
      (∀ n : ℕ, ∃ j h j' h', RC (G.planeG P0 Q0) {d, e} j ∧ RC (G.planeG P0 Q0) {d, e} h ∧
        RC (G.planeG P0 Q0) {d, e} j' ∧ RC (G.planeG P0 Q0) {d, e} h' ∧
        (L.amFrame ax).len ax j.1 h.1 ≤ i ∧ i ≤ (L.amFrame ax).len ax j'.1 h'.1 ∧
        (L.amFrame ax).len ax j'.1 h'.1 - (L.amFrame ax).len ax j.1 h.1 ≤ i / 2 ^ n) ∧
      ∀ {U V : P}, U ≠ V → ∃ j h, RC (G.planeG P0 Q0) {d, e} j ∧ RC (G.planeG P0 Q0) {d, e} h ∧
        |(L.amFrame ax).len ax j.1 h.1 - i| < (L.amFrame ax).len ax U V := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, fun Lg C bC hCA hCM => ?_, fun {P0 Q0} hPQ {d e z} nz => ?_⟩
  · rw [hX Lg bC hCA hCM]
    constructor
    · intro h; exact (div_eq_one_iff_eq hi.ne').1 (Real.exp_injective h)
    · intro h; rw [h, div_self hi.ne']
  obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ nz
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
  have pi0 := Real.pi_pos
  have hde := (ncne axT nz).1
  have rd : RC (G.planeG P0 Q0) {d, e} d := .given (by simp)
  have re : RC (G.planeG P0 Q0) {d, e} e := .given (by simp)
  -- §38 for a constructed angle
  have make : ∀ {W}, RC (G.planeG P0 Q0) {d, e} W → ¬ (G.planeG P0 Q0).Col d e W → ang axT Φ e d W < 1 →
      ∃ j h, RC (G.planeG P0 Q0) {d, e} j ∧ RC (G.planeG P0 Q0) {d, e} h ∧
        Real.exp ((L.amFrame ax).len ax j.1 h.1 / i) * Real.sin (Real.pi / 2 * ang axT Φ e d W) = 1 :=
    fun {W} w n lt => by
      have c1 := ang_comm axT Φ (X := e) (Y := d) (Z := W) n
      have ac := acute_of_ang axT Φ h9 (A := W) (B := d) (C := e) (fun k => n (by cp axT k))
        (by rw [← c1]; exact lt)
      obtain ⟨h, -, j, -, rh, -, rj, -, -, -, -, -, -, -, -, -, x⟩ := core38 axT h9 Φ t hT
        (fun h h' k => plane_corr ax hup hn hPQ h h' k) n ac
      have go : ∀ {v}, RC (G.planeG P0 Q0) {d, W, e} v → RC (G.planeG P0 Q0) {d, e} v := fun r =>
        rc_trans (fun Z hZ => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
          rcases hZ with k | k | k
          · rw [k]; exact rd
          · rw [k]; exact w
          · rw [k]; exact re) r
      exact ⟨j, h, go rj, go rh, by rw [c1]; exact x⟩
  have two : ∀ n : ℕ, ∃ j h j' h', RC (G.planeG P0 Q0) {d, e} j ∧ RC (G.planeG P0 Q0) {d, e} h ∧
      RC (G.planeG P0 Q0) {d, e} j' ∧ RC (G.planeG P0 Q0) {d, e} h' ∧
      (L.amFrame ax).len ax j.1 h.1 ≤ i ∧ i ≤ (L.amFrame ax).len ax j'.1 h'.1 ∧
      (L.amFrame ax).len ax j'.1 h'.1 - (L.amFrame ax).len ax j.1 h.1 ≤ i / 2 ^ n := fun n => by
    obtain ⟨s1, s2⟩ := sin_encloses
    -- the angle with the sine 1/e
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.arcsin (Real.exp (-1)) := ⟨_, rfl⟩
    have e0 := Real.exp_pos (-1)
    have e1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    have sτ : Real.sin τ = Real.exp (-1) := by rw [hτ]; exact Real.sin_arcsin (by linarith) e1.le
    have τ1 : Real.pi / 2 * (1 / 8) ≤ τ := by
      rw [hτ, ← Real.arcsin_sin (x := Real.pi / 2 * (1 / 8)) (by linarith) (by linarith)]
      exact Real.monotone_arcsin s1.le
    have τ2 : τ ≤ Real.pi / 2 * (1 / 4) := by
      rw [hτ, ← Real.arcsin_sin (x := Real.pi / 2 * (1 / 4)) (by linarith) (by linarith)]
      exact Real.monotone_arcsin s2.le
    have q0 := half_pos pi0
    obtain ⟨Z, W, rz, rw', b, hZE, -, nW, a1, a2, a3, a4, a5⟩ := rc_enclose axT h9 Φ hT rd re hde
      (θ := τ / (Real.pi / 2)) (by rw [le_div_iff₀ q0]; linarith) (by rw [div_le_iff₀ q0]; linarith) n
    have nZ : ¬ (G.planeG P0 Q0).Col d e Z := fun k => nW (c3 axT hZE.symm (by cp axT k) (cll axT _ _) (by cb axT b))
    have p2 : (0:ℝ) < 1 / 8 / 2 ^ n := by positivity
    rw [le_div_iff₀ q0] at a2
    rw [div_le_iff₀ q0] at a3
    obtain ⟨j', h', rj', rh', x'⟩ := make rz nZ (by linarith)
    obtain ⟨j, h, rj, rh, x⟩ := make rw' nW (by linarith)
    have a0 : 0 < Real.pi / 2 * ang axT Φ e d Z := mul_pos q0 (by linarith)
    have b1 : Real.pi / 2 * ang axT Φ e d W < Real.pi / 2 := by
      have := mul_lt_mul_of_pos_left (show ang axT Φ e d W < 1 by linarith) q0; linarith
    have mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ Real.pi / 2 → Real.sin x ≤ Real.sin y := fun h1 h2 h3 =>
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h3 h2
    obtain ⟨r1, r2, r3⟩ := enclose a0 (by linarith) b1
      (by rw [← sτ]; exact mono a0.le (by linarith) (by linarith))
      (by rw [← sτ]; exact mono (by linarith) (by linarith) b1.le) x' x
    refine ⟨j, h, j', h', rj, rh, rj', rh', by rwa [div_le_one hi] at r1, by rwa [one_le_div hi] at r2, ?_⟩
    have k : (Real.pi / 2 * ang axT Φ e d W - Real.pi / 2 * ang axT Φ e d Z) /
        (Real.pi / 2 * ang axT Φ e d Z) ≤ 1 / 2 ^ n := by
      rw [← mul_sub, a5, mul_div_mul_left _ _ q0.ne', div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 1 / 2 ^ n by positivity)
      rw [show (1:ℝ) / 8 / 2 ^ n = 1 / 2 ^ n * (1 / 8) by ring]; exact this
    have := mul_le_mul_of_nonneg_left (_root_.le_trans r3 k) hi.le
    rw [mul_sub, mul_div_cancel₀ _ hi.ne', mul_div_cancel₀ _ hi.ne'] at this
    rw [show i / 2 ^ n = i * (1 / 2 ^ n) by ring]; exact this
  refine ⟨?_, two, fun {U V} hUV => ?_⟩
  · obtain ⟨-, -, W, -, -, w, -, -, -, nW, -, a⟩ := rc_angles axT h9 Φ hT rd re hde
    obtain ⟨j, h, rj, rh, x⟩ := make w (fun k => nW (by cp axT k)) (by rw [a]; norm_num)
    rw [a] at x
    obtain ⟨y1, y2⟩ := quarter_number x
    exact ⟨j, h, rj, rh, (lt_div_iff₀ hi).1 y1, (div_lt_iff₀ hi).1 y2⟩
  · have p := (L.amFrame ax).len_pos ax hUV
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos p hi) (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨j, h, j', h', rj, rh, -, -, a1, a2, a3⟩ := two n
    refine ⟨j, h, rj, rh, ?_⟩
    rw [one_div_pow, lt_div_iff₀ hi] at hn
    rw [show i / 2 ^ n = 1 / 2 ^ n * i by ring] at a3
    rw [abs_lt]; constructor <;> linarith

end LFrame

end Tarski
end Bolyai.Absolute
