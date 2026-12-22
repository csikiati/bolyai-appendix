import Bolyai.EuclidF

/-!
# Areas bounded by curves (§32, III and V)

`LFrame.bolyai_32_areas`: in S, for every area that is flat in the small (§43),
* the figure over the segment p up to the curve at the distance q has the area
  s = ½pi(e^{q/i} − e^{−q/i}) (`equi_area`);
* the strip between an arc r of an L-line and the next L-line at the distance x has the area
  u = ri(1 − e^{−x/i}) (`strip_area`), and u → ri as x grows, Bolyai's mabn (`strip_limit`).

Bolyai integrates, and says that it can be done without.  Here it is done without: as for the circle
(§32.IV), the area is the one number between the inscribed and the circumscribed figures.

* `lamb_area`: the quadrilateral with three right angles; its area is i²β with
  sin β = sinh b · sinh h and tan β = tanh b · sinh q.
* `strip_quad`: the piece between two axes and two perpendiculars; its area is i²(g₁ − g₂), where
  g is the complement of the angle of parallelism (`par_compl`).  For a half chord tan g = arc : i,
  for a tangent sin g = arc : i (`tan_len`), so i · arc lies between the two.
* `corr_exp`: e^{jh/i} = cosh hb for the foot h of b on the axis of j ≏ b.
* `LFrame.arcLen_down`: arcs at the distance x are e^{−x/i} times as long (§24).
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Two angles that are small with the figure -/

/-- w ≤ tan w, without division. -/
theorem mul_cos_le_sin {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 2) : w * Real.cos w ≤ Real.sin w := by
  have small : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 → v * Real.cos v ≤ Real.sin v := by
    intro v h0 h1
    have a := self_sub_le_sin h0 h1
    have b := abs_le.1 (Real.cos_bound (by rw [abs_of_nonneg h0]; exact h1))
    rw [abs_of_nonneg h0] at b
    have c := mul_le_mul_of_nonneg_left (show Real.cos v ≤ 1 - v ^ 2 / 2 + v ^ 4 * (5 / 96) by
      linarith [b.2]) h0
    have d : v ^ 4 ≤ v ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
    have e := mul_le_mul_of_nonneg_left d h0
    have f : 0 ≤ v * v ^ 2 := by positivity
    have g : v ^ 3 = v * v ^ 2 := by ring
    linarith [a, c, e, f, g]
  have h := small (v := w / 2) (by linarith) (by linarith)
  have c0 : 0 ≤ Real.cos (w / 2) := by
    have h1 := one_sub_le_cos (w := w / 2) (by linarith) (by linarith)
    have h2 : (w / 2) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have e1 : Real.sin w = 2 * Real.sin (w / 2) * Real.cos (w / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have e2 : Real.cos w = 2 * Real.cos (w / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have e3 := Real.sin_sq_add_cos_sq (w / 2)
  have k := mul_le_mul_of_nonneg_right h c0
  have k2 : 0 ≤ w * Real.sin (w / 2) ^ 2 := by positivity
  have k3 : w * Real.sin (w / 2) ^ 2 = w - w * Real.cos (w / 2) ^ 2 := by rw [← mul_one_sub]; congr 1; linarith
  rw [e1, e2]
  linarith [k, k2, k3]

/-- tan β = y: then β ≤ y, and y − y³ ≤ β if y is small. -/
theorem tan_est {b y : ℝ} (b0 : 0 ≤ b) (b1 : b < Real.pi / 2) (y0 : 0 ≤ y)
    (e : Real.sin b = y * Real.cos b) : b ≤ y ∧ (y ≤ 1 → y - y ^ 3 ≤ b) := by
  have c0 : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], b1⟩
  have h1 : b ≤ y := by
    have h := mul_cos_le_sin b0 (by linarith [Real.pi_le_four])
    rw [e] at h
    exact le_of_mul_le_mul_right h c0
  refine ⟨h1, fun y1 => ?_⟩
  have h2 := one_sub_le_cos b0 (_root_.le_trans h1 y1)
  have h3 := sin_le_self b0
  have h4 : b ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ b0 h1 2
  have h5 := mul_le_mul_of_nonneg_left h2 y0
  have h6 := mul_le_mul_of_nonneg_left h4 y0
  have h7 : 0 ≤ y * y ^ 2 := by positivity
  have h8 : y ^ 3 = y * y ^ 2 := by ring
  linarith [h3, h5, h6, h7, h8, e]

/-- With n equal steps c/n the cubes disappear: C·n·(1/n)³ < ε for some n, however large n has to be. -/
theorem cube_small (C N0 : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ N0 ≤ n ∧ C / (n : ℝ) ^ 2 < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max N0 1) (|C| / ε))
  have h1 : (1:ℝ) < n := _root_.lt_of_le_of_lt (_root_.le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have h0 : N0 ≤ n := (_root_.le_trans (_root_.le_trans (le_max_left _ _) (le_max_left _ _)) hn.le)
  have h2 : |C| / ε < n := _root_.lt_of_le_of_lt (le_max_right _ _) hn
  refine ⟨n, by exact_mod_cast (by linarith : (0:ℝ) < n), h0, ?_⟩
  have p : (0:ℝ) < (n:ℝ) ^ 2 := by positivity
  rw [div_lt_iff₀ p]
  rw [div_lt_iff₀ hε] at h2
  have h3 : (n:ℝ) ≤ n ^ 2 := by
    rw [pow_two]; exact le_mul_of_one_le_left (by linarith) h1.le
  have h4 := mul_le_mul_of_nonneg_right h3 hε.le
  linarith [le_abs_self C]

/-- x ≤ sinh x. -/
theorem self_le_sinh {x : ℝ} (h : 0 ≤ x) : x ≤ Real.sinh x := by
  have a := Real.quadratic_le_exp_of_nonneg h
  have E := Real.exp_pos (-x)
  have pe : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  set u := 1 + x + x ^ 2 / 2 with hu
  have u0 : 0 < u := by positivity
  have b : u * Real.exp (-x) ≤ 1 := by rw [← pe]; exact mul_le_mul_of_nonneg_right a E.le
  have c : Real.exp (-x) ≤ u - 2 * x := by
    have d : 1 ≤ (u - 2 * x) * u := by
      have : (u - 2 * x) * u = 1 + x ^ 4 / 4 := by rw [hu]; ring
      rw [this]; linarith [show 0 ≤ x ^ 4 by positivity]
    refine le_of_mul_le_mul_right ?_ u0
    linarith [b, d]
  rw [Real.sinh_eq]; linarith [a, c]

/-- sinh and cosh near 0. -/
theorem hyp_small {x : ℝ} (h : 0 ≤ x) (h1 : x ≤ 1) :
    Real.sinh x ≤ x + x ^ 3 / 3 ∧ 1 + x ^ 2 / 3 ≤ Real.cosh x ∧ Real.cosh x ≤ 1 + x ^ 2 := by
  have a := abs_le.1 (Real.exp_bound (x := x) (by rw [abs_of_nonneg h]; exact h1) (n := 4) (by norm_num))
  have b := abs_le.1 (Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg h]; exact h1) (n := 4)
    (by norm_num))
  rw [abs_of_nonneg h] at a
  rw [abs_neg, abs_of_nonneg h] at b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat, Nat.cast_one,
    Nat.succ_eq_add_one, pow_zero, pow_one, zero_add, div_one, Nat.reduceAdd, Nat.reduceMul,
    mul_one] at a b
  have x4 : x ^ 4 ≤ x ^ 3 := pow_le_pow_of_le_one h h1 (by norm_num)
  have x5 : x ^ 4 ≤ x ^ 2 := pow_le_pow_of_le_one h h1 (by norm_num)
  have e2 : (-x) ^ 2 = x ^ 2 := by ring
  have e3 : (-x) ^ 3 = -x ^ 3 := by ring
  rw [e2, e3] at b
  rw [Real.sinh_eq, Real.cosh_eq]
  norm_num at a b
  refine ⟨by linarith [a.2, b.1], by linarith [a.1, b.1], by linarith [a.2, b.2]⟩

/-- sinh x ≤ x cosh x. -/
theorem sinh_le_mul_cosh {x : ℝ} (h : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  rcases le_total x 1 with h1 | h1
  · obtain ⟨a, b, -⟩ := hyp_small h h1
    have := mul_le_mul_of_nonneg_left b h
    linarith
  · have c : Real.sinh x ≤ Real.cosh x := by
      rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-x)]
    exact _root_.le_trans c (le_mul_of_one_le_left (Real.cosh_pos x).le h1)

/-- sinh is one to one on positive numbers, and takes every positive value. -/
theorem sinh_inj_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (e : Real.sinh x = Real.sinh y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact absurd e (sinh_lt hx h).ne
  · exact h
  · exact absurd e (sinh_lt hy h).ne'

theorem sinh_surj_pos {S : ℝ} (hS : 0 < S) : ∃ x, 0 < x ∧ Real.sinh x = S := by
  have h1 : 1 < Real.sqrt (1 + S ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [show 0 < S ^ 2 by positivity]
  obtain ⟨x, hx, e⟩ := cosh_surj h1
  refine ⟨x, hx, ?_⟩
  have c := Real.cosh_sq x
  rw [e, Real.sq_sqrt (by positivity)] at c
  exact (pow_left_inj₀ (LFrame.sinh_pos_of_pos hx).le hS.le two_ne_zero).1 (by linarith)

/-! ### §32.III: the area under the equidistant curve -/

/-- **A quadrilateral with three right angles**: ow the base, a over o, b over w, right angles at o, w
and b.  With wb the middle perpendicular it is half of a quadrilateral aoo'a' with oa ≡ o'a'. -/
structure Lamb (T : Tarski P) (A O W B : P) : Prop where
  pO : T.Per A O W
  pW : T.Per O W B
  pB : T.Per W B A
  os : T.OS O W A B

section Equi

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) {μ : P → P → P → ℝ}
  (hμ : ∀ A B C, μ A B C = i ^ 2 * (Real.pi / 2 * defect ax Φ A B C))
include ax h9

omit h9 in
theorem Lamb.ne {A O W B : P} (h : Lamb G A O W B) : ¬ G.Col A O W ∧ ¬ G.Col O W B ∧ B ≠ A := by
  obtain ⟨_, t1, t2⟩ := id h.os
  refine ⟨fun k => t1.1 (by cp ax k), t2.1, fun e => ?_⟩
  have p := h.pW
  rw [e] at p
  exact (ncne ax t1.1).1 (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h.pO (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p))

/-- A quadrilateral with right angles at o and w, cut by the diagonal aw. -/
theorem right_quad {A O W B : P} (pO : G.Per A O W) (pW : G.Per O W B) (os : G.OS O W A B) :
    ¬ G.Col A O B ∧ ¬ G.Col B W A ∧ ang ax Φ O A B = ang ax Φ O A W + ang ax Φ W A B ∧
      ang ax Φ O W A + ang ax Φ A W B = 1 ∧
      defect ax Φ A O W + defect ax Φ A W B = 2 - ang ax Φ O A B - ang ax Φ W B A := by
  obtain ⟨K, b1, b2, n1⟩ := sacc_cross ax h9 pO pW os
  obtain ⟨_, -, -, n2⟩ := sacc_cross ax h9 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pW) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pO)
    (os_symm (os_swap ax.h3 ax.h4 ax.h6 ax.h7 os))
  have nA : ¬ G.Col O W A := by obtain ⟨_, u, -⟩ := os; exact u.1
  have nB : ¬ G.Col O W B := by obtain ⟨_, -, u⟩ := os; exact u.1
  have hOW := (ncne ax nA).1
  have hAK : K ≠ A := fun e => n1 (by rw [e] at b2; cb ax b2)
  have hWK : K ≠ W := fun e => nB (by rw [e] at b2; exact Or.inl b2)
  have hOK : K ≠ O := fun e => nA (by rw [e] at b1; cb ax b1)
  have hBK : K ≠ B := fun e => n2 (by rw [e] at b1; cb ax b1)
  have s1 := ang_split ax h9 Φ n1 b2 hOK hBK
  have s2 := ang_split ax h9 Φ (A := W) (B := O) (C := B) (fun k => nB (by cp ax k)) b2 hOK hBK
  have hAO := (ncne ax n1).1
  have hAB := (ncne ax n1).2.1
  have hWB := (ncne ax nB).2.2
  have t1 := ang_out ax Φ (X := O) (Y := A) (Z := W) (fun k => nA (by cp ax k))
    (orefl ax hAO.symm) (obet ax b1 hAK)
  have t2 := ang_out ax Φ (X := W) (Y := A) (Z := B) (fun k => n2 (by cp ax k))
    (obet ax b1 hAK) (orefl ax hAB.symm)
  have t3 := ang_out ax Φ (X := O) (Y := W) (Z := A) (fun k => nA (by cp ax k))
    (orefl ax hOW) (obet ax (bs ax b1) hWK)
  have t4 := ang_out ax Φ (X := A) (Y := W) (Z := B) (fun k => n2 (by cp ax k))
    (obet ax (bs ax b1) hWK) (orefl ax hWB.symm)
  have r1 := ang_right ax h9 Φ pO hAO hOW.symm
  have r2 := ang_right ax h9 Φ pW hOW hWB.symm
  have c1 := ang_comm ax Φ (X := A) (Y := W) (Z := O) (fun k => nA (by cp ax k))
  have c2 := ang_comm ax Φ (X := A) (Y := B) (Z := W) (fun k => n2 (by cp ax k))
  refine ⟨n1, n2, by linarith [s1, t1, t2], by linarith [s2, t3, t4, r2], ?_⟩
  rw [defect_nc ax Φ (fun k => nA (by cp ax k)), defect_nc ax Φ (fun k => n2 (by cp ax k))]
  linarith [s1, s2, t1, t2, t3, t4, r1, r2, c1, c2]

omit ax h9 in
/-- The trigonometry of the figure, in numbers: b, q, h, a the sides ow, oa, wb, ba; d the diagonal;
S₁ … the sines and cosines of the parts of the angle at a. -/
theorem lamb_real {sb cb sq cq sh ch sa ca sd cd s1 k1 s2 k2 : ℝ} (hd : 0 < sd)
    (e1 : sb = s1 * sd) (e2 : k1 * sd = cb * sq) (e3 : sh = s2 * sd) (e4 : k2 * sd = ch * sa)
    (e5 : sa = cq * sb) (e6 : ca * sh = sq) (p1 : cd = cb * cq) (p2 : cd = ch * ca)
    (hb : cb ^ 2 = sb ^ 2 + 1) (hq2 : cq ^ 2 = sq ^ 2 + 1) (hd2 : cd ^ 2 = sd ^ 2 + 1) :
    k1 * k2 - s1 * s2 = sb * sh ∧ (sb * sh) * cb = sb * sq * (s1 * k2 + k1 * s2) := by
  have d2 : (0:ℝ) < sd ^ 2 := by positivity
  have g1 : (k1 * k2 - s1 * s2) * sd ^ 2 = sb * sh * sd ^ 2 := by
    have h1 : (k1 * k2 - s1 * s2) * sd ^ 2 = (k1 * sd) * (k2 * sd) - (s1 * sd) * (s2 * sd) := by ring
    rw [h1, e2, e4, ← e1, ← e3, ← e6, e5]
    have h2 : cb * (ca * sh) * (ch * (cq * sb)) - sb * sh = ((cb * cq) * (ch * ca) - 1) * (sb * sh) := by ring
    rw [h2, ← p1, ← p2, ← pow_two, hd2]; ring
  have g2 : (sq * (s1 * k2 + k1 * s2)) * sd ^ 2 = (sh * cb) * sd ^ 2 := by
    have h1 : (sq * (s1 * k2 + k1 * s2)) * sd ^ 2 =
        sq * ((s1 * sd) * (k2 * sd) + (k1 * sd) * (s2 * sd)) := by ring
    rw [h1, e2, e4, ← e1, ← e3, e5]
    have h2 : sq * (sb * (ch * (cq * sb)) + cb * sq * sh) = sb ^ 2 * cq * ch * sq + cb * sq ^ 2 * sh := by ring
    have h3 : sb ^ 2 * cq * ch * sq = sb ^ 2 * cq * cd * sh := by rw [← e6, p2]; ring
    have h4 : sd ^ 2 = cq ^ 2 * sb ^ 2 + sq ^ 2 := by
      have : cd ^ 2 = cb ^ 2 * cq ^ 2 := by rw [p1]; ring
      rw [hb] at this; linarith [this, hd2, hq2]
    rw [h2, h3, p1, h4]; ring
  refine ⟨mul_right_cancel₀ d2.ne' g1, ?_⟩
  have := mul_right_cancel₀ d2.ne' g2
  have h5 : sb * sq * (s1 * k2 + k1 * s2) = sb * (sq * (s1 * k2 + k1 * s2)) := by ring
  rw [h5, this]; ring

include t hμ in
/-- **The area of the figure**: i²β with sin β = sinh b · sinh h and tan β = tanh b · sinh q, for the
base b = ow, the heights q = oa and h = wb (all in units of i). -/
theorem lamb_area (hS : G.SPar) {A O W B : P} (h : Lamb G A O W B) :
    ∃ β, 0 < β ∧ β < Real.pi / 2 ∧ μ A O W + μ A W B = i ^ 2 * β ∧
      Real.sin β = Real.sinh (l O W / i) * Real.sinh (l W B / i) ∧
      Real.sin β * Real.cosh (l O W / i) = Real.sinh (l O W / i) * Real.sinh (l O A / i) * Real.cos β := by
  obtain ⟨n1, n2, hBA⟩ := h.ne ax
  obtain ⟨-, n3, sA, sW, D⟩ := right_quad ax h9 Φ h.pO h.pW h.os
  have nA : ¬ G.Col O W A := fun k => n1 (by cp ax k)
  have hWB := (ncne ax n2).2.2
  have r := ang_right ax h9 Φ h.pB hWB hBA.symm
  -- the triangles aow and wba
  have m1 : ¬ G.Col A O W := n1
  have m2 : ¬ G.Col W O A := fun k => n1 (by cp ax k)
  have m3 : ¬ G.Col A B W := fun k => n3 (by cp ax k)
  have m4 : ¬ G.Col W B A := fun k => n3 (by cp ax k)
  have pB' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h.pB
  have pO' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h.pO
  have u1 := trig_sin ax h9 Φ t hS m1 h.pO
  have u2 := trig_cos ax h9 Φ t hS m1 h.pO
  have u3 := trig_sin ax h9 Φ t hS m3 pB'
  have u4 := trig_cos ax h9 Φ t hS m3 pB'
  have u5 := trig_cos ax h9 Φ t hS m2 pO'
  have u6 := trig_sin ax h9 Φ t hS m4 h.pB
  have u7 := trig_cos ax h9 Φ t hS m4 h.pB
  have u8 := trig_sin ax h9 Φ t hS m2 pO'
  have v1 := t.pyth m1 h.pO
  have v2 := t.pyth m3 pB'
  have eW : l W O / i = l O W / i := t.cong (ax.h1 _ _)
  have eA : l A O / i = l O A / i := t.cong (ax.h1 _ _)
  have eD : l W A / i = l A W / i := t.cong (ax.h1 _ _)
  simp only [eW, eA, eD] at u1 u2 u3 u4 u5 u6 u7 u8 v1 v2
  have c1 := ang_comm ax Φ (X := W) (Y := A) (Z := O) (fun k => n1 (by cp ax k))
  have c2 := ang_comm ax Φ (X := A) (Y := W) (Z := O) (fun k => n1 (by cp ax k))
  have hOW := (ncne ax nA).1
  have hWA := (ncne ax nA).2.2
  -- the parts of the right angle at w
  have w1 : Real.pi / 2 * ang ax Φ A W B = Real.pi / 2 - Real.pi / 2 * ang ax Φ A W O := by
    rw [c2, show ang ax Φ A W B = 1 - ang ax Φ O W A by linarith [sW]]; ring
  rw [w1, Real.sin_pi_div_two_sub, u5] at u6
  rw [w1, Real.cos_pi_div_two_sub, ← u8] at u7
  have d0 := LFrame.sinh_pos_of_pos (t.pos hWA.symm)
  have b0 := LFrame.sinh_pos_of_pos (t.pos hOW)
  have h0 := LFrame.sinh_pos_of_pos (t.pos hWB)
  have R := lamb_real d0 u1 u2 u3 u4 u6 u7.symm v1 v2 (Real.cosh_sq _)
    (Real.cosh_sq _) (Real.cosh_sq _)
  set α := Real.pi / 2 * ang ax Φ O A B with hα
  have eα : α = Real.pi / 2 * ang ax Φ W A O + Real.pi / 2 * ang ax Φ W A B := by
    rw [hα, sA, c1]; ring
  have cα : Real.cos α = Real.sinh (l O W / i) * Real.sinh (l W B / i) := by
    rw [eα, Real.cos_add]; exact R.1
  have sα : Real.sinh (l O W / i) * Real.sinh (l W B / i) * Real.cosh (l O W / i) =
      Real.sinh (l O W / i) * Real.sinh (l O A / i) * Real.sin α := by
    rw [eα, Real.sin_add]; exact R.2
  have p0 := Real.pi_pos
  have a0 : 0 < ang ax Φ O A B := Φ.ameas_pos ax h9 (fun k => by
    exact absurd k (right_quad ax h9 Φ h.pO h.pW h.os).1)
  have a2 : ang ax Φ O A B < 2 := by
    have q1 := defect_isArea ax h9 Φ hS
    have q2 := q1.pos (fun k => n1 (by cp ax k) : ¬ G.Col A O W)
    have q3 := q1.pos (fun k => n3 (by cp ax k) : ¬ G.Col A W B)
    linarith [D, r, q2, q3]
  have α0 : 0 < α := mul_pos (half_pos p0) a0
  have α1 : α < Real.pi / 2 := by
    by_contra k
    have k2 : α ≤ Real.pi := by
      have := mul_lt_mul_of_pos_left a2 (half_pos p0); linarith [this]
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 k) (by linarith)
    rw [cα] at this
    linarith [mul_pos b0 h0, this]
  refine ⟨Real.pi / 2 - α, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hμ, hμ, ← mul_add, ← mul_add, D, r, hα]; ring
  · rw [Real.sin_pi_div_two_sub]; exact cα
  · rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, cα]; exact sα

omit ax h9 in
/-- **The area under the equidistant curve, inscribed**: over a base of total length p, figures bounded
above by perpendiculars to the middle ordinates through points at the height q (half chords). -/
def InEqui (T : Tarski P) (μ : P → P → P → ℝ) (l : P → P → ℝ) (p q a : ℝ) : Prop :=
  ∃ (n : ℕ) (A O W B : ℕ → P), (∀ k ∈ Finset.range n, Lamb T (A k) (O k) (W k) (B k) ∧
    l (O k) (A k) = q) ∧ ∑ k ∈ Finset.range n, l (O k) (W k) = p ∧
    a = ∑ k ∈ Finset.range n, (μ (A k) (O k) (W k) + μ (A k) (W k) (B k))

omit ax h9 in
/-- … and circumscribed: bounded above by perpendiculars to the ordinates wb at their ends, at the
height q (tangents of the curve). -/
def OutEqui (T : Tarski P) (μ : P → P → P → ℝ) (l : P → P → ℝ) (p q a : ℝ) : Prop :=
  ∃ (n : ℕ) (A O W B : ℕ → P), (∀ k ∈ Finset.range n, Lamb T (A k) (O k) (W k) (B k) ∧
    l (W k) (B k) = q) ∧ ∑ k ∈ Finset.range n, l (O k) (W k) = p ∧
    a = ∑ k ∈ Finset.range n, (μ (A k) (O k) (W k) + μ (A k) (W k) (B k))

omit ax h9 in
/-- **s is the area of cabdc** (Fig. 12): the number between the inscribed and the circumscribed
figures over the base p at the distance q. -/
def EquiArea (T : Tarski P) (μ : P → P → P → ℝ) (l : P → P → ℝ) (p q s : ℝ) : Prop :=
  (∀ a, InEqui T μ l p q a → a ≤ s) ∧ ∀ a, OutEqui T μ l p q a → s ≤ a

include t in
/-- The figure exists for every base and every outer height. -/
theorem lamb_exists {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    ∃ A O W B, Lamb G A O W B ∧ l O W / i = b ∧ l O A / i = q := by
  have hOE : Φ.O ≠ Φ.E0 := fun e => Φ.nE (by rw [e]; exact cll ax _ _)
  obtain ⟨W, oW, eW⟩ := t.lay hOE hb
  set O := Φ.O
  obtain ⟨Z, nZ⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oW.1.symm
  obtain ⟨A0, pA0, oA0⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ
  have nA0 : ¬ G.Col O W A0 := by obtain ⟨_, -, u⟩ := oA0; exact u.1
  have hOA0 := (ncne ax nA0).2.1
  obtain ⟨A, oA, eA⟩ := t.lay hOA0 hq
  have cA := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oA
  have pA : G.Per A O W := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA0) hOA0.symm (by cp ax cA)
  have hAO := oA.1
  have nA : ¬ G.Col O W A := fun k => nA0 (c3 ax hAO.symm (cll ax _ _) (by cp ax k) cA)
  -- the perpendicular at w and the foot of a on it
  obtain ⟨W1, pW1, oW1⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nA (by cp ax k) : ¬ G.Col W O A)
  have nW1 : ¬ G.Col W O W1 := by obtain ⟨_, -, u⟩ := oW1; exact u.1
  have hWW1 := (ncne ax nW1).2.1
  have hOW := oW.1.symm
  have pOW : ∀ U, G.Col O W U → G.Per U O A := fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA) oW.1 k
  have pWO : ∀ U, G.Col O W U → G.Per U W W1 := fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pW1 hOW (by cp ax k)
  have dis := perps_disjoint ax (cll ax O W) (crr ax O W) hOW hAO hWW1.symm pOW pWO
  have nAW : ¬ G.Col W W1 A := fun k => dis A (cll ax _ _) (by cp ax k)
  obtain ⟨B, cB, pB⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nAW
  have hBW : B ≠ W := fun e => by
    have q2 : G.Per O W A := by
      have q3 := pB W1 (crr ax _ _)
      rw [e] at q3
      have := per_per_col ax.h1 ax.h2 ax.h3 ax.h5 ax.h6 h9 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q3) (pWO O (cll ax _ _)) hWW1
      exact absurd this (fun k => nA (by cp ax k))
    exact hOW (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q2))
  have hBA : B ≠ A := fun e => nAW (by rw [← e]; exact cB)
  have pOWB : G.Per O W B := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pWO O (cll ax _ _)))
    hWW1.symm cB)
  -- ab and ow are perpendicular to the same line
  have d2 := perps_disjoint ax (U := W) (V := W1) (f := B) (g := W) (p := A) (q := O) cB (cll ax _ _)
    hBW hBA.symm hOW pB (fun U k => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by
      by_cases e : U = W
      · rw [e]; exact per_trivial ax.h1 ax.h2 ax.h3 ax.h4 _ _
      · exact per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pWO O (cll ax _ _))) hWW1.symm k)))
  have os : G.OS O W A B := os_of_disjoint ax h9 (fun U k1 k2 => d2 U k2 k1) nA
    (fun k => d2 B (crr ax _ _) k)
  exact ⟨A, O, W, B, ⟨pA, pOWB, pB W (cll ax _ _), os⟩, eW, eA⟩

include t in
/-- … and for every base and every inner height, if these are small enough. -/
theorem lamb_exists' (hS : G.SPar) {b h : ℝ} (hb : 0 < b) (hh : 0 < h)
    (small : Real.sinh b * Real.sinh h < 1) :
    ∃ A O W B, Lamb G A O W B ∧ l O W / i = b ∧ l W B / i = h := by
  have sb := LFrame.sinh_pos_of_pos hb
  have sh := LFrame.sinh_pos_of_pos hh
  have cb := Real.cosh_pos b
  set y := Real.sinh b * Real.sinh h with hy
  have y0 : 0 < y := mul_pos sb sh
  have r0 : 0 < 1 - y ^ 2 := by
    have := mul_lt_mul'' small small y0.le y0.le
    rw [one_mul, ← pow_two] at this; linarith
  set r := Real.sqrt (1 - y ^ 2) with hr
  have rp : 0 < r := Real.sqrt_pos.2 r0
  have r2 : r ^ 2 = 1 - y ^ 2 := Real.sq_sqrt r0.le
  obtain ⟨q, hq, eq⟩ := sinh_surj_pos (S := Real.sinh h * Real.cosh b / r) (by positivity)
  obtain ⟨A, O, W, B, L, e1, e2⟩ := lamb_exists ax h9 Φ t hb hq
  refine ⟨A, O, W, B, L, e1, ?_⟩
  obtain ⟨β, β0, β1, -, k1, k2⟩ := lamb_area ax h9 Φ t (μ := fun A B C => i ^ 2 *
    (Real.pi / 2 * defect ax Φ A B C)) (fun _ _ _ => rfl) hS L
  rw [e1] at k1
  rw [e1, e2, eq] at k2
  have k3 : Real.sin β * r = y * Real.cos β := by
    have : Real.sin β * Real.cosh b * r = Real.sinh b * Real.sinh h * Real.cosh b * Real.cos β := by
      rw [k2]; field_simp
    have k4 : (Real.sin β * r) * Real.cosh b = (y * Real.cos β) * Real.cosh b := by
      rw [hy]; linarith [this]
    exact mul_right_cancel₀ cb.ne' k4
  have s0 : 0 < Real.sin β := Real.sin_pos_of_mem_Ioo ⟨β0, by linarith [Real.pi_pos]⟩
  have k5 : Real.sin β ^ 2 = y ^ 2 := by
    have a : (Real.sin β * r) ^ 2 = (y * Real.cos β) ^ 2 := by rw [k3]
    rw [mul_pow, mul_pow, r2] at a
    have b := Real.sin_sq_add_cos_sq β
    have c : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith
    rw [c] at a; linarith [a]
  have k6 := (pow_left_inj₀ s0.le y0.le two_ne_zero).1 k5
  rw [k1, hy] at k6
  exact sinh_inj_pos (t.pos (ncne ax (L.ne ax).2.1).2.2) hh (mul_left_cancel₀ sb.ne' k6)

include t hμ in
/-- One inscribed and one circumscribed figure, against the base times sinh q. -/
theorem equi_piece (hS : G.SPar) {A O W B : P} (h : Lamb G A O W B) :
    μ A O W + μ A W B ≤ i ^ 2 * (l O W / i * Real.sinh (l O A / i)) ∧
      i ^ 2 * (l O W / i * Real.sinh (l W B / i)) ≤ μ A O W + μ A W B := by
  obtain ⟨β, β0, β1, e, k1, k2⟩ := lamb_area ax h9 Φ t hμ hS h
  obtain ⟨n1, n2, -⟩ := h.ne ax
  have b0 := t.pos (ncne ax n2).1
  have q0 := LFrame.sinh_pos_of_pos (t.pos (ncne ax n1).1.symm)
  have h0 := LFrame.sinh_pos_of_pos (t.pos (ncne ax n2).2.2)
  have cb := Real.cosh_pos (l O W / i)
  have i2 : 0 ≤ i ^ 2 := by positivity
  rw [e]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ i2
    set y := Real.sinh (l O W / i) * Real.sinh (l O A / i) / Real.cosh (l O W / i) with hy
    have y0 : 0 ≤ y := by have := LFrame.sinh_pos_of_pos b0; positivity
    have k3 : Real.sin β = y * Real.cos β := by
      rw [hy, div_mul_eq_mul_div, eq_div_iff cb.ne']; exact k2
    refine _root_.le_trans (tan_est β0.le β1 y0 k3).1 ?_
    rw [hy, div_le_iff₀ cb]
    have := mul_le_mul_of_nonneg_right (sinh_le_mul_cosh b0.le) q0.le
    linarith [this]
  · refine mul_le_mul_of_nonneg_left ?_ i2
    refine _root_.le_trans ?_ (sin_le_self β0.le)
    rw [k1]
    exact mul_le_mul_of_nonneg_right (self_le_sinh b0.le) h0.le

include t hμ in
/-- **§32.III: the area under the equidistant curve**: s = ½pi(e^{q/i} − e^{−q/i}), "absque
integratione": all inscribed figures are smaller, all circumscribed ones greater, and no other number
lies between them. -/
theorem equi_area (hi : 0 < i) (hS : G.SPar) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    EquiArea G μ l p q s ↔ s = p * i * Real.sinh (q / i) := by
  set S := Real.sinh (q / i) with hSd
  have S0 : 0 < S := LFrame.sinh_pos_of_pos (div_pos hq hi)
  have form : ∀ b, i ^ 2 * (b / i * S) = b * (i * S) := fun b => by field_simp
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    have g := abs_pos.2 (sub_ne_zero.2 hne)
    set c := p / i with hc
    have c0 : 0 < c := div_pos hp hi
    obtain ⟨n, n0, n1, n2⟩ := cube_small (i ^ 2 * (c ^ 3 * (S + 8 * S ^ 3))) (c * (1 + 4 * S)) g
    have np : (0:ℝ) < n := by exact_mod_cast n0
    set b := c / n with hb
    have b0 : 0 < b := div_pos c0 np
    have b1 : b * (1 + 4 * S) ≤ 1 := by rw [hb, div_mul_eq_mul_div, div_le_one np]; exact n1
    have bS : 0 < b * S := mul_pos b0 S0
    have b2 : b ≤ 1 := by linarith
    obtain ⟨u1, -, u3⟩ := hyp_small b0.le b2
    have b3 : b ^ 3 ≤ b := by
      have := pow_le_pow_of_le_one b0.le b2 (show 1 ≤ 3 by norm_num); rwa [pow_one] at this
    have sb2 : Real.sinh b ≤ 2 * b := by linarith
    have ySmall : Real.sinh b * S ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right sb2 S0.le; linarith
    have hqi := div_pos hq hi
    -- n equal inscribed figures
    obtain ⟨A, O, W, B, L, e1, e2⟩ := lamb_exists ax h9 Φ t b0 hqi
    obtain ⟨A', O', W', B', L', e1', e2'⟩ := lamb_exists' ax h9 Φ t hS b0 hqi (by rw [← hSd]; linarith)
    have sum : ∀ {X Y : P}, l X Y / i = b → ∑ _k ∈ Finset.range n, l X Y = p := by
      intro X Y e
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, (div_eq_iff hi.ne').1 e, hb, hc]
      field_simp
    have k1 := h1 _ ⟨n, fun _ => A, fun _ => O, fun _ => W, fun _ => B,
      fun _ _ => ⟨L, by rw [div_left_inj₀ hi.ne'] at e2; exact e2⟩, sum e1, rfl⟩
    have k2 := h2 _ ⟨n, fun _ => A', fun _ => O', fun _ => W', fun _ => B',
      fun _ _ => ⟨L', by rw [div_left_inj₀ hi.ne'] at e2'; exact e2'⟩, sum e1', rfl⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at k1 k2
    obtain ⟨β, β0, β1, a1, -, r1⟩ := lamb_area ax h9 Φ t hμ hS L
    obtain ⟨γ, γ0, γ1, a2, r2, -⟩ := lamb_area ax h9 Φ t hμ hS L'
    rw [e1, e2, ← hSd] at r1
    rw [e1', e2', ← hSd] at r2
    rw [a1] at k1
    rw [a2] at k2
    have cb := Real.cosh_pos b
    have sb := LFrame.sinh_pos_of_pos b0
    -- the estimates
    have low : b * S - b ^ 3 * (S + 8 * S ^ 3) ≤ β := by
      set y := Real.sinh b * S / Real.cosh b with hy
      have y0 : 0 ≤ y := by positivity
      have k3 : Real.sin β = y * Real.cos β := by
        rw [hy, div_mul_eq_mul_div, eq_div_iff cb.ne']; exact r1
      have yb : y ≤ b * S := by
        rw [hy, div_le_iff₀ cb]
        have := mul_le_mul_of_nonneg_right (sinh_le_mul_cosh b0.le) S0.le
        linarith [this]
      have yl : (b - b ^ 3) * S ≤ y := by
        rw [hy, le_div_iff₀ cb]
        have q1 : (b - b ^ 3) * Real.cosh b ≤ Real.sinh b := by
          have := mul_le_mul_of_nonneg_left u3 (sub_nonneg.2 b3)
          have := self_le_sinh b0.le
          linarith [show 0 ≤ b ^ 5 by positivity]
        have := mul_le_mul_of_nonneg_right q1 S0.le
        linarith [this]
      have j := (tan_est β0.le β1 y0 k3).2 (by linarith)
      have y3 : y ^ 3 ≤ (b * S) ^ 3 := pow_le_pow_left₀ y0 yb 3
      have e6 : (b * S) ^ 3 = b ^ 3 * S ^ 3 := by ring
      linarith [show 0 ≤ b ^ 3 * S ^ 3 by positivity]
    have high : γ ≤ b * S + b ^ 3 * (S + 8 * S ^ 3) := by
      have j := (angle_of_sin γ0 γ1 r2 ySmall).2
      have y3 : (Real.sinh b * S) ^ 3 ≤ (2 * b * S) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right sb2 S0.le) 3
      have e6 : (2 * b * S) ^ 3 = 8 * (b ^ 3 * S ^ 3) := by ring
      have y1 := mul_le_mul_of_nonneg_right u1 S0.le
      linarith [show 0 ≤ b ^ 3 * S by positivity]
    have i2 : 0 < i ^ 2 := by positivity
    have m1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low i2.le) np.le
    have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left high i2.le) np.le
    have f1 : (n:ℝ) * (i ^ 2 * (b * S)) = p * i * S := by rw [hb, hc]; field_simp
    have f2 : (n:ℝ) * (i ^ 2 * (b ^ 3 * (S + 8 * S ^ 3))) =
        i ^ 2 * (c ^ 3 * (S + 8 * S ^ 3)) / (n:ℝ) ^ 2 := by rw [hb]; field_simp
    have : |s - p * i * S| ≤ i ^ 2 * (c ^ 3 * (S + 8 * S ^ 3)) / (n:ℝ) ^ 2 := by
      rw [abs_le]; constructor <;> linarith [k1, k2, m1, m2, f1, f2]
    linarith [this, n2]
  · intro e
    rw [e]
    constructor
    · rintro a ⟨n, A, O, W, B, h, sp, rfl⟩
      refine _root_.le_trans (Finset.sum_le_sum fun k hk => (equi_piece ax h9 Φ t hμ hS (h k hk).1).1) ?_
      rw [Finset.sum_congr rfl fun k hk => by rw [(h k hk).2, ← hSd, form], ← Finset.sum_mul, sp]
      exact _root_.le_of_eq (by ring)
    · rintro a ⟨n, A, O, W, B, h, sp, rfl⟩
      refine _root_.le_trans ?_ (Finset.sum_le_sum fun k hk => (equi_piece ax h9 Φ t hμ hS (h k hk).1).2)
      rw [Finset.sum_congr rfl fun k hk => by rw [(h k hk).2, ← hSd, form], ← Finset.sum_mul, sp]
      exact _root_.le_of_eq (by ring)

end Equi

/-! ### §32.V: the strip between two L-lines -/

section Strip

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) {μ : P → P → P → ℝ}
  (hμ : ∀ A B C, μ A B C = i ^ 2 * (Real.pi / 2 * defect ax Φ A B C))
include ax h9

/-- The foot h of b on a line jw lies on the ray jw, if the angle bjw is acute. -/
theorem foot_out {B J W H : P} (n : ¬ G.Col J B W) (lt : ang ax Φ B J W < 1) (cH : G.Col J W H)
    (p : ∀ U, G.Col J W U → G.Per U H B) : G.Out J H W := by
  have hWJ := (ncne ax n).2.1.symm
  have hHB : H ≠ B := fun e => n (by rw [e] at cH; cp ax cH)
  have hJH : J ≠ H := fun k => by
    have r := ang_right ax h9 Φ (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p W (crr ax _ _))) hHB.symm (by rw [← k]; exact hWJ)
    rw [k] at lt; linarith [r, lt]
  obtain ⟨F, oF, pF⟩ := acute_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (A := B) (C := J) (E := W) (fun k => n (by cp ax k))
    (acute_of_ang ax Φ h9 n lt)
  have cF : G.Col J W F := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oF; cp ax this
  have e : F = H := by
    have c5 : G.Col J F H := c3 ax hWJ.symm (cll ax _ _) cF cH
    have q3 : G.Per H F B := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pF) oF.1.symm (by cp ax c5)
    have q4 : G.Per F H B := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p J (cll ax _ _)) hJH (by cp ax c5)
    exact per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q3) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q4)
  rw [← e]; exact oF

include t in
/-- **The angle of parallelism**: db ⊥ bn and dm ∥ bn give cosh db · sin mdb = 1. -/
theorem par_pi (hS : G.SPar) {D M B N : P} (h : G.BolyaiPar D M B N) (p : G.Per D B N) :
    ang ax Φ M D B < 1 ∧ Real.cosh (l D B / i) * Real.sin (Real.pi / 2 * ang ax Φ M D B) = 1 := by
  have n := h.1
  have hBN := (ncne ax n).1
  obtain ⟨M', -, h', lt, e⟩ := core34 ax h9 Φ t hS (S := Set.univ) (A := N) (B := B) (D := D) (N := N)
    (.given trivial) (.given trivial) (.given trivial) (fun k => n (by cp ax k)) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hBN
    (cll ax _ _)
  have o := bolyai_par_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h h'
  have nM : ¬ G.Col D M B := fun k => (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h).1 (by cp ax k)
  have a := ang_out ax Φ (X := M) (Y := D) (Z := B) (X' := M') (Z' := B) nM (out_symm o)
    (orefl ax (ncne ax n).2.1)
  rw [a]; exact ⟨lt, e⟩

include t in
/-- The foot h of b on the axis jw of j ≏ b lies beyond j, and e^{jh} = cosh hb (§38, §32.II). -/
theorem corr_exp (hS : G.SPar) {B N J W H : P} (c : G.Corr B N J W) (cHW : G.Col J W H)
    (pW : ∀ U, G.Col J W U → G.Per U H B) :
    G.Out J H W ∧ Real.exp (l J H / i) = Real.cosh (l H B / i) := by
  obtain ⟨nBN, os⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c.1
  have nBW : ¬ G.Col J B W := by obtain ⟨_, -, u⟩ := os; exact u.1
  have s := par_sum_lt ax h9 Φ hS c.1
  have eA := Φ.ameas_conga ax (fun k => nBN (by cp ax k)) c.2
  have lt1 : ang ax Φ B J W < 1 := by simp only [ang] at *; linarith [s, eA]
  have oHW := foot_out ax h9 Φ nBW lt1 cHW pW
  refine ⟨oHW, ?_⟩
  have hJH := oHW.1.symm
  have hHB : H ≠ B := fun e => nBW (by rw [e] at cHW; cp ax cHW)
  have cJ : G.Col J W J := cll ax _ _
  -- bn is parallel to the ray from h
  obtain ⟨W2, bW, hW2⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 J H
  have hWJ2 : W2 ≠ J := fun e => hJH (by rw [e] at bW; exact ax.h6 _ _ bW)
  have o2 : G.Out J W2 W := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hWJ2, hJH.symm, Or.inr bW⟩ oHW
  have par := bolyai_par_fwd ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 c.1 o2 bW hW2.symm
  have nHN : ¬ G.Col B H N := fun k => bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 par (by cp ax k) (cll ax _ _)
  have n : ¬ G.Col B H N := nHN
  have oH := orefl ax hHB
  obtain ⟨-, eH⟩ := par_pi ax h9 Φ t hS par (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pW W2 (by
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o2; cp ax this)))
  -- h is inside the angle jbn, so jbn = jbh + hbn
  have nJHB : ¬ G.Col J H B := fun k => nBW (by
    have c5 : G.Col J H W := by cp ax cHW
    exact c3 ax hJH (cll ax _ _) k c5)
  obtain ⟨⟨-, -, -, X, bX, hX⟩, -⟩ := par_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 c.1 oHW
  have nN : ¬ G.Col B J N := fun k => nBN (by cp ax k)
  have oX : G.Out B X H := hX.resolve_left (fun e => nN (by rw [e] at bX; cb ax bX))
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have hXJ : X ≠ J := fun k => nJHB (by rw [k] at cX; cp ax cX)
  have hXN : X ≠ N := fun k => nHN (by rw [k] at cX; cp ax cX)
  have sp := ang_split ax h9 Φ (A := B) (B := J) (C := N) (D := X) nN bX hXJ hXN
  have nX1 : ¬ G.Col B J X := fun k => nJHB (by
    have := c3 ax oX.1.symm (cll ax _ _) cX (by cp ax k); cp ax this)
  have nX2 : ¬ G.Col B X N := fun k => nHN (c3 ax oX.1.symm (cll ax _ _) cX k)
  have hJB := (ncne ax nBW).1
  have hNB := (ncne ax nBN).2.2
  have a1 := ang_out ax Φ (X := J) (Y := B) (Z := X) (X' := J) (Z' := H) nX1
    (orefl ax hJB) (out_symm oX)
  have a2 := ang_out ax Φ (X := X) (Y := B) (Z := N) (X' := H) (Z' := N) nX2
    (out_symm oX) (orefl ax hNB.symm)
  have a3 := ang_out ax Φ (X := N) (Y := B) (Z := H) (X' := N) (Z' := H) (fun k => n (by cp ax k))
    (orefl ax hNB.symm) oH
  have a4 := ang_comm ax Φ (X := H) (Y := B) (Z := N) nHN
  have a5 := ang_out ax Φ (X := B) (Y := J) (Z := W) (X' := B) (Z' := H) nBW (orefl ax hJB.symm) oHW
  -- the right triangle jhb, from j and from b
  have p1 : G.Per J H B := pW J cJ
  have p2 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1
  have nBHJ : ¬ G.Col B H J := fun k => nJHB (by cp ax k)
  have s1 := trig_sin ax h9 Φ t hS nJHB p1
  have s2 := trig_sin ax h9 Φ t hS nBHJ p2
  have k2 := trig_cos ax h9 Φ t hS nBHJ p2
  have l3 : l J B / i = l B J / i := t.cong (ax.h1 _ _)
  have rr := right_range ax h9 Φ hS nBHJ p2
  have pi0 := Real.pi_pos
  have x0 := LFrame.sinh_pos_of_pos (t.pos hHB.symm)
  have cx := Real.cosh_pos (l B H / i)
  simp only [l3] at s1 s2 k2
  set β := Real.pi / 2 * ang ax Φ J B H with hβ
  set θ := Real.pi / 2 * ang ax Φ N B H with hθ
  have eS : Real.pi / 2 * ang ax Φ B J H = β + θ := by
    rw [hβ, hθ, ← mul_add]; congr 1
    simp only [ang] at *; linarith [eA, sp, a1, a2, a3, a4, a5]
  rw [eS, Real.sin_add] at s1
  -- cos θ = sinh x · sin θ
  have rθ : 0 < ang ax Φ N B H ∧ ang ax Φ N B H < 1 := by
    have g1 := Φ.ameas_pos ax h9 (fun k => n (by cp ax k) : ¬ G.Col B N H)
    simp only [ang] at *
    exact ⟨g1, by linarith [s, eA, lt1, sp, a1, a2, a3, a4, rr.1]⟩
  have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by
    have := mul_pos (half_pos pi0) rθ.1; linarith [this, pi0], by
    have := mul_lt_mul_of_pos_left rθ.2 (half_pos pi0); linarith [this]⟩
  have sq := Real.sin_sq_add_cos_sq θ
  have ch := Real.cosh_sq (l B H / i)
  have sθ : 0 < Real.sin θ := by
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos cx.le (not_lt.1 k)
    linarith [this, eH]
  have cθ : Real.cos θ = Real.sinh (l B H / i) * Real.sin θ := by
    have q : Real.cos θ ^ 2 = (Real.sinh (l B H / i) * Real.sin θ) ^ 2 := by
      have e2 : (Real.cosh (l B H / i) * Real.sin θ) ^ 2 = 1 := by rw [eH, one_pow]
      rw [mul_pow, ch] at e2
      rw [mul_pow]; linarith [e2, sq]
    exact (pow_left_inj₀ c0.le (mul_pos x0 sθ).le two_ne_zero).1 q
  rw [cθ] at s1
  have fin : Real.sinh (l B H / i) *
      (Real.exp (l J H / i) * Real.sin θ) = Real.sinh (l B H / i) * 1 := by
    rw [← Real.sinh_add_cosh, mul_one]
    calc _ = Real.sinh (l J H / i) * (Real.sinh (l B H / i) * Real.sin θ) +
          Real.cosh (l J H / i) * Real.sinh (l B H / i) * Real.sin θ := by ring
      _ = _ := by rw [s2, ← k2]; linarith [s1]
  have fin2 := mul_left_cancel₀ x0.ne' fin
  have l1 : l H B / i = l B H / i := t.cong (ax.h1 _ _)
  rw [l1]
  exact mul_right_cancel₀ sθ.ne' (fin2.trans eH.symm)

include t in
/-- **The tangent and the half chord**: d ≏ c, k the foot of d on the axis cm, t on the axis of d with
tc ⊥ cm; then sinh kd = tanh ct. -/
theorem tan_len (hS : G.SPar) {C M D N N1 K T0 : P} (c : G.Corr D N C M) (cK : G.Col C M K)
    (pK : ∀ U, G.Col C M U → G.Per U K D) (hT : G.BolyaiPar T0 N1 C M) (cN1 : G.Col D N N1)
    (cT : G.Col D N T0) (pT : G.Per T0 C M) :
    Real.sinh (l K D / i) * Real.cosh (l T0 C / i) = Real.sinh (l T0 C / i) := by
  obtain ⟨nDN, os⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c.1
  have nDM : ¬ G.Col C D M := by obtain ⟨_, -, u⟩ := os; exact u.1
  have s := par_sum_lt ax h9 Φ hS c.1
  have eA := Φ.ameas_conga ax (fun k => nDN (by cp ax k)) c.2
  have lt1 : ang ax Φ D C M < 1 := by simp only [ang] at *; linarith [s, eA]
  have oK := foot_out ax h9 Φ nDM lt1 cK pK
  have hDN := c.1.2.1.symm
  -- the foot p of c on the line dn
  have nC : ¬ G.Col D N C := fun k => nDN (by cp ax k)
  obtain ⟨Q, cQ, pQ⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nC
  have lt2 : ang ax Φ C D N < 1 := by simp only [ang] at *; linarith [s, eA]
  have oQ := foot_out ax h9 Φ (B := C) (J := D) (W := N) (fun k => nC (by cp ax k)) lt2 cQ pQ
  obtain ⟨lt3, e3⟩ := par_pi ax h9 Φ t hS hT pT
  have hTN := hT.2.1.symm
  have cN : ∀ {U}, G.Col T0 N1 U → G.Col D N U := fun {U} k =>
    c3 ax hTN (c3 ax hDN cT cN1 (cll ax _ _)) (c3 ax hDN cT cN1 (crr ax _ _)) k
  have nTN : ¬ G.Col T0 C N1 := fun k => nC (cN (by cp ax k))
  have cQ' : G.Col T0 N1 Q := c3 ax hDN cT cN1 cQ
  have c4 := ang_comm ax Φ (X := N1) (Y := T0) (Z := C) (fun k => nTN (by cp ax k))
  have oT := foot_out ax h9 Φ (B := C) (J := T0) (W := N1) nTN (by rw [← c4]; exact lt3) cQ'
    (fun U k => pQ U (cN k))
  -- three right triangles
  have m1 : ¬ G.Col C K D := fun k => nDM (by
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oK
    exact (fun h => by cp ax h) (c3 ax oK.1.symm (cll ax _ _) k this))
  have m2 : ¬ G.Col D Q C := fun k => nC (by
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oQ
    have h := c3 ax oQ.1.symm (cll ax _ _) this k
    exact h)
  have m3 : ¬ G.Col T0 Q C := fun k => nTN (by
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oT
    have h := c3 ax oT.1.symm (cll ax _ _) k this
    exact h)
  have u1 := trig_sin ax h9 Φ t hS m1 (pK C (cll ax _ _))
  have u2 := trig_sin ax h9 Φ t hS m2 (pQ D (cll ax _ _))
  have u3 := trig_sin ax h9 Φ t hS m3 (pQ T0 cT)
  have a1 := ang_out ax Φ (X := D) (Y := C) (Z := M) (X' := D) (Z' := K) nDM
    (orefl ax (ncne ax nDM).1.symm) oK
  have a2 := ang_out ax Φ (X := C) (Y := D) (Z := N) (X' := C) (Z' := Q) (fun k => nC (by cp ax k))
    (orefl ax (ncne ax nDM).1) oQ
  have a3 := ang_out ax Φ (X := C) (Y := T0) (Z := N1) (X' := C) (Z' := Q) nTN
    (orefl ax (ncne ax nTN).1.symm) oT
  have l1 : l D K / i = l K D / i := t.cong (ax.h1 _ _)
  have l2 : l D C / i = l C D / i := t.cong (ax.h1 _ _)
  have eB : ang ax Φ D C M = ang ax Φ C D N := by simp only [ang] at *; exact eA.symm
  simp only [l1] at u1
  simp only [l2] at u2
  rw [← a1, eB, a2, ← u2, u3, ← a3, ← c4] at u1
  rw [u1]
  linear_combination Real.sinh (l T0 C / i) * e3

include t in
/-- The complement g of the angle of parallelism at the distance s = db: tan g = sinh s, sin g = tanh s. -/
theorem par_compl (hS : G.SPar) {D M B N : P} (h : G.BolyaiPar D M B N) (p : G.Per D B N) :
    ∃ g, 0 < g ∧ g < Real.pi / 2 ∧ Real.pi / 2 * ang ax Φ M D B = Real.pi / 2 - g ∧
      Real.sin g * Real.cosh (l D B / i) = Real.sinh (l D B / i) ∧
      Real.sin g = Real.sinh (l D B / i) * Real.cos g := by
  obtain ⟨lt, e⟩ := par_pi ax h9 Φ t hS h p
  have p0 := Real.pi_pos
  have nM : ¬ G.Col D M B := fun k => (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h).1 (by cp ax k)
  have a0 : 0 < ang ax Φ M D B := Φ.ameas_pos ax h9 nM
  have b0 := mul_pos (half_pos p0) a0
  have b1 : Real.pi / 2 * ang ax Φ M D B < Real.pi / 2 := by
    have := mul_lt_mul_of_pos_left lt (half_pos p0); linarith [this]
  set w := Real.pi / 2 * ang ax Φ M D B
  have s0 := LFrame.sinh_pos_of_pos (t.pos (ncne ax h.1).2.1.symm)
  have c0 := Real.cosh_pos (l D B / i)
  have k0 : 0 < Real.cos w := Real.cos_pos_of_mem_Ioo ⟨by linarith, b1⟩
  have key : Real.cos w * Real.cosh (l D B / i) = Real.sinh (l D B / i) := by
    have a : (Real.cos w * Real.cosh (l D B / i)) ^ 2 = Real.sinh (l D B / i) ^ 2 := by
      have e2 : (Real.cosh (l D B / i) * Real.sin w) ^ 2 = 1 := by rw [e, one_pow]
      have q := Real.sin_sq_add_cos_sq w
      have r := Real.cosh_sq (l D B / i)
      rw [mul_pow] at e2 ⊢
      have k : Real.cos w ^ 2 = 1 - Real.sin w ^ 2 := by linarith
      rw [k]; linarith [e2, r]
    exact (pow_left_inj₀ (mul_pos k0 c0).le s0.le two_ne_zero).1 a
  refine ⟨Real.pi / 2 - w, by linarith, by linarith, by ring, ?_, ?_⟩
  · rw [Real.sin_pi_div_two_sub]; exact key
  · rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, ← key]
    linear_combination -Real.cos w * e

include t hμ in
/-- **The figure between two axes**, cut off by two perpendiculars to one of them: uv ⊥ um and
zw ⊥ um, v and w on the axis vn ∥ um.  Its area is i²(g₁ − g₂). -/
theorem strip_quad (hS : G.SPar) {V N U M Z W : P} (h : G.BolyaiPar V N U M) (pV : G.Per V U M)
    (oZ : G.Out U Z M) (pZ : G.Per U Z W) (oW : G.Out V W N) :
    ∃ g1 g2, (0 < g1 ∧ g1 < Real.pi / 2 ∧ Real.sin g1 * Real.cosh (l V U / i) = Real.sinh (l V U / i) ∧
        Real.sin g1 = Real.sinh (l V U / i) * Real.cos g1) ∧
      (0 < g2 ∧ g2 < Real.pi / 2 ∧ Real.sin g2 * Real.cosh (l W Z / i) = Real.sinh (l W Z / i) ∧
        Real.sin g2 = Real.sinh (l W Z / i) * Real.cos g2) ∧
      μ V U Z + μ V Z W = i ^ 2 * (g1 - g2) := by
  have cZ : G.Col U M Z := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oZ; cp ax this
  have cW : G.Col V N W := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oW; cp ax this
  have hUM := (ncne ax h.1).1
  have dis : ∀ {X}, G.Col U Z X → ¬ G.Col V W X := fun {X} k1 k2 =>
    bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h (c3 ax oW.1.symm (cll ax _ _) (by cp ax cW) k2)
      (c3 ax oZ.1.symm (cll ax _ _) (by cp ax cZ) k1)
  have hZU := oZ.1
  have hWV := oW.1
  have nV : ¬ G.Col U Z V := fun k => dis k (cll ax _ _)
  have nW : ¬ G.Col U Z W := fun k => dis k (crr ax _ _)
  have os : G.OS U Z V W := os_of_disjoint ax h9 (fun X k1 k2 => dis k1 k2) nV nW
  have pV' : G.Per V U Z := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pV) hUM.symm cZ)
  obtain ⟨n1, n2, -, -, D⟩ := right_quad ax h9 Φ pV' pZ os
  -- the parallel from w
  obtain ⟨N2, bN, hN2⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 V W
  have hN2V : N2 ≠ V := fun e => hWV (by rw [e] at bN; exact (ax.h6 _ _ bN).symm)
  have oN : G.Out V N N2 := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm oW) ⟨hWV, hN2V, Or.inl bN⟩
  have k1 := bolyai_par_src ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 (bolyai_par_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h oN) (Or.inl bN) hN2
  obtain ⟨M2, bM, hM2⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 U Z
  have hM2U : M2 ≠ U := fun e => hZU (by rw [e] at bM; exact (ax.h6 _ _ bM).symm)
  have oM : G.Out U M2 M := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hM2U, hZU, Or.inr bM⟩ oZ
  have k2 := bolyai_par_fwd ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 k1 oM bM hM2.symm
  have pW2 : G.Per W Z M2 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pZ hZU.symm (by cb ax bM))
  obtain ⟨g1, a1, a2, a3, a4, a5⟩ := par_compl ax h9 Φ t hS h pV
  obtain ⟨g2, b1, b2, b3, b4, b5⟩ := par_compl ax h9 Φ t hS k2 pW2
  refine ⟨g1, g2, ⟨a1, a2, a4, a5⟩, ⟨b1, b2, b4, b5⟩, ?_⟩
  have nN : ¬ G.Col V U N := fun k => (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h).1 (by cp ax k)
  have nN2 : ¬ G.Col W Z N2 := fun k => (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k2).1 (by cp ax k)
  have hUV := (ncne ax nV).2.1
  have e1 := ang_out ax Φ (X := U) (Y := V) (Z := N) (X' := U) (Z' := W) nN (orefl ax hUV) oW
  have e2 := ang_comm ax Φ (X := U) (Y := V) (Z := N) nN
  have e3 := Φ.ameas_supp ax h9 (A := V) (B := W) (C := Z) (D := N2) (fun k => n2 (by
    cp ax k)) bN hN2.symm
  have e4 := ang_comm ax Φ (X := V) (Y := W) (Z := Z) (fun k => n2 (by cp ax k))
  have e5 := ang_comm ax Φ (X := Z) (Y := W) (Z := N2) nN2
  rw [hμ, hμ, ← mul_add, ← mul_add, D]
  have e6 : (2:ℝ) - ang ax Φ U V W - ang ax Φ Z W V = ang ax Φ N2 W Z - ang ax Φ N V U := by
    simp only [ang] at *; linarith [e1, e2, e3, e4, e5]
  rw [e6, mul_sub, a3, b3]; ring

end Strip

section StripArea

/-- **A piece of the strip** cabd (Fig. 9): e and b ≏ e on an L-line with the axes em, bn; c and d on
the axes at the distance x, on the L-line next to it. -/
structure StripFig (T : Tarski P) (l : P → P → ℝ) (x : ℝ) (E M B N C D : P) : Prop where
  corr : T.Corr B N E M
  oC : T.Out E C M
  lC : l E C = x
  oD : T.Out B D N
  lD : l B D = x

/-- **Inscribed figures**: between the half chord bk of the outer L-line and the tangent ct of the
inner one, for pieces whose arcs eb have the sum r. -/
def InStrip (T : Tarski P) (μ : P → P → P → ℝ) (l σ : P → P → ℝ) (r x a : ℝ) : Prop :=
  ∃ (n : ℕ) (E M B N C D K T0 : ℕ → P), (∀ k ∈ Finset.range n,
    StripFig T l x (E k) (M k) (B k) (N k) (C k) (D k) ∧
    (T.Col (E k) (M k) (K k) ∧ ∀ U, T.Col (E k) (M k) U → T.Per U (K k) (B k)) ∧
    (T.Bet (E k) (K k) (C k) ∧ K k ≠ C k) ∧ T.Per (E k) (C k) (T0 k) ∧ T.Out (B k) (T0 k) (N k)) ∧
    ∑ k ∈ Finset.range n, σ (E k) (B k) = r ∧
    a = ∑ k ∈ Finset.range n, (μ (B k) (K k) (C k) + μ (B k) (C k) (T0 k))

/-- **Circumscribed figures**: between the tangent et of the outer L-line and the half chord dk of the
inner one. -/
def OutStrip (T : Tarski P) (μ : P → P → P → ℝ) (l σ : P → P → ℝ) (r x a : ℝ) : Prop :=
  ∃ (n : ℕ) (E M B N C D K T0 : ℕ → P), (∀ k ∈ Finset.range n,
    StripFig T l x (E k) (M k) (B k) (N k) (C k) (D k) ∧
    (T.Per (T0 k) (E k) (M k) ∧ T.BolyaiPar (T0 k) (N k) (E k) (M k) ∧
      T.Out (T0 k) (B k) (N k) ∧ T.Out (T0 k) (D k) (N k)) ∧
    T.Col (E k) (M k) (K k) ∧ ∀ U, T.Col (E k) (M k) U → T.Per U (K k) (D k)) ∧
    ∑ k ∈ Finset.range n, σ (E k) (B k) = r ∧
    a = ∑ k ∈ Finset.range n, (μ (T0 k) (E k) (K k) + μ (T0 k) (K k) (D k))

/-- **u is the area of the strip** cabdc between the arc ab = r of an L-line and the next L-line at the
distance x: the number between the inscribed and the circumscribed figures. -/
def StripArea (T : Tarski P) (μ : P → P → P → ℝ) (l σ : P → P → ℝ) (r x u : ℝ) : Prop :=
  (∀ a, InStrip T μ l σ r x a → a ≤ u) ∧ ∀ a, OutStrip T μ l σ r x a → u ≤ a

/-- What is used of the length σ of the arcs of L-lines (§30, §24): the arc eb over the half chord kb
is i · sinh kb, and an arc becomes e^{−x/i} times as long at the distance x. -/
structure ArcLaw (T : Tarski P) (l σ : P → P → ℝ) (i : ℝ) : Prop where
  half : ∀ {E M B N K : P}, T.Corr B N E M → T.Col E M K → (∀ U, T.Col E M U → T.Per U K B) →
    σ E B = i * Real.sinh (l K B / i)
  down : ∀ {x : ℝ} {E M B N C D : P}, 0 < x → StripFig T l x E M B N C D →
    (∃ N' M', T.Bet B D N' ∧ T.Bet E C M' ∧ T.Corr D N' C M') ∧ σ C D = σ E B * Real.exp (-(x / i))

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) {μ : P → P → P → ℝ}
  (hμ : ∀ A B C, μ A B C = i ^ 2 * (Real.pi / 2 * defect ax Φ A B C))
include ax h9

omit h9 in
/-- A point of a ray beyond two given ones. -/
theorem beyond2 {B N P1 P2 : P} (o1 : G.Out B P1 N) (o2 : G.Out B P2 N) :
    ∃ N2, G.Out B N N2 ∧ (G.Bet B P1 N2 ∧ N2 ≠ P1) ∧ G.Bet B P2 N2 ∧ N2 ≠ P2 := by
  have key : ∀ {P1 P2 : P}, G.Out B P1 N → G.Out B P2 N → G.Bet B P1 P2 →
      ∃ N2, G.Out B N N2 ∧ (G.Bet B P1 N2 ∧ N2 ≠ P1) ∧ G.Bet B P2 N2 ∧ N2 ≠ P2 := by
    intro P1 P2 o1 o2 b
    obtain ⟨N2, bN, hN⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 B P2
    have b1 : G.Bet B P1 N2 := bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 b bN
    have hB : N2 ≠ B := fun e => o2.1 (by rw [e] at bN; exact (ax.h6 _ _ bN).symm)
    refine ⟨N2, out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm o2) ⟨o2.1, hB, Or.inl bN⟩, ⟨b1, fun e => ?_⟩, bN, hN.symm⟩
    have b2 := bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 b bN
    rw [← e] at b2
    exact hN (ax.h6 _ _ b2).symm
  rcases (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o1 (out_symm o2)).2.2 with b | b
  · exact key o1 o2 b
  · obtain ⟨N2, a, b1, b2⟩ := key o2 o1 b
    exact ⟨N2, a, b2, b1.1, b1.2⟩

/-- A corresponding ray may be replaced by a longer one. -/
theorem corr_out_left {B N N2 E M : P} (c : G.Corr B N E M) (o : G.Out B N N2) : G.Corr B N2 E M := by
  have s : G.Corr E M B N := ⟨bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 c.1, conga_symm ax.h1 ax.h2 c.2⟩
  have s2 := corr_out ax s o
  exact ⟨bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 s2.1, conga_symm ax.h1 ax.h2 s2.2⟩

include t in
/-- **The tangent at c meets the axis of d**, if the half chord is short: sinh kd < 1. -/
theorem tangent_exists (hS : G.SPar) {C M D N K : P} (c : G.Corr D N C M) (cK : G.Col C M K)
    (pK : ∀ U, G.Col C M U → G.Per U K D) (small : Real.sinh (l K D / i) < 1) :
    ∃ T0 N1, G.Per T0 C M ∧ G.Col D N T0 ∧ G.Col D N N1 ∧ G.BolyaiPar T0 N1 C M ∧ G.OS C M D T0 := by
  have nD : ¬ G.Col C M D := c.1.1
  have hCM := (ncne ax nD).1
  have hKD : K ≠ D := fun e => nD (by rw [← e]; exact cK)
  set y := Real.sinh (l K D / i) with hy
  have y0 : 0 < y := LFrame.sinh_pos_of_pos (t.pos hKD)
  have r0 : 0 < 1 - y ^ 2 := by
    have := mul_lt_mul'' small small y0.le y0.le
    rw [one_mul, ← pow_two] at this; linarith
  obtain ⟨s, hs, es⟩ := sinh_surj_pos (S := y / Real.sqrt (1 - y ^ 2)) (by positivity)
  -- erect s at c on the side of d
  obtain ⟨T1, pT1, oT1⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nD
  have nT1 : ¬ G.Col C M T1 := by obtain ⟨_, -, u⟩ := oT1; exact u.1
  have hCT1 := (ncne ax nT1).2.1
  obtain ⟨T0, oT, eT⟩ := t.lay hCT1 hs
  have cT := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oT
  have os1 : G.OS C M D T0 := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oT1 (cll ax _ _) (out_symm oT)
  have nT0 : ¬ G.Col C M T0 := by obtain ⟨_, -, u⟩ := os1; exact u.1
  have pT : G.Per T0 C M := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pT1) hCT1.symm (by cp ax cT)
  obtain ⟨N1, h1⟩ := bolyai_par_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 nT0
  obtain ⟨F, W, -, -, cF, cW, k⟩ := corr37 ax h9 (S := Set.univ) (bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 h1)
    (.given trivial) (.given trivial) (.given trivial) (.given trivial)
  have k' : G.Corr F W C M := ⟨bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 k.1, conga_symm ax.h1 ax.h2 k.2⟩
  have hFW := k'.1.2.1.symm
  have hTN := h1.2.1.symm
  have nF := k'.1.1
  obtain ⟨K1, cK1, pK1⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nF
  have cT0 : G.Col F W T0 := c3 ax hTN cF cW (cll ax _ _)
  have cN1 : G.Col F W N1 := c3 ax hTN cF cW (crr ax _ _)
  -- f has the same distance from cm as d, so f = d
  have e1 := tan_len ax h9 Φ t hS k' cK1 pK1 h1 cN1 cT0 pT
  have eT' : l T0 C / i = s := (t.cong (ax.h1 _ _)).trans eT
  rw [eT'] at e1
  have cs : 0 < Real.cosh s := Real.cosh_pos s
  have e2 : y * Real.cosh s = Real.sinh s := by
    have a : (y * Real.cosh s) ^ 2 = Real.sinh s ^ 2 := by
      rw [mul_pow, Real.cosh_sq, es, div_pow, Real.sq_sqrt r0.le]; field_simp; ring
    exact (pow_left_inj₀ (mul_pos y0 cs).le (LFrame.sinh_pos_of_pos hs).le two_ne_zero).1 a
  have hKF : K1 ≠ F := fun e => nF (by rw [← e]; exact cK1)
  have e3 : l K1 F / i = l K D / i := sinh_inj_pos (t.pos hKF) (t.pos hKD)
    (mul_right_cancel₀ cs.ne' (e1.trans e2.symm))
  obtain ⟨oK, x1⟩ := corr_exp ax h9 Φ t hS c cK pK
  obtain ⟨oK1, x2⟩ := corr_exp ax h9 Φ t hS k' cK1 pK1
  have eK : K1 = K := out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oK1 (out_symm oK))
    (t.eq (Real.exp_injective (by rw [x1, x2, e3])))
  rw [eK] at e3 pK1
  have os2 : G.OS C M F T0 := by
    by_cases e : F = T0
    · rw [e]; exact os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nT0
    · exact os_of_disjoint ax h9 (fun U k1 k2 => bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 k'.1
        (c3 ax e (c3 ax hFW (cll ax _ _) cT0 (cll ax _ _))
          (c3 ax hFW (cll ax _ _) cT0 (crr ax _ _)) k2) k1) nF nT0
  have os3 := os_sameline ax hCM oK.1.symm (cll ax _ _) cK (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os2 (os_symm os1))
  have eF : F = D := perp_unique ax h9 (pK1 C (cll ax _ _)) (pK C (cll ax _ _)) (t.eq e3) os3
  rw [eF] at k' cT0 cN1
  have o := bolyai_par_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 k'.1 c.1
  have cN : G.Col D W N := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
  exact ⟨T0, N1, pT, c3 ax o.1.symm (cll ax _ _) cN cT0, c3 ax o.1.symm (cll ax _ _) cN cN1, h1, os1⟩

include t hμ in
/-- One inscribed piece: its area is i²(g₁ − g₂) with tan g₁ = eb/i and sin g₂ = cd/i. -/
theorem in_strip (hi : 0 < i) (hS : G.SPar) {σ : P → P → ℝ} (al : ArcLaw G l σ i) {x : ℝ} (hx : 0 < x)
    {E M B N C D K T0 : P} (f : StripFig G l x E M B N C D) (cK : G.Col E M K)
    (pK : ∀ U, G.Col E M U → G.Per U K B) (bK : G.Bet E K C) (hKC : K ≠ C) (pT : G.Per E C T0)
    (oT : G.Out B T0 N) : ∃ g1 g2 y, 0 < y ∧ σ E B = i * y ∧ (0 < g1 ∧ g1 < Real.pi / 2) ∧
      (0 < g2 ∧ g2 < Real.pi / 2) ∧ Real.sin g1 = y * Real.cos g1 ∧
      Real.sin g2 = y * Real.exp (-(x / i)) ∧ μ B K C + μ B C T0 = i ^ 2 * (g1 - g2) := by
  have nB := f.corr.1.1
  have hKB : K ≠ B := fun e => nB (by rw [← e]; exact cK)
  have hEC := f.oC.1.symm
  have cC : G.Col E M C := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 f.oC; cp ax this
  have e1 := al.half f.corr cK pK
  obtain ⟨⟨N', M', bD, bC, c'⟩, e2⟩ := al.down hx f
  -- a point n₂ far out on the axis of b
  have hDN' := c'.1.2.1
  have hBN' : N' ≠ B := fun e => f.oD.1 (by rw [e] at bD; exact (ax.h6 _ _ bD).symm)
  have oN' : G.Out B N' N := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hBN', f.oD.1, Or.inr bD⟩ f.oD
  obtain ⟨N2, o2, ⟨b1, h1⟩, b2, h2⟩ := beyond2 ax oN' oT
  have hM'E : M' ≠ E := fun e => hEC (by rw [e] at bC; exact ax.h6 _ _ bC)
  have oM' : G.Out E M' M := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hM'E, hEC.symm, Or.inr bC⟩ f.oC
  have hCM' := (ncne ax c'.1.1).1
  have p0 := bolyai_par_fwd ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (bolyai_par_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 f.corr.1 o2) oM' bC hCM'.symm
  have p1 := bolyai_par_src ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 p0 (Or.inl b2) (Ne.symm h2)
  have o3 : G.Out D N' N2 := ⟨hDN', fun e => hDN' (by
    have b := bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 bD b1
    rw [e] at b; exact (ax.h6 _ _ b).symm), Or.inl (bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 bD b1)⟩
  have c2 := corr_out_left ax h9 c' o3
  -- the foot of d
  obtain ⟨K2, cK2, pK2⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c2.1.1
  have e3 := al.half c2 cK2 pK2
  have cT : G.Col D N2 T0 := by
    have k1 : G.Col B N D := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 f.oD; cp ax this
    have k2 : G.Col B N N2 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o2
    have k3 : G.Col B N T0 := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oT; cp ax this
    exact c3 ax o2.1.symm k1 k2 k3
  have cEC' : G.Col E C M' := Or.inl bC
  have pT' : G.Per T0 C M' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pT hEC (by cp ax cEC'))
  have e4 := tan_len ax h9 Φ t hS c2 cK2 pK2 p1 (crr ax _ _) cT pT'
  -- the figure
  have h := bolyai_par_fwd ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 f.corr.1 f.oC bK hKC.symm
  have pV : G.Per B K C := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pK C cC)
  have pZ : G.Per K C T0 := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pT hEC (by cb ax bK)
  obtain ⟨g1, g2, ⟨a1, a2, -, a4⟩, ⟨b1', b2', b3, -⟩, A⟩ := strip_quad ax h9 Φ t hμ hS h pV
    (orefl ax hKC.symm) pZ oT
  have y0 := LFrame.sinh_pos_of_pos (t.pos hKB)
  refine ⟨g1, g2, Real.sinh (l K B / i), y0, e1, ⟨a1, a2⟩, ⟨b1', b2'⟩, ?_, ?_, A⟩
  · rw [show l K B / i = l B K / i from t.cong (ax.h1 _ _)]; exact a4
  · rw [e1, e3] at e2
    have e5 : Real.sinh (l K2 D / i) = Real.sinh (l K B / i) * Real.exp (-(x / i)) :=
      mul_left_cancel₀ hi.ne' (by rw [e2]; ring)
    rw [← e5]
    exact mul_right_cancel₀ (Real.cosh_pos _).ne' (b3.trans e4.symm)

include t hμ in
/-- One circumscribed piece: its area is i²(g₁ − g₂) with sin g₁ = eb/i and tan g₂ = cd/i. -/
theorem out_strip (hi : 0 < i) (hS : G.SPar) {σ : P → P → ℝ} (al : ArcLaw G l σ i) {x : ℝ} (hx : 0 < x)
    {E M B N C D K T0 : P} (f : StripFig G l x E M B N C D) (pT : G.Per T0 E M)
    (h : G.BolyaiPar T0 N E M) (oB : G.Out T0 B N) (oD : G.Out T0 D N) (cK : G.Col E M K)
    (pK : ∀ U, G.Col E M U → G.Per U K D) : ∃ g1 g2 y, 0 < y ∧ σ E B = i * y ∧
      (0 < g1 ∧ g1 < Real.pi / 2) ∧ (0 < g2 ∧ g2 < Real.pi / 2) ∧ Real.sin g1 = y ∧
      Real.sin g2 = y * Real.exp (-(x / i)) * Real.cos g2 ∧
      μ T0 E K + μ T0 K D = i ^ 2 * (g1 - g2) := by
  have nB := f.corr.1.1
  obtain ⟨K1, cK1, pK1⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nB
  have e1 := al.half f.corr cK1 pK1
  obtain ⟨⟨N', M', bD, bC, c'⟩, e2⟩ := al.down hx f
  have hEC := f.oC.1.symm
  have hEM := f.oC.2.1.symm
  have cC : G.Col E M C := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 f.oC; cp ax this
  have cM' : G.Col E M M' := c3 ax hEC (cll ax _ _) (by cp ax cC) (Or.inl bC)
  have hCM' := (ncne ax c'.1.1).1
  have lin : ∀ {U}, G.Col C M' U → G.Col E M U := fun {U} k =>
    c3 ax hCM' (c3 ax hEM cC cM' (cll ax _ _)) (c3 ax hEM cC cM' (crr ax _ _)) k
  have cK' : G.Col C M' K := c3 ax hEM cC cM' cK
  have e3 := al.half c' cK' (fun U k => pK U (lin k))
  have oK' := (corr_exp ax h9 Φ t hS c' cK' (fun U k => pK U (lin k))).1
  -- k is ahead of e
  have bK : G.Bet E C K := bs ax (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm oK') (bs ax bC))
  have hKE : K ≠ E := fun e => hEC (by rw [e] at bK; exact ax.h6 _ _ bK)
  have oK : G.Out E K M := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hKE, hEC.symm, Or.inr bK⟩ f.oC
  have cT : G.Col B N T0 := by
    have k := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oB
    cp ax k
  have e4 := tan_len ax h9 Φ t hS f.corr cK1 pK1 h (crr ax _ _) cT pT
  obtain ⟨g1, g2, ⟨a1, a2, a3, -⟩, ⟨b1', b2', -, b4⟩, A⟩ := strip_quad ax h9 Φ t hμ hS h pT oK
    (pK E (cll ax _ _)) oD
  have hKB : K1 ≠ B := fun e => nB (by rw [← e]; exact cK1)
  have y0 := LFrame.sinh_pos_of_pos (t.pos hKB)
  refine ⟨g1, g2, Real.sinh (l K1 B / i), y0, e1, ⟨a1, a2⟩, ⟨b1', b2'⟩, ?_, ?_, A⟩
  · exact mul_right_cancel₀ (Real.cosh_pos _).ne' (a3.trans e4.symm)
  · rw [e1, e3] at e2
    have e5 : Real.sinh (l K D / i) = Real.sinh (l K1 B / i) * Real.exp (-(x / i)) :=
      mul_left_cancel₀ hi.ne' (by rw [e2]; ring)
    rw [← e5, show l K D / i = l D K / i from t.cong (ax.h1 _ _)]; exact b4

include t in
/-- The figure exists for every half chord s, short against x. -/
theorem fig_exists (hi : 0 < i) (hS : G.SPar) {s x : ℝ} (hs : 0 < s) (hx : 0 < x)
    (small : Real.cosh s < Real.exp (x / i)) : ∃ E M B N C D K, StripFig G l x E M B N C D ∧
      G.Col E M K ∧ (∀ U, G.Col E M U → G.Per U K B) ∧ G.Bet E K C ∧ K ≠ C ∧ l K B / i = s := by
  have n0 : ¬ G.Col Φ.O Φ.A0 Φ.E0 := Φ.nE
  obtain ⟨B1, p1, o1⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n0
  have nB1 : ¬ G.Col Φ.O Φ.A0 B1 := by obtain ⟨_, -, u⟩ := o1; exact u.1
  set K := Φ.O
  set M0 := Φ.A0
  have hKB1 := (ncne ax nB1).2.1
  obtain ⟨B, oB, eB⟩ := t.lay hKB1 hs
  have cB := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oB
  have nB : ¬ G.Col K M0 B := fun k => nB1 (c3 ax oB.1.symm (cll ax _ _) (by cp ax k) cB)
  have pB : ∀ U, G.Col K M0 U → G.Per U K B := fun U k => by
    have q1 : G.Per B K M0 := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1) hKB1.symm (by cp ax cB)
    exact per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q1) (ncne ax n0).1.symm k
  obtain ⟨N, h⟩ := bolyai_par_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 nB
  obtain ⟨E, M, -, -, cE, cM, c⟩ := corr37 ax h9 (S := Set.univ) h (.given trivial) (.given trivial)
    (.given trivial) (.given trivial)
  have hKM := (ncne ax n0).1
  have hEM := (ncne ax c.1.1).1
  have lin : ∀ {U}, G.Col E M U → G.Col K M0 U := fun {U} k =>
    c3 ax hEM (c3 ax hKM cE cM (cll ax _ _)) (c3 ax hKM cE cM (crr ax _ _)) k
  have cK : G.Col E M K := c3 ax hKM cE cM (cll ax _ _)
  have pK : ∀ U, G.Col E M U → G.Per U K B := fun U k => pB U (lin k)
  obtain ⟨oK, ex⟩ := corr_exp ax h9 Φ t hS c cK pK
  have hxi := div_pos hx hi
  obtain ⟨C, oC, eC⟩ := t.lay hEM hxi
  obtain ⟨D, oD, eD⟩ := t.lay c.1.2.1.symm hxi
  rw [div_left_inj₀ hi.ne'] at eC eD
  have lt : l E K / i < l E C / i := by
    rw [eC, ← Real.exp_lt_exp, ex, eB]; exact small
  have bK : G.Bet E K C := by
    rcases (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oK (out_symm oC)).2.2 with b | b
    · exact b
    · have := t.add b
      by_cases e : C = K
      · rw [e] at lt; exact absurd lt (lt_irrefl _)
      · linarith [t.pos e]
  exact ⟨E, M, B, N, C, D, K, ⟨c, oC, eC, oD, eD⟩, cK, pK, bK, fun e => by
    rw [e] at lt; exact lt_irrefl _ lt, eB⟩

include t in
/-- For a short half chord the inscribed and the circumscribed piece exist. -/
theorem pieces_exist (hi : 0 < i) (hS : G.SPar) {σ : P → P → ℝ} (al : ArcLaw G l σ i) {s x : ℝ}
    (hs : 0 < s) (hx : 0 < x) (small : Real.cosh s < Real.exp (x / i)) (s1 : Real.sinh s < 1) :
    (∃ E M B N C D K T0, StripFig G l x E M B N C D ∧ (G.Col E M K ∧ ∀ U, G.Col E M U → G.Per U K B) ∧
      (G.Bet E K C ∧ K ≠ C) ∧ G.Per E C T0 ∧ G.Out B T0 N ∧ σ E B = i * Real.sinh s) ∧
    ∃ E M B N C D K T0, StripFig G l x E M B N C D ∧ (G.Per T0 E M ∧ G.BolyaiPar T0 N E M ∧
      G.Out T0 B N ∧ G.Out T0 D N) ∧ (G.Col E M K ∧ ∀ U, G.Col E M U → G.Per U K D) ∧
      σ E B = i * Real.sinh s := by
  obtain ⟨E, M, B, N, C, D, K, f, cK, pK, bK, hKC, eK⟩ := fig_exists ax h9 Φ t hi hS hs hx small
  have e1 := al.half f.corr cK pK
  rw [eK] at e1
  have nB := f.corr.1.1
  have hKB : K ≠ B := fun e => nB (by rw [← e]; exact cK)
  have hEC := f.oC.1.symm
  have hEM := f.oC.2.1.symm
  have cC : G.Col E M C := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 f.oC; cp ax this
  constructor
  · obtain ⟨⟨N', M', bD, bC, c'⟩, e2⟩ := al.down hx f
    obtain ⟨K2, cK2, pK2⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c'.1.1
    have e3 := al.half c' cK2 pK2
    have y0 := LFrame.sinh_pos_of_pos hs
    have e5 : Real.sinh (l K2 D / i) = Real.sinh s * Real.exp (-(x / i)) :=
      mul_left_cancel₀ hi.ne' (by rw [← e3, e2, e1]; ring)
    have ex1 : Real.exp (-(x / i)) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith [div_pos hx hi]
    obtain ⟨T0, -, pT, cT, -, -, os⟩ := tangent_exists ax h9 Φ t hS c' cK2 pK2 (by
      rw [e5]; have := mul_lt_mul_of_pos_left ex1 y0; linarith)
    have hCM' := (ncne ax c'.1.1).1
    have pT' : G.Per E C T0 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pT) hCM'.symm
      (by cb ax bC)))
    have hCT : T0 ≠ C := fun e => by
      obtain ⟨_, -, u⟩ := os; exact u.1 (by rw [e]; exact cll ax _ _)
    -- t₀ is on the side of n of the line kb
    have h := bolyai_par_fwd ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 f.corr.1 f.oC bK hKC.symm
    have pC : ∀ U, G.Col E M U → G.Per U C T0 := fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pT' hEC
      (c3 ax hEM cC (cll ax _ _) k)
    have dis := perps_disjoint ax cK cC hKC hKB.symm hCT pK pC
    have o1 : G.OS K B C T0 := os_of_disjoint ax h9 (fun U k1 k2 => dis U (by cp ax k1) (by cp ax k2))
      (fun k => dis C (by cp ax k) (crr ax _ _)) (fun k => dis T0 (by cp ax k) (cll ax _ _))
    have o2 := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h).2 o1
    have nT : ¬ G.Col K B T0 := by obtain ⟨_, -, u⟩ := o2; exact u.1
    have nN : ¬ G.Col K B N := by obtain ⟨_, u, -⟩ := o2; exact u.1
    have cT2 : G.Col B N T0 := by
      have k1 : G.Col B N D := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 f.oD; cp ax this
      have k2 : G.Col B N N' := c3 ax f.oD.1.symm (cll ax _ _) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 f.oD) (Or.inl bD)
      exact c3 ax c'.1.2.1.symm (c3 ax f.corr.1.2.1.symm k1 k2 (cll ax _ _))
        (c3 ax f.corr.1.2.1.symm k1 k2 (crr ax _ _)) cT
    have oT : G.Out B T0 N := out_of_col ax.h3 ax.h4 ax.h6 ax.h7 (ncne ax nT).2.2.symm f.corr.1.2.1 (by cp ax cT2)
      (fun b => l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨nT, nN, B, crr ax _ _, b⟩ (os_symm o2))
    exact ⟨E, M, B, N, C, D, K, T0, f, ⟨cK, pK⟩, ⟨bK, hKC⟩, pT', oT, e1⟩
  · obtain ⟨T0, N1, pT, cT, cN1, h1, os⟩ := tangent_exists ax h9 Φ t hS f.corr cK pK (by rw [eK]; exact s1)
    -- b is on the side of m of the line et₀
    have nT : ¬ G.Col E M T0 := by obtain ⟨_, -, u⟩ := os; exact u.1
    have hET := (ncne ax nT).2.1
    obtain ⟨nBN, osB⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 f.corr.1
    have s := par_sum_lt ax h9 Φ hS f.corr.1
    have eA := Φ.ameas_conga ax (fun k => nBN (by cp ax k)) f.corr.2
    have a1 := ang_comm ax Φ (X := B) (Y := E) (Z := M) (fun k => nB (by cp ax k))
    have a2 := ang_right ax h9 Φ (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pT) hEM.symm hET.symm
    obtain ⟨-, nBT, iB⟩ := ang_between ax h9 Φ (O := E) (H := M) (N := B) (R := T0) nB nT os (by
      simp only [ang] at *; linarith [s, eA, a1, a2])
    have o1 : G.OS E T0 B M := inangle_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nT (by cp ax k)) (inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 iB)
      (fun k => nBT (by cp ax k))
    have o2 : G.OS E T0 B N1 := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o1 (os_symm (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h1).2)
    have nN1 : ¬ G.Col E T0 N1 := by obtain ⟨_, -, u⟩ := o2; exact u.1
    have nB2 : ¬ G.Col E T0 B := by obtain ⟨_, u, -⟩ := o2; exact u.1
    have hBT := (ncne ax nB2).2.2
    have oB : G.Out T0 B N1 := out_of_col ax.h3 ax.h4 ax.h6 ax.h7 hBT.symm h1.2.1 (by
      have := c3 ax f.corr.1.2.1.symm (cll ax _ _) cT cN1; exact this)
      (fun b => l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨nB2, nN1, T0, crr ax _ _, b⟩ o2)
    obtain ⟨N2, bN, hN2⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 T0 B
    have hN2T : N2 ≠ T0 := fun e => hBT (by rw [e] at bN; exact ax.h6 _ _ bN)
    have oN2 : G.Out T0 B N2 := ⟨hBT.symm, hN2T, Or.inl bN⟩
    have h2 := bolyai_par_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h1 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm oB) oN2)
    have h3 := bolyai_par_src ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 h2 (Or.inl bN) hN2
    have o3 := bolyai_par_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 f.corr.1 h3
    have bD : G.Bet T0 B D := bs ax (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm o3) (out_symm f.oD))
      (bs ax bN))
    have hDT : D ≠ T0 := fun e => hBT (by rw [e] at bD; exact ax.h6 _ _ bD)
    obtain ⟨⟨N', M', -, bC, c'⟩, -⟩ := al.down hx f
    have nD : ¬ G.Col E M D := fun k => by
      have k1 : G.Col B N D := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 f.oD; cp ax this
      exact bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 f.corr.1 k1 k
    obtain ⟨K2, cK2, pK2⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nD
    exact ⟨E, M, B, N2, C, D, K2, T0, ⟨corr_out_left ax h9 f.corr o3, f.oC, f.lC,
      out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 f.oD o3, f.lD⟩, ⟨pT, h2, oN2, out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hDT, hBT.symm, Or.inr bD⟩ oN2⟩,
      ⟨cK2, pK2⟩, e1⟩

include t hμ in
/-- **§32.V: the strip between two L-lines**: u = ri(1 − e^{−x/i}), without integration: every inscribed
figure is smaller, every circumscribed one greater, and no other number lies between them. -/
theorem strip_area (hi : 0 < i) (hS : G.SPar) {σ : P → P → ℝ} (al : ArcLaw G l σ i) {r x : ℝ}
    (hr : 0 < r) (hx : 0 < x) (u : ℝ) :
    StripArea G μ l σ r x u ↔ u = r * i * (1 - Real.exp (-(x / i))) := by
  set e := Real.exp (-(x / i)) with he
  have e0 : 0 < e := Real.exp_pos _
  have e1 : e < 1 := by rw [he, Real.exp_lt_one_iff]; linarith [div_pos hx hi]
  have i2 : 0 < i ^ 2 := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    have g := abs_pos.2 (sub_ne_zero.2 hne)
    set c := r / i with hc
    have c0 : 0 < c := div_pos hr hi
    have ex0 : 0 < x / i := div_pos hx hi
    obtain ⟨n, n0, n1, n2⟩ := cube_small (i ^ 2 * (2 * c ^ 3)) (c * (2 + 1 / (x / i))) g
    have np : (0:ℝ) < n := by exact_mod_cast n0
    set y := c / n with hy
    have y0 : 0 < y := div_pos c0 np
    have y1 : y * (2 + 1 / (x / i)) ≤ 1 := by rw [hy, div_mul_eq_mul_div, div_le_one np]; exact n1
    have y2 : y ≤ 1 / 2 := by
      have : 0 < y * (1 / (x / i)) := by positivity
      linarith
    have y3 : y ≤ x / i := by
      have : y * (1 / (x / i)) ≤ 1 := by linarith
      rwa [mul_one_div, div_le_one ex0] at this
    obtain ⟨s, hs, es⟩ := sinh_surj_pos y0
    -- the half chord is short enough
    have sm : Real.cosh s < Real.exp (x / i) := by
      have a := Real.cosh_sq s
      rw [es] at a
      have b := Real.add_one_le_exp (x / i)
      have d : Real.cosh s ^ 2 < (1 + y) ^ 2 := by rw [a]; linarith [show (1 + y) ^ 2 = y ^ 2 + 1 + 2 * y by ring]
      have := lt_of_pow_lt_pow_left₀ 2 (by linarith) d
      linarith
    obtain ⟨⟨E, M, B, N, C, D, K, T0, f, ⟨k1, k2⟩, ⟨k3, k4⟩, k5, k6, k7⟩,
      E', M', B', N', C', D', K', T', f', ⟨j1, j2, j3, j4⟩, ⟨j5, j6⟩, j7⟩ :=
      pieces_exist ax h9 Φ t hi hS al hs hx sm (by rw [es]; linarith)
    have sum : ∀ {X Y : P}, σ X Y = i * Real.sinh s → ∑ _k ∈ Finset.range n, σ X Y = r := by
      intro X Y h
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h, es, hy, hc]
      field_simp
    have a1 := h1 _ ⟨n, fun _ => E, fun _ => M, fun _ => B, fun _ => N, fun _ => C, fun _ => D,
      fun _ => K, fun _ => T0, fun _ _ => ⟨f, ⟨k1, k2⟩, ⟨k3, k4⟩, k5, k6⟩, sum k7, rfl⟩
    have a2 := h2 _ ⟨n, fun _ => E', fun _ => M', fun _ => B', fun _ => N', fun _ => C', fun _ => D',
      fun _ => K', fun _ => T', fun _ _ => ⟨f', ⟨j1, j2, j3, j4⟩, j5, j6⟩, sum j7, rfl⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a1 a2
    obtain ⟨g1, g2, z, z0, ez, ⟨p1, p2⟩, ⟨p3, p4⟩, p5, p6, p7⟩ :=
      in_strip ax h9 Φ t hμ hi hS al hx f k1 k2 k3 k4 k5 k6
    obtain ⟨w1, w2, v, v0, ev, ⟨q1, q2⟩, ⟨q3, q4⟩, q5, q6, q7⟩ :=
      out_strip ax h9 Φ t hμ hi hS al hx f' j1 j2 j3 j4 j5 j6
    have zy : z = y := by rw [← es]; exact mul_left_cancel₀ hi.ne' (ez.symm.trans k7)
    have vy : v = y := by rw [← es]; exact mul_left_cancel₀ hi.ne' (ev.symm.trans j7)
    rw [zy, ← he] at p6
    rw [zy] at p5
    rw [vy] at q5
    rw [vy, ← he] at q6
    rw [p7] at a1
    rw [q7] at a2
    have ye0 : 0 < y * e := mul_pos y0 e0
    have ye1 : y * e ≤ y := by
      have := mul_le_mul_of_nonneg_left e1.le y0.le; rwa [mul_one] at this
    have ye3 : (y * e) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ ye0.le ye1 3
    have low : y * (1 - e) - 2 * y ^ 3 ≤ g1 - g2 := by
      have b1 := (tan_est p1.le p2 y0.le p5).2 (by linarith)
      have b2 := (angle_of_sin p3 p4 p6 (by linarith)).2
      linarith
    have high : w1 - w2 ≤ y * (1 - e) + 2 * y ^ 3 := by
      have b1 := (angle_of_sin q1 q2 q5 y2).2
      have b2 := (tan_est q3.le q4 ye0.le q6).2 (by linarith)
      linarith
    have m1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low i2.le) np.le
    have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left high i2.le) np.le
    have f1 : (n:ℝ) * (i ^ 2 * (y * (1 - e))) = r * i * (1 - e) := by rw [hy, hc]; field_simp
    have f2 : (n:ℝ) * (i ^ 2 * (2 * y ^ 3)) = i ^ 2 * (2 * c ^ 3) / (n:ℝ) ^ 2 := by rw [hy]; field_simp
    have : |u - r * i * (1 - e)| ≤ i ^ 2 * (2 * c ^ 3) / (n:ℝ) ^ 2 := by
      rw [abs_le]; constructor <;> linarith [a1, a2, m1, m2, f1, f2]
    linarith [this, n2]
  · intro hu
    rw [hu]
    have form : ∀ z : ℝ, i ^ 2 * (z - z * e) = (i * z) * (i * (1 - e)) := fun z => by ring
    constructor
    · rintro a ⟨n, E, M, B, N, C, D, K, T0, h, sp, rfl⟩
      have b : ∀ k ∈ Finset.range n, μ (B k) (K k) (C k) + μ (B k) (C k) (T0 k) ≤
          σ (E k) (B k) * (i * (1 - e)) := fun k hk => by
        obtain ⟨f, ⟨k1, k2⟩, ⟨k3, k4⟩, k5, k6⟩ := h k hk
        obtain ⟨g1, g2, z, z0, ez, ⟨p1, p2⟩, ⟨p3, p4⟩, p5, p6, p7⟩ :=
          in_strip ax h9 Φ t hμ hi hS al hx f k1 k2 k3 k4 k5 k6
        rw [p7, ez, ← form]
        refine mul_le_mul_of_nonneg_left ?_ i2.le
        have b1 := (tan_est p1.le p2 z0.le p5).1
        have b2 := sin_le_self p3.le
        rw [p6] at b2
        linarith
      refine _root_.le_trans (Finset.sum_le_sum b) ?_
      rw [← Finset.sum_mul, sp]
      exact _root_.le_of_eq (by ring)
    · rintro a ⟨n, E, M, B, N, C, D, K, T0, h, sp, rfl⟩
      have b : ∀ k ∈ Finset.range n, σ (E k) (B k) * (i * (1 - e)) ≤
          μ (T0 k) (E k) (K k) + μ (T0 k) (K k) (D k) := fun k hk => by
        obtain ⟨f, ⟨j1, j2, j3, j4⟩, j5, j6⟩ := h k hk
        obtain ⟨g1, g2, z, z0, ez, ⟨p1, p2⟩, ⟨p3, p4⟩, p5, p6, p7⟩ :=
          out_strip ax h9 Φ t hμ hi hS al hx f j1 j2 j3 j4 j5 j6
        rw [p7, ez, ← form]
        refine mul_le_mul_of_nonneg_left ?_ i2.le
        have b1 := sin_le_self p1.le
        rw [p5] at b1
        have b2 := (tan_est p3.le p4 (mul_pos z0 e0).le p6).1
        linarith
      refine _root_.le_trans ?_ (Finset.sum_le_sum b)
      rw [← Finset.sum_mul, sp]
      exact _root_.le_of_eq (by ring)

omit ax h9 in
/-- **mabn = ri** (§32.V): as x grows the strip tends to ri. -/
theorem strip_limit {i r : ℝ} (hi : 0 < i) :
    Filter.Tendsto (fun x => r * i * (1 - Real.exp (-(x / i)))) Filter.atTop (nhds (r * i)) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x / i) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_div_const hi
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_sub 1 |>.const_mul (r * i)
  simpa using h2

end StripArea

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Arcs at the distance x** (§24): the arc cd cut off by the same axes is eb · e^{−x/i}. -/
theorem arcLen_down (hS : G.SPar) {i : ℝ}
    (hX : ∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i))
    {E M B N C D : P} (c : G.Corr B N E M) (bC : G.Bet E C M) (hCE : C ≠ E) (hCM : C ≠ M)
    (oD : G.Out B D N) (e : G.Cong E C B D) :
    L.arcLen ax hup hn C D =
      L.arcLen ax hup hn E B * Real.exp (-((L.amFrame ax).len ax E C / i)) := by
  have hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn := fun L' => L'.arcCont_S ax hup hn hS
  obtain ⟨P0, Q0, hPQ, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn E M B
  have hEM := (ncne ax c.1.1).1
  have hBE := (ncne ax c.1.1).2.1.symm
  let Lg : G.LFrame := ⟨E, M, P0, Q0, B, hPQ, hEM, h1, h2, ⟨Or.inr ⟨N, c⟩, h3⟩, hBE⟩
  have hx := hX Lg bC hCE hCM
  let U := Lg.shiftU ax hup hn C bC hCM
  -- the carried point is d
  have sp := Lg.carry_spec ax Lg.hE hCE.symm
  have ca := Lg.corr_of_ne ax Lg.hE Lg.hEA
  have o := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn ca.1 c.1
  have eD : Lg.carry ax C Lg.E = D := out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 sp.1 o) (out_symm oD)) (cong_trans ax.h1 ax.h2 sp.2 e)
  have cu := Lg.carry_E_in_unit ax hup hn bC hCE hCM
  have us := Lg.unitPt_spec ax hup hn bC hCM
  rw [eD] at cu
  have g1 : U.arc ax hup hn C D = U.alen ax hup hn D := by
    rw [U.arc_unit ax hup hn hArc cu.2]
    exact (U.alen_chord ax hup hn U (cong_refl ax.h1 ax.h2 _ _) cu.1).symm
  have g2 : U.arc ax hup hn E B = 1 := by
    rw [U.arc_congr ax hup hn hArc (cong_symm ax.h1 ax.h2 us.2.2.1)]
    change U.arc ax hup hn U.A U.E = 1
    rw [U.arc_unit ax hup hn hArc (show G.Le U.A U.E U.A U.E from le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _),
      ← U.alen_chord ax hup hn U (cong_refl ax.h1 ax.h2 _ _) (U.E_side ax), U.alen_unit ax hup hn]
  have k0 := U.arc_pos ax hup hn hArc (Ne.symm L.hEA)
  have b1 := L.arc_base ax hup hn hArc U C D
  have b2 := L.arc_base ax hup hn hArc U E B
  rw [g1] at b1
  rw [g2] at b2
  -- the ratio is e^{−x/i}
  have r1 : U.alen ax hup hn D = Real.exp (-((L.amFrame ax).len ax E C / i)) := by
    have r2 : Lg.ratio ax hup hn C bC hCM = U.alen ax hup hn D := by
      change U.alen ax hup hn (Lg.carry ax C Lg.E) = _
      rw [eD]
    have r3 : 1 / U.alen ax hup hn D = Real.exp ((L.amFrame ax).len ax E C / i) := by
      rw [← r2]; exact hx
    rw [Real.exp_neg, ← r3, one_div, inv_inv]
  rw [r1] at b1
  have h : L.arc ax hup hn C D =
      L.arc ax hup hn E B * Real.exp (-((L.amFrame ax).len ax E C / i)) := by
    refine mul_left_cancel₀ k0.ne' ?_
    rw [← b1, ← mul_assoc, ← b2, one_mul]
  unfold arcLen
  rw [h]; ring

/-- The length of the arcs of L-lines (§30) obeys the two laws used for the strip, in every plane. -/
theorem arcLaw (hS : G.SPar) {i : ℝ}
    (hX : ∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i))
    (hR : ∀ {K N B E : P}, G.CircFig K N B E → L.arcLen ax hup hn E B =
        i * ((Real.exp ((L.amFrame ax).len ax K B / i) -
          (Real.exp ((L.amFrame ax).len ax K B / i))⁻¹) / 2))
    {P0 Q0 : P} (hPQ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (h9 : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame)
    (t : Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i)) :
    ArcLaw (G.planeG P0 Q0) (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
      (fun X Y => L.arcLen ax hup hn X.1 Y.1) i := by
  have hT := plane_S ax hup hn hS hPQ Φ.nE
  constructor
  · intro E M B N K c cK pK
    obtain ⟨oK, -⟩ := corr_exp axT h9 Φ t hT c cK pK
    obtain ⟨M2, bM, hM2⟩ := extend_distinct axT.h1 axT.h2 axT.h3 axT.h4 axT.h6 axT.h7 axT.h8 E K
    have hM2E : M2 ≠ E := fun e => oK.1 (by rw [e] at bM; exact (axT.h6 _ _ bM).symm)
    have oM : (G.planeG P0 Q0).Out E M2 M := out_trans axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 ⟨hM2E, oK.1, Or.inr bM⟩ oK
    have h := bolyai_par_fwd axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 c.1 oM bM hM2.symm
    have cM2 : (G.planeG P0 Q0).Col E M M2 := by
      have := col_of_out axT.h3 axT.h4 axT.h6 axT.h7 oM; cp axT this
    have pB : G.Per M2.1 K.1 B.1 := per_of_T (pK M2 cM2)
    have par := par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ h
    have cs : (G.planeG P0 Q0).Corr E M B N :=
      ⟨bolyai_par_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 axT.h11 c.1, conga_symm axT.h1 axT.h2 c.2⟩
    have fig : G.CircFig K.1 M2.1 B.1 E.1 := ⟨pB, par.1, by
      have k : (G.planeG P0 Q0).Col K M2 E := by cb axT bM
      exact k, N.1, par, Or.inr ⟨M.1, par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ cs.1, (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).1 cs.2⟩⟩
    change L.arcLen ax hup hn E.1 B.1 = _
    rw [hR fig, Real.sinh_eq, Real.exp_neg]
  · intro x E M B N C D hx f
    have hCE := f.oC.1
    obtain ⟨M2, bM, hM2⟩ := extend_distinct axT.h1 axT.h2 axT.h3 axT.h4 axT.h6 axT.h7 axT.h8 E C
    have hM2E : M2 ≠ E := fun e => hCE (by rw [e] at bM; exact (axT.h6 _ _ bM).symm)
    have oM : (G.planeG P0 Q0).Out E M M2 := out_trans axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 (out_symm f.oC) ⟨hCE, hM2E, Or.inl bM⟩
    have c2 := corr_out axT f.corr oM
    have c3' : G.Corr B.1 N.1 E.1 M2.1 := ⟨par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ c2.1, (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).1 c2.2⟩
    have e : G.Cong E.1 C.1 B.1 D.1 := ((L.amFrame ax).cong_iff_len_eq ax).2 (f.lC.trans f.lD.symm)
    have oD := out_T.1 f.oD
    have h1 : C.1 ≠ E.1 := fun k => hCE (Subtype.ext k)
    have h2 : C.1 ≠ M2.1 := fun k => hM2 (Subtype.ext k)
    obtain ⟨N', c', -, bD⟩ := corr_shift ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c3' bM h1 h2 oD e
    have hN' := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 C.2 M2.2 D.2 c'.1
    refine ⟨⟨⟨N', hN'⟩, M2, bD, bM, par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 c'.1, (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 c'.2⟩, ?_⟩
    have := L.arcLen_down ax hup hn hS hX c3' bM h1 h2 oD e
    rw [show (L.amFrame ax).len ax E.1 C.1 = x from f.lC] at this
    exact this

/-- **Bolyai, Appendix §32, III and V: two areas bounded by curves**, "absque integratione".  In S let
i be the length of §30.  In every plane, for every area that is flat in the small (§43):
1. the figure cabdc (Fig. 12) over the segment ab = p, up to the curve at the distance q from it, has
   the area s = ½pi(e^{q/i} − e^{−q/i});
2. the strip cabdc (Fig. 9) between an arc ab = r of an L-line and the next L-line at the distance x
   has the area u = ri(1 − e^{−x/i});
3. as x grows, u tends to ri, Bolyai's mabn.
Each area is the one number between the inscribed and the circumscribed figures. -/
theorem bolyai_32_areas (hS : G.SPar) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (_ : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).AFrame)
        {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
          {X : P // G.Cong X P0 X Q0} → ℝ}, IsArea (G.planeG P0 Q0) μ →
        FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
        (∀ {p q : ℝ}, 0 < p → 0 < q → ∀ s : ℝ,
          EquiArea (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) p q s ↔
            s = p * i / 2 * (Real.exp (q / i) - Real.exp (-(q / i)))) ∧
        (∀ {r x : ℝ}, 0 < r → 0 < x → ∀ u : ℝ,
          StripArea (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
            (fun X Y => L.arcLen ax hup hn X.1 Y.1) r x u ↔
            u = r * i * (1 - Real.exp (-(x / i)))) ∧
        ∀ r : ℝ, Filter.Tendsto (fun x => r * i * (1 - Real.exp (-(x / i)))) Filter.atTop
          (nhds (r * i)) := by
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
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ {μ} m hf => ?_⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  have hT := plane_S ax hup hn hS hPQ Φ.nE
  have t := L.plane_trig ax hup hn axT h9 Φ hi h31
  have ar := area_unit axT h9 Φ hi t hT m hf
  have al := L.arcLaw ax hup hn hS hX hR hPQ axT h9 Φ t
  refine ⟨fun {p q} hp hq s => ?_, fun {r x} hr hx u => strip_area axT h9 Φ t ar hi hT al hr hx u,
    fun r => strip_limit hi⟩
  rw [equi_area axT h9 Φ t ar hi hT hp hq s, Real.sinh_eq]
  constructor <;> intro e <;> rw [e] <;> ring

end LFrame

end Tarski
end Bolyai.Absolute
