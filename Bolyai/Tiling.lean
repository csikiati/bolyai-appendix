import Bolyai.Hyperbolic

/-!
# Triangles, tiles and inscribed circles

Three things that are not in the *Appendix*, proved from `Hyperbolic.lean` alone.

* `exists_triangle`: any three angles with a sum less than π are the angles of a triangle (by
  `aaa` of only one, up to congruence);
* `exists_tile`: if 1/p + 1/q < 1/2, there is a regular p-gon with all its angles 2π/q: q of them
  fit around a corner.  Its side, its radius and its area are given;
* `incircle`: every triangle has an inscribed circle, with the radius r, tanh² r · sinh s = sinh
  (s − a) sinh (s − b) sinh (s − c), s half the sum of the sides.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai
namespace HypPlane

variable {P : Type*} (H : HypPlane P)

/-! ### Triangles with given angles -/

theorem cos_gap {α β γ : ℝ} (a0 : 0 < α) (b0 : 0 < β) (c0 : 0 < γ) (h : α + β + γ < Real.pi) :
    Real.sin β * Real.sin γ < Real.cos α + Real.cos β * Real.cos γ := by
  have k := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ β + γ by linarith)
    (show Real.pi - α ≤ Real.pi by linarith) (show β + γ < Real.pi - α by linarith)
  rw [Real.cos_pi_sub, Real.cos_add] at k
  linarith

/-- From the second law of cosines at the three corners back to the first. -/
theorem tri_alg {x y z b c A B C SA SB SC : ℝ} (sA : 0 < SA) (sB : 0 < SB) (sC : 0 < SC) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (pA : SA ^ 2 + A ^ 2 = 1) (pB : SB ^ 2 + B ^ 2 = 1) (pC : SC ^ 2 + C ^ 2 = 1)
    (yb : y ^ 2 = b ^ 2 + 1) (zc : z ^ 2 = c ^ 2 + 1) (hx : x * (SB * SC) = A + B * C)
    (hy : y * (SA * SC) = B + A * C) (hz : z * (SA * SB) = C + A * B) : x = z * y - c * b * A := by
  have q : (b * SC * SA) ^ 2 = (c * SB * SA) ^ 2 := by
    linear_combination -SA ^ 2 * SC ^ 2 * yb + SA ^ 2 * SB ^ 2 * zc + (y * SA * SC + B + A * C) * hy
      - (z * SA * SB + C + A * B) * hz - (B ^ 2 - C ^ 2) * pA - SA ^ 2 * (pC - pB)
  have e : b * SC = c * SB := mul_right_cancel₀ sA.ne' (sq_inj (by positivity) (by positivity) q)
  refine mul_left_cancel₀ (show SA ^ 2 * (SB * SC) ≠ 0 by positivity) ?_
  linear_combination SA ^ 2 * hx - z * SA * SB * hy - (B + A * C) * hz - A * b * SC * SA ^ 2 * e
    + A * (-SA ^ 2 * SC ^ 2 * yb + (y * SA * SC + B + A * C) * hy) + (-A * SC ^ 2 + A + B * C) * pA
    + (A ^ 3 - A) * pC

/-- **Any three angles with a sum less than π are the angles of a triangle.** -/
theorem exists_triangle {α β γ : ℝ} (a0 : 0 < α) (b0 : 0 < β) (c0 : 0 < γ) (h : α + β + γ < Real.pi) :
    ∃ A B C, H.Tri A B C ∧ H.angle B A C = α ∧ H.angle A B C = β ∧ H.angle A C B = γ := by
  have sA := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have sB := Real.sin_pos_of_pos_of_lt_pi b0 (by linarith)
  have sC := Real.sin_pos_of_pos_of_lt_pi c0 (by linarith)
  have pA := Real.sin_sq_add_cos_sq α
  have pB := Real.sin_sq_add_cos_sq β
  have pC := Real.sin_sq_add_cos_sq γ
  obtain ⟨a, ha, ea⟩ := exists_cosh ((one_lt_div (mul_pos sB sC)).2 (cos_gap a0 b0 c0 h))
  obtain ⟨b, hb, eb⟩ := exists_cosh ((one_lt_div (mul_pos sA sC)).2 (cos_gap b0 a0 c0 (by linarith)))
  obtain ⟨c, hc, ec⟩ := exists_cosh ((one_lt_div (mul_pos sA sB)).2 (cos_gap c0 a0 b0 (by linarith)))
  rw [eq_div_iff (mul_pos sB sC).ne'] at ea
  rw [eq_div_iff (mul_pos sA sC).ne'] at eb
  rw [eq_div_iff (mul_pos sA sB).ne'] at ec
  have sa := (Real.sinh_pos_iff.2 ha).le
  have sb := (Real.sinh_pos_iff.2 hb).le
  have sc := (Real.sinh_pos_iff.2 hc).le
  have l1 := tri_alg sA sB sC sb sc pA pB pC (Real.cosh_sq b) (Real.cosh_sq c) ea eb ec
  have l2 := tri_alg sB sA sC sa sc pB pA pC (Real.cosh_sq a) (Real.cosh_sq c) eb ea
    (by linear_combination ec)
  have l3 := tri_alg sC sA sB sa sb pC pA pB (Real.cosh_sq a) (Real.cosh_sq b) ec
    (by linear_combination ea) (by linear_combination eb)
  obtain ⟨A, -⟩ := H.exists_tri
  obtain ⟨pt, hr, hd, -⟩ := H.polar A
  have e := hd c 0 b α
  rw [zero_sub, Real.cos_neg, ← l1] at e
  have dB := hr c 0 hc.le
  have dC := hr b α hb.le
  have dBC := cosh_inj_nonneg (H.d_nonneg _ _) ha.le e
  obtain ⟨n, t1⟩ := H.cos_law_conv (A := A) (B := pt c 0) (C := pt b α) a0 (by linarith)
    (by rw [dB]; exact hc) (by rw [dC]; exact hb) (by rw [dB, dC, dBC]; exact l1)
  obtain ⟨-, t2⟩ := H.cos_law_conv (A := pt c 0) (B := A) (C := pt b α) b0 (by linarith)
    (by rw [H.d_comm, dB]; exact hc) (by rw [dBC]; exact ha)
    (by rw [H.d_comm (pt c 0) A, dB, dC, dBC]; exact l2)
  obtain ⟨-, t3⟩ := H.cos_law_conv (A := pt b α) (B := A) (C := pt c 0) c0 (by linarith)
    (by rw [H.d_comm, dC]; exact hb) (by rw [H.d_comm, dBC]; exact ha)
    (by rw [H.d_comm (pt b α) A, H.d_comm (pt b α) (pt c 0), dB, dC, dBC]; exact l3)
  exact ⟨A, pt c 0, pt b α, n, t1, t2, t3⟩

/-! ### Regular tiles -/

/-- **The tile {p, q}.**  If 1/p + 1/q < 1/2, there is around every point O a regular p-gon with the corners
V 0, V 1, …, V p = V 0 and all its angles 2π/q.  Its radius R and its side s are given by
cosh R = cot (π/p) cot (π/q) and cosh (s/2) = cos (π/p) / sin (π/q), and its area is (p − 2)π − p · 2π/q. -/
theorem exists_tile (O : P) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : 1 / (p : ℝ) + 1 / (q : ℝ) < 1 / 2) :
    ∃ (V : ℤ → P) (R s : ℝ), 0 < R ∧ 0 < s ∧
      Real.cosh R * (Real.sin (Real.pi / p) * Real.sin (Real.pi / q)) = Real.cos (Real.pi / p) * Real.cos (Real.pi / q) ∧
      Real.cosh (s / 2) * Real.sin (Real.pi / q) = Real.cos (Real.pi / p) ∧
      -- the corners come back after p steps, and not before
      (∀ j k, V j = V k ↔ (p : ℤ) ∣ j - k) ∧
      -- on a circle around O, with equal sides
      (∀ k, H.d O (V k) = R) ∧ (∀ k, H.d (V k) (V (k + 1)) = s) ∧
      -- the angles at the corners
      (∀ k, H.Tri (V k) (V (k - 1)) (V (k + 1)) ∧ H.angle (V (k - 1)) (V k) (V (k + 1)) = 2 * Real.pi / q) ∧
      -- the p triangles around O
      (∀ k, H.Tri O (V k) (V (k + 1)) ∧ H.angle (V k) O (V (k + 1)) = 2 * Real.pi / p ∧
        H.angle O (V k) (V (k + 1)) = Real.pi / q ∧ H.angle O (V (k + 1)) (V k) = Real.pi / q) ∧
      -- the area
      ∑ k ∈ Finset.range p, H.area O (V k) (V (k + 1)) = (p - 2) * Real.pi - p * (2 * Real.pi / q) := by
  have pi0 := Real.pi_pos
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨a, ha⟩ : ∃ a, a = Real.pi / p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.pi / q := ⟨_, rfl⟩
  have hap : a * p = Real.pi := by rw [ha]; exact div_mul_cancel₀ _ p0.ne'
  have a0 : 0 < a := by rw [ha]; exact div_pos pi0 p0
  have b0 : 0 < b := by rw [hb]; exact div_pos pi0 q0
  have ab : a + b < Real.pi / 2 := by
    have k := mul_lt_mul_of_pos_left h pi0
    have e : Real.pi * (1 / (p : ℝ) + 1 / (q : ℝ)) = a + b := by rw [ha, hb]; ring
    rw [e] at k
    linarith
  rw [show 2 * Real.pi / (q : ℝ) = 2 * b by rw [hb]; ring, show 2 * Real.pi / (p : ℝ) = 2 * a by rw [ha]; ring,
    ← ha, ← hb]
  clear ha hb
  have sa := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have sb := Real.sin_pos_of_pos_of_lt_pi b0 (by linarith)
  have pa := Real.sin_sq_add_cos_sq a
  have pb := Real.sin_sq_add_cos_sq b
  have g1 : Real.sin a * Real.sin b < Real.cos a * Real.cos b := by
    have k := Real.cos_pos_of_mem_Ioo (x := a + b) ⟨by linarith, by linarith⟩
    rw [Real.cos_add] at k
    linarith
  have g2 : Real.sin b < Real.cos a := by
    have k := Real.cos_lt_cos_of_nonneg_of_le_pi a0.le (show Real.pi / 2 - b ≤ Real.pi by linarith)
      (show a < Real.pi / 2 - b by linarith)
    rwa [Real.cos_pi_div_two_sub] at k
  obtain ⟨R, R0, eR⟩ := exists_cosh ((one_lt_div (mul_pos sa sb)).2 g1)
  obtain ⟨t, t0, et⟩ := exists_cosh ((one_lt_div sb).2 g2)
  rw [eq_div_iff (mul_pos sa sb).ne'] at eR
  rw [eq_div_iff sb.ne'] at et
  have sR := Real.sinh_pos_iff.2 R0
  have st := Real.sinh_pos_iff.2 t0
  have qR := Real.cosh_sq R
  have qt := Real.cosh_sq t
  -- half a side, seen from O
  have K1 : Real.cosh t ^ 2 = 1 + Real.sinh R ^ 2 * Real.sin a ^ 2 := by
    refine mul_right_cancel₀ (pow_pos sb 2).ne' ?_
    linear_combination (Real.cosh t * Real.sin b + Real.cos a) * et
      + Real.sin a ^ 2 * Real.sin b ^ 2 * qR
      - (Real.cosh R * (Real.sin a * Real.sin b) + Real.cos a * Real.cos b) * eR
      - Real.cos a ^ 2 * pb + Real.sin b ^ 2 * pa
  have K2 : Real.sinh t = Real.sinh R * Real.sin a :=
    sq_inj st.le (mul_pos sR sa).le (by linear_combination K1 - qt)
  have K3 : Real.cosh R * Real.sin a = Real.cosh t * Real.cos b :=
    mul_right_cancel₀ sb.ne' (by linear_combination eR - Real.cos b * et)
  have W1 : Real.cosh (2 * t) = 1 + 2 * Real.sinh R ^ 2 * Real.sin a ^ 2 := by
    rw [Real.cosh_two_mul]; linear_combination 2 * K1 - qt
  have W2 := Real.cosh_sq (2 * t)
  have W3 : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := Real.sinh_two_mul t
  have c2 := Real.cos_two_mul a
  have S1 : Real.cosh R * Real.cosh R - Real.sinh R * Real.sinh R * Real.cos (2 * a) = Real.cosh (2 * t) := by
    rw [W1, c2]; linear_combination qR - 2 * Real.sinh R ^ 2 * pa
  have S2 : Real.cosh R * Real.cosh R - Real.sinh R * Real.sinh R * Real.cos (2 * (2 * a)) =
      Real.cosh (2 * t) * Real.cosh (2 * t) - Real.sinh (2 * t) * Real.sinh (2 * t) * Real.cos (2 * b) := by
    have l : Real.cosh R * Real.cosh R - Real.sinh R * Real.sinh R * Real.cos (2 * (2 * a)) =
        1 + 8 * Real.sinh R ^ 2 * Real.sin a ^ 2 * Real.cos a ^ 2 := by
      rw [Real.cos_two_mul (2 * a), c2]; linear_combination qR - 8 * Real.sinh R ^ 2 * Real.cos a ^ 2 * pa
    have r : Real.cosh (2 * t) * Real.cosh (2 * t) - Real.sinh (2 * t) * Real.sinh (2 * t) * Real.cos (2 * b) =
        1 + 8 * Real.sinh R ^ 2 * Real.sin a ^ 2 * (Real.sin b ^ 2 * (1 + Real.sinh R ^ 2 * Real.sin a ^ 2)) := by
      rw [Real.cos_two_mul b]
      linear_combination (2 * Real.cos b ^ 2 - 1) * W2 - 2 * (Real.cosh (2 * t) ^ 2 - 1) * pb
        + 2 * Real.sin b ^ 2 * (Real.cosh (2 * t) + 1 + 2 * Real.sinh R ^ 2 * Real.sin a ^ 2) * W1
    rw [l, r, ← K1]
    linear_combination -8 * Real.sinh R ^ 2 * Real.sin a ^ 2 * (Real.cosh t * Real.sin b + Real.cos a) * et
  have S3 : Real.cosh R = Real.cosh R * Real.cosh (2 * t) - Real.sinh R * Real.sinh (2 * t) * Real.cos b := by
    rw [W1, W3, K2]; linear_combination -2 * Real.sinh R ^ 2 * Real.sin a * K3
  obtain ⟨pt, hr, hd, -⟩ := H.polar O
  obtain ⟨V, hV⟩ : ∃ V : ℤ → P, ∀ k : ℤ, V k = pt R ((k : ℝ) * (2 * a)) := ⟨_, fun _ => rfl⟩
  have dd : ∀ j k : ℤ, Real.cosh (H.d (V j) (V k)) = Real.cosh R * Real.cosh R -
      Real.sinh R * Real.sinh R * Real.cos ((j : ℝ) * (2 * a) - (k : ℝ) * (2 * a)) := fun j k => by
    rw [hV, hV, hd]
  have dO : ∀ k, H.d O (V k) = R := fun k => by rw [hV]; exact hr R _ R0.le
  have t2 : 0 < 2 * t := by linarith
  have side : ∀ k, H.d (V k) (V (k + 1)) = 2 * t := fun k => by
    refine cosh_inj_nonneg (H.d_nonneg _ _) t2.le ?_
    rw [dd, ← S1, show (k : ℝ) * (2 * a) - ((k + 1 : ℤ) : ℝ) * (2 * a) = -(2 * a) by push_cast; ring, Real.cos_neg]
  have side' : ∀ k, H.d (V k) (V (k - 1)) = 2 * t := fun k => by
    have e := side (k - 1)
    rw [sub_add_cancel] at e
    rw [H.d_comm]; exact e
  have cen : ∀ k, H.Tri O (V k) (V (k + 1)) ∧ H.angle (V k) O (V (k + 1)) = 2 * a ∧
      H.angle O (V k) (V (k + 1)) = b ∧ H.angle O (V (k + 1)) (V k) = b := fun k => by
    obtain ⟨n, t1⟩ := H.cos_law_conv (A := O) (B := V k) (C := V (k + 1)) (α := 2 * a) (by linarith) (by linarith)
      (by rw [dO]; exact R0) (by rw [dO]; exact R0) (by rw [dO, dO, side]; exact S1.symm)
    obtain ⟨-, t2'⟩ := H.cos_law_conv (A := V k) (B := O) (C := V (k + 1)) b0 (by linarith)
      (by rw [H.d_comm, dO]; exact R0) (by rw [side]; exact t2)
      (by rw [H.d_comm (V k) O, dO, dO, side]; exact S3)
    obtain ⟨-, t3⟩ := H.cos_law_conv (A := V (k + 1)) (B := O) (C := V k) b0 (by linarith)
      (by rw [H.d_comm, dO]; exact R0) (by rw [H.d_comm, side]; exact t2)
      (by rw [H.d_comm (V (k + 1)) O, H.d_comm (V (k + 1)) (V k), dO, dO, side]; exact S3)
    exact ⟨n, t1, t2', t3⟩
  refine ⟨V, R, 2 * t, R0, t2, eR, ?_, fun j k => ⟨fun e => ?_, ?_⟩, dO, side, fun k => ?_, cen, ?_⟩
  · rw [show 2 * t / 2 = t by ring]; exact et
  · have k1 := dd j k
    rw [e, H.d_self, Real.cosh_zero] at k1
    have c1 : Real.cos ((j : ℝ) * (2 * a) - (k : ℝ) * (2 * a)) = 1 :=
      mul_left_cancel₀ (mul_pos sR sR).ne' (by linear_combination qR + k1)
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 c1
    refine ⟨n, ?_⟩
    have r : (j : ℝ) - k = p * n := mul_right_cancel₀ (show 2 * a ≠ 0 from (mul_pos two_pos a0).ne')
      (by linear_combination -hn - 2 * (n : ℝ) * hap)
    exact_mod_cast r
  · rintro ⟨n, hn⟩
    have r : (j : ℝ) - k = p * n := by exact_mod_cast hn
    have c1 : Real.cos ((j : ℝ) * (2 * a) - (k : ℝ) * (2 * a)) = 1 :=
      (Real.cos_eq_one_iff _).2 ⟨n, by linear_combination -(2 * a) * r - 2 * (n : ℝ) * hap⟩
    refine H.d_eq_zero.1 (cosh_inj_nonneg (H.d_nonneg _ _) le_rfl ?_)
    rw [dd, c1, Real.cosh_zero]; linear_combination qR
  · refine H.cos_law_conv (by linarith) (by linarith) (by rw [side']; exact t2) (by rw [side]; exact t2) ?_
    rw [side' k, side k, dd (k - 1) (k + 1), ← S2,
      show ((k - 1 : ℤ) : ℝ) * (2 * a) - ((k + 1 : ℤ) : ℝ) * (2 * a) = -(2 * (2 * a)) by push_cast; ring,
      Real.cos_neg]
  · have ar : ∀ k : ℤ, H.area O (V k) (V (k + 1)) = Real.pi - 2 * a - 2 * b := fun k => by
      obtain ⟨n, t1, t2', t3⟩ := cen k
      rw [H.area_eq n, t1, t2', t3]; ring
    rw [Finset.sum_congr rfl fun (k : ℕ) _ => ar k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linear_combination -2 * hap

/-! ### The inscribed circle -/

/-- The circle around I with the radius r touches the side bc in the point D: D is on it, and every other point of
the side is outside. -/
def Touches (I : P) (r : ℝ) (D B C : P) : Prop :=
  H.G.Bet B D C ∧ H.d I D = r ∧ ∀ X, H.G.Bet B X C → X ≠ D → r < H.d I X

theorem touches_of {I B C : P} {r y z : ℝ} (r0 : 0 < r) (y0 : 0 < y) (z0 : 0 < z) (hBC : H.d B C = y + z)
    (hB : Real.cosh (H.d I B) = Real.cosh r * Real.cosh y)
    (hC : Real.cosh (H.d I C) = Real.cosh r * Real.cosh z) : ∃ D, H.Touches I r D B C ∧ H.d B D = y := by
  have s0 : Real.sinh (y + z) ≠ 0 := (Real.sinh_pos_iff.2 (add_pos y0 z0)).ne'
  have key : ∀ X, H.G.Bet B X C → Real.cosh (H.d I X) = Real.cosh r * Real.cosh (H.d B X - y) := fun X b => by
    have k := H.stewart I b
    have a := H.d_add b
    have v : H.d X C = y + z - H.d B X := by linarith
    rw [hB, hC, hBC, v] at k
    refine mul_right_cancel₀ s0 (k.trans ?_)
    rw [Real.sinh_sub, Real.cosh_sub, Real.sinh_add, Real.cosh_add]
    linear_combination -(Real.cosh r * Real.cosh z * Real.sinh (H.d B X)) * Real.cosh_sq y
  obtain ⟨D, b, dD, dDC⟩ := H.exists_on_side y0.le z0.le hBC
  refine ⟨D, ⟨b, ?_, fun X bX ne => ?_⟩, dD⟩
  · refine cosh_inj_nonneg (H.d_nonneg _ _) r0.le ?_
    rw [key D b, dD, sub_self, Real.cosh_zero, mul_one]
  · have u : H.d B X - y ≠ 0 := fun e => ne (H.d_eq_zero.1 (by
      have k := H.stewart D bX
      have a := H.d_add bX
      have e1 : H.d B X = y := by linarith
      have e2 : H.d X C = z := by linarith
      rw [H.d_comm D B, dD, dDC, e1, e2, hBC] at k
      rw [H.d_comm]
      refine cosh_inj_nonneg (H.d_nonneg _ _) le_rfl (mul_right_cancel₀ s0 (k.trans ?_))
      rw [Real.cosh_zero, Real.sinh_add]; ring))
    have l : Real.cosh r < Real.cosh (H.d I X) := by
      rw [key X bX]
      have k := mul_lt_mul_of_pos_left (Real.one_lt_cosh.2 u) (Real.cosh_pos r)
      rwa [mul_one] at k
    have k := Real.cosh_lt_cosh.1 l
    rwa [abs_of_nonneg r0.le, abs_of_nonneg (H.d_nonneg _ _)] at k

/-- **The inscribed circle**, with its radius. -/
theorem incircle {A B C : P} (n : H.Tri A B C) : ∃ I D E F r, 0 < r ∧
    H.Touches I r D B C ∧ H.Touches I r E C A ∧ H.Touches I r F A B ∧
    ∀ s, s = (H.d B C + H.d C A + H.d A B) / 2 →
      Real.tanh r ^ 2 * Real.sinh s = Real.sinh (s - H.d B C) * Real.sinh (s - H.d C A) * Real.sinh (s - H.d A B) := by
  -- the pieces x, y, z of the sides
  have n1 := H.d_triangle_lt n
  have n2 := H.d_triangle_lt n.swap
  have n3 := H.d_triangle_lt n.flip
  rw [H.d_comm B A] at n2
  rw [H.d_comm C B] at n3
  obtain ⟨x, hx⟩ : ∃ x, x = (H.d A B + H.d A C - H.d B C) / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (H.d A B + H.d B C - H.d A C) / 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (H.d A C + H.d B C - H.d A B) / 2 := ⟨_, rfl⟩
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have z0 : 0 < z := by linarith
  have dAB : H.d A B = x + y := by linarith
  have dAC : H.d A C = x + z := by linarith
  have dBC : H.d B C = y + z := by linarith
  have sx := Real.sinh_pos_iff.2 x0
  have sy := Real.sinh_pos_iff.2 y0
  have sz := Real.sinh_pos_iff.2 z0
  have cx := Real.cosh_pos x
  have cy := Real.cosh_pos y
  have cz := Real.cosh_pos z
  have qx := Real.cosh_sq x
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sinh (x + y + z) := ⟨_, rfl⟩
  have eσ : σ = Real.sinh x * Real.cosh y * Real.cosh z + Real.cosh x * Real.sinh y * Real.cosh z +
      Real.cosh x * Real.cosh y * Real.sinh z + Real.sinh x * Real.sinh y * Real.sinh z := by
    rw [hσ, Real.sinh_add, Real.sinh_add, Real.cosh_add]; ring
  obtain ⟨N, hN⟩ : ∃ N, N = Real.sinh x * Real.sinh y * Real.sinh z := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; positivity
  have Nσ : 0 < σ - N := by
    have e : σ - N = Real.sinh x * Real.cosh y * Real.cosh z + Real.cosh x * Real.sinh y * Real.cosh z +
        Real.cosh x * Real.cosh y * Real.sinh z := by rw [eσ, hN]; ring
    rw [e]; positivity
  have σ0 : 0 < σ := by linarith
  -- the radius
  obtain ⟨r, r0, er⟩ := exists_cosh (y := √(σ / (σ - N))) (by
    rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div Nσ]; linarith)
  have W : Real.cosh r ^ 2 * (σ - N) = σ := by
    rw [er, Real.sq_sqrt (div_pos σ0 Nσ).le]; exact div_mul_cancel₀ _ Nσ.ne'
  have r1 : 1 < Real.cosh r := Real.one_lt_cosh.2 r0.ne'
  have x1 : 1 < Real.cosh x := Real.one_lt_cosh.2 x0.ne'
  obtain ⟨ρ, ρ0, eρ⟩ := exists_cosh (y := Real.cosh r * Real.cosh x) (by
    have k := mul_pos (sub_pos.2 r1) (sub_pos.2 x1)
    linarith)
  have sρ := Real.sinh_pos_iff.2 ρ0
  have qρ := Real.cosh_sq ρ
  rw [eρ] at qρ
  -- half the angle at a
  obtain ⟨m, hm⟩ : ∃ m, m = Real.cos (H.angle B A C / 2) := ⟨_, rfl⟩
  have m0 : 0 < m := by
    rw [hm]
    have k1 := H.angle_pos n.swap
    have k2 := H.angle_lt_pi n.swap
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cm : Real.cos (H.angle B A C) = 2 * m ^ 2 - 1 := by
    rw [hm, ← Real.cos_two_mul]; congr 1; ring
  have c := H.cos_law n
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.sinh (x + y) * Real.sinh (x + z) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by
    rw [hQ]; exact mul_pos (Real.sinh_pos_iff.2 (add_pos x0 y0)) (Real.sinh_pos_iff.2 (add_pos x0 z0))
  have Q1 : Q = Real.sinh x * σ + Real.sinh y * Real.sinh z := by
    rw [hQ, eσ, Real.sinh_add, Real.sinh_add]
    linear_combination Real.sinh y * Real.sinh z * qx
  have Q2 : m ^ 2 * Q = Real.sinh x * σ := by
    have k : Real.cosh (y + z) = Real.cosh (x + y) * Real.cosh (x + z) - Q * (2 * m ^ 2 - 1) := by
      rw [hQ, ← cm, ← dAB, ← dAC, ← dBC]; exact c
    have k2 : Real.cosh (x + y) * Real.cosh (x + z) - Real.cosh (y + z) =
        Real.sinh x * σ - Real.sinh y * Real.sinh z := by
      rw [eσ, Real.cosh_add, Real.cosh_add, Real.cosh_add]
      linear_combination Real.cosh y * Real.cosh z * qx
    linarith
  have key : m * Real.sinh ρ = Real.cosh r * Real.sinh x := by
    refine sq_inj (mul_pos m0 sρ).le (mul_pos (Real.cosh_pos r) sx).le ?_
    have k : Real.sinh ρ ^ 2 * σ = Real.cosh r ^ 2 * Real.sinh x * Q := by
      rw [Q1]
      linear_combination -σ * qρ + Real.cosh r ^ 2 * σ * qx + W + Real.cosh r ^ 2 * hN
    refine mul_right_cancel₀ (mul_pos σ0 Q0).ne' ?_
    linear_combination Real.sinh ρ ^ 2 * σ * Q2 + Real.sinh x * σ * k
  -- the centre, in polar coordinates around a
  obtain ⟨pt, hr, hd, hs⟩ := H.polar A
  obtain ⟨θ, hB⟩ := hs B
  obtain ⟨φ, hC⟩ := hs C
  have cd : Real.cos (θ - φ) = Real.cos (H.angle B A C) := by
    have k := hd (H.d A B) θ (H.d A C) φ
    rw [hB, hC, c] at k
    obtain ⟨hAB, hAC, -⟩ := Absolute.Tarski.ncne H.ax n
    exact mul_left_cancel₀ (mul_pos (Real.sinh_pos_iff.2 (H.d_pos hAB)) (Real.sinh_pos_iff.2 (H.d_pos hAC))).ne'
      (by linarith)
  obtain ⟨ψ, h1, h2⟩ : ∃ ψ, Real.cos (ψ - θ) = m ∧ Real.cos (ψ - φ) = m := by
    have k : (Real.cos ((θ - φ) / 2) - m) * (Real.cos ((θ - φ) / 2) + m) = 0 := by
      have k1 := Real.cos_two_mul ((θ - φ) / 2)
      rw [show 2 * ((θ - φ) / 2) = θ - φ by ring, cd, cm] at k1
      linear_combination -k1 / 2
    rcases mul_eq_zero.1 k with k | k
    · refine ⟨(θ + φ) / 2, ?_, ?_⟩
      · rw [show (θ + φ) / 2 - θ = -((θ - φ) / 2) by ring, Real.cos_neg]; linarith
      · rw [show (θ + φ) / 2 - φ = (θ - φ) / 2 by ring]; linarith
    · refine ⟨(θ + φ) / 2 + Real.pi, ?_, ?_⟩
      · rw [show (θ + φ) / 2 + Real.pi - θ = -((θ - φ) / 2) + Real.pi by ring, Real.cos_add_pi, Real.cos_neg]
        linarith
      · rw [show (θ + φ) / 2 + Real.pi - φ = (θ - φ) / 2 + Real.pi by ring, Real.cos_add_pi]; linarith
  have iA : Real.cosh (H.d (pt ρ ψ) A) = Real.cosh r * Real.cosh x := by
    rw [H.d_comm, hr ρ ψ ρ0.le, eρ]
  have iB : Real.cosh (H.d (pt ρ ψ) B) = Real.cosh r * Real.cosh y := by
    have k := hd ρ ψ (H.d A B) θ
    rw [hB, h1, dAB, eρ, Real.cosh_add, Real.sinh_add] at k
    rw [k]
    linear_combination -(Real.sinh x * Real.cosh y + Real.cosh x * Real.sinh y) * key + Real.cosh r * Real.cosh y * qx
  have iC : Real.cosh (H.d (pt ρ ψ) C) = Real.cosh r * Real.cosh z := by
    have k := hd ρ ψ (H.d A C) φ
    rw [hC, h2, dAC, eρ, Real.cosh_add, Real.sinh_add] at k
    rw [k]
    linear_combination -(Real.sinh x * Real.cosh z + Real.cosh x * Real.sinh z) * key + Real.cosh r * Real.cosh z * qx
  obtain ⟨D, tD, -⟩ := H.touches_of r0 y0 z0 dBC iB iC
  obtain ⟨E, tE, -⟩ := H.touches_of r0 z0 x0 (show H.d C A = z + x by rw [H.d_comm, dAC]; ring) iC iA
  obtain ⟨F, tF, -⟩ := H.touches_of r0 x0 y0 dAB iA iB
  refine ⟨pt ρ ψ, D, E, F, r, r0, tD, tE, tF, fun s hs => ?_⟩
  rw [H.d_comm C A, dAB, dAC, dBC] at hs ⊢
  have e : s = x + y + z := by linarith
  rw [e, show x + y + z - (y + z) = x by ring, show x + y + z - (x + z) = y by ring,
    show x + y + z - (x + y) = z by ring, ← hσ, ← hN, Real.tanh_eq_sinh_div_cosh, div_pow, div_mul_eq_mul_div,
    div_eq_iff (pow_pos (Real.cosh_pos r) 2).ne']
  linear_combination -σ * Real.cosh_sq r + W

end HypPlane
end Bolyai
