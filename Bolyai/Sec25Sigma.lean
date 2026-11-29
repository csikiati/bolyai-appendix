import Mathlib

/-!
# Bolyai János, Appendix (1832), §25 — the Σ case left unstated

§25 (absolute sine law): in any rectilinear triangle the circumferences with the
sides as radii are as the sines of the opposite angles.

Bolyai's proof, for a right angle at b: erect am ⊥ plane bac, draw bn, cp ||| am, and cut
with the F-surface of cp through c; it meets am in e and bn in d. On F (§21) the
L-triangle ced gives  ec : dc = 1 : sin cab.  Then he uses §18 — *plane sections of F
are circles*, an S-only result — to get  ○ec : ○dc = ○ac : ○bc.

In Σ that step is never written down. This file writes it down:

* Part 1 — in Σ, F is the plane through c perpendicular to the common direction v of
  the parallels (§16). Since am ⊥ plane bac, that plane contains a and b, so the
  feet e and d ARE a and b: the triangle ced is the triangle cab itself.
* Part 2 — then §25 is the ordinary Euclidean sine law for a right triangle,
  with ○r = 2πr.

Points are vectors of a real inner product space `V` (any dimension, so ℝ³ included).

STATUS: compiles without errors (Lean 4 + Mathlib, 2026-11-29) — all theorems proved.
Lemma names are from Mathlib as of 2025–2026; if the build reports an unknown
identifier, the fix is usually a renamed lemma.
-/

open EuclideanGeometry Real

namespace Bolyai

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ## Part 1. In Σ the F-surface of §25 passes through a and b -/

/-- The point `a + t • v` (on the line through `a` in direction `v`, i.e. on the axis `am`)
lies in the plane through `c` perpendicular to `v` (the F-surface of `cp` in Σ) only when
`t = 0`, provided `a - c ⊥ v` (`a` lies in that plane, because `am ⊥ bac`). -/
theorem foot_on_F_eq (a c v : V) (t : ℝ) (hv : v ≠ 0)
    (hac : inner ℝ (a - c) v = 0)
    (hF : inner ℝ ((a + t • v) - c) v = 0) :
    a + t • v = a := by
  have hsplit : inner ℝ ((a + t • v) - c) v = inner ℝ (a - c) v + t * inner ℝ v v := by
    rw [show (a + t • v) - c = (a - c) + t • v by abel, inner_add_left, real_inner_smul_left]
  rw [hsplit, hac, zero_add] at hF
  have hvv : inner ℝ v v ≠ 0 := inner_self_ne_zero.mpr hv
  have ht : t = 0 := (mul_eq_zero.mp hF).resolve_right hvv
  simp [ht]

/-- §25 in Σ, first half: the feet `e` (on `am`) and `d` (on `bn`) of the F-surface
through `c` coincide with `a` and `b`. Hence `○ec : ○dc = ○ac : ○bc` holds trivially —
this replaces Bolyai's appeal to §18, which is valid only in S. -/
theorem sec25_sigma_feet (a b c v : V) (t s : ℝ) (hv : v ≠ 0)
    (ha : inner ℝ (a - c) v = 0) (hb : inner ℝ (b - c) v = 0)
    (he : inner ℝ ((a + t • v) - c) v = 0)
    (hd : inner ℝ ((b + s • v) - c) v = 0) :
    a + t • v = a ∧ b + s • v = b :=
  ⟨foot_on_F_eq a c v t hv ha he, foot_on_F_eq b c v s hv hb hd⟩

/-! ## Part 2. §25 in Σ for the right triangle: the Euclidean sine law -/

/-- §25 in Σ, right angle at `b`:  `○ac : ○bc = 1 : sin cab`, with `○r = 2πr` (§21),
written as  `○bc = ○ac · sin cab`. -/
theorem sec25_sigma_right {a b c : V} (h : ∠ a b c = π / 2) :
    2 * π * dist b c = 2 * π * dist a c * Real.sin (∠ c a b) := by
  have h' : ∠ c b a = π / 2 := by rw [angle_comm]; exact h
  -- Mathlib: ∠ p₁ p₂ p₃ = π/2 → sin (∠ p₂ p₃ p₁) * dist p₁ p₃ = dist p₁ p₂
  have key := sin_angle_mul_dist_of_angle_eq_pi_div_two h'
  -- key : sin (∠ b a c) * dist c a = dist c b
  rw [angle_comm b a c, dist_comm c a, dist_comm c b] at key
  rw [← key]
  ring

end Bolyai
