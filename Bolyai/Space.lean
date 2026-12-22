import Bolyai.Uniform
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A space S, and Bolyai's last sentence (§15, end of §43)

"Superesset denique … impossibilitatem, (absque suppositione aliqua) decidendi, num Σ, aut aliquod
(et quodnam) S sit, demonstrare: quod tamen occasioni magis idoneae reservatur."

* `mq`, `HP3`, `hyper3`: hyperbolic space, the upper sheet of −t² + x² + y² + z² = −1 in ℝ⁴;
* `hyper3_absolute3`: it satisfies the axioms of absolute space, A1–A8, A11, `Normal3`, `Upper3`;
* `iso_hyper`, `plane_S_iso`: every plane of a space S is, point by point, the plane of the
  hyperboloid, so all planes of all spaces S are the same;
* `axiomXI_iff`: in space Axiom XI holds exactly if S does not;
* `hyper3_S`, `euclid3_sigma`: hyperbolic space is an S, ℝ³ is a Σ;
* `sigma_or_S_undecidable`: Bolyai's last sentence, in space.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute

/-! ### Vectors of ℝ⁴ with the form −tt′ + xx′ + yy′ + zz′ -/

section Form

/-- The vectors (t, x, y, z). -/
abbrev V4 := ℝ × ℝ × ℝ × ℝ

/-- The form −tt′ + xx′ + yy′ + zz′. -/
def mq (u v : V4) : ℝ := -(u.1 * v.1) + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

theorem mq_comm (u v : V4) : mq u v = mq v u := by simp only [mq]; ring

theorem mq_add (u v w : V4) : mq u (v + w) = mq u v + mq u w := by
  simp only [mq, Prod.fst_add, Prod.snd_add]; ring

theorem mq_smul (r : ℝ) (u v : V4) : mq u (r • v) = r * mq u v := by
  simp only [mq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem mq_sub (u v w : V4) : mq u (v - w) = mq u v - mq u w := by
  simp only [mq, Prod.fst_sub, Prod.snd_sub]; ring

theorem mq_add' (u v w : V4) : mq (u + v) w = mq u w + mq v w := by
  rw [mq_comm, mq_add, mq_comm w u, mq_comm w v]

theorem mq_smul' (r : ℝ) (u v : V4) : mq (r • u) v = r * mq u v := by rw [mq_comm, mq_smul, mq_comm]

theorem mq_sub' (u v w : V4) : mq (u - v) w = mq u w - mq v w := by
  rw [mq_comm, mq_sub, mq_comm w u, mq_comm w v]

/-- **The points of hyperbolic space**: the upper sheet of vv = −1. -/
abbrev HP3 := {v : V4 // mq v v = -1 ∧ 0 < v.1}

/-- A vector perpendicular to a point is 0 or has a positive square. -/
theorem mq_pos (a : HP3) {n : V4} (h : mq a.1 n = 0) (n0 : n ≠ 0) : 0 < mq n n := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ha, a0⟩ := a
  obtain ⟨n1, n2, n3, n4⟩ := n
  simp only [mq] at ha h a0 ⊢
  have cs : (a1 * n1) ^ 2 ≤ (a1 ^ 2 - 1) * (n2 ^ 2 + n3 ^ 2 + n4 ^ 2) := by
    rw [show a1 * n1 = a2 * n2 + a3 * n3 + a4 * n4 by linarith,
      show a1 ^ 2 - 1 = a2 ^ 2 + a3 ^ 2 + a4 ^ 2 by linarith]
    linarith [sq_nonneg (a2 * n3 - a3 * n2), sq_nonneg (a2 * n4 - a4 * n2), sq_nonneg (a3 * n4 - a4 * n3)]
  have S0 : 0 < n2 ^ 2 + n3 ^ 2 + n4 ^ 2 := by
    by_contra k
    have q2 := sq_nonneg n2
    have q3 := sq_nonneg n3
    have q4 := sq_nonneg n4
    have e2 : n2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e3 : n3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e4 : n4 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    rw [e2, e3, e4] at h
    have e1 : n1 = 0 := by
      have : a1 * n1 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left a0.ne'
    exact n0 (by rw [e1, e2, e3, e4]; rfl)
  have : 0 < a1 ^ 2 * (n2 ^ 2 + n3 ^ 2 + n4 ^ 2 - n1 ^ 2) := by linarith [mul_pow a1 n1 2]
  have := pos_of_mul_pos_right this (sq_nonneg a1)
  linarith

theorem mq_neg (a b : HP3) : mq a.1 b.1 < 0 := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ha, a0⟩ := a
  obtain ⟨⟨b1, b2, b3, b4⟩, hb, b0⟩ := b
  simp only [mq] at ha hb a0 b0 ⊢
  have cs : (a2 * b2 + a3 * b3 + a4 * b4) ^ 2 ≤ (a1 ^ 2 - 1) * (b1 ^ 2 - 1) := by
    rw [show a1 ^ 2 - 1 = a2 ^ 2 + a3 ^ 2 + a4 ^ 2 by linarith, show b1 ^ 2 - 1 = b2 ^ 2 + b3 ^ 2 + b4 ^ 2 by linarith]
    linarith [sq_nonneg (a2 * b3 - a3 * b2), sq_nonneg (a2 * b4 - a4 * b2), sq_nonneg (a3 * b4 - a4 * b3)]
  have a2' : 1 ≤ a1 ^ 2 := by linarith [sq_nonneg a2, sq_nonneg a3, sq_nonneg a4]
  have b2' : 1 ≤ b1 ^ 2 := by linarith [sq_nonneg b2, sq_nonneg b3, sq_nonneg b4]
  have lt : (a2 * b2 + a3 * b3 + a4 * b4) ^ 2 < (a1 * b1) ^ 2 := by rw [mul_pow]; linarith
  have := abs_lt_of_sq_lt_sq lt (mul_pos a0 b0).le
  linarith [(abs_lt.1 this).2, le_abs_self (a2 * b2 + a3 * b3 + a4 * b4)]

/-- −ab is the cosh of the distance: it is at least 1, and 1 only for a = b. -/
theorem one_le_mq (a b : HP3) : 1 ≤ -mq a.1 b.1 ∧ (mq a.1 b.1 = -1 → a = b) := by
  obtain ⟨k, hk⟩ : ∃ k, k = mq a.1 b.1 := ⟨_, rfl⟩
  have k0 := mq_neg a b
  have ha := a.2.1
  have hb := b.2.1
  have o : mq a.1 (b.1 + k • a.1) = 0 := by rw [mq_add, mq_smul, ha, ← hk]; ring
  have s : mq (b.1 + k • a.1) (b.1 + k • a.1) = k ^ 2 - 1 := by
    rw [mq_add, mq_smul, mq_comm _ a.1, o, mq_add', mq_smul', hb, ← hk]; ring
  rw [← hk] at k0 ⊢
  by_cases z : b.1 + k • a.1 = 0
  · rw [z] at s
    have e : k ^ 2 - 1 = 0 := by rw [← s]; simp [mq]
    have : (k - 1) * (k + 1) = 0 := by linarith
    have k1 : k = -1 := by
      rcases mul_eq_zero.1 this with h | h <;> linarith
    refine ⟨by linarith, fun _ => Subtype.ext ?_⟩
    rw [k1, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at z
    exact z.symm
  · have p := mq_pos a o z
    rw [s] at p
    refine ⟨by nlinarith, fun e => ?_⟩
    rw [e] at p; norm_num at p

/-- A vector with vv = −1 and a negative product with a point is a point. -/
theorem future4 {E : V4} (B : HP3) (hE : mq E E = -1) (h : mq E B.1 < 0) : 0 < E.1 := by
  by_contra k
  have k := not_lt.1 k
  have ne : E.1 ≠ 0 := fun e => by
    simp only [mq, e] at hE
    linarith [mul_self_nonneg E.2.1, mul_self_nonneg E.2.2.1, mul_self_nonneg E.2.2.2]
  have lt : 0 < ((-1 : ℝ) • E).1 := by
    simp only [Prod.smul_fst, smul_eq_mul]; linarith [lt_of_le_of_ne k ne]
  have := mq_neg ⟨(-1 : ℝ) • E, by rw [mq_smul, mq_smul', hE]; norm_num, lt⟩ B
  rw [mq_smul'] at this
  linarith

/-- From P in a direction w perpendicular to it there is a point at any distance. -/
theorem ray4 (P : HP3) {w : V4} (hw : mq P.1 w = 0) (w0 : w ≠ 0) {K : ℝ} (hK : 1 ≤ K) :
    ∃ β : ℝ, 0 ≤ β ∧ β ^ 2 * mq w w = K ^ 2 - 1 ∧ ∃ E : HP3, E.1 = K • P.1 + β • w ∧ mq P.1 E.1 = -K := by
  have p := mq_pos P hw w0
  have K2 : 0 ≤ K ^ 2 - 1 := by nlinarith
  have hβ : √((K ^ 2 - 1) / mq w w) ^ 2 * mq w w = K ^ 2 - 1 := by
    rw [Real.sq_sqrt (div_nonneg K2 p.le)]; field_simp
  obtain ⟨β, eβ⟩ : ∃ β, β = √((K ^ 2 - 1) / mq w w) := ⟨_, rfl⟩
  rw [← eβ] at hβ
  have hP := P.2.1
  have e1 : mq P.1 (K • P.1 + β • w) = -K := by rw [mq_add, mq_smul, mq_smul, hw, hP]; ring
  have e2 : mq (K • P.1 + β • w) (K • P.1 + β • w) = -1 := by
    rw [mq_add', mq_smul', e1, mq_smul', mq_add, mq_smul, mq_comm w P.1, hw, mq_smul]; linear_combination hβ
  exact ⟨β, by rw [eβ]; exact Real.sqrt_nonneg _, hβ,
    ⟨K • P.1 + β • w, e2, future4 P e2 (by rw [mq_comm, e1]; linarith)⟩, rfl, e1⟩

/-- A positive combination of two points, put on the sheet. -/
theorem norm4 (P Q : HP3) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ k : ℝ, 0 < k ∧ ∃ Z : HP3, Z.1 = k • (a • P.1 + b • Q.1) := by
  have h := (one_le_mq P Q).1
  have hP := P.2.1
  have hQ := Q.2.1
  have e : mq (a • P.1 + b • Q.1) (a • P.1 + b • Q.1) = -(a ^ 2 + 2 * a * b * -mq P.1 Q.1 + b ^ 2) := by
    rw [mq_add', mq_smul', mq_smul', mq_add, mq_add, mq_smul, mq_smul, mq_smul, mq_smul, hP, hQ, mq_comm Q.1 P.1]; ring
  have N : 0 < a ^ 2 + 2 * a * b * -mq P.1 Q.1 + b ^ 2 := by
    have := mul_nonneg (mul_nonneg ha.le hb) (show 0 ≤ -mq P.1 Q.1 by linarith)
    nlinarith [sq_nonneg b, mul_pos ha ha]
  have r0 := Real.sqrt_pos.2 N
  have r2 := Real.sq_sqrt N.le
  generalize √(a ^ 2 + 2 * a * b * -mq P.1 Q.1 + b ^ 2) = r at r0 r2
  refine ⟨r⁻¹, inv_pos.2 r0, ⟨r⁻¹ • (a • P.1 + b • Q.1), ?_, ?_⟩, rfl⟩
  · rw [mq_smul, mq_smul', e, ← r2]; field_simp
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
    exact mul_pos (inv_pos.2 r0) (by linarith [mul_pos ha P.2.2, mul_nonneg hb Q.2.2.le])

end Form

/-! ### Hyperbolic space satisfies A1–A8 -/

/-- **Hyperbolic space** as a geometry of Tarski. -/
def hyper3 : Tarski HP3 where
  Bet a b c := ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ b.1 = s • a.1 + u • c.1
  Cong a b c d := mq a.1 b.1 = mq c.1 d.1

theorem hyper3_a1 : hyper3.A1 := fun A B => mq_comm A.1 B.1

theorem hyper3_a2 : hyper3.A2 := fun _ _ _ _ _ _ h h' => Eq.trans (Eq.symm h) h'

theorem hyper3_a3 : hyper3.A3 := fun A B C h => (one_le_mq A B).2 (Eq.trans h C.2.1)

theorem hyper3_a4 : hyper3.A4 := by
  intro A B C D
  obtain ⟨K, hK⟩ : ∃ K, K = -mq C.1 D.1 := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; exact (one_le_mq C D).1
  have co : ∀ {E : HP3}, mq B.1 E.1 = -K → hyper3.Cong B E C D := fun {E} h => by
    change mq B.1 E.1 = mq C.1 D.1; rw [h, hK]; ring
  by_cases hAB : A = B
  · subst hAB
    have b0 := A.2.2
    obtain ⟨β, -, -, E, -, e⟩ := ray4 A (w := (A.1.2.1, A.1.1, 0, 0)) (by simp only [mq]; ring)
      (fun h => b0.ne' (congrArg (fun z : V4 => z.2.1) h)) K1
    exact ⟨E, ⟨1, 0, zero_le_one, le_rfl, by rw [one_smul, zero_smul, add_zero]⟩, co e⟩
  · obtain ⟨c, hc⟩ : ∃ c, c = -mq A.1 B.1 := ⟨_, rfl⟩
    have c1 : 1 ≤ c := by rw [hc]; exact (one_le_mq A B).1
    have o : mq B.1 (c • B.1 - A.1) = 0 := by rw [mq_sub, mq_smul, B.2.1, mq_comm, hc]; ring
    obtain ⟨β, β0, -, E, hE, e⟩ := ray4 B o (fun h => by
      rw [sub_eq_zero] at h
      have k := A.2.1
      rw [← h, mq_smul, mq_smul', B.2.1] at k
      have : (c - 1) * (c + 1) = 0 := by linarith
      have : c = 1 := by rcases mul_eq_zero.1 this with h | h <;> linarith
      rw [this, one_smul] at h
      exact hAB (Subtype.ext h.symm)) K1
    have D0 : 0 < K + β * c := by have := mul_nonneg β0 (show 0 ≤ c by linarith); linarith
    refine ⟨E, ⟨β / (K + β * c), 1 / (K + β * c), div_nonneg β0 D0.le, by positivity, ?_⟩, co e⟩
    rw [hE]
    have r : ∀ x y : ℝ, y = β / (K + β * c) * x + 1 / (K + β * c) * (K * y + β * (c * y - x)) := fun x y => by
      field_simp; ring
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> exact r _ _

theorem seg4 {A B C : HP3} {s u : ℝ} (h : B.1 = s • A.1 + u • C.1) :
    -mq A.1 B.1 = s + u * -mq A.1 C.1 ∧ -mq B.1 C.1 = s * -mq A.1 C.1 + u ∧
      s ^ 2 + 2 * s * u * -mq A.1 C.1 + u ^ 2 = 1 ∧ ∀ D : V4, mq B.1 D = s * mq A.1 D + u * mq C.1 D := by
  have hD : ∀ D : V4, mq B.1 D = s * mq A.1 D + u * mq C.1 D := fun D => by rw [h, mq_add', mq_smul', mq_smul']
  have hA := A.2.1
  have hB := B.2.1
  have hC := C.2.1
  have e1 := hD A.1
  have e2 := hD C.1
  have e3 := hD B.1
  rw [hA, mq_comm C.1 A.1] at e1
  rw [hC] at e2
  rw [hB, mq_comm A.1 B.1, mq_comm C.1 B.1, e1, e2] at e3
  exact ⟨by rw [mq_comm A.1 B.1, e1]; ring, by rw [e2]; ring, by linarith, hD⟩

theorem hyper3_a5 : hyper3.A5 := by
  intro A B C D A' B' C' D' hAB hBet hBet' e1 e2 e3 e4
  change mq A.1 B.1 = mq A'.1 B'.1 at e1
  change mq B.1 C.1 = mq B'.1 C'.1 at e2
  change mq A.1 D.1 = mq A'.1 D'.1 at e3
  change mq B.1 D.1 = mq B'.1 D'.1 at e4
  change mq C.1 D.1 = mq C'.1 D'.1
  obtain ⟨s, u, hs, hu, h⟩ := hBet
  obtain ⟨s', u', hs', hu', h'⟩ := hBet'
  obtain ⟨h1, h2, h3, h4⟩ := seg4 h
  obtain ⟨h1', h2', h3', h4'⟩ := seg4 h'
  rw [← e1] at h1'
  rw [← e2] at h2'
  obtain ⟨l, r⟩ := one_le_mq A B
  obtain ⟨hss, huu, u0⟩ := seg_unique _ _ _ _ s u s' u' (lt_of_le_of_ne l fun k => hAB (r (by linarith)))
    hs hu hs' hu' h1 h2 h3 h1' h2' h3'
  have k := h4 D.1
  have k' := h4' D'.1
  rw [← hss, ← huu] at k'
  exact mul_left_cancel₀ u0.ne' (by linear_combination e4 - s * e3 - k + k')

theorem hyper3_a6 : hyper3.A6 := by
  rintro A B ⟨s, u, hs, hu, h⟩
  rw [← add_smul] at h
  have k := B.2.1
  rw [h, mq_smul, mq_smul', A.2.1] at k
  have : (s + u - 1) * (s + u + 1) = 0 := by linarith
  have e : s + u = 1 := by rcases mul_eq_zero.1 this with h | h <;> linarith
  rw [e, one_smul] at h
  exact Subtype.ext h.symm

theorem hyper3_a7 : hyper3.A7 := by
  rintro A B C X Y ⟨s1, u1, hs1, hu1, hX⟩ ⟨s2, u2, hs2, hu2, hY⟩
  rcases hu2.lt_or_eq with u0 | u0
  · obtain ⟨k, hk, Z, hZ⟩ := norm4 X B u0 (mul_nonneg hu1 hs2)
    refine ⟨Z, ⟨k * u2, k * (u1 * s2), by positivity, by positivity, by rw [hZ, smul_add, smul_smul, smul_smul]⟩,
      ⟨k * u1, k * (u2 * s1), by positivity, by positivity, ?_⟩⟩
    rw [hZ, hX, hY]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  · rw [← u0, zero_smul, add_zero] at hY
    exact ⟨Y, ⟨0, s2, le_rfl, hs2, by rw [zero_smul, zero_add, hY]⟩,
      ⟨1, 0, zero_le_one, le_rfl, by rw [one_smul, zero_smul, add_zero]⟩⟩

/-- A point of the plane model, as a point of the plane z = 0 of space. -/
def flat3 (p : HPt) : HP3 := ⟨(p.1.t, p.1.x, p.1.y, 0), by
  have := p.2.1; simp only [mf] at this; simp only [mq]; linarith, p.2.2⟩

theorem flat3_bet (a b c : HPt) : hyper3.Bet (flat3 a) (flat3 b) (flat3 c) ↔ hyper.Bet a b c := by
  constructor
  · rintro ⟨s, u, hs, hu, h⟩
    exact ⟨s, u, hs, hu, congrArg Prod.fst h, congrArg (fun z : V4 => z.2.1) h, congrArg (fun z : V4 => z.2.2.1) h⟩
  · rintro ⟨s, u, hs, hu, h1, h2, h3⟩
    refine ⟨s, u, hs, hu, ?_⟩
    ext
    · exact h1
    · exact h2
    · exact h3
    · simp [flat3]

theorem hyper3_flat_inj {a b : HPt} (h : flat3 a = flat3 b) : a = b := by
  have e := congrArg Subtype.val h
  exact Subtype.ext (P3.ext (congrArg Prod.fst e) (congrArg (fun z : V4 => z.2.1) e) (congrArg (fun z : V4 => z.2.2.1) e))

theorem hyper3_a8 : hyper3.A8 := by
  obtain ⟨a, b, c, h1, h2, h3⟩ := hyper_a8
  exact ⟨flat3 a, flat3 b, flat3 c, by rwa [flat3_bet], by rwa [flat3_bet], by rwa [flat3_bet]⟩

/-! ### Continuity, by the central projection to ℝ³ -/

/-- The central projection of the sheet to the space t = 1. -/
noncomputable def klein3 (p : HP3) : E3 := ⟨p.1.2.1 / p.1.1, p.1.2.2.1 / p.1.1, p.1.2.2.2 / p.1.1⟩

theorem klein3_bet {a b c : HP3} : euclid3.Bet (klein3 a) (klein3 b) (klein3 c) ↔ hyper3.Bet a b c := by
  have a0 := a.2.2
  have b0 := b.2.2
  have c0 := c.2.2
  constructor
  · rintro ⟨τ, h0, h1, hx, hy, hz⟩
    refine ⟨b.1.1 * (1 - τ) / a.1.1, b.1.1 * τ / c.1.1, div_nonneg (mul_nonneg b0.le (by linarith)) a0.le,
      div_nonneg (mul_nonneg b0.le h0) c0.le, ?_⟩
    simp only [klein3] at hx hy hz
    have r : ∀ x y z : ℝ, y / b.1.1 = x / a.1.1 + τ * (z / c.1.1 - x / a.1.1) →
        y = b.1.1 * (1 - τ) / a.1.1 * x + b.1.1 * τ / c.1.1 * z := fun x y z h => by
      have : y = b.1.1 * (y / b.1.1) := by field_simp
      rw [this, h]; ring
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · field_simp; ring
    · exact r _ _ _ hx
    · exact r _ _ _ hy
    · exact r _ _ _ hz
  · rintro ⟨s, u, hs, hu, h⟩
    have e1 := congrArg Prod.fst h
    have e2 := congrArg (fun z : V4 => z.2.1) h
    have e3 := congrArg (fun z : V4 => z.2.2.1) h
    have e4 := congrArg (fun z : V4 => z.2.2.2) h
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2 e3 e4
    have p1 := mul_nonneg hs a0.le
    have p2 := mul_nonneg hu c0.le
    have r : ∀ x y z : ℝ, y = s * x + u * z →
        y / b.1.1 = x / a.1.1 + u * c.1.1 / b.1.1 * (z / c.1.1 - x / a.1.1) := fun x y z k => by
      rw [k, div_eq_iff b0.ne']
      have : (x / a.1.1 + u * c.1.1 / b.1.1 * (z / c.1.1 - x / a.1.1)) * b.1.1 =
          x / a.1.1 * (b.1.1 - u * c.1.1) + u * z := by field_simp; ring
      rw [this, e1]; field_simp; ring
    refine ⟨u * c.1.1 / b.1.1, div_nonneg p2 b0.le, by rw [div_le_one b0]; linarith, r _ _ _ e2, r _ _ _ e3, r _ _ _ e4⟩

theorem klein3_ball (p : HP3) : (klein3 p).x ^ 2 + (klein3 p).y ^ 2 + (klein3 p).z ^ 2 < 1 := by
  obtain ⟨⟨t, x, y, z⟩, h, t0⟩ := p
  simp only [mq] at h
  simp only at t0
  simp only [klein3]
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_lt_one (by positivity)]
  linarith

theorem klein3_surj {p : E3} (h : p.x ^ 2 + p.y ^ 2 + p.z ^ 2 < 1) : ∃ P, klein3 P = p := by
  have N : 0 < 1 - (p.x ^ 2 + p.y ^ 2 + p.z ^ 2) := by linarith
  have r0 := Real.sqrt_pos.2 N
  have r2 := Real.sq_sqrt N.le
  generalize √(1 - (p.x ^ 2 + p.y ^ 2 + p.z ^ 2)) = r at r0 r2
  refine ⟨⟨(1 / r, p.x / r, p.y / r, p.z / r), ?_, by positivity⟩, ?_⟩
  · simp only [mq]; field_simp; linarith
  · ext <;> simp only [klein3] <;> field_simp

theorem hyper3_a11 : hyper3.A11 := by
  rintro X Y ⟨A, hA⟩
  by_cases hX : X.Nonempty
  swap
  · exact ⟨A, fun x hx => absurd ⟨x, hx⟩ hX⟩
  by_cases hY : Y.Nonempty
  swap
  · exact ⟨A, fun x _ y hy => absurd ⟨y, hy⟩ hY⟩
  obtain ⟨B', hB⟩ := euclid3_a11 (klein3 '' X) (klein3 '' Y) ⟨klein3 A, by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact klein3_bet.2 (hA x hx y hy)⟩
  obtain ⟨x0, hx0⟩ := hX
  obtain ⟨y0, hy0⟩ := hY
  have ball : B'.x ^ 2 + B'.y ^ 2 + B'.z ^ 2 < 1 := by
    obtain ⟨τ, h0, h1, e1, e2, e3⟩ := hB _ ⟨x0, hx0, rfl⟩ _ ⟨y0, hy0, rfl⟩
    have p := klein3_ball x0
    have q := klein3_ball y0
    generalize klein3 x0 = p' at *
    generalize klein3 y0 = q' at *
    have e : B'.x ^ 2 + B'.y ^ 2 + B'.z ^ 2 = (1 - τ) * (p'.x ^ 2 + p'.y ^ 2 + p'.z ^ 2) +
        τ * (q'.x ^ 2 + q'.y ^ 2 + q'.z ^ 2) -
        τ * (1 - τ) * ((q'.x - p'.x) ^ 2 + (q'.y - p'.y) ^ 2 + (q'.z - p'.z) ^ 2) := by rw [e1, e2, e3]; ring
    have k : 0 ≤ τ * (1 - τ) * ((q'.x - p'.x) ^ 2 + (q'.y - p'.y) ^ 2 + (q'.z - p'.z) ^ 2) :=
      mul_nonneg (mul_nonneg h0 (by linarith)) (by positivity)
    rcases h0.lt_or_eq with g | g
    · have a1 := mul_le_mul_of_nonneg_left p.le (show 0 ≤ 1 - τ by linarith)
      have a2 := mul_lt_mul_of_pos_left q g
      linarith
    · rw [← g] at e; linarith
  obtain ⟨B, rfl⟩ := klein3_surj ball
  exact ⟨B, fun x hx y hy => klein3_bet.1 (hB _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩)⟩

/-! ### Dimension three -/

/-- Three points have a common perpendicular. -/
theorem perp4 (a b c : V4) : ∃ n : V4, n ≠ 0 ∧ mq a n = 0 ∧ mq b n = 0 ∧ mq c n = 0 := by
  let f : V4 →ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun n => (mq a n, mq b n, mq c n)
      map_add' := fun x y => by simp only [mq_add, Prod.mk_add_mk]
      map_smul' := fun r x => by simp only [mq_smul, RingHom.id_apply, Prod.smul_mk, smul_eq_mul] }
  have k : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨n, hn, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  have h : (mq a n, mq b n, mq c n) = (0 : ℝ × ℝ × ℝ) := hn
  exact ⟨n, n0, congrArg Prod.fst h, congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2) h⟩

theorem hyper3_normal3 : hyper3.Normal3 := by
  intro A B C
  obtain ⟨n, n0, ha, hb, hc⟩ := perp4 A.1 B.1 C.1
  have o' : mq A.1 ((-1 : ℝ) • n) = 0 := by rw [mq_smul, ha, mul_zero]
  have n0' : (-1 : ℝ) • n ≠ 0 := fun h => n0 (by rwa [neg_one_smul, neg_eq_zero] at h)
  obtain ⟨β, β0, e, E, hE, eE⟩ := ray4 A ha n0 one_le_two
  obtain ⟨β', β0', e', E', hE', eE'⟩ := ray4 A o' n0' one_le_two
  have p := mq_pos A ha n0
  have ββ : β' = β := by
    rw [mq_smul, mq_smul'] at e'
    exact (pow_left_inj₀ β0' β0 two_ne_zero).1 (mul_right_cancel₀ p.ne' (by linarith))
  have mid : hyper3.Midpoint A E E' := by
    constructor
    · refine ⟨1 / 4, 1 / 4, by norm_num, by norm_num, ?_⟩
      rw [hE, hE', ββ]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    · change mq E.1 A.1 = mq A.1 E'.1
      rw [mq_comm, eE, eE']
  have per : ∀ X : HP3, mq X.1 n = 0 → hyper3.Per X A E := fun X h => ⟨E', mid, by
    change mq X.1 E.1 = mq X.1 E'.1
    rw [hE, hE', mq_add, mq_add, mq_smul, mq_smul, mq_smul, mq_smul, h, mul_zero, mul_zero, mul_zero]⟩
  refine ⟨E, fun h => ?_, per B hb, per C hc⟩
  rw [h, A.2.1] at eE; norm_num at eE

/-- Five vectors of ℝ⁴ that are perpendicular to each other are not all different from the null directions. -/
theorem five4 {a b c m w : V4} (ab : mq a b = 0) (ac : mq a c = 0) (am : mq a m = 0) (aw : mq a w = 0)
    (bc : mq b c = 0) (bm : mq b m = 0) (bw : mq b w = 0) (cm : mq c m = 0) (cw : mq c w = 0) (mw : mq m w = 0)
    (a0 : mq a a ≠ 0) (b0 : mq b b ≠ 0) (c0 : mq c c ≠ 0) (m0 : mq m m ≠ 0) (w0 : mq w w ≠ 0) : False := by
  let f : (ℝ × ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] V4 :=
    { toFun := fun r => r.1 • a + r.2.1 • b + r.2.2.1 • c + r.2.2.2.1 • m + r.2.2.2.2 • w
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun r x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have k : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨r, hr, r0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  have h : r.1 • a + r.2.1 • b + r.2.2.1 • c + r.2.2.2.1 • m + r.2.2.2.2 • w = 0 := hr
  have g : ∀ v : V4, r.1 * mq v a + r.2.1 * mq v b + r.2.2.1 * mq v c + r.2.2.2.1 * mq v m + r.2.2.2.2 * mq v w = 0 :=
    fun v => by
      have := congrArg (mq v) h
      rw [mq_add, mq_add, mq_add, mq_add, mq_smul, mq_smul, mq_smul, mq_smul, mq_smul] at this
      rw [this]; simp [mq]
  have ga := g a
  have gb := g b
  have gc := g c
  have gm := g m
  have gw := g w
  rw [ab, ac, am, aw] at ga
  rw [mq_comm b a, ab, bc, bm, bw] at gb
  rw [mq_comm c a, ac, mq_comm c b, bc, cm, cw] at gc
  rw [mq_comm m a, am, mq_comm m b, bm, mq_comm m c, cm, mw] at gm
  rw [mq_comm w a, aw, mq_comm w b, bw, mq_comm w c, cw, mq_comm w m, mw] at gw
  simp only [mul_zero, add_zero, zero_add] at ga gb gc gm gw
  refine r0 ?_
  ext
  · exact (mul_eq_zero.1 ga).resolve_right a0
  · exact (mul_eq_zero.1 gb).resolve_right b0
  · exact (mul_eq_zero.1 gc).resolve_right c0
  · exact (mul_eq_zero.1 gm).resolve_right m0
  · exact (mul_eq_zero.1 gw).resolve_right w0

theorem hyper3_upper3 : hyper3.Upper3 := by
  intro P0 Q0 A B C X Y hPQ hXY hX hY hA hB hC eA eB eC
  change mq X.1 P0.1 = mq X.1 Q0.1 at hX
  change mq Y.1 P0.1 = mq Y.1 Q0.1 at hY
  change mq A.1 P0.1 = mq A.1 Q0.1 at hA
  change mq B.1 P0.1 = mq B.1 Q0.1 at hB
  change mq C.1 P0.1 = mq C.1 Q0.1 at hC
  change mq A.1 X.1 = mq A.1 Y.1 at eA
  change mq B.1 X.1 = mq B.1 Y.1 at eB
  change mq C.1 X.1 = mq C.1 Y.1 at eC
  by_cases hAC : A = C
  · right; left
    exact ⟨0, 1, le_rfl, zero_le_one, by rw [hAC, zero_smul, one_smul, zero_add]⟩
  obtain ⟨m, hm⟩ : ∃ m, m = P0.1 - Q0.1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = X.1 - Y.1 := ⟨_, rfl⟩
  have m0 : m ≠ 0 := fun h => hPQ (Subtype.ext (by rwa [hm, sub_eq_zero] at h))
  have w0 : w ≠ 0 := fun h => hXY (Subtype.ext (by rwa [hw, sub_eq_zero] at h))
  have am : mq A.1 m = 0 := by rw [hm, mq_sub, hA, sub_self]
  have bm : mq B.1 m = 0 := by rw [hm, mq_sub, hB, sub_self]
  have cm : mq C.1 m = 0 := by rw [hm, mq_sub, hC, sub_self]
  have aw : mq A.1 w = 0 := by rw [hw, mq_sub, eA, sub_self]
  have bw : mq B.1 w = 0 := by rw [hw, mq_sub, eB, sub_self]
  have cw : mq C.1 w = 0 := by rw [hw, mq_sub, eC, sub_self]
  have mw : mq m w = 0 := by
    rw [mq_comm, hw, mq_sub', hm, mq_sub, mq_sub, hX, hY]; ring
  -- the direction e from a to c
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = -mq A.1 C.1 := ⟨_, rfl⟩
  have γ1 : 1 < γ := by
    obtain ⟨l, r⟩ := one_le_mq A C
    rw [hγ]; exact lt_of_le_of_ne l fun k => hAC (r (by linarith))
  obtain ⟨e, he⟩ : ∃ e, e = C.1 - γ • A.1 := ⟨_, rfl⟩
  have ae : mq A.1 e = 0 := by rw [he, mq_sub, mq_smul, A.2.1, hγ]; ring
  have ee : mq e e = γ ^ 2 - 1 := by
    rw [he, mq_sub, mq_smul, ← he, mq_comm e A.1, ae, he, mq_sub', mq_smul', C.2.1, hγ]; ring
  have e0 : mq e e ≠ 0 := by rw [ee]; nlinarith
  have em : mq e m = 0 := by rw [he, mq_sub', mq_smul', cm, am]; ring
  have ew : mq e w = 0 := by rw [he, mq_sub', mq_smul', cw, aw]; ring
  -- b without its parts along a and e is 0
  obtain ⟨g, hg⟩ : ∃ g, g = B.1 + mq A.1 B.1 • A.1 - (mq e B.1 / mq e e) • e := ⟨_, rfl⟩
  have ag : mq A.1 g = 0 := by rw [hg, mq_sub, mq_add, mq_smul, mq_smul, A.2.1, ae]; ring
  have eg : mq e g = 0 := by
    rw [hg, mq_sub, mq_add, mq_smul, mq_smul, mq_comm e A.1, ae]; field_simp; ring
  have gm : mq g m = 0 := by rw [hg, mq_sub', mq_add', mq_smul', mq_smul', bm, am, em]; ring
  have gw : mq g w = 0 := by rw [hg, mq_sub', mq_add', mq_smul', mq_smul', bw, aw, ew]; ring
  have g0 : g = 0 := by
    by_contra k
    exact five4 ae ag am aw eg em ew gm gw mw (by rw [A.2.1]; norm_num) e0 (mq_pos A ag k).ne' (mq_pos A am m0).ne'
      (mq_pos A aw w0).ne'
  obtain ⟨s, u, hB'⟩ : ∃ s u : ℝ, B.1 = s • A.1 + u • C.1 := by
    obtain ⟨z, hz⟩ : ∃ z, z = mq e B.1 / mq e e := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = mq A.1 B.1 := ⟨_, rfl⟩
    rw [g0, ← hz, ← hy, eq_comm, sub_eq_zero] at hg
    have : B.1 = z • e - y • A.1 := by rw [← hg, add_sub_cancel_right]
    refine ⟨-y - z * γ, z, ?_⟩
    rw [this, he]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  -- the signs
  have t := congrArg Prod.fst hB'
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at t
  have a0 := A.2.2
  have b0 := B.2.2
  have c0 := C.2.2
  by_cases hs : 0 ≤ s
  · by_cases hu : 0 ≤ u
    · exact Or.inl ⟨s, u, hs, hu, hB'⟩
    · have hu := not_le.1 hu
      have s0 : 0 < s := by
        by_contra h
        have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) a0.le
        have h2 := mul_neg_of_neg_of_pos hu c0
        linarith
      right; right
      refine ⟨-u / s, 1 / s, div_nonneg (by linarith) s0.le, by positivity, ?_⟩
      rw [hB']
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
  · have hs := not_le.1 hs
    have u0 : 0 < u := by
      by_contra h
      have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) c0.le
      have h2 := mul_neg_of_neg_of_pos hs a0
      linarith
    right; left
    refine ⟨1 / u, -s / u, by positivity, div_nonneg (by linarith) u0.le, ?_⟩
    rw [hB']
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring

/-- **Hyperbolic space is an absolute space**: A1–A8, A11, `Normal3` and `Upper3` hold. -/
theorem hyper3_absolute3 : hyper3.IsAbsolute3 :=
  ⟨hyper3_a1, hyper3_a2, hyper3_a3, hyper3_a4, hyper3_a5, hyper3_a6, hyper3_a7, hyper3_a8, hyper3_a11,
    hyper3_normal3, hyper3_upper3⟩

namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Every plane of S is the plane of the hyperboloid -/

section Iso

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
  (hS : G.SPar)
include ax h9 t hS

/-- **A plane of S and the hyperboloid are the same geometry**, point by point. -/
theorem iso_hyper : ∃ φ : P ≃ HPt, (∀ X Y Z W, G.Cong X Y Z W ↔ hyper.Cong (φ X) (φ Y) (φ Z) (φ W)) ∧
    ∀ X Y Z, G.Bet X Y Z ↔ hyper.Bet (φ X) (φ Y) (φ Z) := by
  obtain ⟨V, M⟩ := model_exists ax h9 Φ t hS Φ.nE
  let ψ : P → HPt := fun X => ⟨⟨(V X).1, (V X).2.1, (V X).2.2⟩, by
    have := M.one X; simp only [fm] at this; simp only [mf]; linarith, M.pos X⟩
  have dist : ∀ X Y, -mf (ψ X).1 (ψ Y).1 = Real.cosh (d X Y) := fun X Y => by
    rw [M.dist]; simp only [ψ, mf, fm]; ring
  have inj : ∀ {X Y}, ψ X = ψ Y → X = Y := fun {X Y} h => by
    by_contra n
    have a := dist X Y
    rw [h, (ψ Y).2.1] at a
    linarith [one_lt_cosh (t.pos n)]
  have sur : Function.Surjective ψ := fun p => by
    obtain ⟨X, hX⟩ := M.surj (p.1.t, p.1.x, p.1.y) (by
      have := p.2.1; simp only [mf] at this; simp only [fm]; linarith) p.2.2
    refine ⟨X, Subtype.ext (P3.ext ?_ ?_ ?_)⟩ <;> simp only [ψ, hX]
  have fl : ∀ p q : HPt, mq (flat3 p).1 (flat3 q).1 = mf p.1 q.1 := fun p q => by
    simp only [flat3, mq, mf]; ring
  have cong : ∀ X Y Z W, G.Cong X Y Z W ↔ hyper.Cong (ψ X) (ψ Y) (ψ Z) (ψ W) := fun X Y Z W => by
    change _ ↔ mf (ψ X).1 (ψ Y).1 = mf (ψ Z).1 (ψ W).1
    rw [← neg_inj, dist, dist]
    exact ⟨fun h => by rw [t.cong h], fun h => t.eq (d_eq_of_cosh ax Φ t h)⟩
  -- between in the plane, between on the sheet
  have fwd : ∀ {X Y Z}, G.Bet X Y Z → hyper.Bet (ψ X) (ψ Y) (ψ Z) := by
    intro X Y Z b
    by_cases hXY : X = Y
    · rw [hXY]; exact ⟨1, 0, zero_le_one, le_rfl, by ring, by ring, by ring⟩
    by_cases hYZ : Y = Z
    · rw [hYZ]; exact ⟨0, 1, le_rfl, zero_le_one, by ring, by ring, by ring⟩
    have a := t.add b
    have p := t.pos hXY
    have q := t.pos hYZ
    have sp := LFrame.sinh_pos_of_pos p
    have sq := LFrame.sinh_pos_of_pos q
    have r := LFrame.sinh_pos_of_pos (show 0 < d X Z by linarith)
    have c1 : mq (flat3 (ψ X)).1 (flat3 (ψ Y)).1 = -Real.cosh (d X Y) := by rw [fl]; linarith [dist X Y]
    have c2 : mq (flat3 (ψ Y)).1 (flat3 (ψ Z)).1 = -Real.cosh (d Y Z) := by rw [fl]; linarith [dist Y Z]
    have c3 : mq (flat3 (ψ X)).1 (flat3 (ψ Z)).1 = -Real.cosh (d X Z) := by rw [fl]; linarith [dist X Z]
    have o1 := (flat3 (ψ X)).2.1
    have o2 := (flat3 (ψ Y)).2.1
    have o3 := (flat3 (ψ Z)).2.1
    have i1 := Real.sinh_add (d X Y) (d Y Z)
    have i2 := Real.cosh_add (d X Y) (d Y Z)
    have i3 := Real.cosh_sq (d X Y)
    have i4 := Real.cosh_sq (d Y Z)
    rw [← a] at i1 i2
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sinh (d Y Z) / Real.sinh (d X Z) := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = Real.sinh (d X Y) / Real.sinh (d X Z) := ⟨_, rfl⟩
    have es : s * Real.sinh (d X Z) = Real.sinh (d Y Z) := by rw [hs]; field_simp
    have eu : u * Real.sinh (d X Z) = Real.sinh (d X Y) := by rw [hu]; field_simp
    obtain ⟨w, hw⟩ : ∃ w, w = (flat3 (ψ Y)).1 - (s • (flat3 (ψ X)).1 + u • (flat3 (ψ Z)).1) := ⟨_, rfl⟩
    have x0 : mq (flat3 (ψ X)).1 w = 0 := by
      rw [hw, mq_sub, mq_add, mq_smul, mq_smul, o1, c1, c3]
      refine mul_left_cancel₀ r.ne' ?_
      linear_combination es + Real.cosh (d X Z) * eu - Real.cosh (d X Y) * i1 + Real.sinh (d X Y) * i2 -
        Real.sinh (d Y Z) * i3
    have z0 : mq (flat3 (ψ Z)).1 w = 0 := by
      rw [hw, mq_sub, mq_add, mq_smul, mq_smul, o3, mq_comm _ (flat3 (ψ Y)).1, mq_comm _ (flat3 (ψ X)).1, c2, c3]
      refine mul_left_cancel₀ r.ne' ?_
      linear_combination eu + Real.cosh (d X Z) * es - Real.cosh (d Y Z) * i1 + Real.sinh (d Y Z) * i2 -
        Real.sinh (d X Y) * i4
    have y0 : mq (flat3 (ψ Y)).1 w = 0 := by
      rw [hw, mq_sub, mq_add, mq_smul, mq_smul, o2, mq_comm _ (flat3 (ψ X)).1, c1, c2]
      refine mul_left_cancel₀ r.ne' ?_
      linear_combination Real.cosh (d X Y) * es + Real.cosh (d Y Z) * eu - i1
    have w0 : w = 0 := by
      by_contra n
      have k := mq_pos _ x0 n
      have : mq w w = 0 := by
        rw [show mq w w = mq ((flat3 (ψ Y)).1 - (s • (flat3 (ψ X)).1 + u • (flat3 (ψ Z)).1)) w by rw [← hw],
          mq_sub', mq_add', mq_smul', mq_smul', x0, y0, z0]; ring
      linarith
    rw [hw, sub_eq_zero] at w0
    exact (flat3_bet _ _ _).1 ⟨s, u, by rw [hs]; positivity, by rw [hu]; positivity, w0⟩
  have back : ∀ {X Y Z}, hyper.Bet (ψ X) (ψ Y) (ψ Z) → G.Bet X Y Z := by
    intro X Y Z b
    by_cases hXZ : X = Z
    · rw [← hXZ] at b ⊢
      rw [← inj (hyper_a6 _ _ b)]; exact betl ax _ _
    obtain ⟨s, u, hs, hu, b1, b2, b3⟩ := b
    obtain ⟨e1, -, e3, -⟩ := hyp_seg _ _ _ s u b1 b2 b3
    have g1 : 1 < -mf (ψ X).1 (ψ Z).1 := by rw [dist]; exact one_lt_cosh (t.pos hXZ)
    obtain ⟨γ, hγ⟩ : ∃ γ, γ = -mf (ψ X).1 (ψ Z).1 := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α, α = -mf (ψ X).1 (ψ Y).1 := ⟨_, rfl⟩
    rw [← hγ] at g1
    rw [← hγ, ← hα] at e1
    rw [← hγ] at e3
    have g2 : 0 < γ ^ 2 - 1 := by nlinarith
    have su := mul_nonneg hs hu
    have k : α ^ 2 - 1 = u ^ 2 * (γ ^ 2 - 1) := by rw [e1]; linear_combination e3
    have u1 : u ^ 2 ≤ 1 := by nlinarith [mul_nonneg su (show 0 ≤ γ by linarith), sq_nonneg s]
    have αγ : α ≤ γ := by
      by_contra h
      have := mul_le_mul_of_nonneg_right u1 g2.le
      nlinarith [not_le.1 h]
    have dd : d X Y ≤ d X Z := by
      by_contra h
      have h := not_le.1 h
      have m := cosh_mono (dnn ax Φ t X Z) h.le
      rw [← dist, ← dist, ← hα, ← hγ] at m
      have e : Real.cosh (d X Y) = Real.cosh (d X Z) := by rw [← dist, ← dist, ← hα, ← hγ]; linarith
      exact h.ne (d_eq_of_cosh ax Φ t e).symm
    obtain ⟨Y', b', c'⟩ := (le_iff_d ax Φ t).2 dd
    obtain ⟨s', u', hs', hu', f1, f2, f3⟩ := fwd b'
    obtain ⟨g1', -, g3', -⟩ := hyp_seg _ _ _ s' u' f1 f2 f3
    have cα : -mf (ψ X).1 (ψ Y').1 = α := by rw [hα, dist, dist, t.cong c']
    rw [cα, ← hγ] at g1'
    rw [← hγ] at g3'
    have k' : α ^ 2 - 1 = u' ^ 2 * (γ ^ 2 - 1) := by rw [g1']; linear_combination g3'
    have uu : u = u' := (pow_left_inj₀ hu hu' two_ne_zero).1 (mul_right_cancel₀ g2.ne' (k.symm.trans k'))
    have ss : s = s' := by rw [uu] at e1; linarith
    have : Y = Y' := inj (Subtype.ext (P3.ext (by rw [b1, f1, uu, ss]) (by rw [b2, f2, uu, ss]) (by rw [b3, f3, uu, ss])))
    rw [this]; exact b'
  exact ⟨Equiv.ofBijective ψ ⟨fun _ _ h => inj h, sur⟩, cong, fun _ _ _ => ⟨fwd, back⟩⟩

end Iso

/-! ### S is the failure of Axiom XI, in space -/

section SpaceXI

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax hup

/-- A pair of parallels of a plane with less than 2R is one of space. -/
theorem S_of_plane {P0 Q0 : P} (hPQ : P0 ≠ Q0) (h : (G.planeG P0 Q0).SPar) : G.SPar := by
  obtain ⟨A, B, M, N, par, X, bX, hX, l⟩ := h
  exact ⟨A.1, B.1, M.1, N.1, par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ par, X.1, bX,
    fun e => hX (Subtype.ext e), lta_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 l⟩

include hn

/-- **All planes of a space S are the plane of the hyperboloid**: they differ in nothing that can be said with
"between" and "equally far". -/
theorem plane_S_iso (hS : G.SPar) {P0 Q0 : P} (hPQ : P0 ≠ Q0) {u v w : {X : P // G.Cong X P0 X Q0}}
    (n : ¬ (G.planeG P0 Q0).Col u v w) : ∃ φ : {X : P // G.Cong X P0 X Q0} ≃ HPt,
      (∀ X Y Z W, (G.planeG P0 Q0).Cong X Y Z W ↔ hyper.Cong (φ X) (φ Y) (φ Z) (φ W)) ∧
      ∀ X Y Z, (G.planeG P0 Q0).Bet X Y Z ↔ hyper.Bet (φ X) (φ Y) (φ Z) := by
  obtain ⟨L⟩ := LFrame.lframe_exists ax hup hn hPQ n
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ n
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨i, hi, -, H⟩ := L.s_plane ax hup hn hS
  obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
  exact iso_hyper axT h9 Φ t hT

/-- **S is the failure of Axiom XI** (§15): in space Axiom XI, in Tarski's form, holds exactly if the angles at
parallels do not make less than 2R. -/
theorem axiomXI_iff : G.A10 ↔ ¬ G.SPar := by
  constructor
  · intro h hS
    obtain ⟨U, V, W, k1, k2, k3⟩ := ax.h8
    have nU : ¬ G.Col U V W := by rintro (k | k | k) <;> contradiction
    obtain ⟨P0, Q0, hPQ, hU, hV, hW⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn U V W
    obtain ⟨φ, -, hB⟩ := plane_S_iso ax hup hn hS hPQ (u := ⟨U, hU⟩) (v := ⟨V, hV⟩) (w := ⟨W, hW⟩) nU
    refine hyper_not_a10 fun a b c e t b1 b2 ne => ?_
    have tr : ∀ {x y z}, hyper.Bet x y z → G.Bet (φ.symm x).1 (φ.symm y).1 (φ.symm z).1 := fun {x y z} k =>
      (hB _ _ _).2 (by simpa only [Equiv.apply_symm_apply] using k)
    have bk : ∀ {x y : HPt} {Z : {X : P // G.Cong X P0 X Q0}}, G.Bet (φ.symm x).1 (φ.symm y).1 Z.1 →
        hyper.Bet x y (φ Z) := fun {x y Z} k => by
      have := (hB _ _ _).1 (show (G.planeG P0 Q0).Bet (φ.symm x) (φ.symm y) Z from k)
      simpa only [Equiv.apply_symm_apply] using this
    have tl : ∀ x y : HPt, hyper.Bet x x y := fun x y => ⟨1, 0, zero_le_one, le_rfl, by ring, by ring, by ring⟩
    have tt : ∀ x y : HPt, hyper.Bet x y y := fun x y => ⟨0, 1, le_rfl, zero_le_one, by ring, by ring, by ring⟩
    by_cases hab : a = b
    · exact ⟨t, c, by rw [hab]; exact tl _ _, tt _ _, tl _ _⟩
    by_cases hac : a = c
    · exact ⟨b, t, tt _ _, by rw [hac]; exact tl _ _, tt _ _⟩
    have nv : ∀ {x y : HPt}, x ≠ y → (φ.symm x).1 ≠ (φ.symm y).1 := fun {x y} k q =>
      k (φ.symm.injective (Subtype.ext q))
    obtain ⟨X, Y, c1, c2, c3⟩ := h _ _ _ _ _ (tr b1) (tr b2) (nv ne)
    have hX := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl c1) (nv hab) (φ.symm a).2 (φ.symm b).2
    have hY := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl c2) (nv hac) (φ.symm a).2 (φ.symm c).2
    refine ⟨φ ⟨X, hX⟩, φ ⟨Y, hY⟩, bk c1, bk c2, ?_⟩
    have := (hB ⟨X, hX⟩ (φ.symm t) ⟨Y, hY⟩).1 c3
    simpa only [Equiv.apply_symm_apply] using this
  · intro hS A B C D T bT bD hAD
    -- a plane that holds the figure
    have key : ∀ {U V W : P}, ¬ G.Col U V W → (∀ {P0 Q0}, G.Cong U P0 U Q0 → G.Cong V P0 V Q0 → G.Cong W P0 W Q0 →
        G.Cong A P0 A Q0 ∧ G.Cong B P0 B Q0 ∧ G.Cong C P0 C Q0) →
        ∃ X Y, G.Bet A B X ∧ G.Bet A C Y ∧ G.Bet X T Y := by
      intro U V W n h
      obtain ⟨P0, Q0, hPQ, hU, hV, hW⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn U V W
      obtain ⟨hA, hB, hC⟩ := h hU hV hW
      have hD := plane_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 bD hB hC
      have hT := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bT) hAD hA hD
      obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ (u := ⟨U, hU⟩) (v := ⟨V, hV⟩) (w := ⟨W, hW⟩) n
      obtain ⟨X, Y, c1, c2, c3⟩ := a10_of_sigma axT h9 (fun k => hS (S_of_plane ax hup hPQ k)) ⟨A, hA⟩ ⟨B, hB⟩
        ⟨C, hC⟩ ⟨D, hD⟩ ⟨T, hT⟩ bT bD (fun e => hAD (congrArg Subtype.val e))
      exact ⟨X.1, Y.1, c1, c2, c3⟩
    by_cases n : G.Col A B C
    · obtain ⟨W, nW⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAD
      refine key nW fun {P0 Q0} hA hD _ => ?_
      by_cases hBC : B = C
      · have : B = D := ax.h6 _ _ (by rw [← hBC] at bD; exact bD)
        exact ⟨hA, by rw [this]; exact hD, by rw [← hBC, this]; exact hD⟩
      have k : G.Col B C A := by cp ax n
      have k' : G.Col B C D := by cb ax bD
      have c1 := c3 ax hBC k k' (cll ax _ _)
      have c2 := c3 ax hBC k k' (crr ax _ _)
      exact ⟨hA, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 c1 hAD hA hD,
        plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 c2 hAD hA hD⟩
    · exact key n fun hA hB hC => ⟨hA, hB, hC⟩

end SpaceXI

end Tarski

/-! ### Bolyai's last sentence, in space -/

theorem IsAbsolute3.abs {P : Type*} {G : Tarski P} (h : G.IsAbsolute3) : G.Abs :=
  ⟨h.a1, h.a2, h.a3, h.a4, h.a5, h.a6, h.a7, h.a8, h.a11⟩

/-- **Hyperbolic space is a space S.** -/
theorem hyper3_S : hyper3.SPar := by
  by_contra h
  have a10 := (Tarski.axiomXI_iff (IsAbsolute3.abs hyper3_absolute3) hyper3_upper3 hyper3_normal3).2 h
  have o : ∀ {x y : HPt} {Z : HP3}, x ≠ y → hyper3.Bet (flat3 x) (flat3 y) Z → ∃ z, Z = flat3 z := by
    rintro x y Z n ⟨s, u, hs, hu, e⟩
    have e4 := congrArg (fun z : V4 => z.2.2.2) e
    simp only [flat3, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add] at e4
    have u0 : u ≠ 0 := fun k => n (hyper3_flat_inj (hyper3_a6 _ _ ⟨s, 0, hs, le_rfl, by
      rw [k, zero_smul, add_zero] at e; rw [zero_smul, add_zero]; exact e⟩))
    have z0 : Z.1.2.2.2 = 0 := (mul_eq_zero.1 e4.symm).resolve_left u0
    refine ⟨⟨⟨Z.1.1, Z.1.2.1, Z.1.2.2.1⟩, ?_, Z.2.2⟩, Subtype.ext ?_⟩
    · have := Z.2.1; simp only [mq, z0] at this; simp only [mf]; linarith
    · ext
      · rfl
      · rfl
      · rfl
      · exact z0
  refine hyper_not_a10 fun a b c e t b1 b2 ne => ?_
  by_cases hab : a = b
  · exact ⟨t, c, by rw [hab]; exact ⟨1, 0, zero_le_one, le_rfl, by ring, by ring, by ring⟩,
      ⟨0, 1, le_rfl, zero_le_one, by ring, by ring, by ring⟩, ⟨1, 0, zero_le_one, le_rfl, by ring, by ring, by ring⟩⟩
  by_cases hac : a = c
  · exact ⟨b, t, ⟨0, 1, le_rfl, zero_le_one, by ring, by ring, by ring⟩,
      by rw [hac]; exact ⟨1, 0, zero_le_one, le_rfl, by ring, by ring, by ring⟩,
      ⟨0, 1, le_rfl, zero_le_one, by ring, by ring, by ring⟩⟩
  obtain ⟨X, Y, c1, c2, c3⟩ := a10 _ _ _ _ _ ((flat3_bet _ _ _).2 b1) ((flat3_bet _ _ _).2 b2)
    (fun k => ne (hyper3_flat_inj k))
  obtain ⟨x, rfl⟩ := o hab c1
  obtain ⟨y, rfl⟩ := o hac c2
  exact ⟨x, y, (flat3_bet _ _ _).1 c1, (flat3_bet _ _ _).1 c2, (flat3_bet _ _ _).1 c3⟩

/-- Axiom XI holds in ℝ³. -/
theorem euclid3_a10 : euclid3.A10 := by
  rintro A B C D T ⟨r, r0, r1, x1, y1, z1⟩ ⟨q, q0, q1, x2, y2, z2⟩ hAD
  have r' : r ≠ 0 := fun k => hAD (by rw [k] at x1 y1 z1; ext <;> linarith)
  have R : ∀ a b : ℝ, b = a + r * (a + (b - a) / r - a) := fun a b => by field_simp; ring
  have S : ∀ a b c d t : ℝ, d = a + r * (t - a) → d = b + q * (c - b) →
      t = a + (b - a) / r + q * (a + (c - a) / r - (a + (b - a) / r)) := fun a b c d t h h' => by
    have : r * t = r * a + (d - a) := by linarith
    refine mul_left_cancel₀ r' ?_
    rw [this, h']; field_simp; ring
  exact ⟨⟨A.x + (B.x - A.x) / r, A.y + (B.y - A.y) / r, A.z + (B.z - A.z) / r⟩,
    ⟨A.x + (C.x - A.x) / r, A.y + (C.y - A.y) / r, A.z + (C.z - A.z) / r⟩,
    ⟨r, r0, r1, R _ _, R _ _, R _ _⟩, ⟨r, r0, r1, R _ _, R _ _, R _ _⟩,
    ⟨q, q0, q1, S _ _ _ _ _ x1 x2, S _ _ _ _ _ y1 y2, S _ _ _ _ _ z1 z2⟩⟩

/-- ℝ³ is a space Σ. -/
theorem euclid3_sigma : ¬ euclid3.SPar :=
  (Tarski.axiomXI_iff (IsAbsolute3.abs euclid3_absolute3) euclid3_upper3 euclid3_normal3).1 euclid3_a10

/-- **Bolyai's last sentence, in space**: "impossibilitatem, (absque suppositione aliqua) decidendi, num Σ, aut
aliquod … S sit, demonstrare".  From the axioms of absolute space it does not follow that S holds, and it does
not follow that it fails; nor does Axiom XI follow, nor its negation. -/
theorem sigma_or_S_undecidable :
    (¬ ∀ (P : Type) (G : Tarski P), G.IsAbsolute3 → G.SPar) ∧
    (¬ ∀ (P : Type) (G : Tarski P), G.IsAbsolute3 → ¬ G.SPar) ∧
    (¬ ∀ (P : Type) (G : Tarski P), G.IsAbsolute3 → G.A10) ∧
    ¬ ∀ (P : Type) (G : Tarski P), G.IsAbsolute3 → ¬ G.A10 :=
  ⟨fun h => euclid3_sigma (h _ _ euclid3_absolute3), fun h => h _ _ hyper3_absolute3 hyper3_S,
    fun h => (Tarski.axiomXI_iff (IsAbsolute3.abs hyper3_absolute3) hyper3_upper3 hyper3_normal3).1
      (h _ _ hyper3_absolute3) hyper3_S,
    fun h => h _ _ euclid3_absolute3 euclid3_a10⟩

end Bolyai.Absolute
