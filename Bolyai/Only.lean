import Bolyai.Regular
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# "Et nonnisi" (§43): the circle is squared only in Gauss's cases

"… (et nonnisi pro talibus valoribus ipsius z) figuram rectilineam aequalem constituere licet.
Nam … sectionem ipsius 2R requirit, quam (ut ostendi potest) unice sub dicta conditione
geometrice perficere licet."

* `pow2_sqrt`, `pow2_cnum`: numbers given by square roots lie in a field whose degree over ℚ
  is a power of 2;
* `gauss_only`: the converse of Gauss's theorem, on the degree φ(n) of the n-th roots of unity;
* `defect_cis_sum`: the angles of a constructed rectilinear figure are given by square roots;
* `LFrame.bolyai_43_only`: for a rational tang² z, if and only if.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### The converse of Gauss's theorem -/

section Degree

open Complex Polynomial IntermediateField

/-- A field of complex numbers whose degree over ℚ is a power of 2. -/
def Pow2 (K : IntermediateField ℚ ℂ) : Prop := ∃ k : ℕ, Module.finrank ℚ K = 2 ^ k

/-- **A square root at most doubles the degree.** -/
theorem pow2_sqrt {K : IntermediateField ℚ ℂ} (h : Pow2 K) {w : ℂ} (hw : w ^ 2 ∈ K) :
    ∃ K' : IntermediateField ℚ ℂ, Pow2 K' ∧ K ≤ K' ∧ w ∈ K' := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(K⟮w⟯).restrictScalars ℚ, ?_, fun x hx => ?_, mem_adjoin_simple_self K w⟩
  · have mo : (X ^ 2 - C (⟨w ^ 2, hw⟩ : K)).Monic := monic_X_pow_sub_C _ two_ne_zero
    have ev : aeval w (X ^ 2 - C (⟨w ^ 2, hw⟩ : K)) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C]; exact sub_self _
    have int : IsIntegral K w := ⟨_, mo, ev⟩
    have le : (minpoly K w).natDegree ≤ 2 := by
      have := natDegree_le_natDegree (minpoly.min K w mo ev)
      rwa [natDegree_X_pow_sub_C] at this
    have pos := minpoly.natDegree_pos int
    have : Module.Free K K⟮w⟯ := Module.Free.of_divisionRing K K⟮w⟯
    have e : Module.finrank ℚ K * Module.finrank K K⟮w⟯ = Module.finrank ℚ K⟮w⟯ := Module.finrank_mul_finrank ℚ K _
    rw [hk, adjoin.finrank int] at e
    have g : Module.finrank ℚ ((K⟮w⟯).restrictScalars ℚ) = Module.finrank ℚ K⟮w⟯ := rfl
    rcases (show (minpoly K w).natDegree = 1 ∨ (minpoly K w).natDegree = 2 by omega) with d | d
    · exact ⟨k, by rw [g, ← e, d, mul_one]⟩
    · exact ⟨k + 1, by rw [g, ← e, d, pow_succ]⟩
  · exact (K⟮w⟯).algebraMap_mem ⟨x, hx⟩

theorem pow2_qnum {x : ℝ} (hx : QNum x) : ∀ K : IntermediateField ℚ ℂ, Pow2 K →
    ∃ K' : IntermediateField ℚ ℂ, Pow2 K' ∧ K ≤ K' ∧ (x : ℂ) ∈ K' := by
  induction hx with
  | one => exact fun K h => ⟨K, h, le_rfl, by rw [ofReal_one]; exact K.one_mem⟩
  | sub _ _ a b =>
    intro K h
    obtain ⟨K1, h1, l1, m1⟩ := a K h
    obtain ⟨K2, h2, l2, m2⟩ := b K1 h1
    exact ⟨K2, h2, l1.trans l2, by rw [ofReal_sub]; exact K2.sub_mem (l2 m1) m2⟩
  | mul _ _ a b =>
    intro K h
    obtain ⟨K1, h1, l1, m1⟩ := a K h
    obtain ⟨K2, h2, l2, m2⟩ := b K1 h1
    exact ⟨K2, h2, l1.trans l2, by rw [ofReal_mul]; exact K2.mul_mem (l2 m1) m2⟩
  | inv _ a =>
    intro K h
    obtain ⟨K1, h1, l1, m1⟩ := a K h
    exact ⟨K1, h1, l1, by rw [ofReal_inv]; exact K1.inv_mem m1⟩
  | @sqrt x x0 _ a =>
    intro K h
    obtain ⟨K1, h1, l1, m1⟩ := a K h
    obtain ⟨K2, h2, l2, m2⟩ := pow2_sqrt h1 (w := ((√x : ℝ) : ℂ)) (by
      rw [← ofReal_pow, Real.sq_sqrt x0]; exact m1)
    exact ⟨K2, h2, l1.trans l2, m2⟩

theorem pow2_cnum {z : ℂ} (hz : CNum z) : ∃ K : IntermediateField ℚ ℂ, Pow2 K ∧ z ∈ K := by
  obtain ⟨K1, h1, -, m1⟩ := pow2_qnum hz.1 ⊥ ⟨0, by rw [IntermediateField.finrank_bot, pow_zero]⟩
  obtain ⟨K2, h2, l2, m2⟩ := pow2_qnum hz.2 K1 h1
  obtain ⟨K3, h3, l3, m3⟩ := pow2_sqrt h2 (w := I) (by rw [I_sq]; exact K2.neg_mem K2.one_mem)
  exact ⟨K3, h3, by rw [← re_add_im z]; exact K3.add_mem (l3 (l2 m1)) (K3.mul_mem (l3 m2) m3)⟩

/-- If φ(n) is a power of 2, then n is of Gauss's form. -/
theorem gaussForm_of_totient {n k : ℕ} (n0 : 0 < n) (h : n.totient = 2 ^ k) : GaussForm n := by
  refine ⟨n0, fun p hp hd => ?_⟩
  by_cases p2 : p = 2
  · exact Or.inl p2
  refine Or.inr ⟨?_, fun sq => p2 ?_⟩
  · have d := Nat.totient_dvd_of_dvd hd
    rw [h, Nat.totient_prime hp] at d
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 d
    exact ⟨j, by have := hp.two_le; omega⟩
  · have d := Nat.totient_dvd_of_dvd sq
    rw [h, Nat.totient_prime_pow hp two_pos] at d
    have d2 : p ∣ 2 ^ k := _root_.dvd_trans (Dvd.intro _ (by rw [show 2 - 1 = 1 from rfl, pow_one])) d
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow d2)

/-- **The converse of Gauss's theorem** ("sectionem ipsius 2R … quam unice sub dicta conditione geometrice
perficere licet"): if the n-th roots of unity are given by square roots, n is of Gauss's form. -/
theorem gauss_only {n : ℕ} (n0 : 0 < n) (h : CNum (cis (2 * Real.pi / n))) : GaussForm n := by
  obtain ⟨K, ⟨k, hk⟩, m⟩ := pow2_cnum h
  have e : cis (2 * Real.pi / n) = Complex.exp (2 * Real.pi * I / n) := by
    unfold cis; congr 1; push_cast; ring
  rw [e] at m
  have pr := Complex.isPrimitiveRoot_exp n n0.ne'
  have int : IsIntegral ℚ (Complex.exp (2 * Real.pi * I / n)) := (pr.isIntegral n0).tower_top
  have f := adjoin.finrank int
  rw [← cyclotomic_eq_minpoly_rat pr n0, natDegree_cyclotomic] at f
  have le : ℚ⟮Complex.exp (2 * Real.pi * I / n)⟯ ≤ K := adjoin_simple_le_iff.2 m
  have d := finrank_dvd_of_le_right le
  rw [f, hk] at d
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 d
  exact gaussForm_of_totient n0 hj

end Degree

section Only

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
  (hS : G.SPar) {A0 B0 N0 : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A0 B0 N0 V)

theorem cis_cnum {x : ℝ} (h : QNum (Real.cos x)) : CNum (cis x) := by
  refine ⟨by rw [cis_re]; exact h, ?_⟩
  have e : (cis x).im = Real.sin x := Complex.exp_ofReal_mul_I_im x
  rw [e]
  exact qnum_sq (by rw [Real.sin_sq, sq]; exact QNum.one.sub (h.mul h))

include h9 t hS M

/-- The defect of a triangle whose vertices have coordinates given by square roots. -/
theorem defect_cis {A B C : P} (a : VNum (V A)) (b : VNum (V B)) (c : VNum (V C)) (n : ¬ G.Col A B C) :
    CNum (cis (Real.pi / 2 * defect ax Φ A B C)) := by
  have x := cis_cnum (ang_coord ax h9 Φ t hS M b a c n)
  have y := cis_cnum (ang_coord ax h9 Φ t hS M a b c (fun k => n (by cp ax k)))
  have z := cis_cnum (ang_coord ax h9 Φ t hS M a c b (fun k => n (by cp ax k)))
  have p : CNum (cis Real.pi) := cis_cnum (by rw [Real.cos_pi]; exact QNum.one.neg)
  have inv : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by
    have := cis_int x (-1)
    rwa [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul] at this
  rw [defect_nc ax Φ n, show Real.pi / 2 * (2 - ang ax Φ B A C - ang ax Φ A B C - ang ax Φ A C B) =
    Real.pi + -(Real.pi / 2 * ang ax Φ B A C) + -(Real.pi / 2 * ang ax Φ A B C) +
      -(Real.pi / 2 * ang ax Φ A C B) by ring, cis_add, cis_add, cis_add, inv, inv, inv]
  exact ((p.mul x.inv).mul y.inv).mul z.inv

theorem defect_cis_sum {a b c : ℕ → P} (N : ℕ) (h : ∀ k < N, VNum (V (a k)) ∧ VNum (V (b k)) ∧ VNum (V (c k)) ∧
    ¬ G.Col (a k) (b k) (c k)) :
    CNum (cis (∑ k ∈ Finset.range N, Real.pi / 2 * defect ax Φ (a k) (b k) (c k))) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    exact cis_cnum (by rw [Real.cos_zero]; exact QNum.one)
  | succ N ih =>
    rw [Finset.sum_range_succ, cis_add]
    obtain ⟨x, y, z, n⟩ := h N (Nat.lt_succ_self N)
    exact (ih fun k hk => h k (Nat.lt_succ_of_lt hk)).mul (defect_cis ax h9 Φ t hS M x y z n)

end Only

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **"Et nonnisi pro talibus valoribus"** (§43): the circle can be squared exactly in Gauss's cases, for a
rational tang² z.  In S let the circle of radius uv have the area (m/n) □, with m/n > 0 in its lowest terms
and □ = πi².  From u and v ruler and compass give a rectilinear figure of this area — triangles whose areas add
up to it — if and only if n is of Gauss's form.

Bolyai says "ut ostendi potest" of the section of 2R on which this rests; the proof is `gauss_only`.
Whether an irrational tang² z may occur is not said here. -/
theorem bolyai_43_only (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
      {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
        {X : P // G.Cong X P0 X Q0} → ℝ}, IsArea (G.planeG P0 Q0) μ →
      FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
      ∀ {u v : {X : P // G.Cong X P0 X Q0}} {m n : ℕ}, u ≠ v → 0 < m → 0 < n → Nat.Coprime m n →
        DiscArea (G.planeG P0 Q0) (Φ.ameas axT) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
          ((L.amFrame ax).len ax u.1 v.1) (m / n * (Real.pi * i ^ 2)) →
        ((∃ (N : ℕ) (a b c : ℕ → {X : P // G.Cong X P0 X Q0}), (∀ k < N,
          RC (G.planeG P0 Q0) {u, v} (a k) ∧ RC (G.planeG P0 Q0) {u, v} (b k) ∧
            RC (G.planeG P0 Q0) {u, v} (c k) ∧ ¬ (G.planeG P0 Q0).Col (a k) (b k) (c k)) ∧
          ∑ k ∈ Finset.range N, μ (a k) (b k) (c k) = m / n * (Real.pi * i ^ 2)) ↔ GaussForm n) := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  obtain ⟨j, hj, hY, Ga⟩ := L.bolyai_43_gauss ax hup hn hS
  have hij := L.unit_one ax hup hn hi hj hX hY
  subst hij
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ {μ} hμ hf {u v m n} huv m0 n0 co D => ⟨?_, fun g => ?_⟩⟩
  · rintro ⟨N, a, b, c, h, sum⟩
    obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
    obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
    have ar := area_unit axT h9 Φ hi t hT hμ hf
    have n0' : (0:ℝ) < n := by exact_mod_cast n0
    -- the radius is given by square roots
    have r0 := (L.amFrame ax).len_pos ax (fun k => huv (Subtype.ext k))
    have e := (disc_area axT h9 Φ hi t ar hT r0 _).1 D
    obtain ⟨r, hr⟩ : ∃ r, r = (L.amFrame ax).len ax u.1 v.1 / i := ⟨_, rfl⟩
    have ch : Real.cosh r = 1 + m / (2 * n) := by
      rw [← hr] at e
      have k : (m:ℝ) / n = Real.exp r - 2 + Real.exp (-r) :=
        mul_right_cancel₀ (show Real.pi * i ^ 2 ≠ 0 by positivity) (by rw [e]; ring)
      rw [Real.cosh_eq, show (m:ℝ) / (2 * n) = m / n / 2 by field_simp, k]; ring
    have q1 : QNum (Real.cosh r) := by
      rw [ch]; have := QNum.one.add ((QNum.nat m).div ((QNum.nat 2).mul (QNum.nat n))); exact_mod_cast this
    have q2 : QNum (Real.sinh r) := qnum_sq (by rw [Real.sinh_sq, sq]; exact (q1.mul q1).sub QNum.one)
    -- the coordinates with the axis uv
    obtain ⟨w, nw⟩ : ∃ w, ¬ (G.planeG P0 Q0).Col u v w := by
      by_contra k; push Not at k
      exact Φ.nE (c3 axT huv (k _) (k _) (k _))
    obtain ⟨V, M⟩ := model_exists axT h9 Φ t hT nw
    have triv : ∀ X Y, (G.planeG P0 Q0).Per X Y Y := fun X Y => per_trivial axT.h1 axT.h2 axT.h3 axT.h4 X Y
    have vu : V u = (1, 0, 0) := by
      have := M.coord (X := u) (ξ := 0) (η := 0) ⟨u, cll axT _ _, fun W _ => triv W u,
        Or.inl ⟨le_rfl, Or.inl rfl, dself axT Φ t u⟩, Or.inl ⟨rfl, rfl⟩⟩
      simpa using this
    have vv : V v = (Real.cosh r, Real.sinh r, 0) := by
      have := M.coord (X := v) (ξ := r) (η := 0) ⟨v, crr axT _ _, fun W _ => triv W v,
        Or.inl ⟨by rw [hr]; positivity, Or.inr (orefl axT huv.symm), hr.symm⟩, Or.inl ⟨rfl, rfl⟩⟩
      simpa using this
    have hV : ∀ X ∈ ({u, v} : Set _), VNum (V X) := fun X hX => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with k | k
      · rw [k, vu]; exact ⟨QNum.one, QNum.zero, QNum.zero⟩
      · rw [k, vv]; exact ⟨q1, q2, QNum.zero⟩
    have co' := fun {X} r => rc_coord axT h9 Φ t hT M hV (X := X) r
    have z := defect_cis_sum axT h9 Φ t hT M (a := a) (b := b) (c := c) N
      fun k hk => ⟨co' (h k hk).1, co' (h k hk).2.1, co' (h k hk).2.2.1, (h k hk).2.2.2⟩
    have s : ∑ k ∈ Finset.range N, Real.pi / 2 * defect axT Φ (a k) (b k) (c k) = m / n * Real.pi := by
      refine mul_left_cancel₀ (show i ^ 2 ≠ 0 by positivity) ?_
      rw [Finset.mul_sum, ← Finset.sum_congr rfl fun k _ => ar (a k) (b k) (c k), sum]; ring
    rw [s] at z
    -- from m to 1
    obtain ⟨x, y, hxy⟩ : ∃ x y : ℤ, (m:ℤ) * x + n * y = 1 := by
      have := Int.gcd_eq_gcd_ab m n
      rw [Int.gcd_natCast_natCast, co] at this
      exact ⟨_, _, this.symm⟩
    have hr : (m:ℝ) * x + n * y = 1 := by exact_mod_cast hxy
    refine gauss_only n0 ?_
    have : cis (2 * Real.pi / n) = cis (m / n * Real.pi) ^ (2 * x) := by
      have p := cis_two_pi y
      rw [← cis_int, ← mul_one (cis (((2 * x : ℤ) : ℝ) * _)), ← p, ← cis_add]; congr 1; push_cast; field_simp
      linear_combination -hr
    rw [this]; exact z.zpow _
  · obtain ⟨-, F⟩ := Ga hPQ axT Φ huv g
    obtain ⟨_, _, a, b, c, ⟨-, -, ra, rb, rc⟩, -, nc, A⟩ := F m m0
    refine ⟨8 * m, fun _ => a, fun _ => c, fun _ => b, fun _ _ => ⟨ra, rc, rb, nc⟩, ?_⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← (A hμ hf).1]; push_cast; ring

end LFrame

end Tarski
end Bolyai.Absolute
