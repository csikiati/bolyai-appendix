import Bolyai.Unit
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units

/-!
# The circle and Gauss's polygons (§43)

"Quoties tang z² vel numerus integer vel fractio rationalis fuerit, cujus denominator …:
per theoriam polygonorum ill. GAUSS … figuram rectilineam aequalem constituere licet."

* `QNum`: the numbers that arise from 1 by the four operations and square roots;
* `gauss_prime`: for a prime p = 2ʳ + 1 the p-th roots of unity are such numbers;
  Gauss's periods are halved r times;
* `GaussForm`, `gauss_root`: the same for every n of Gauss's form;
* `rcos_mul_pos`, `rcos_div_pos`, `rcos_avg`: cosines of constructed angles of S are multiplied
  and divided with right triangles and the parallels of §34 and §35;
* `rang_of_cos`: every angle whose cosine is such a number can be constructed in S;
* `LFrame.bolyai_43_gauss`: Bolyai's theorem.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Numbers by square roots, and Gauss's theorem -/

section Gauss

open Complex Finset

/-- **The numbers that arise from 1 by +, −, ·, : and square roots** ("per meras radices quadraticas"). -/
inductive QNum : ℝ → Prop
  | one : QNum 1
  | sub {x y : ℝ} : QNum x → QNum y → QNum (x - y)
  | mul {x y : ℝ} : QNum x → QNum y → QNum (x * y)
  | inv {x : ℝ} : QNum x → QNum x⁻¹
  | sqrt {x : ℝ} : 0 ≤ x → QNum x → QNum √x

namespace QNum

theorem zero : QNum 0 := by have := one.sub one; rwa [sub_self] at this

theorem neg {x : ℝ} (h : QNum x) : QNum (-x) := by have := zero.sub h; rwa [zero_sub] at this

theorem add {x y : ℝ} (h : QNum x) (k : QNum y) : QNum (x + y) := by
  have := h.sub k.neg; rwa [sub_neg_eq_add] at this

theorem div {x y : ℝ} (h : QNum x) (k : QNum y) : QNum (x / y) := h.mul k.inv

theorem nat (n : ℕ) : QNum n := by
  induction n with
  | zero => simpa using zero
  | succ n ih => push_cast; exact ih.add one

theorem two : QNum 2 := by exact_mod_cast nat 2

end QNum

/-- Complex numbers with such parts. -/
def CNum (z : ℂ) : Prop := QNum z.re ∧ QNum z.im

namespace CNum

theorem of_real {x : ℝ} (h : QNum x) : CNum (x : ℂ) := ⟨by simpa using h, by simpa using QNum.zero⟩

theorem add {z w : ℂ} (h : CNum z) (k : CNum w) : CNum (z + w) := ⟨h.1.add k.1, h.2.add k.2⟩

theorem sub {z w : ℂ} (h : CNum z) (k : CNum w) : CNum (z - w) := ⟨h.1.sub k.1, h.2.sub k.2⟩

theorem mul {z w : ℂ} (h : CNum z) (k : CNum w) : CNum (z * w) :=
  ⟨(h.1.mul k.1).sub (h.2.mul k.2), (h.1.mul k.2).add (h.2.mul k.1)⟩

theorem neg {z : ℂ} (h : CNum z) : CNum (-z) := ⟨h.1.neg, h.2.neg⟩

theorem inv {z : ℂ} (h : CNum z) : CNum z⁻¹ := by
  have n : QNum (normSq z) := by rw [normSq_apply]; exact (h.1.mul h.1).add (h.2.mul h.2)
  exact ⟨by rw [inv_re]; exact h.1.div n, by rw [inv_im]; exact h.2.neg.div n⟩

theorem one : CNum 1 := ⟨QNum.one, QNum.zero⟩

theorem pow {z : ℂ} (h : CNum z) (n : ℕ) : CNum (z ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem zpow {z : ℂ} (h : CNum z) (n : ℤ) : CNum (z ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact h.pow n
  | negSucc n => rw [zpow_negSucc]; exact (h.pow _).inv

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, CNum (f i)) : CNum (∑ i ∈ s, f i) :=
  Finset.sum_induction f CNum (fun _ _ => add) ⟨QNum.zero, QNum.zero⟩ h

/-- **Square roots of such complex numbers are such numbers.** -/
theorem of_sq {z : ℂ} (h : CNum (z ^ 2)) : CNum z := by
  obtain ⟨a, b⟩ := h
  have e1 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, mul_re]; ring
  have e2 : (z ^ 2).im = 2 * (z.re * z.im) := by rw [sq, mul_im]; ring
  rw [e1] at a
  rw [e2] at b
  -- |z|² is a square root
  have n : QNum (z.re ^ 2 + z.im ^ 2) := by
    have s : √((z.re ^ 2 - z.im ^ 2) * (z.re ^ 2 - z.im ^ 2) + 2 * (z.re * z.im) * (2 * (z.re * z.im))) =
        z.re ^ 2 + z.im ^ 2 := by
      rw [show (z.re ^ 2 - z.im ^ 2) * (z.re ^ 2 - z.im ^ 2) + 2 * (z.re * z.im) * (2 * (z.re * z.im)) =
        (z.re ^ 2 + z.im ^ 2) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [← s]
    exact QNum.sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) ((a.mul a).add (b.mul b))
  have r : ∀ {x : ℝ}, QNum (x ^ 2) → QNum x := fun {x} h => by
    have := QNum.sqrt (sq_nonneg x) h
    rw [Real.sqrt_sq_eq_abs] at this
    rcases abs_choice x with e | e <;> rw [e] at this
    · exact this
    · have := this.neg; rwa [neg_neg] at this
  constructor <;> refine r ?_
  · have := (n.add a).div QNum.two
    rwa [show (z.re ^ 2 + z.im ^ 2 + (z.re ^ 2 - z.im ^ 2)) / 2 = z.re ^ 2 by ring] at this
  · have := (n.sub a).div QNum.two
    rwa [show (z.re ^ 2 + z.im ^ 2 - (z.re ^ 2 - z.im ^ 2)) / 2 = z.im ^ 2 by ring] at this

/-- Two numbers with a given sum and product. -/
theorem of_sum_mul {z w : ℂ} (s : CNum (z + w)) (p : CNum (z * w)) : CNum z := by
  have two : CNum 2 := by have := one.add one; rwa [one_add_one_eq_two] at this
  have d : CNum (z - w) := of_sq (by
    have := (s.pow 2).sub ((two.pow 2).mul p)
    rwa [show (z + w) ^ 2 - 2 ^ 2 * (z * w) = (z - w) ^ 2 by ring] at this)
  have := (s.add d).mul two.inv
  rwa [show (z + w + (z - w)) * 2⁻¹ = z by ring] at this

end CNum

/-- cos x + i sin x. -/
noncomputable def cis (x : ℝ) : ℂ := Complex.exp (x * I)

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf

theorem cis_re (x : ℝ) : (cis x).re = Real.cos x := Complex.exp_ofReal_mul_I_re x

theorem cis_int (x : ℝ) (n : ℤ) : cis (n * x) = cis x ^ n := by
  unfold cis; rw [← Complex.exp_int_mul]; push_cast; ring_nf

theorem cis_two_pi (n : ℤ) : cis (n * (2 * Real.pi)) = 1 := by
  rw [cis_int]; unfold cis; push_cast; rw [Complex.exp_two_pi_mul_I, one_zpow]

/-- **Gauss's periods, halved again and again**: the p-th roots of unity, for a prime p = 2ʳ + 1. -/
theorem gauss_prime {p r : ℕ} (hp : p.Prime) (hr : p = 2 ^ r + 1) : CNum (cis (2 * Real.pi / p)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- Fermat's theorem
  have fermat : ∀ {u : ZMod p}, u ≠ 0 → u ^ (p - 1) = 1 := fun {u} h => by
    have k := pow_card_eq_one (x := Units.mk0 u h)
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at k
    have := congrArg Units.val k
    simpa using this
  -- the roots, by residues
  obtain ⟨e, he⟩ : ∃ e : ZMod p → ℂ, e = fun a => cis (a.val * (2 * Real.pi / p)) := ⟨_, rfl⟩
  have per : ∀ k : ℕ, cis ((k % p : ℕ) * (2 * Real.pi / p)) = cis (k * (2 * Real.pi / p)) := fun k => by
    have h : (k : ℝ) * (2 * Real.pi / p) = (k % p : ℕ) * (2 * Real.pi / p) + (k / p : ℕ) * (2 * Real.pi) := by
      have : (k : ℝ) = p * (k / p : ℕ) + (k % p : ℕ) := by exact_mod_cast (Nat.div_add_mod k p).symm
      rw [this]; field_simp; ring
    have z := cis_two_pi ((k / p : ℕ) : ℤ)
    rw [Int.cast_natCast] at z
    rw [h, cis_add, z, mul_one]
  have ea : ∀ a b, e (a + b) = e a * e b := fun a b => by
    rw [he]; simp only
    rw [ZMod.val_add, per, ← cis_add]; push_cast; ring_nf
  have e0 : e 0 = 1 := by rw [he]; simp [cis]
  have e1 : e 1 = cis (2 * Real.pi / p) := by
    rw [he]; simp only
    rw [ZMod.val_one'' hp.one_lt.ne', Nat.cast_one, one_mul]
  have ne1 : e 1 ≠ 1 := fun h => by
    rw [e1] at h
    unfold cis at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    have h2 : ((2 * Real.pi / p : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      have := mul_right_cancel₀ I_ne_zero (hn.trans (by ring : (n:ℂ) * (2 * Real.pi * I) = (n * (2 * Real.pi)) * I))
      rw [this]; push_cast; ring
    have h3 : 2 * Real.pi / p = n * (2 * Real.pi) := by exact_mod_cast h2
    have h4 : (1:ℝ) = n * p := by
      have := Real.pi_pos
      field_simp at h3; linarith
    have h5 : (1:ℤ) = n * p := by exact_mod_cast h4
    have h6 : (p:ℤ) ∣ 1 := ⟨n, by rw [h5]; ring⟩
    exact hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h6))
  -- the sum of all of them
  have all : ∑ a, e a = 0 := by
    have h : e 1 * ∑ a, e a = ∑ a, e a := by
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) e]
      exact Finset.sum_congr rfl fun a _ => (ea 1 a).symm
    have : (e 1 - 1) * ∑ a, e a = 0 := by rw [sub_mul, h]; ring
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne1)
  -- the periods
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Finset (ZMod p), U = fun j => Finset.univ.filter fun u => u ^ 2 ^ j = 1 := ⟨_, rfl⟩
  have mU : ∀ {j u}, u ∈ U j ↔ u ^ 2 ^ j = 1 := fun {j u} => by rw [hU]; simp
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ZMod p → ℂ, S = fun j a => ∑ u ∈ U j, e (a * u) := ⟨_, rfl⟩
  have u0 : ∀ {j u}, u ∈ U j → u ≠ 0 := fun h k => by
    rw [mU, k, zero_pow (by positivity)] at h; exact zero_ne_one h
  have inv : ∀ {j a u}, u ∈ U j → S j (a * u) = S j a := fun {j a u} h => by
    rw [hS]
    refine Finset.sum_bij (fun v _ => u * v) (fun v hv => ?_) (fun v _ w _ e => mul_left_cancel₀ (u0 h) e)
      (fun v hv => ⟨u⁻¹ * v, ?_, mul_inv_cancel_left₀ (u0 h) v⟩) (fun v _ => by rw [mul_assoc])
    · rw [mU] at *; rw [mul_pow, h, hv, one_mul]
    · rw [mU] at *; rw [mul_pow, inv_pow, h, hv, inv_one, one_mul]
  -- the top: all residues but 0
  have top : ∀ a, CNum (S r a) := fun a => by
    have hr' : 2 ^ r = p - 1 := (Nat.sub_eq_of_eq_add hr).symm
    have ef : U r = Finset.univ.erase 0 := by
      ext u; rw [mU, hr', Finset.mem_erase]
      refine ⟨fun h => ⟨fun k => ?_, Finset.mem_univ _⟩, fun h => fermat h.1⟩
      rw [k, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)] at h; exact zero_ne_one h
    by_cases h : a = 0
    · rw [hS]; simp only [h, zero_mul, e0]
      exact CNum.sum _ fun _ _ => CNum.one
    · have s : S r a = -1 := by
        rw [hS]; simp only
        rw [ef]
        have k : ∑ u, e (a * u) = 0 := by
          rw [← all]; exact Equiv.sum_comp (Equiv.mulLeft₀ a h) e
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), mul_zero, e0] at k
        linear_combination k
      rw [s]; exact CNum.one.neg
  -- one halving
  have step : ∀ j, j < r → (∀ a, CNum (S (j + 1) a)) → ∀ a, CNum (S j a) := fun j hj H a => by
    obtain ⟨h, hh⟩ : ∃ h : ZMod p, h ^ 2 ^ j = -1 := by
      obtain ⟨c, hc⟩ : ∃ c : ZMod p, c ≠ 0 ∧ c ^ 2 ^ (r - 1) = -1 := by
        have h2 : p - 1 = 2 ^ (r - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.ne_zero_of_lt hj))]
          exact Nat.sub_eq_of_eq_add hr
        by_contra no
        push Not at no
        have sub : Finset.univ.erase (0 : ZMod p) ⊆ (Polynomial.nthRoots (2 ^ (r - 1)) (1 : ZMod p)).toFinset :=
          fun c hc => by
            have c0 := (Finset.mem_erase.1 hc).1
            rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by positivity)]
            have := fermat c0
            rw [h2, pow_mul] at this
            exact (sq_eq_one_iff.1 this).resolve_right (no c c0)
        have k := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at k
        have k2 := _root_.le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots (2 ^ (r - 1)) (1 : ZMod p))
        have : 0 < 2 ^ (r - 1) := by positivity
        omega
      refine ⟨c ^ 2 ^ (r - 1 - j), ?_⟩
      rw [← pow_mul, ← pow_add, show r - 1 - j + j = r - 1 by omega]; exact hc.2
    have hh2 : h ^ 2 ∈ U j := by rw [mU, ← pow_mul, mul_comm, pow_mul, hh]; norm_num
    have h0 : h ≠ 0 := fun k => by
      rw [k, zero_pow (by positivity)] at hh
      exact one_ne_zero (neg_eq_zero.1 hh.symm)
    have neg1 : (-1 : ZMod p) ≠ 1 := fun k => by
      have hj' : 0 < r := by omega
      have : (2 : ZMod p) = 0 := by
        have := congrArg (1 + ·) k; norm_num at this; exact this.symm
      have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast this)
      have := Nat.le_of_dvd two_pos h2
      have := hp.two_le
      have h3 : p = 2 := by omega
      have : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right two_pos hj'
      omega
    have split : ∀ b, S (j + 1) b = S j b + S j (b * h) := fun b => by
      have d : U (j + 1) = U j ∪ (U j).image (h * ·) := by
        ext u; rw [mem_union, mem_image, mU, mU]
        constructor
        · intro k
          rw [pow_succ, pow_mul] at k
          rcases sq_eq_one_iff.1 k with e | e
          · exact Or.inl e
          · refine Or.inr ⟨h⁻¹ * u, ?_, mul_inv_cancel_left₀ h0 u⟩
            rw [mU, mul_pow, inv_pow, hh, e]; norm_num
        · rintro (k | ⟨v, hv, rfl⟩)
          · rw [pow_succ, pow_mul, k, one_pow]
          · rw [mU] at hv; rw [mul_pow, pow_succ, pow_mul, pow_mul, hh, hv]; norm_num
      have dj : Disjoint (U j) ((U j).image (h * ·)) := by
        rw [Finset.disjoint_left]
        intro u hu hv
        obtain ⟨v, hv0, rfl⟩ := mem_image.1 hv
        rw [mU] at hu
        have hv' := mU.1 hv0
        rw [mul_pow, hh, hv', mul_one] at hu
        exact neg1 hu
      rw [hS]; simp only
      rw [d, sum_union dj, sum_image (fun v _ w _ e => mul_left_cancel₀ h0 e)]
      simp only [mul_assoc]
    have prod : S j a * S j (a * h) = ∑ w ∈ U j, S j (a * (1 + h * w)) := by
      rw [hS]; simp only
      rw [Finset.sum_mul_sum, Finset.sum_comm (s := U j) (t := U j) (f := fun w u => e (a * (1 + h * w) * u))]
      refine Finset.sum_congr rfl fun u hu => ?_
      refine (Finset.sum_bij (fun w _ => u * w) (fun w hw => ?_)
        (fun v _ w _ k => mul_left_cancel₀ (u0 hu) k)
        (fun v hv => ⟨u⁻¹ * v, ?_, mul_inv_cancel_left₀ (u0 hu) v⟩) (fun w _ => ?_)).symm
      · rw [mU] at *; rw [mul_pow, hu, hw, one_mul]
      · rw [mU] at *; rw [mul_pow, inv_pow, hu, hv, inv_one, one_mul]
      · rw [← ea]; congr 1; ring
    have swap : ∑ w ∈ U j, S j (a * (1 + h * w)) = ∑ w ∈ U j, S j (a * (1 + h * w) * h) := by
      have inU : ∀ w ∈ U j, (h ^ 2 * w)⁻¹ ∈ U j := fun w hw => by
        rw [mU] at *; rw [inv_pow, mul_pow, hh2, hw, mul_one, inv_one]
      refine Finset.sum_bij (fun w _ => (h ^ 2 * w)⁻¹) (fun w hw => inU w hw) (fun v _ w _ k => ?_)
        (fun v hv => ⟨(h ^ 2 * v)⁻¹, inU v hv, ?_⟩) (fun w hw => ?_)
      · exact mul_left_cancel₀ (pow_ne_zero 2 h0) (inv_injective k)
      · have := u0 hv; field_simp
      · have w0 := u0 hw
        rw [← inv (a := a * (1 + h * (h ^ 2 * w)⁻¹) * h) hw]
        congr 1; field_simp; ring
    have two : (2 : ℂ) * (S j a * S j (a * h)) = ∑ w ∈ U j, S (j + 1) (a * (1 + h * w)) := by
      have k := prod.trans swap
      rw [two_mul]
      nth_rewrite 1 [prod]
      rw [k, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => (split _).symm
    have c2 : CNum 2 := by have := CNum.one.add CNum.one; rwa [one_add_one_eq_two] at this
    have pr : CNum (S j a * S j (a * h)) := by
      have := c2.inv.mul (two ▸ CNum.sum _ fun w _ => H _ : CNum (2 * (S j a * S j (a * h))))
      rwa [inv_mul_cancel_left₀ two_ne_zero] at this
    exact CNum.of_sum_mul (split a ▸ H a) pr
  have down : ∀ k, k ≤ r → ∀ a, CNum (S (r - k) a) := fun k => by
    induction k with
    | zero => exact fun _ => top
    | succ k ih =>
      intro hk
      refine step _ (by omega) ?_
      rw [show r - (k + 1) + 1 = r - k by omega]
      exact ih (by omega)
  have f := down r le_rfl 1
  rw [Nat.sub_self, hS] at f
  have : U 0 = {1} := by ext u; rw [mU]; simp
  simp only [this, sum_singleton, mul_one, e1] at f
  exact f

end Gauss

section GaussForm

open Complex

/-- **Gauss's form, as Bolyai states it**: n > 0, and every prime factor of n is 2 — "qui solus quotvis
vicibus occurrere potest" — or a prime 2ᵐ + 1 that occurs only once. -/
def GaussForm (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ ((∃ m, p = 2 ^ m + 1) ∧ ¬ p ^ 2 ∣ n)

theorem GaussForm.of_mul {n k : ℕ} (h : GaussForm (k * n)) : GaussForm n := by
  refine ⟨Nat.pos_of_ne_zero fun e => ?_, fun p hp d => ?_⟩
  · have := h.1; rw [e, mul_zero] at this; exact absurd this (Nat.lt_irrefl 0)
  · rcases h.2 p hp (d.mul_left k) with e | ⟨a, b⟩
    · exact Or.inl e
    · exact Or.inr ⟨a, fun d2 => b (d2.mul_left k)⟩

theorem GaussForm.two_mul {n : ℕ} (h : GaussForm n) : GaussForm (2 * n) := by
  refine ⟨Nat.mul_pos two_pos h.1, fun p hp d => ?_⟩
  by_cases e : p = 2
  · exact Or.inl e
  · have cp : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 e
    rcases h.2 p hp (cp.dvd_of_dvd_mul_left d) with e' | ⟨a, b⟩
    · exact Or.inl e'
    · exact Or.inr ⟨a, fun d2 => b ((cp.pow_left 2).dvd_of_dvd_mul_left d2)⟩

/-- **Gauss's theorem**: for n of this form the n-th roots of unity are given by square roots. -/
theorem gauss_root (n : ℕ) (h : GaussForm n) : CNum (cis (2 * Real.pi / n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases n1 : n = 1
    · have z := cis_two_pi 1
      rw [n1]
      rw [Int.cast_one, one_mul] at z
      rw [Nat.cast_one, div_one, z]; exact CNum.one
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd n1
    have h' := h.of_mul
    have k0 : (k:ℝ) ≠ 0 := by exact_mod_cast h'.1.ne'
    have p0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have ck := ih k (lt_mul_of_one_lt_left h'.1 hp.one_lt) h'
    rcases h.2 p hp (Dvd.intro k rfl) with e | ⟨⟨m, hm⟩, sq⟩
    · -- a square root
      refine CNum.of_sq ?_
      rw [e]
      have : cis (2 * Real.pi / ((2 * k : ℕ) : ℝ)) ^ 2 = cis (2 * Real.pi / k) := by
        rw [pow_two, ← cis_add]; congr 1; push_cast; field_simp; ring
      rw [this]; exact ck
    · -- 1/(pk) = y/p + x/k
      have cp := gauss_prime hp hm
      have co : Nat.Coprime p k := (hp.coprime_iff_not_dvd).2 fun ⟨j, hj⟩ => sq ⟨j, by rw [hj]; ring⟩
      obtain ⟨x, y, hxy⟩ : ∃ x y : ℤ, (p:ℤ) * x + k * y = 1 := by
        have := Int.gcd_eq_gcd_ab p k
        rw [Int.gcd_natCast_natCast, co] at this
        exact ⟨_, _, this.symm⟩
      have hr : (p:ℝ) * x + k * y = 1 := by exact_mod_cast hxy
      have : cis (2 * Real.pi / ((p * k : ℕ) : ℝ)) = cis (2 * Real.pi / p) ^ y * cis (2 * Real.pi / k) ^ x := by
        rw [← cis_int, ← cis_int, ← cis_add]; congr 1; push_cast; field_simp
        linear_combination -hr
      rw [this]; exact (cp.zpow y).mul (ck.zpow x)

/-- cos and sin of every multiple of 4R : n. -/
theorem gauss_cos {n : ℕ} (h : GaussForm n) (k : ℕ) : QNum (Real.cos (k * (2 * Real.pi / n))) := by
  have := (gauss_root n h).pow k
  have e := cis_int (2 * Real.pi / n) k
  rw [Int.cast_natCast, zpow_natCast] at e
  rw [← e] at this
  have r := this.1
  rwa [cis_re] at r

end GaussForm

/-! ### The arithmetic of angles and lengths in S -/

section Arith

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hS : G.SPar)
  (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
  {S : Set P}

/-- The angle a (in right angles) is constructed from the points of S. -/
def RAng (S : Set P) (a : ℝ) : Prop :=
  ∃ X O Y, RC G S X ∧ RC G S O ∧ RC G S Y ∧ ¬ G.Col O X Y ∧ ang ax Φ X O Y = a

omit Φ in
/-- The length x (in units of i) is constructed from the points of S. -/
def RLen (_ : G.Abs) (l : P → P → ℝ) (i : ℝ) (S : Set P) (x : ℝ) : Prop :=
  ∃ U V, RC G S U ∧ RC G S V ∧ U ≠ V ∧ l U V / i = x

include h9 hS

omit hS in
theorem rang_range {a : ℝ} (h : RAng ax Φ S a) : 0 < a ∧ a < 2 := by
  obtain ⟨X, O, Y, -, -, -, n, e⟩ := h
  rw [← e]; exact ⟨Φ.ameas_pos ax h9 n, Φ.ameas_lt_two ax h9 n⟩

omit hS in
/-- The supplement. -/
theorem rang_supp {a : ℝ} (h : RAng ax Φ S a) : RAng ax Φ S (2 - a) := by
  obtain ⟨X, O, Y, x, o, y, n, e⟩ := h
  obtain ⟨X', mX⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O X
  have hOX := (ncne ax n).1
  have hX' : X' ≠ O := fun k => hOX.symm (by rw [k] at mX; exact ax.h3 _ _ _ mX.2)
  have n' : ¬ G.Col O Y X' := fun k => n (by
    have := mX.1
    have k' := c3 ax hX'.symm (cll ax _ _) (by cb ax this : G.Col O X' X) (by cp ax k)
    exact k')
  have s := Φ.ameas_supp ax h9 (A := X) (B := O) (C := Y) (D := X') n mX.1 hX'
  exact ⟨Y, O, X', y, o, rc_reflect ax x o mX, n', by simp only [ang] at *; linarith⟩

/-- Half an angle. -/
theorem rang_half {a : ℝ} (h : RAng ax Φ S a) : RAng ax Φ S (a / 2) := by
  obtain ⟨X, O, Y, x, o, y, n, e⟩ := h
  obtain ⟨M, m, b, hM, -, a1, -⟩ := rc_bisect ax h9 Φ hS o x y (fun k => n (by cp ax k))
  exact ⟨X, O, M, x, o, m, fun k => n (c3 ax hM.symm (by cp ax k) (cll ax _ _) (by cb ax b)), by rw [a1, e]⟩

/-- An acute angle in a right triangle xfy, right at f. -/
theorem rang_tri {a : ℝ} (h : RAng ax Φ S a) (h1 : a < 1) : ∃ X Y F, RC G S X ∧ RC G S Y ∧ RC G S F ∧
    ¬ G.Col Y F X ∧ G.Per Y F X ∧ ang ax Φ X Y F = a := by
  have _ := hS
  obtain ⟨X, O, Y, x, o, y, n, e⟩ := h
  have ac := acute_of_ang ax Φ h9 (A := X) (B := O) (C := Y) n (by rw [e]; exact h1)
  have hOX := (ncne ax n).1
  have hOY := (ncne ax n).2.1
  obtain ⟨F, oF, cF, pF, -⟩ := ray_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (X := X) (Y := O) (Z := Y) (Pp := X) (fun k => n (by cp ax k)) ac
    (orefl ax hOX.symm)
  have nF : ¬ G.Col O F X := fun k => n (c3 ax oF.1.symm (cll ax _ _) (by cp ax k) (by cp ax cF))
  have a1 := ang_out ax Φ (X := X) (Y := O) (Z := Y) (X' := X) (Z' := F) n (orefl ax hOX.symm) oF
  exact ⟨X, O, F, x, o, rc_foot ax h9 o y hOY x cF pF, nF, pF O (cll ax _ _), by rw [← a1, e]⟩

/-- An acute constructed angle at a given vertex, on a given side of a given ray. -/
theorem rang_at {a : ℝ} (h : RAng ax Φ S a) (h1 : a < 1) {O E N : P} (o : RC G S O) (e : RC G S E)
    (n : ¬ G.Col O E N) : ∃ M, RC G S M ∧ G.OS O E M N ∧ ¬ G.Col O E M ∧ ang ax Φ E O M = a := by
  obtain ⟨X, Y, F, x, y, f, nF, p, ea⟩ := rang_tri ax h9 Φ hS h h1
  obtain ⟨M, m, os, em⟩ := rc_copy ax h9 Φ x y f nF p o e n
  have nM : ¬ G.Col O E M := by obtain ⟨_, k, -⟩ := os; exact k.1
  exact ⟨M, m, os, nM, by rw [ang_comm ax Φ nM, em, ea]⟩

/-- The difference of two angles, the smaller one acute. -/
theorem rang_sub {a b : ℝ} (h : RAng ax Φ S a) (k : RAng ax Φ S b) (b1 : b < 1) (ba : b < a) :
    RAng ax Φ S (a - b) := by
  obtain ⟨X, O, Y, x, o, y, n, e⟩ := h
  obtain ⟨M, m, os, nM, em⟩ := rang_at ax h9 Φ hS k b1 o x n
  obtain ⟨s, n', -⟩ := ang_between ax h9 Φ (O := O) (H := X) (N := M) (R := Y) nM n os (by rw [em, e]; exact ba)
  exact ⟨M, O, Y, m, o, y, n', by linarith⟩

/-- The sum, if one is acute and the sum is less than 2R. -/
theorem rang_add {a b : ℝ} (h : RAng ax Φ S a) (k : RAng ax Φ S b) (b1 : b < 1) (ab : a + b < 2) :
    RAng ax Φ S (a + b) := by
  have := rang_supp ax h9 Φ (rang_sub ax h9 Φ hS (rang_supp ax h9 Φ h) k b1 (by linarith))
  rwa [show 2 - (2 - a - b) = a + b by ring] at this

include t

/-- **From the angle to the length** (§35): tanh x = cos a. -/
theorem len_of_ang (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
    {a : ℝ} (h : RAng ax Φ S a) (h1 : a < 1) :
    ∃ x, RLen ax l i S x ∧ 0 < x ∧ Real.sinh x = Real.cos (Real.pi / 2 * a) * Real.cosh x := by
  obtain ⟨a0, -⟩ := rang_range ax h9 Φ h
  obtain ⟨X, Y, F, x, y, f, nF, p, ea⟩ := rang_tri ax h9 Φ hS h h1
  obtain ⟨U, V, u, v, hUV, e⟩ := rc_par_len ax h9 Φ t hS h10 x y f nF p
  have x0 := t.pos hUV
  rw [ea] at e
  refine ⟨_, ⟨U, V, u, v, hUV, rfl⟩, x0, ?_⟩
  have pi0 := half_pos Real.pi_pos
  have b1 := mul_lt_mul_of_pos_left h1 pi0
  have b0 := mul_pos pi0 a0
  have c0 := Real.cos_pos_of_mem_Ioo (x := Real.pi / 2 * a) ⟨by linarith, by linarith⟩
  refine (sq_eq_sq₀ (LFrame.sinh_pos_of_pos x0).le (by positivity)).1 ?_
  have s := Real.sin_sq_add_cos_sq (Real.pi / 2 * a)
  have e2 : (Real.cosh (l U V / i) * Real.sin (Real.pi / 2 * a)) ^ 2 = 1 := by rw [e, one_pow]
  rw [Real.sinh_sq]
  linear_combination -Real.cosh (l U V / i) ^ 2 * s + e2

/-- **From the length to the angle** (§34). -/
theorem ang_of_len {x : ℝ} (h : RLen ax l i S x) :
    ∃ a, RAng ax Φ S a ∧ a < 1 ∧ Real.sinh x = Real.cos (Real.pi / 2 * a) * Real.cosh x := by
  obtain ⟨U, V, u, v, hUV, rfl⟩ := h
  obtain ⟨N, n', nN, pN⟩ := rc_perp ax h9 v u hUV.symm
  have hVN := (ncne ax nN).2.1
  obtain ⟨M, m, par, lt, e⟩ := core34 ax h9 Φ t hS n' v u (N := N) (fun k => nN (by cp ax k))
    (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pN) hVN (cll ax _ _)
  obtain ⟨nM, -⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 par
  have nM' : ¬ G.Col U M V := fun k => nM (by cp ax k)
  have r := Φ.ameas_pos ax h9 nM'
  refine ⟨_, ⟨M, U, V, m, u, v, nM', rfl⟩, lt, ?_⟩
  have pi0 := half_pos Real.pi_pos
  have b1 := mul_lt_mul_of_pos_left lt pi0
  have b0 := mul_pos pi0 r
  have c0 := Real.cos_pos_of_mem_Ioo (x := Real.pi / 2 * ang ax Φ M U V) ⟨by linarith, by linarith⟩
  refine (sq_eq_sq₀ (LFrame.sinh_pos_of_pos (t.pos hUV)).le (by positivity)).1 ?_
  have s := Real.sin_sq_add_cos_sq (Real.pi / 2 * ang ax Φ M U V)
  have e2 : (Real.cosh (l U V / i) * Real.sin (Real.pi / 2 * ang ax Φ M U V)) ^ 2 = 1 := by rw [e, one_pow]
  rw [Real.sinh_sq]
  linear_combination -Real.cosh (l U V / i) ^ 2 * s + e2

/-- A right triangle with a constructed hypotenuse and a constructed angle. -/
theorem tri_hyp {a c : ℝ} (h : RAng ax Φ S a) (h1 : a < 1) (k : RLen ax l i S c) :
    ∃ A C B, RC G S A ∧ RC G S C ∧ RC G S B ∧ ¬ G.Col A C B ∧ G.Per A C B ∧ ang ax Φ B A C = a ∧
      l A B / i = c := by
  have _ := t
  obtain ⟨X, Y, F, x, y, f, nF, p, ea⟩ := rang_tri ax h9 Φ hS h h1
  obtain ⟨U, V, u, v, hUV, rfl⟩ := k
  have hYX := (ncne ax nF).2.1
  have hYF := (ncne ax nF).1
  obtain ⟨B, b, oB, eB⟩ := rc_ray ax y x u v hYX hUV
  have ac := acute_of_ang ax Φ h9 (A := X) (B := Y) (C := F) (fun k => nF (by cp ax k)) (by rw [ea]; exact h1)
  obtain ⟨C, oC, cC, pC, nB⟩ := ray_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (X := X) (Y := Y) (Z := F) (Pp := B) nF ac oB
  have nC : ¬ G.Col Y C B := fun k => nB (c3 ax oC.1.symm (cll ax _ _) (by cp ax cC) k)
  have e := ang_out ax Φ (X := X) (Y := Y) (Z := F) (X' := B) (Z' := C) (fun k => nF (by cp ax k)) oB oC
  exact ⟨Y, C, B, y, rc_foot ax h9 y f hYF b cC pC, b, nC, pC Y (cll ax _ _), by rw [← e, ea], t.cong eB⟩

/-- cos a · tanh c = tanh b in a right triangle. -/
theorem leg_real {A B C : P} (n : ¬ G.Col A C B) (p : G.Per A C B) :
    Real.cos (Real.pi / 2 * ang ax Φ B A C) * Real.sinh (l A B / i) * Real.cosh (l A C / i) =
      Real.sinh (l A C / i) * Real.cosh (l A B / i) := by
  have c := trig_cos ax h9 Φ t hS n p
  rw [c, t.pyth n p]; ring

end Arith

/-! ### Every angle whose cosine is given by square roots -/

section CosSet

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hS : G.SPar)
  (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
  {S : Set P}

/-- x is the cosine of a constructed angle. -/
def RCos (S : Set P) (x : ℝ) : Prop := ∃ a, RAng ax Φ S a ∧ Real.cos (Real.pi / 2 * a) = x

include h9

theorem rcos_lt {x : ℝ} (h : RCos ax Φ S x) : -1 < x ∧ x < 1 := by
  obtain ⟨a, r, rfl⟩ := h
  obtain ⟨a0, a2⟩ := rang_range ax h9 Φ r
  have pi0 := half_pos Real.pi_pos
  have b0 := mul_pos pi0 a0
  have b2 := mul_lt_mul_of_pos_left a2 pi0
  have s := pow_pos (Real.sin_pos_of_pos_of_lt_pi b0 (by linarith)) 2
  rw [Real.sin_sq] at s
  exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by linarith))

/-- A positive cosine belongs to an acute angle. -/
theorem rcos_acute {x : ℝ} (h : RCos ax Φ S x) (h0 : 0 < x) :
    ∃ a, RAng ax Φ S a ∧ 0 < a ∧ a < 1 ∧ Real.cos (Real.pi / 2 * a) = x := by
  obtain ⟨a, r, e⟩ := h
  obtain ⟨a0, a2⟩ := rang_range ax h9 Φ r
  refine ⟨a, r, a0, ?_, e⟩
  by_contra k; push Not at k
  have pi0 := half_pos Real.pi_pos
  have b2 := mul_lt_mul_of_pos_left a2 pi0
  have b1 := mul_le_mul_of_nonneg_left k pi0.le
  have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := Real.pi / 2 * a) (by linarith) (by linarith)
  linarith

theorem rcos_neg {x : ℝ} (h : RCos ax Φ S x) : RCos ax Φ S (-x) := by
  obtain ⟨a, r, rfl⟩ := h
  refine ⟨_, rang_supp ax h9 Φ r, ?_⟩
  rw [show Real.pi / 2 * (2 - a) = Real.pi - Real.pi / 2 * a by ring, Real.cos_pi_sub]

theorem rang_one {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) : RAng ax Φ S 1 := by
  obtain ⟨X, x, n, p⟩ := rc_perp ax h9 o e hOE
  exact ⟨E, O, X, e, o, x, n, ang_right ax h9 Φ p hOE.symm (ncne ax n).2.1.symm⟩

include t hS

omit h9 in
theorem tanh_inj {x y u : ℝ} (hx : Real.sinh x = u * Real.cosh x) (hy : Real.sinh y = u * Real.cosh y) : x = y := by
  have _ := t
  have _ := hS
  have : Real.sinh (x - y) = 0 := by rw [Real.sinh_sub, hx, hy]; ring
  rcases lt_trichotomy (x - y) 0 with k | k | k
  · have q := LFrame.sinh_pos_of_pos (show 0 < -(x - y) by linarith)
    rw [Real.sinh_neg, this] at q; linarith
  · linarith
  · have q := LFrame.sinh_pos_of_pos k
    linarith

include h10

theorem rcos_mul_pos {x y : ℝ} (h : RCos ax Φ S x) (k : RCos ax Φ S y) (x0 : 0 < x) (y0 : 0 < y) :
    RCos ax Φ S (x * y) := by
  obtain ⟨a, r, -, a1, ea⟩ := rcos_acute ax h9 Φ h x0
  obtain ⟨b, s, -, b1, eb⟩ := rcos_acute ax h9 Φ k y0
  obtain ⟨c, lc, -, ec⟩ := len_of_ang ax h9 Φ t hS h10 s b1
  obtain ⟨A, C, B, ra, rc, -, n, p, e, e2⟩ := tri_hyp ax h9 Φ t hS r a1 lc
  have g := leg_real ax h9 Φ t hS n p
  rw [e, ea, e2, ec, eb] at g
  obtain ⟨d, rd, -, ed⟩ := ang_of_len ax h9 Φ t hS (S := S) ⟨A, C, ra, rc, (ncne ax n).1, rfl⟩
  refine ⟨d, rd, ?_⟩
  have c1 := Real.cosh_pos (l A C / i)
  have c2 := Real.cosh_pos c
  rw [ed] at g
  refine mul_right_cancel₀ (mul_pos c1 c2).ne' ?_
  linear_combination -g

theorem rcos_div_pos {x y : ℝ} (h : RCos ax Φ S x) (k : RCos ax Φ S y) (x0 : 0 < x) (xy : x < y) :
    RCos ax Φ S (x / y) := by
  obtain ⟨a, r, -, a1, ea⟩ := rcos_acute ax h9 Φ h x0
  obtain ⟨b, s, -, b1, eb⟩ := rcos_acute ax h9 Φ k (by linarith)
  obtain ⟨u, ⟨U, V, ru, rv, hUV, e1⟩, -, eu⟩ := len_of_ang ax h9 Φ t hS h10 r a1
  obtain ⟨w, ⟨W, Z, rw', rz, hWZ, e2⟩, -, ew⟩ := len_of_ang ax h9 Φ t hS h10 s b1
  rw [ea] at eu
  rw [eb] at ew
  have cu := Real.cosh_pos u
  have cw := Real.cosh_pos w
  have lt : u < w := by
    by_contra q; push Not at q
    have g := sinh_nn (show 0 ≤ u - w by linarith)
    rw [Real.sinh_sub, eu, ew] at g
    have := mul_pos (sub_pos.2 xy) (mul_pos cu cw)
    linarith
  obtain ⟨O, E, o, e, hOE⟩ : ∃ O E, RC G S O ∧ RC G S E ∧ O ≠ E := ⟨U, V, ru, rv, hUV⟩
  obtain ⟨K, Z', rk, rz', n, p, eK, eZ⟩ := rc_hyp_leg ax h9 Φ t o e rw' rz ru rv hOE hUV (by rw [e1, e2]; exact lt)
  have g := leg_real ax h9 Φ t hS n p
  have g1 : l K Z' / i = w := by rw [← e2]; exact t.cong eZ
  have g2 : l K O / i = u := by rw [← e1]; exact t.cong (by cg ax eK)
  rw [g1, g2, eu, ew] at g
  refine ⟨_, ⟨Z', K, O, rz', rk, o, fun k => n (by cp ax k), rfl⟩, ?_⟩
  rw [eq_div_iff (by linarith)]
  exact mul_right_cancel₀ (mul_pos cu cw).ne' (by linear_combination g)

theorem rcos_mul {x y : ℝ} (z : RCos ax Φ S 0) (h : RCos ax Φ S x) (k : RCos ax Φ S y) :
    RCos ax Φ S (x * y) := by
  have M := fun {x y} => rcos_mul_pos ax h9 Φ t hS h10 (S := S) (x := x) (y := y)
  have N := fun {x} => rcos_neg ax h9 Φ (S := S) (x := x)
  rcases lt_trichotomy x 0 with x0 | x0 | x0
  · rcases lt_trichotomy y 0 with y0 | y0 | y0
    · have := M (N h) (N k) (by linarith) (by linarith); rwa [neg_mul_neg] at this
    · rw [y0, mul_zero]; exact z
    · have := N (M (N h) k (by linarith) y0); rwa [neg_mul, neg_neg] at this
  · rw [x0, zero_mul]; exact z
  · rcases lt_trichotomy y 0 with y0 | y0 | y0
    · have := N (M h (N k) x0 (by linarith)); rwa [mul_neg, neg_neg] at this
    · rw [y0, mul_zero]; exact z
    · exact M h k x0 y0

/-- **The mean of two cosines** is a product of cosines: ½(cos u + cos v) = cos ½(u + v) cos ½(u − v). -/
theorem rcos_avg {x y : ℝ} (z : RCos ax Φ S 0) (h : RCos ax Φ S x) (k : RCos ax Φ S y) :
    RCos ax Φ S ((x + y) / 2) := by
  have key : ∀ {a b : ℝ}, RAng ax Φ S a → RAng ax Φ S b → b < a →
      RCos ax Φ S ((Real.cos (Real.pi / 2 * a) + Real.cos (Real.pi / 2 * b)) / 2) := fun {a b} r s lt => by
    obtain ⟨a0, a2⟩ := rang_range ax h9 Φ r
    obtain ⟨b0, b2⟩ := rang_range ax h9 Φ s
    -- half the difference
    have d : RAng ax Φ S ((a - b) / 2) := by
      by_cases b1 : b < 1
      · exact rang_half ax h9 Φ hS (rang_sub ax h9 Φ hS r s b1 lt)
      · have := rang_sub ax h9 Φ hS (rang_supp ax h9 Φ s) (rang_supp ax h9 Φ r) (by linarith) (by linarith)
        rw [show 2 - b - (2 - a) = a - b by ring] at this
        exact rang_half ax h9 Φ hS this
    have u := rang_add ax h9 Φ hS s d (by linarith) (by linarith)
    have := rcos_mul ax h9 Φ t hS h10 z ⟨_, u, rfl⟩ ⟨_, d, rfl⟩
    have e1 := Real.cos_add (Real.pi / 2 * (b + (a - b) / 2)) (Real.pi / 2 * ((a - b) / 2))
    have e2 := Real.cos_sub (Real.pi / 2 * (b + (a - b) / 2)) (Real.pi / 2 * ((a - b) / 2))
    rw [show Real.pi / 2 * (b + (a - b) / 2) + Real.pi / 2 * ((a - b) / 2) = Real.pi / 2 * a by ring] at e1
    rw [show Real.pi / 2 * (b + (a - b) / 2) - Real.pi / 2 * ((a - b) / 2) = Real.pi / 2 * b by ring] at e2
    rw [e1, e2]
    convert this using 1; ring
  obtain ⟨a, r, rfl⟩ := id h
  obtain ⟨b, s, rfl⟩ := id k
  rcases lt_trichotomy a b with q | q | q
  · rw [add_comm]; exact key s r q
  · rw [q, add_self_div_two]; exact k
  · exact key r s q

theorem rcos_pow {x : ℝ} (z : RCos ax Φ S 0) (h : RCos ax Φ S x) (n : ℕ) : RCos ax Φ S (x / 2 ^ n) := by
  induction n with
  | zero => rw [pow_zero, div_one]; exact h
  | succ n ih =>
    have := rcos_avg ax h9 Φ t hS h10 z ih z
    rwa [add_zero, div_div, ← pow_succ] at this

/-- cos ⅔R = ½, from the angle ⅓R of §38. -/
theorem rcos_half {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) : RCos ax Φ S (1 / 2) := by
  obtain ⟨Y, F, X, y, f, x, n, p, s⟩ := rc_third ax h9 Φ t hS h10 o e hOE
  have r := right_range ax h9 Φ hS n p
  have k := rang_sub ax h9 Φ hS (rang_one ax h9 Φ o e hOE)
    ⟨X, Y, F, x, y, f, fun k => n (by cp ax k), rfl⟩ (by linarith [r.2.1, r.2.2]) (by linarith [r.2.1, r.2.2])
  refine ⟨_, k, ?_⟩
  rw [mul_sub, mul_one, Real.cos_pi_div_two_sub]; exact s

/-- What is constructed after division by a power of 2 is constructed, if it is a cosine at all. -/
theorem rcos_up {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) {x : ℝ} {n : ℕ}
    (h : RCos ax Φ S (x / 2 ^ n)) (h1 : -1 < x) (h2 : x < 1) : RCos ax Φ S x := by
  have z : RCos ax Φ S 0 := ⟨1, rang_one ax h9 Φ o e hOE, by rw [mul_one, Real.cos_pi_div_two]⟩
  have pos : ∀ {x : ℝ}, RCos ax Φ S (x / 2 ^ n) → 0 < x → x < 1 → RCos ax Φ S x := fun {x} h x0 x1 => by
    cases n with
    | zero => rwa [pow_zero, div_one] at h
    | succ n =>
      have u := rcos_pow ax h9 Φ t hS h10 z (rcos_half ax h9 Φ t hS h10 o e hOE) n
      rw [div_div, ← pow_succ'] at u
      have p : (0:ℝ) < 2 ^ (n + 1) := by positivity
      have := rcos_div_pos ax h9 Φ t hS h10 h u (by positivity) (by rw [div_lt_div_iff_of_pos_right p]; exact x1)
      rwa [div_div_div_cancel_right₀ p.ne', div_one] at this
  rcases lt_trichotomy x 0 with x0 | x0 | x0
  · have := rcos_neg ax h9 Φ (pos (x := -x) (by rw [neg_div]; exact rcos_neg ax h9 Φ h) (by linarith) (by linarith))
    rwa [neg_neg] at this
  · rw [x0]; exact z
  · exact pos h x0 h2

/-- **Every number given by square roots is, up to a power of 2, the cosine of a constructed angle.** -/
theorem rcos_qnum {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) {x : ℝ} (h : QNum x) :
    ∃ n : ℕ, RCos ax Φ S (x / 2 ^ n) := by
  have z : RCos ax Φ S 0 := ⟨1, rang_one ax h9 Φ o e hOE, by rw [mul_one, Real.cos_pi_div_two]⟩
  have hf := rcos_half ax h9 Φ t hS h10 o e hOE
  have down := fun {x} (h : RCos ax Φ S x) n => rcos_pow ax h9 Φ t hS h10 z h n
  have sub : ∀ {x y : ℝ}, (∃ n : ℕ, RCos ax Φ S (x / 2 ^ n)) → (∃ n : ℕ, RCos ax Φ S (y / 2 ^ n)) →
      ∃ n : ℕ, RCos ax Φ S ((x - y) / 2 ^ n) := fun {x y} ⟨n, a⟩ ⟨k, b⟩ => by
    have := rcos_avg ax h9 Φ t hS h10 z (down a k) (rcos_neg ax h9 Φ (down b n))
    refine ⟨n + k + 1, ?_⟩
    convert this using 1
    rw [pow_succ, pow_add]; field_simp; ring
  have one : ∃ n : ℕ, RCos ax Φ S (1 / 2 ^ n) := ⟨1, by rw [pow_one]; exact hf⟩
  induction h with
  | one => exact one
  | sub _ _ a b => exact sub a b
  | mul _ _ a b =>
    obtain ⟨n, a⟩ := a
    obtain ⟨k, b⟩ := b
    refine ⟨n + k, ?_⟩
    have := rcos_mul ax h9 Φ t hS h10 z a b
    rwa [div_mul_div_comm, ← pow_add] at this
  | @inv x _ a =>
    obtain ⟨n, a⟩ := a
    have pos : ∀ {x : ℝ}, RCos ax Φ S (x / 2 ^ n) → 0 < x → ∃ n : ℕ, RCos ax Φ S (x⁻¹ / 2 ^ n) :=
      fun {x} a x0 => by
        have s0 : 0 < x / 2 ^ n := by positivity
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one s0 (show (1 / 2 : ℝ) < 1 by norm_num)
        have p2 : (0:ℝ) < 2 ^ k := by positivity
        rw [one_div_pow] at hk
        have u := down hf k
        rw [div_div, ← pow_succ'] at u
        have lt : (1:ℝ) / 2 ^ (k + 1) < x / 2 ^ n := by
          refine _root_.lt_of_le_of_lt ?_ hk
          rw [pow_succ]
          exact one_div_le_one_div_of_le p2 (by linarith)
        have := down (rcos_div_pos ax h9 Φ t hS h10 u a (by positivity) lt) n
        refine ⟨k + 1, ?_⟩
        convert this using 1
        field_simp
    rcases lt_trichotomy x 0 with x0 | x0 | x0
    · obtain ⟨k, b⟩ := pos (x := -x) (by rw [neg_div]; exact rcos_neg ax h9 Φ a) (by linarith)
      have := rcos_neg ax h9 Φ b
      rw [inv_neg, neg_div, neg_neg] at this
      exact ⟨k, this⟩
    · exact ⟨0, by rw [x0, inv_zero, zero_div]; exact z⟩
    · exact pos a x0
  | @sqrt x x0 _ a =>
    rcases eq_or_lt_of_le x0 with e' | x0
    · exact ⟨0, by rw [← e', Real.sqrt_zero, zero_div]; exact z⟩
    obtain ⟨n, a⟩ := a
    -- s = x : 4ⁿ⁺¹, and 2s − 1 is a cosine
    obtain ⟨s, hs⟩ : ∃ s, s = x / 2 ^ n / 2 ^ (n + 2) := ⟨_, rfl⟩
    have cs : RCos ax Φ S s := by rw [hs]; exact down a (n + 2)
    have s0 : 0 < s := by rw [hs]; positivity
    have s1 := (rcos_lt ax h9 Φ cs).2
    have cs0 : ∃ n : ℕ, RCos ax Φ S (s / 2 ^ n) := ⟨0, by rw [pow_zero, div_one]; exact cs⟩
    obtain ⟨k, b⟩ := sub cs0 (sub one cs0)
    have c := rcos_up ax h9 Φ t hS h10 o e hOE b (by linarith) (by linarith)
    obtain ⟨d, rd, ed⟩ := c
    refine ⟨n + 1, d / 2, rang_half ax h9 Φ hS rd, ?_⟩
    obtain ⟨d0, d2⟩ := rang_range ax h9 Φ rd
    have pi0 := half_pos Real.pi_pos
    have c0 : 0 < Real.cos (Real.pi / 2 * (d / 2)) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [mul_pos pi0 d0], by linarith [mul_lt_mul_of_pos_left d2 pi0]⟩
    have h2 := Real.cos_two_mul (Real.pi / 2 * (d / 2))
    rw [show 2 * (Real.pi / 2 * (d / 2)) = Real.pi / 2 * d by ring, ed] at h2
    refine (sq_eq_sq₀ c0.le (by positivity)).1 ?_
    rw [div_pow, Real.sq_sqrt x0.le, show Real.cos (Real.pi / 2 * (d / 2)) ^ 2 = s by linarith, hs, div_div]
    congr 1; ring

/-- **Every angle whose cosine is given by square roots can be constructed** from any two points of a
plane of S, with ruler and compass. -/
theorem rang_of_cos {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) {a : ℝ} (a0 : 0 < a) (a2 : a < 2)
    (h : QNum (Real.cos (Real.pi / 2 * a))) : RAng ax Φ S a := by
  have pi0 := half_pos Real.pi_pos
  have b0 := mul_pos pi0 a0
  have b2 := mul_lt_mul_of_pos_left a2 pi0
  have s := pow_pos (Real.sin_pos_of_pos_of_lt_pi b0 (by linarith)) 2
  rw [Real.sin_sq] at s
  have r := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (show Real.cos (Real.pi / 2 * a) ^ 2 < 1 by linarith))
  obtain ⟨n, c⟩ := rcos_qnum ax h9 Φ t hS h10 o e hOE h
  obtain ⟨b, rb, eb⟩ := rcos_up ax h9 Φ t hS h10 o e hOE c r.1 r.2
  obtain ⟨c0, c2⟩ := rang_range ax h9 Φ rb
  rw [← cos_right_inj c0 c2 a0 a2 eb]; exact rb

/-- … and every length x for which tanh x is given by square roots. -/
theorem rlen_of_tanh {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) {u : ℝ} (u0 : 0 < u) (u1 : u < 1)
    (h : QNum u) : ∃ x, RLen ax l i S x ∧ 0 < x ∧ Real.sinh x = u * Real.cosh x := by
  obtain ⟨n, c⟩ := rcos_qnum ax h9 Φ t hS h10 o e hOE h
  obtain ⟨a, ra, -, a1, ea⟩ := rcos_acute ax h9 Φ (rcos_up ax h9 Φ t hS h10 o e hOE c (by linarith) u1) u0
  have := len_of_ang ax h9 Φ t hS h10 ra a1
  rwa [ea] at this

end CosSet

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Bolyai, Appendix §43, with Gauss's polygons**: "Quoties tang z² vel numerus integer vel fractio
rationalis fuerit, cujus (ad simplicissimam formam reductae) denominator aut numerus primus formae
2ᵐ + 1 … aut productum fuerit e quotcunque primis hujus formae, quorum (ipsum 2 … excipiendo) quivis
semel ut factor occurrit: per theoriam polygonorum ill. GAUSS … figuram rectilineam aequalem constituere
licet."  In S let □ = πi², the limit of the areas of triangles, and let n be of Gauss's form
(`GaussForm`), with any numerator m > 0.  From any two points d ≠ e of a plane ruler and compass give:
1. every angle of k · 4R : n less than 2R ("sectionem ipsius 2R");
2. two points u, v such that the circle of radius uv has the area (m/n) □;
3. a triangle abc of the area □ : 8n, so that 8m triangles abc are equal to this circle.
Gauss's theorem is proved here as well (`gauss_root`), not assumed. -/
theorem bolyai_43_gauss (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
      {d e : {X : P // G.Cong X P0 X Q0}} (_ : d ≠ e) {n : ℕ} (_ : GaussForm n),
      (∀ k : ℕ, 0 < k → 2 * k < n → ∃ x o y, RC (G.planeG P0 Q0) {d, e} x ∧ RC (G.planeG P0 Q0) {d, e} o ∧
        RC (G.planeG P0 Q0) {d, e} y ∧ ¬ (G.planeG P0 Q0).Col o x y ∧
        Φ.ameas axT x o y = 4 * k / n) ∧
      ∀ m : ℕ, 0 < m → ∃ u v a b c, (RC (G.planeG P0 Q0) {d, e} u ∧ RC (G.planeG P0 Q0) {d, e} v ∧
          RC (G.planeG P0 Q0) {d, e} a ∧ RC (G.planeG P0 Q0) {d, e} b ∧ RC (G.planeG P0 Q0) {d, e} c) ∧
        u ≠ v ∧ ¬ (G.planeG P0 Q0).Col a c b ∧
        ∀ {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
            {X : P // G.Cong X P0 X Q0} → ℝ}, IsArea (G.planeG P0 Q0) μ →
          FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
          8 * m * μ a c b = m / n * (Real.pi * i ^ 2) ∧
          DiscArea (G.planeG P0 Q0) (Φ.ameas axT) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
            ((L.amFrame ax).len ax u.1 v.1) (8 * m * μ a c b) := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ {d e} hde {n} hn' => ?_⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
  have h10 : ∀ {A M B N C Q : {X : P // G.Cong X P0 X Q0}}, (G.planeG P0 Q0).Corr B N A M →
      (G.planeG P0 Q0).Corr C Q A M → ¬ (G.planeG P0 Q0).Col B N C →
      (G.planeG P0 Q0).Corr B N C Q := fun h h' k => plane_corr ax hup hn hPQ h h' k
  have rd : RC (G.planeG P0 Q0) {d, e} d := .given (by simp)
  have re : RC (G.planeG P0 Q0) {d, e} e := .given (by simp)
  have pi0 := Real.pi_pos
  have n0 : (0:ℝ) < n := by exact_mod_cast hn'.1
  refine ⟨fun k k0 kn => ?_, fun m m0 => ?_⟩
  · have k0' : (0:ℝ) < k := by exact_mod_cast k0
    have kn' : 2 * (k:ℝ) < n := by exact_mod_cast kn
    obtain ⟨x, o, y, rx, ro, ry, nc, e⟩ := rang_of_cos axT h9 Φ t hT h10 rd re hde
      (a := 4 * k / n) (by positivity) (by rw [div_lt_iff₀ n0]; linarith) (by
        have := gauss_cos hn' k
        rwa [show (k:ℝ) * (2 * Real.pi / n) = Real.pi / 2 * (4 * k / n) by ring] at this)
    exact ⟨x, o, y, rx, ro, ry, nc, e⟩
  have m0' : (0:ℝ) < m := by exact_mod_cast m0
  -- the radius: 4 sinh² ½s = m/n
  obtain ⟨u, v, ru, rv, huv, hs⟩ : ∃ u v, RC (G.planeG P0 Q0) {d, e} u ∧ RC (G.planeG P0 Q0) {d, e} v ∧ u ≠ v ∧
      Real.sinh ((L.amFrame ax).len ax u.1 v.1 / i / 2) ^ 2 = m / (4 * n) := by
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = m / (4 * n) := ⟨_, rfl⟩
    have q0 : 0 < q := by rw [hq]; positivity
    have Qq : QNum q := by
      rw [hq]; have := (QNum.nat m).div ((QNum.nat 4).mul (QNum.nat n)); exact_mod_cast this
    have w0 : 0 < q / (1 + q) := by positivity
    have w1 : q / (1 + q) < 1 := by rw [div_lt_one (by linarith)]; linarith
    obtain ⟨x, ⟨U, V, rU, rV, hUV, e1⟩, x0, ex⟩ := rlen_of_tanh axT h9 Φ t hT h10 rd re hde
      (u := √(q / (1 + q))) (Real.sqrt_pos.2 w0) ((Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact w1))
      (QNum.sqrt w0.le (Qq.div (QNum.one.add Qq)))
    have sx : Real.sinh x ^ 2 = q := by
      have a : Real.sinh x ^ 2 = q / (1 + q) * Real.cosh x ^ 2 := by rw [ex, mul_pow, Real.sq_sqrt w0.le]
      rw [Real.cosh_sq] at a
      field_simp at a
      linarith
    obtain ⟨W, mW⟩ := reflect_exists axT.h1 axT.h2 axT.h4 V U
    have hUW : U ≠ W := fun k => by
      have b := mW.1
      rw [← k] at b; exact hUV (axT.h6 _ _ b)
    refine ⟨U, W, rU, rc_reflect axT rU rV mW, hUW, ?_⟩
    have a1 := t.add mW.1
    have a2 := t.cong mW.2
    simp only at a1 a2 e1
    rw [a1, ← a2, e1, add_self_div_two, sx, hq]
  -- the triangle with the angles R, ½R, ½R − R : 4n
  obtain ⟨b0, hb0⟩ : ∃ b0 : ℝ, b0 = 1 / 2 - 1 / (4 * n) := ⟨_, rfl⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn'.1
  have b1 : 1 / 4 ≤ b0 ∧ b0 < 1 / 2 := by
    have h1 : 1 / (4 * (n:ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 0 < 1 / (4 * (n:ℝ)) := by positivity
    rw [hb0]; constructor <;> linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = Real.pi / 2 * b0 := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; exact mul_pos (half_pos pi0) (by linarith)
  have β1 : β < Real.pi / 4 := by
    have := mul_lt_mul_of_pos_left b1.2 (half_pos pi0); rw [hβ]; linarith
  have sβ := Real.sin_pos_of_pos_of_lt_pi β0 (by linarith)
  have cβ := Real.cos_pos_of_mem_Ioo (x := β) ⟨by linarith, by linarith⟩
  have scβ : Real.sin β < Real.cos β := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have Qβ : QNum (Real.cos β) ∧ QNum (Real.sin β) := by
    have h16 : GaussForm (2 * (2 * (2 * (2 * n)))) := hn'.two_mul.two_mul.two_mul.two_mul
    have c := gauss_cos h16 (2 * n - 1)
    have ek : ((2 * n - 1 : ℕ) : ℝ) = 2 * n - 1 := by
      have := hn'.1
      push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega)]; ring
    have e1 : ((2 * n - 1 : ℕ) : ℝ) * (2 * Real.pi / ((2 * (2 * (2 * (2 * n))) : ℕ) : ℝ)) = β := by
      rw [ek, hβ, hb0]; push_cast; field_simp
      ring
    rw [e1] at c
    refine ⟨c, ?_⟩
    have := QNum.sqrt (show 0 ≤ 1 - Real.cos β * Real.cos β by
      have := Real.sin_sq_add_cos_sq β; nlinarith) (QNum.one.sub (c.mul c))
    rwa [show 1 - Real.cos β * Real.cos β = Real.sin β ^ 2 by
      have := Real.sin_sq_add_cos_sq β; linarith [pow_two (Real.cos β)], Real.sqrt_sq sβ.le] at this
  -- the hypotenuse c with cosh c = cot β
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - Real.sin β ^ 2 / Real.cos β ^ 2 := ⟨_, rfl⟩
  have rat : Real.sin β ^ 2 / Real.cos β ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; exact pow_lt_pow_left₀ scβ sβ.le two_ne_zero
  have w0 : 0 < w := by rw [hw]; linarith
  have w1 : w < 1 := by rw [hw]; have : 0 < Real.sin β ^ 2 / Real.cos β ^ 2 := by positivity
                        linarith
  obtain ⟨x, lx, x0, ex⟩ := rlen_of_tanh axT h9 Φ t hT h10 rd re hde (u := √w) (Real.sqrt_pos.2 w0)
    ((Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact w1)) (QNum.sqrt w0.le (by
      rw [hw, pow_two, pow_two]; exact QNum.one.sub ((Qβ.2.mul Qβ.2).div (Qβ.1.mul Qβ.1))))
  have hc : Real.cosh x * Real.sin β = Real.cos β := by
    refine (sq_eq_sq₀ (by positivity) cβ.le).1 ?_
    have a : Real.sinh x ^ 2 = w * Real.cosh x ^ 2 := by rw [ex, mul_pow, Real.sq_sqrt w0.le]
    rw [Real.sinh_sq, hw] at a
    rw [mul_pow]
    field_simp at a
    linarith
  -- half a right angle at a
  have half := rang_half axT h9 Φ hT (rang_one axT h9 Φ rd re hde)
  obtain ⟨A, C, B, ra, rc, rb, nc, p, eA, eAB⟩ := tri_hyp axT h9 Φ t hT half (by norm_num) lx
  refine ⟨u, v, A, B, C, ⟨ru, rv, ra, rb, rc⟩, huv, nc, fun {μ} hμ hf => ?_⟩
  have ar := area_unit axT h9 Φ hi t hT hμ hf
  have D := (defect_right axT h9 Φ hT nc p).1
  have r1 := right_range axT h9 Φ hT nc p
  -- the angle at b
  have s1 := trig_sin axT h9 Φ t hT nc p
  have c1 := trig_cos axT h9 Φ t hT nc p
  have py := t.pyth nc p
  have nc' : ¬ (G.planeG P0 Q0).Col B C A := fun k => nc (by cp axT k)
  have s2 := trig_sin axT h9 Φ t hT nc' (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 p)
  have c2 := trig_cos axT h9 Φ t hT nc' (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 p)
  have eBA : (L.amFrame ax).len ax B.1 A.1 = (L.amFrame ax).len ax A.1 B.1 := (L.amFrame ax).len_comm ax _ _
  rw [eBA] at s2 c2
  rw [eAB, eA] at s1 c1
  rw [eAB] at s2 c2 py
  obtain ⟨b, hb⟩ : ∃ b, b = Real.pi / 2 * ang axT Φ A B C := ⟨_, rfl⟩
  rw [← hb] at s2 c2
  have b2 : 0 < b ∧ b < Real.pi / 2 := by
    rw [hb]
    have := mul_lt_mul_of_pos_left (show ang axT Φ A B C < 1 by linarith [r1.1, r1.2.2]) (half_pos pi0)
    exact ⟨mul_pos (half_pos pi0) r1.2.1, by linarith⟩
  have sx := sinh_pos_of_pos x0
  have q4 : Real.sin (Real.pi / 2 * (1 / 2)) = Real.cos (Real.pi / 2 * (1 / 2)) := by
    rw [← Real.sin_pi_div_two_sub]; congr 1; ring
  have q5 : 0 < Real.cos (Real.pi / 2 * (1 / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [q4] at s1
  -- cos b = cosh c · sin b
  have hb' : Real.cos b = Real.cosh x * Real.sin b := by
    refine mul_right_cancel₀ (mul_pos sx (mul_pos q5 sx)).ne' ?_
    calc _ = (Real.cos b * Real.sinh x) * (Real.cos (Real.pi / 2 * (1 / 2)) * Real.sinh x) := by ring
      _ = Real.cosh x * (Real.sinh ((L.amFrame ax).len ax A.1 C.1 / i) *
          Real.sinh ((L.amFrame ax).len ax B.1 C.1 / i)) := by rw [c1, c2, py]; ring
      _ = _ := by rw [s1, s2]; ring
  have be : b = β := by
    have z : Real.sin (b - β) = 0 := by
      rw [Real.sin_sub, hb', ← hc]; ring
    by_contra k
    rcases lt_or_gt_of_ne k with k | k
    · have := Real.sin_pos_of_pos_of_lt_pi (x := -(b - β)) (by linarith) (by linarith [b2.1])
      rw [Real.sin_neg, z] at this; linarith
    · have := Real.sin_pos_of_pos_of_lt_pi (x := b - β) (by linarith) (by linarith [b2.2])
      linarith
  have eB : ang axT Φ A B C = b0 := by
    rw [hb, hβ] at be; exact mul_left_cancel₀ (half_pos pi0).ne' be
  have cm := ang_comm axT Φ (X := C) (Y := A) (Z := B) nc
  have cm2 := ang_comm axT Φ (X := A) (Y := B) (Z := C) (fun k => nc (by cp axT k))
  have df : defect axT Φ A C B = 1 / (4 * n) := by
    rw [hb0] at eB; linarith [D, cm, cm2, eA, eB]
  have eq : 8 * m * μ A C B = m / n * (Real.pi * i ^ 2) := by
    rw [ar A C B, df]; field_simp; ring
  refine ⟨eq, ?_⟩
  rw [eq]
  refine (disc_area axT h9 Φ hi t ar hT ((L.amFrame ax).len_pos ax fun k => huv (Subtype.ext k)) _).2 ?_
  obtain ⟨y, hy⟩ : ∃ y, y = (L.amFrame ax).len ax u.1 v.1 / i / 2 := ⟨_, rfl⟩
  rw [← hy] at hs
  have e1 : Real.exp ((L.amFrame ax).len ax u.1 v.1 / i) = Real.exp y ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; rw [hy]; ring
  have e2 : Real.exp (-((L.amFrame ax).len ax u.1 v.1 / i)) = Real.exp (-y) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; rw [hy]; ring
  have e3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have e4 : Real.exp y ^ 2 - 2 + Real.exp (-y) ^ 2 = 4 * Real.sinh y ^ 2 := by
    rw [Real.sinh_eq]; linear_combination (2 : ℝ) * e3
  rw [e1, e2, e4, hs]; field_simp

end LFrame

end Tarski
end Bolyai.Absolute
