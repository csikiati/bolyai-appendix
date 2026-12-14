import Bolyai.Absolute

/-!
# Measure: real lengths from Tarski's axioms and Dedekind's axiom

STATUS: compiles (Lean 4 + Mathlib, 2026-12-14) — segment length complete, no sorry.

The synthetic theory (`Bolyai/Absolute.lean`) compares segments (`Le`) but never assigns them
numbers.  Bolyai's later sections (§23–§43) speak of ratios, circumferences and sines, so they
need a measure.  This file builds one from A1–A8 and Dedekind's axiom A11 alone — in any
dimension, without Euclid's axiom and without `Upper3` — by the classical dyadic construction:

* a **frame** fixes a unit segment oe on a ray (with a point q behind o, so every graduation step
  runs away from q);
* `half n` halves oe n times (midpoints, `midpoint_exists`);
* `mult n k` lays off the n-th half k times along the ray from o;
* `len a b` is the supremum of the dyadic numbers k / 2ⁿ whose graduation point stays within ab.

Proved: `len_unit` (len oe = 1), `len_cong` and `cong_iff_len_eq` (congruent exactly when equally
long), `len_eq_zero_iff` (length 0 exactly for a = b), `len_add` (b between a and c gives
len ac = len ab + len bc), `le_iff_len_le` (ab ≤ cd exactly when len ab ≤ len cd), `len_mult`
(the graduation point mult n k lies at k / 2ⁿ) and `len_surj` (every real x ≥ 0 is len ox for a
point x of the ray).  Archimedes (`archimedes_le`, from A11) gives the bound and positivity;
Dedekind's axiom itself gives surjectivity.  Footprint: A1–A8 and A11 (`Abs`).

Compile with `lake env lean Measure.lean` after `lake build Bolyai.Absolute`.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false
namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-- The axioms the measure layer uses: A1–A8 and Dedekind's axiom A11. -/
structure Abs (G : Tarski P) : Prop where
  h1 : G.A1
  h2 : G.A2
  h3 : G.A3
  h4 : G.A4
  h5 : G.A5
  h6 : G.A6
  h7 : G.A7
  h8 : G.A8
  h11 : G.A11

/-- A **frame**: a unit segment oe, and a point q with o strictly between q and e (so that
segments laid off from o away from q run along the ray oe). -/
structure Frame (G : Tarski P) where
  Q : P
  O : P
  E : P
  bQ : G.Bet Q O E
  hQO : Q ≠ O
  hOE : O ≠ E

namespace Frame

variable (ax : G.Abs) (F : G.Frame)
include ax

/-- `half n`: the unit oe halved n times, as a point of the ray oe. -/
noncomputable def half : ℕ → P
  | 0 => F.E
  | n + 1 => Classical.choose (midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      F.O (half n))

/-- `mult n k`: the n-th half laid off k times from o along the ray oe. -/
noncomputable def mult (n : ℕ) : ℕ → P
  | 0 => F.O
  | k + 1 => Classical.choose (ax.h4 F.Q (mult n k) F.O (F.half ax n))

theorem half_succ (n : ℕ) : G.Midpoint (F.half ax (n + 1)) F.O (F.half ax n) :=
  Classical.choose_spec (midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    F.O (F.half ax n))

theorem mult_succ (n k : ℕ) :
    G.Bet F.Q (F.mult ax n k) (F.mult ax n (k + 1)) ∧
      G.Cong (F.mult ax n k) (F.mult ax n (k + 1)) F.O (F.half ax n) :=
  Classical.choose_spec (ax.h4 F.Q (F.mult ax n k) F.O (F.half ax n))

/-- The halves are proper: `half n ≠ o`. -/
theorem half_ne (n : ℕ) : F.half ax n ≠ F.O := by
  induction n with
  | zero => exact Ne.symm F.hOE
  | succ n ih =>
    intro e
    have m := F.half_succ ax n
    rw [e] at m
    exact ih (ax.h3 F.O (F.half ax n) F.O (cong_symm ax.h1 ax.h2 m.2)).symm

/-- The halves lie on the ray oe. -/
theorem half_out (n : ℕ) : G.Out F.O (F.half ax n) F.E := by
  induction n with
  | zero => exact out_refl ax.h3 ax.h4 (Ne.symm F.hOE)
  | succ n ih =>
    exact out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      ⟨F.half_ne ax (n + 1), F.half_ne ax n, Or.inl (F.half_succ ax n).1⟩ ih

/-- The graduation runs away from q: o lies between q and every graduation point. -/
theorem mult_bet (n k : ℕ) : G.Bet F.Q F.O (F.mult ax n k) := by
  induction k with
  | zero => exact bet_trivial ax.h3 ax.h4 F.Q F.O
  | succ k ih =>
    exact bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ih (F.mult_succ ax n k).1

/-- Consecutive graduation points are distinct. -/
theorem mult_ne_succ (n k : ℕ) : F.mult ax n (k + 1) ≠ F.mult ax n k := by
  intro e
  have c := (F.mult_succ ax n k).2
  rw [e] at c
  exact F.half_ne ax n (ax.h3 F.O (F.half ax n) (F.mult ax n k) (cong_symm ax.h1 ax.h2 c)).symm

/-- The graduation is monotone: `mult n k` lies between o and `mult n (k + 1)`. -/
theorem mult_bet_succ (n k : ℕ) : G.Bet F.O (F.mult ax n k) (F.mult ax n (k + 1)) :=
  bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 (F.mult_bet ax n k) (F.mult_succ ax n k).1

/-- Points laid off from one graduation point away from q, at the same distance, coincide. -/
theorem ray_uniq {M X Y : P} (hQM : F.Q ≠ M) (bX : G.Bet F.Q M X) (bY : G.Bet F.Q M Y)
    (hXM : X ≠ M) (hYM : Y ≠ M) (e : G.Cong M X M Y) : X = Y := by
  have o : G.Out M X Y := by
    rcases l5_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hQM bX bY with b | b
    · exact ⟨hXM, hYM, Or.inl b⟩
    · exact ⟨hXM, hYM, Or.inr b⟩
  exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o e

/-- q is not a graduation point. -/
theorem q_ne_mult (n k : ℕ) : F.Q ≠ F.mult ax n k := by
  intro e
  have b := F.mult_bet ax n k
  rw [← e] at b
  exact F.hQO (ax.h6 F.Q F.O b)

/-- The graduation is monotone: `mult n j` lies between o and `mult n (j + k)`. -/
theorem mult_mono (n j k : ℕ) : G.Bet F.O (F.mult ax n j) (F.mult ax n (j + k)) := by
  induction k with
  | zero => exact bet_trivial ax.h3 ax.h4 F.O (F.mult ax n j)
  | succ k ih =>
    exact bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ih (F.mult_bet_succ ax n (j + k))

/-- The graduation is translation invariant: from `mult n j` to `mult n (j + k)` is as long as
from o to `mult n k`. -/
theorem mult_cong (n j k : ℕ) : G.Cong (F.mult ax n j) (F.mult ax n (j + k)) F.O (F.mult ax n k) := by
  induction k with
  | zero => exact cong_null ax.h3 ax.h4 _ _
  | succ k ih =>
    exact seg_add ax.h1 ax.h2 ax.h3 ax.h4 ax.h5
      (bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 (F.mult_mono ax n j k) (F.mult_bet_succ ax n (j + k)))
      (F.mult_bet_succ ax n k) ih
      (cong_trans ax.h1 ax.h2 (F.mult_succ ax n (j + k)).2
        (cong_symm ax.h1 ax.h2 (F.mult_succ ax n k).2))

/-- One step of the n-th graduation is the n-th half: `mult n 1 = half n`. -/
theorem mult_one (n : ℕ) : F.mult ax n 1 = F.half ax n := by
  have hb : G.Bet F.Q F.O (F.half ax n) := by
    rcases (F.half_out ax n).2.2 with b | b
    · exact bet_inner_trans ax.h3 ax.h4 ax.h6 ax.h7 F.bQ b
    · exact bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 F.bQ
        (bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 F.bQ b F.hOE)
  exact F.ray_uniq ax F.hQO (F.mult_succ ax n 0).1 hb (F.mult_ne_succ ax n 0) (F.half_ne ax n)
    (F.mult_succ ax n 0).2

/-- **Two half-steps make a step**: `mult (n + 1) (2 k) = mult n k`. -/
theorem mult_double (n k : ℕ) : F.mult ax (n + 1) (2 * k) = F.mult ax n k := by
  -- two steps of the (n+1)-th graduation reach the n-th half
  have two : F.mult ax (n + 1) 2 = F.half ax n := by
    have m := F.half_succ ax n
    have e1 := F.mult_one ax (n + 1)
    have b1 : G.Bet F.Q (F.half ax (n + 1)) (F.mult ax (n + 1) 2) := by
      rw [← e1]; exact (F.mult_succ ax (n + 1) 1).1
    have b2 : G.Bet F.Q (F.half ax (n + 1)) (F.half ax n) := by
      rw [← e1]
      exact bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (F.mult_bet ax (n + 1) 1)
        (by rw [e1]; exact m.1) (by rw [e1]; exact (F.half_ne ax (n + 1)).symm)
    have n2 : F.mult ax (n + 1) 2 ≠ F.half ax (n + 1) := by
      rw [← e1]; exact F.mult_ne_succ ax (n + 1) 1
    have nh : F.half ax n ≠ F.half ax (n + 1) := by
      intro e; rw [e] at m
      exact F.half_ne ax (n + 1) (ax.h3 _ _ _ m.2).symm
    have qh : F.Q ≠ F.half ax (n + 1) := by rw [← e1]; exact F.q_ne_mult ax (n + 1) 1
    refine F.ray_uniq ax qh b1 b2 n2 nh ?_
    have c := (F.mult_succ ax (n + 1) 1).2
    rw [e1] at c
    exact cong_trans ax.h1 ax.h2 c m.2
  induction k with
  | zero => rfl
  | succ k ih =>
    have c1 : G.Cong (F.mult ax (n + 1) (2 * k)) (F.mult ax (n + 1) (2 * k + 2)) F.O (F.half ax n) := by
      have := F.mult_cong ax (n + 1) (2 * k) 2
      rw [two] at this; exact this
    rw [ih] at c1
    have b1 : G.Bet F.Q (F.mult ax n k) (F.mult ax (n + 1) (2 * k + 2)) := by
      rw [← ih]
      exact bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (F.mult_succ ax (n + 1) (2 * k)).1
        (F.mult_succ ax (n + 1) (2 * k + 1)).1
    have ne1 : F.mult ax (n + 1) (2 * k + 2) ≠ F.mult ax n k := by
      intro e; rw [e] at c1
      exact F.half_ne ax n (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c1)).symm
    show F.mult ax (n + 1) (2 * k + 2) = F.mult ax n (k + 1)
    exact F.ray_uniq ax (F.q_ne_mult ax n k) b1 (F.mult_succ ax n k).1 ne1 (F.mult_ne_succ ax n k)
      (cong_trans ax.h1 ax.h2 c1 (cong_symm ax.h1 ax.h2 (F.mult_succ ax n k).2))

/-- **2ⁿ steps of the n-th graduation reach e.** -/
theorem mult_pow (n : ℕ) : F.mult ax n (2 ^ n) = F.E := by
  induction n with
  | zero => rw [pow_zero]; exact F.mult_one ax 0
  | succ n ih =>
    rw [pow_succ, mul_comm, F.mult_double ax n (2 ^ n), ih]

/-- The n-th graduation refined i times: `mult (n + i) (2ⁱ k) = mult n k`. -/
theorem mult_scale (n i k : ℕ) : F.mult ax (n + i) (2 ^ i * k) = F.mult ax n k := by
  induction i with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ i ih =>
    have e : 2 ^ (i + 1) * k = 2 * (2 ^ i * k) := by ring
    show F.mult ax (n + i + 1) (2 ^ (i + 1) * k) = F.mult ax n k
    rw [e, F.mult_double ax (n + i), ih]

/-- Distinct graduation numbers give distinct points. -/
theorem mult_lt_ne {n j k : ℕ} (h : j < k) : F.mult ax n j ≠ F.mult ax n k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  intro e
  have b1 := F.mult_bet_succ ax n j
  have b2 := F.mult_mono ax n (j + 1) d
  rw [show j + 1 + d = j + d + 1 by omega, ← e] at b2
  exact F.mult_ne_succ ax n j (bet_antisymm ax.h6 ax.h7 (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b1)
    (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b2))

/-- **The graduation orders like the numbers**: o·mult n k ≤ o·mult n j iff k ≤ j. -/
theorem mult_le_iff (n j k : ℕ) :
    G.Le F.O (F.mult ax n k) F.O (F.mult ax n j) ↔ k ≤ j := by
  constructor
  · intro l
    by_contra hkj
    have hjk : j < k := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk.le
    have b := F.mult_mono ax n j d
    rw [← hd] at b
    exact F.mult_lt_ne ax hjk (le_bet_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b l)
  · intro hkj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    exact le_of_bet ax.h1 ax.h2 (F.mult_mono ax n k d)

/-- The points of Tarski's graduation of the ray oe (`Grad`) are graduation points of `mult 0`. -/
theorem grad_mult {A B X : P} (g : G.Grad A B X) (eA : A = F.O) (eB : B = F.E) :
    ∃ m, X = F.mult ax 0 (m + 1) := by
  induction g with
  | base => exact ⟨0, by rw [Nat.zero_add, F.mult_one ax 0]; exact eB⟩
  | step g b c ih =>
    obtain ⟨m, hm⟩ := ih
    rw [eA, hm] at b
    rw [eA, eB, hm] at c
    have hMO : F.mult ax 0 (m + 1) ≠ F.O := fun e =>
      F.mult_lt_ne ax (Nat.succ_pos m) (show F.mult ax 0 0 = F.mult ax 0 (m + 1) from e.symm)
    refine ⟨m + 1, F.ray_uniq ax (F.q_ne_mult ax 0 (m + 1))
      (bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (F.mult_bet ax 0 (m + 1)) b
        (Ne.symm hMO)) (F.mult_succ ax 0 (m + 1)).1 ?_ (F.mult_ne_succ ax 0 (m + 1))
      (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 c) (cong_symm ax.h1 ax.h2 (F.mult_succ ax 0 (m + 1)).2))⟩
    intro e; rw [e] at c; exact F.hOE (ax.h3 _ _ _ c)

/-- **Archimedes for segments**: every segment is at most some multiple of the unit. -/
theorem le_mult_bound (A B : P) : ∃ m, G.Le A B F.O (F.mult ax 0 m) := by
  by_cases hAB : A = B
  · rw [hAB]; exact ⟨0, le_zero ax.h3 ax.h4 ax.h6 ax.h7 B F.O F.O⟩
  · have m01 : F.mult ax 0 1 = F.E := F.mult_one ax 0
    obtain ⟨D, oD, eD⟩ := out_construct ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      (Ne.symm F.hOE) hAB
    rcases oD.2.2 with b | b
    · exact ⟨1, D, by rw [m01]; exact b, cong_symm ax.h1 ax.h2 eD⟩
    · obtain ⟨X, g, bX⟩ := archimedes ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 F.hOE b
      obtain ⟨m, hm⟩ := F.grad_mult ax g rfl rfl
      exact ⟨m + 1, D, by rw [← hm]; exact bX, cong_symm ax.h1 ax.h2 eD⟩

/-- The dyadic numbers k / 2ⁿ whose graduation point fits within ab. -/
def lenSet (A B : P) : Set ℝ :=
  {r | ∃ n k : ℕ, r = (k : ℝ) / 2 ^ n ∧ G.Le F.O (F.mult ax n k) A B}

/-- **The length of ab** (unit oe): the least upper bound of the dyadic numbers that fit. -/
noncomputable def len (A B : P) : ℝ := sSup (F.lenSet ax A B)

theorem zero_mem_lenSet (A B : P) : (0 : ℝ) ∈ F.lenSet ax A B :=
  ⟨0, 0, by simp, le_zero ax.h3 ax.h4 ax.h6 ax.h7 F.O A B⟩

theorem lenSet_bdd (A B : P) : ∃ m : ℕ, ∀ r ∈ F.lenSet ax A B, r ≤ m := by
  obtain ⟨m, hm⟩ := F.le_mult_bound ax A B
  refine ⟨m, fun r ⟨n, k, hr, hk⟩ => ?_⟩
  have l := le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hk hm
  have e := F.mult_scale ax 0 n m
  rw [Nat.zero_add] at e
  rw [← e, F.mult_le_iff] at l
  have l' : (k : ℝ) ≤ (2 : ℝ) ^ n * m := by exact_mod_cast l
  rw [hr, div_le_iff₀ (by positivity)]
  linarith

theorem bddAbove_lenSet (A B : P) : BddAbove (F.lenSet ax A B) := by
  obtain ⟨m, hm⟩ := F.lenSet_bdd ax A B
  exact ⟨m, hm⟩

theorem le_len {A B : P} {r : ℝ} (h : r ∈ F.lenSet ax A B) : r ≤ F.len ax A B :=
  le_csSup (F.bddAbove_lenSet ax A B) h

theorem len_nonneg (A B : P) : 0 ≤ F.len ax A B := F.le_len ax (F.zero_mem_lenSet ax A B)

/-- **Congruent segments have equal length.** -/
theorem len_cong {A B C D : P} (e : G.Cong A B C D) : F.len ax A B = F.len ax C D := by
  unfold len
  congr 1
  ext r
  constructor
  · rintro ⟨n, k, hr, hk⟩
    exact ⟨n, k, hr, le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hk
      (cong_refl ax.h1 ax.h2 _ _) e⟩
  · rintro ⟨n, k, hr, hk⟩
    exact ⟨n, k, hr, le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hk
      (cong_refl ax.h1 ax.h2 _ _) (cong_symm ax.h1 ax.h2 e)⟩

/-- **The unit has length 1.** -/
theorem len_unit : F.len ax F.O F.E = 1 := by
  have one_mem : (1 : ℝ) ∈ F.lenSet ax F.O F.E :=
    ⟨0, 1, by norm_num, by
      rw [F.mult_one ax 0]; exact le_of_bet ax.h1 ax.h2 (bet_trivial ax.h3 ax.h4 F.O F.E)⟩
  refine _root_.le_antisymm (csSup_le ⟨1, one_mem⟩ ?_) (F.le_len ax one_mem)
  rintro r ⟨n, k, hr, hk⟩
  rw [← F.mult_pow ax n, F.mult_le_iff] at hk
  have hk' : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
  rw [hr, div_le_iff₀ (by positivity)]
  linarith

/-- Reversing a segment keeps its length. -/
theorem len_comm (A B : P) : F.len ax A B = F.len ax B A :=
  F.len_cong ax (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 A B))

/-- If ab fits within the n-th half-unit, then the m-th multiple of ab (Tarski's graduation) fits
within m half-units, for one m that serves every n. -/
theorem grad_le_mult {A B X : P} (g : G.Grad A B X) :
    ∃ m, ∀ n, G.Le A B F.O (F.half ax n) → G.Le A X F.O (F.mult ax n m) := by
  induction g with
  | base => exact ⟨1, fun n l => by rw [F.mult_one ax n]; exact l⟩
  | step _ b c ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 1, fun n l => ?_⟩
    have l2 := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l c
      (cong_symm ax.h1 ax.h2 (F.mult_succ ax n m).2)
    exact le_add ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b (F.mult_bet_succ ax n m) (hm n l) l2

/-- **A proper segment holds some half-unit**: for a ≠ b, the n-th half of oe fits within ab for
some n.  (Archimedes: m copies of ab cover oe; were ab shorter than the m-th half, m copies would
stay within m/2ᵐ < 1 units.) -/
theorem half_le_of_ne {A B : P} (hAB : A ≠ B) : ∃ n, G.Le F.O (F.half ax n) A B := by
  obtain ⟨X, g, lX⟩ := archimedes_le ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11
    (C := F.O) (D := F.E) hAB
  obtain ⟨m, hm⟩ := F.grad_le_mult ax g
  refine ⟨m, ?_⟩
  rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 F.O (F.half ax m) A B with l | l
  · exact l
  · exfalso
    have l3 := le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 lX (hm m l)
    rw [← F.mult_pow ax m, F.mult_le_iff] at l3
    have key : ∀ j : ℕ, j < 2 ^ j := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih => rw [pow_succ]; generalize 2 ^ j = t at *; omega
    exact absurd l3 (Nat.not_le.mpr (key m))

/-- **A null segment has length 0.** -/
theorem len_self (A : P) : F.len ax A A = 0 := by
  refine _root_.le_antisymm (csSup_le ⟨0, F.zero_mem_lenSet ax A A⟩ ?_) (F.len_nonneg ax A A)
  rintro r ⟨n, k, hr, y, by', ey⟩
  rw [← ax.h6 A y by'] at ey
  have e0 : F.O = F.mult ax n k := ax.h3 _ _ _ ey
  have hk : k = 0 := by
    by_contra hk
    exact F.mult_lt_ne ax (Nat.pos_of_ne_zero hk) (show F.mult ax n 0 = F.mult ax n k from e0)
  rw [hr, hk]
  simp

/-- **A proper segment has positive length.** -/
theorem len_pos {A B : P} (hAB : A ≠ B) : 0 < F.len ax A B := by
  obtain ⟨n, l⟩ := F.half_le_of_ne ax hAB
  have m : (1 : ℝ) / 2 ^ n ∈ F.lenSet ax A B :=
    ⟨n, 1, by norm_num, by rw [F.mult_one ax n]; exact l⟩
  exact lt_of_lt_of_le (by positivity) (F.le_len ax m)

/-- **Length 0 exactly for null segments.** -/
theorem len_eq_zero_iff {A B : P} : F.len ax A B = 0 ↔ A = B := by
  constructor
  · intro h
    by_contra hAB
    exact (F.len_pos ax hAB).ne' h
  · intro h
    rw [h]
    exact F.len_self ax B

theorem mem_lenSet_of_le {A B : P} {n k : ℕ} (h : G.Le F.O (F.mult ax n k) A B) :
    (k : ℝ) / 2 ^ n ∈ F.lenSet ax A B :=
  ⟨n, k, rfl, h⟩

/-- **The integer part at level n**: some a has o·mult n a ≤ ab ≤ o·mult n (a + 1). -/
theorem floor_exists (A B : P) (n : ℕ) :
    ∃ a, G.Le F.O (F.mult ax n a) A B ∧ G.Le A B F.O (F.mult ax n (a + 1)) := by
  obtain ⟨M, hM⟩ := F.le_mult_bound ax A B
  have e := F.mult_scale ax 0 n M
  rw [Nat.zero_add] at e
  rw [← e] at hM
  by_contra hne
  have all : ∀ j, G.Le F.O (F.mult ax n j) A B := by
    intro j
    induction j with
    | zero => exact le_zero ax.h3 ax.h4 ax.h6 ax.h7 F.O A B
    | succ j ih =>
      rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 F.O (F.mult ax n (j + 1)) A B with l | l
      · exact l
      · exact absurd ⟨j, ih, l⟩ hne
  have l := le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (all (2 ^ n * M + 1)) hM
  rw [F.mult_le_iff] at l
  exact Nat.not_succ_le_self _ l

/-- Fitting pieces add up: if r₁ fits within ab and r₂ within bc (b between a and c), then
r₁ + r₂ fits within ac. -/
theorem lenSet_add {A B C : P} (hbet : G.Bet A B C) {r₁ r₂ : ℝ} (h₁ : r₁ ∈ F.lenSet ax A B)
    (h₂ : r₂ ∈ F.lenSet ax B C) : r₁ + r₂ ∈ F.lenSet ax A C := by
  obtain ⟨n₁, k₁, rfl, l₁⟩ := h₁
  obtain ⟨n₂, k₂, rfl, l₂⟩ := h₂
  have l₁' : G.Le F.O (F.mult ax (n₁ + n₂) (2 ^ n₂ * k₁)) A B := by rw [F.mult_scale]; exact l₁
  have l₂' : G.Le F.O (F.mult ax (n₁ + n₂) (2 ^ n₁ * k₂)) B C := by
    rw [Nat.add_comm n₁ n₂, F.mult_scale]; exact l₂
  have l₂'' := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l₂'
    (cong_symm ax.h1 ax.h2 (F.mult_cong ax (n₁ + n₂) (2 ^ n₂ * k₁) (2 ^ n₁ * k₂))) (cong_refl ax.h1 ax.h2 B C)
  refine ⟨n₁ + n₂, 2 ^ n₂ * k₁ + 2 ^ n₁ * k₂, ?_,
    le_add ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (F.mult_mono ax (n₁ + n₂) _ _) hbet l₁' l₂''⟩
  rw [div_add_div _ _ (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero), pow_add]
  push_cast
  ring

/-- **Superadditivity**: len ab + len bc ≤ len ac for b between a and c. -/
theorem len_add_le {A B C : P} (hbet : G.Bet A B C) :
    F.len ax A B + F.len ax B C ≤ F.len ax A C := by
  have s₁ : ∀ r₂ ∈ F.lenSet ax B C, F.len ax A B ≤ F.len ax A C - r₂ := fun r₂ h₂ =>
    csSup_le ⟨0, F.zero_mem_lenSet ax A B⟩ (fun r₁ h₁ => by
      have := F.le_len ax (F.lenSet_add ax hbet h₁ h₂)
      linarith)
  have s₂ : F.len ax B C ≤ F.len ax A C - F.len ax A B :=
    csSup_le ⟨0, F.zero_mem_lenSet ax B C⟩ (fun r₂ h₂ => by
      have := s₁ r₂ h₂
      linarith)
  linarith

/-- At level n, what fits within ac exceeds len ab + len bc by at most two steps. -/
theorem len_bound_add {A B C : P} (hbet : G.Bet A B C) {n k : ℕ} (h : G.Le F.O (F.mult ax n k) A C) :
    (k : ℝ) / 2 ^ n ≤ F.len ax A B + F.len ax B C + 2 / 2 ^ n := by
  obtain ⟨a, la, la'⟩ := F.floor_exists ax A B n
  obtain ⟨b, lb, lb'⟩ := F.floor_exists ax B C n
  have lbc := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 lb' (cong_refl ax.h1 ax.h2 B C)
    (cong_symm ax.h1 ax.h2 (F.mult_cong ax n (a + 1) (b + 1)))
  have lac := le_add ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hbet (F.mult_mono ax n (a + 1) (b + 1)) la' lbc
  have hk := le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h lac
  rw [F.mult_le_iff] at hk
  have hk' : (k : ℝ) ≤ (a : ℝ) + b + 2 := by exact_mod_cast (show k ≤ a + b + 2 by omega)
  have ha := F.le_len ax (F.mem_lenSet_of_le ax la)
  have hb := F.le_len ax (F.mem_lenSet_of_le ax lb)
  have hd : (k : ℝ) / 2 ^ n ≤ ((a : ℝ) + b + 2) / 2 ^ n := by gcongr
  rw [add_div, add_div] at hd
  linarith

/-- **Subadditivity**: len ac ≤ len ab + len bc for b between a and c (each dyadic number that
fits within ac, read at ever finer levels, exceeds len ab + len bc by less than any ε). -/
theorem len_le_add {A B C : P} (hbet : G.Bet A B C) :
    F.len ax A C ≤ F.len ax A B + F.len ax B C := by
  refine csSup_le ⟨0, F.zero_mem_lenSet ax A C⟩ ?_
  rintro r ⟨n, k, rfl, h⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  have h' : G.Le F.O (F.mult ax (n + m) (2 ^ m * k)) A C := by rw [F.mult_scale]; exact h
  have key := F.len_bound_add ax hbet h'
  have e₁ : ((2 ^ m * k : ℕ) : ℝ) / 2 ^ (n + m) = (k : ℝ) / 2 ^ n := by
    rw [pow_add]
    push_cast
    rw [mul_comm ((2 : ℝ) ^ n), mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]
  have e₂ : (2 : ℝ) / 2 ^ (n + m) ≤ 2 / 2 ^ m := by
    have hp : (2 : ℝ) ^ m ≤ 2 ^ (n + m) := pow_le_pow_right₀ (by norm_num) (by omega)
    gcongr
  have e₃ : (2 : ℝ) / 2 ^ m = 2 * (1 / 2) ^ m := by
    rw [one_div_pow]
    ring
  rw [e₁] at key
  linarith

/-- **Additivity of length**: for b between a and c, len ac = len ab + len bc. -/
theorem len_add {A B C : P} (hbet : G.Bet A B C) :
    F.len ax A C = F.len ax A B + F.len ax B C :=
  _root_.le_antisymm (F.len_le_add ax hbet) (F.len_add_le ax hbet)

/-- A part is no longer than the whole. -/
theorem len_mono {A B C : P} (hbet : G.Bet A B C) : F.len ax A B ≤ F.len ax A C := by
  rw [F.len_add ax hbet]
  linarith [F.len_nonneg ax B C]

/-- **Longer segment, larger length**: ab ≤ cd gives len ab ≤ len cd. -/
theorem len_le_of_le {A B C D : P} (l : G.Le A B C D) : F.len ax A B ≤ F.len ax C D := by
  refine csSup_le_csSup (F.bddAbove_lenSet ax C D) ⟨0, F.zero_mem_lenSet ax A B⟩ ?_
  rintro r ⟨n, k, hr, hk⟩
  exact ⟨n, k, hr, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hk l⟩

/-- **Larger length, longer segment**: len ab ≤ len cd gives ab ≤ cd.  (Otherwise cd fits
properly within ab, and the leftover piece has positive length.) -/
theorem le_of_len_le {A B C D : P} (h : F.len ax A B ≤ F.len ax C D) : G.Le A B C D := by
  rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A B C D with l | l
  · exact l
  obtain ⟨y, hy, ey⟩ := l
  by_cases hyB : y = B
  · rw [hyB] at ey
    exact le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (le_refl ax.h1 ax.h2 ax.h3 ax.h4 A B)
      (cong_refl ax.h1 ax.h2 A B) (cong_symm ax.h1 ax.h2 ey)
  · exfalso
    have e₁ := F.len_add ax hy
    have e₂ := F.len_pos ax hyB
    have e₃ := F.len_cong ax ey
    linarith

/-- ≤ of segments is ≤ of lengths. -/
theorem le_iff_len_le {A B C D : P} : G.Le A B C D ↔ F.len ax A B ≤ F.len ax C D :=
  ⟨F.len_le_of_le ax, F.le_of_len_le ax⟩

/-- **Congruent exactly when equally long.** -/
theorem cong_iff_len_eq {A B C D : P} : G.Cong A B C D ↔ F.len ax A B = F.len ax C D := by
  constructor
  · exact F.len_cong ax
  · intro e
    exact le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (F.le_of_len_le ax e.le)
      (F.le_of_len_le ax e.ge)

/-- **On the ray from o (away from q), the nearer point is between**: len ox < len oy gives
o–x–y. -/
theorem ray_bet_of_len_lt {X Y : P} (hX : G.Bet F.Q F.O X) (hY : G.Bet F.Q F.O Y)
    (h : F.len ax F.O X < F.len ax F.O Y) : G.Bet F.O X Y := by
  rcases l5_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 F.hQO hX hY with b | b
  · exact b
  · exfalso
    have := F.len_mono ax b
    linarith

/-- k steps of the n-th half-unit measure k times one step. -/
theorem len_mult_half (n k : ℕ) :
    F.len ax F.O (F.mult ax n k) = k * F.len ax F.O (F.half ax n) := by
  induction k with
  | zero =>
    show F.len ax F.O F.O = _
    rw [F.len_self]
    simp
  | succ k ih =>
    rw [F.len_add ax (F.mult_bet_succ ax n k), ih, F.len_cong ax (F.mult_succ ax n k).2]
    push_cast
    ring

/-- **The n-th half of the unit has length 1/2ⁿ.** -/
theorem len_half (n : ℕ) : F.len ax F.O (F.half ax n) = 1 / 2 ^ n := by
  have h := F.len_mult_half ax n (2 ^ n)
  rw [F.mult_pow, F.len_unit] at h
  push_cast at h
  rw [eq_div_iff (pow_ne_zero _ two_ne_zero), mul_comm]
  exact h.symm

/-- **The graduation points sit at the dyadic lengths**: len o·mult n k = k/2ⁿ. -/
theorem len_mult (n k : ℕ) : F.len ax F.O (F.mult ax n k) = k / 2 ^ n := by
  rw [F.len_mult_half, F.len_half]
  ring

/-- **Every non-negative real is a length** (Dedekind): for x ≥ 0 some x on the ray from o
(away from q) has len ox = x.  Dedekind's axiom cuts the ray between the points nearer than x and
those farther; a step of a small half-unit either way from the cut point b leads to a
contradiction unless len ob = x. -/
theorem len_surj {x : ℝ} (hx : 0 ≤ x) : ∃ X, G.Bet F.Q F.O X ∧ F.len ax F.O X = x := by
  rcases hx.eq_or_lt with h0 | hx
  · exact ⟨F.O, bet_trivial ax.h3 ax.h4 F.Q F.O, by rw [F.len_self]; exact h0⟩
  obtain ⟨B, hB⟩ := ax.h11 {Y | G.Bet F.Q F.O Y ∧ F.len ax F.O Y < x}
    {Y | G.Bet F.Q F.O Y ∧ x < F.len ax F.O Y}
    ⟨F.O, fun _ h₁ _ h₂ => F.ray_bet_of_len_lt ax h₁.1 h₂.1 (lt_trans h₁.2 h₂.2)⟩
  have hO : G.Bet F.Q F.O F.O ∧ F.len ax F.O F.O < x :=
    ⟨bet_trivial ax.h3 ax.h4 F.Q F.O, by rw [F.len_self]; exact hx⟩
  have hZ : G.Bet F.Q F.O (F.mult ax 0 (⌈x⌉₊ + 1)) ∧ x < F.len ax F.O (F.mult ax 0 (⌈x⌉₊ + 1)) :=
    ⟨F.mult_bet ax 0 _, by
      rw [F.len_mult, pow_zero, div_one]
      push_cast
      linarith [Nat.le_ceil x]⟩
  have bOBZ := hB F.O hO _ hZ
  have bQOB : G.Bet F.Q F.O B := bet_inner_trans ax.h3 ax.h4 ax.h6 ax.h7 (F.mult_bet ax 0 _) bOBZ
  refine ⟨B, bQOB, ?_⟩
  rcases lt_trichotomy (F.len ax F.O B) x with hlt | heq | hgt
  · -- b is too near: a small step beyond b stays below x, yet lies past the cut
    exfalso
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hlt) (show (1 / 2 : ℝ) < 1 by norm_num)
    rw [one_div_pow] at hn
    obtain ⟨B', bB', eB'⟩ := ax.h4 F.Q B F.O (F.half ax n)
    have bOBB' : G.Bet F.O B B' := bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 bQOB bB'
    have bQOB' : G.Bet F.Q F.O B' := bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 bQOB bB'
    have lBB' : F.len ax B B' = 1 / 2 ^ n := by rw [F.len_cong ax eB', F.len_half]
    have e₁ := F.len_add ax bOBB'
    have h₁ : G.Bet F.Q F.O B' ∧ F.len ax F.O B' < x := ⟨bQOB', by linarith⟩
    have bB'BZ := hB B' h₁ _ hZ
    have bOB'Z := F.ray_bet_of_len_lt ax bQOB' hZ.1 (lt_trans h₁.2 hZ.2)
    have e₂ := F.len_add ax bB'BZ
    have e₃ := F.len_add ax bOB'Z
    have e₄ := F.len_add ax bOBZ
    have e₅ := F.len_nonneg ax B' B
    have e₆ : (0 : ℝ) < 1 / 2 ^ n := by positivity
    linarith
  · exact heq
  · -- b is too far: a small step back from b stays above x, yet lies before the cut
    exfalso
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hgt) (show (1 / 2 : ℝ) < 1 by norm_num)
    rw [one_div_pow] at hn
    have lh : F.len ax F.O (F.half ax n) ≤ F.len ax B F.O := by
      rw [F.len_half, F.len_comm ax B F.O]
      linarith
    obtain ⟨B', bB', eB'⟩ := F.le_of_len_le ax lh
    have bOB'B : G.Bet F.O B' B := bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bB'
    have bQOB' : G.Bet F.Q F.O B' := bet_inner_trans ax.h3 ax.h4 ax.h6 ax.h7 bQOB bOB'B
    have lBB' : F.len ax B B' = 1 / 2 ^ n := by rw [← F.len_cong ax eB', F.len_half]
    have e₁ := F.len_add ax bOB'B
    have e₂ := F.len_comm ax B' B
    have h₂ : G.Bet F.Q F.O B' ∧ x < F.len ax F.O B' := ⟨bQOB', by linarith⟩
    have e₃ := F.len_add ax (hB F.O hO B' h₂)
    have e₆ : (0 : ℝ) < 1 / 2 ^ n := by positivity
    linarith

end Frame

/-! ## Axiom audit -/

#print axioms Frame.len_unit
#print axioms Frame.cong_iff_len_eq
#print axioms Frame.len_eq_zero_iff
#print axioms Frame.len_add
#print axioms Frame.le_iff_len_le
#print axioms Frame.len_surj

end Tarski
end Bolyai.Absolute
