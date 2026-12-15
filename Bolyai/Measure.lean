import Bolyai.Absolute

/-!
# Measure: real lengths from Tarski's axioms and Dedekind's axiom

STATUS: compiles (Lean 4 + Mathlib, 2026-12-15) — segment length, angle measure, and §23 for dyadic arcs of L; no sorry.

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

**Angles** (from `AFrame`, a right angle a₀oe₀ with a₀' opposite a₀): a protractor `W n k` halves
the right angle n times by bisectors (`angle_bisect_exists`), its steps are equal (`step_conga`,
by `half_conga`), in order (`proto`) and add up (`proto_sum`, with `tail` and `sum_bound` keeping
sums below the straight angle).  `ameas a b c` is the supremum of the k/2ⁿ whose protractor angle
fits abc, in right angles.  Proved: `ameas_right` (the right angle measures 1), `ameas_conga` and
`conga_iff_ameas_eq`, `lec_iff_ameas_le`, `ameas_add` (x inside abc: ameas abc = ameas abx +
ameas xbc), `ameas_pos` (Archimedes for angles, `apos_exists`, from `angle_dbl_bound`),
`ameas_le_two`, and `ameas_surj` (every x in (0, 2) is a measure; `ameas_ivt` by Dedekind's cut
on a crossbar).  Planar: footprint A1–A9 and A11.

**Arcs of L** (from `LFrame`, an L-line of am in a plane through am with a unit arc ae): the
reflection in an axis keeps L (`reflect_axis_L`, Bolyai's turning of F, §17); a point of L is
fixed by its distance and side from another (`L_unique`); the arc is halved by the axis through
the chord's midpoint (`arcmid_exists`, §8 and §11) and laid off by reflections (`g`, with equal
chords `g_step`).  §23 for dyadic arcs (`bolyai_23_dyadic`): carrying L along the axes to the
concentric L′ (§22, `carry`) takes the graduation of every level to equal steps on L′ and the
halvings to halvings.  Order along L and a real arc measure are not yet done.  Footprint:
A1–A8, A11, `Upper3` and `Normal3`.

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

/-! ## Angle measure

Angles are measured the same way as segments, with the right angle as unit: halve it again and
again (angle bisectors), lay the halves side by side inside an angle, and take the supremum of
the dyadic numbers that fit.  First the bisector and the sequence of half-angles. -/

/-- **Every proper angle has a bisector** (stated for all a, b, c so that it can be chosen
uniformly): mark c' on bc with bc' ≡ ba; the midpoint m of ac' is inside abc, and the triangles
abm, c'bm have equal sides, so abm ≡ mbc.  Footprint: A1–A8. -/
theorem angle_bisect_exists (ax : G.Abs) (A B C : P) :
    ∃ M, ¬ G.Col B A C → G.InAngle M A B C ∧ G.CongA A B M M B C ∧ ¬ G.Col B A M := by
  by_cases n : G.Col B A C
  · exact ⟨A, fun h => absurd n h⟩
  have hBA : B ≠ A := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 n
  have hCB : C ≠ B := fun e => n (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 A B)))
  obtain ⟨C', oC', eC'⟩ := out_construct ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCB hBA
  have hC'B : C' ≠ B := oC'.1
  have nC' : ¬ G.Col B A C' := fun k =>
    n (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hC'B)
      (col_rot (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oC'))
  obtain ⟨M, mM⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A C'
  have hMB : M ≠ B := by
    intro e
    rw [e] at mM
    exact nC' (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mM.1)))
  have hAM : A ≠ M := by
    intro e
    rw [← e] at mM
    have e' : A = C' := ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mM.2)
    rw [← e'] at nC'
    exact nC' (Or.inl (bet_trivial ax.h3 ax.h4 B A))
  have nM : ¬ G.Col B A M := fun k =>
    nC' (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM (col_rot k)
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 M A))) (Or.inl mM.1))
  have inM : G.InAngle M A B C :=
    inangle_out_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nC'
      ⟨Ne.symm hBA, hC'B, hMB, M, mM.1, Or.inr (out_refl ax.h3 ax.h4 hMB)⟩ oC'
  have c₁ : G.CongA A B M C' B M :=
    l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_refl ax.h3 ax.h4 (Ne.symm hBA))
      (out_refl ax.h3 ax.h4 hMB) (out_refl ax.h3 ax.h4 hC'B) (out_refl ax.h3 ax.h4 hMB)
      (cong_symm ax.h1 ax.h2 eC') (cong_refl ax.h1 ax.h2 B M) (cong_right_comm ax.h1 ax.h2 mM.2)
  have c₂ : G.CongA A B M M B C' :=
    conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c₁
      (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hC'B hMB)
  exact ⟨M, fun _ => ⟨inM, conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c₂
    (out_refl ax.h3 ax.h4 (Ne.symm hBA)) (out_refl ax.h3 ax.h4 hMB) (out_refl ax.h3 ax.h4 hMB)
    (out_symm oC'), nM⟩⟩

/-- **Halves of equal angles are equal**: if m bisects abc and m' bisects a'b'c', and
abc ≡ a'b'c', then abm ≡ a'b'm'.  (Were abm smaller, abm + abm ≤ a'b'm' + a'b'm' would force
a'b'm' ≤ abm, `sumA_le_mixed`.)  Footprint: A1–A9. -/
theorem half_conga (ax : G.Abs) (h9 : G.A9) {A B C M A' B' C' M' : P}
    (nC : ¬ G.Col B A C) (nC' : ¬ G.Col B' A' C') (nM : ¬ G.Col B A M) (nM' : ¬ G.Col B' A' M')
    (inM : G.InAngle M A B C) (cM : G.CongA A B M M B C)
    (inM' : G.InAngle M' A' B' C') (cM' : G.CongA A' B' M' M' B' C')
    (c : G.CongA A B C A' B' C') : G.CongA A B M A' B' M' := by
  have s₂ : G.SumA A B M A B M A B C :=
    sumA_conga_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      (sumA_of_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 inM) (conga_symm ax.h1 ax.h2 cM)
  have s₂' : G.SumA A' B' M' A' B' M' A' B' C' :=
    sumA_conga_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      (sumA_of_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 inM') (conga_symm ax.h1 ax.h2 cM')
  have hBA : B ≠ A := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nC
  have hCB : C ≠ B := fun e => nC (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 A B)))
  have hBA' : B' ≠ A' := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nC'
  have hCB' : C' ≠ B' := fun e => nC' (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 A' B')))
  rcases lta_trichotomy ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nM nM' with l | c₀ | l
  · exfalso
    rcases sumA_le_mixed ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nM' nM' nC' nC nM nM nC
        s₂' (Or.inr (conga_symm ax.h1 ax.h2 c)) s₂
        (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hBA) hCB) (Or.inl l) with l' | c'
    · exact lta_asym ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nM nM' l l'
    · exact lta_not_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nM' l (conga_symm ax.h1 ax.h2 c')
  · exact c₀
  · exfalso
    rcases sumA_le_mixed ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nM nM nC nC' nM' nM' nC'
        s₂ (Or.inr c) s₂'
        (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hBA') hCB') (Or.inl l) with l' | c'
    · exact lta_asym ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nM' nM l l'
    · exact lta_not_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nM l (conga_symm ax.h1 ax.h2 c')

/-- The first arm is inside its own angle. -/
theorem inangle_self (ax : G.Abs) {A B C : P} (hA : A ≠ B) (hC : C ≠ B) : G.InAngle A A B C :=
  ⟨hA, hC, hA, A, bet_trivial_left ax.h3 ax.h4 ax.h6 ax.h7 A C, Or.inr (out_refl ax.h3 ax.h4 hA)⟩

/-- Every ray is inside a straight angle. -/
theorem inangle_straight {A B C Q : P} (hA : A ≠ B) (hC : C ≠ B) (hQ : Q ≠ B) (b : G.Bet A B C) :
    G.InAngle Q A B C :=
  ⟨hA, hC, hQ, B, b, Or.inl rfl⟩

/-- A point of the segment uv other than u makes a proper angle ubz (b off the line uv). -/
theorem ncol_seg (ax : G.Abs) {B U V Z : P} (nV : ¬ G.Col B U V) (b : G.Bet U Z V) (hZ : Z ≠ U) :
    ¬ G.Col B U Z := fun k =>
  nV (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hZ) (col_rot k)
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 Z U))) (Or.inl b))

/-- Two different points of the segment uv make a proper angle at b. -/
theorem ncol_seg2 (ax : G.Abs) {B U V Z₁ Z₂ : P} (nV : ¬ G.Col B U V) (b₁ : G.Bet U Z₁ V)
    (b₂ : G.Bet U Z₂ V) (hne : Z₁ ≠ Z₂) : ¬ G.Col B Z₁ Z₂ := by
  have hUV : U ≠ V := fun e => nV (by rw [e]; exact Or.inl (bet_trivial ax.h3 ax.h4 B V))
  have c₁ : G.Col U V Z₁ := Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b₁))
  have c₂ : G.Col U V Z₂ := Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b₂))
  have cU : G.Col U V U := Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 V U))
  have cV : G.Col U V V := Or.inl (bet_trivial ax.h3 ax.h4 U V)
  have d₁ := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV c₁ c₂ cU
  have d₂ := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV c₁ c₂ cV
  intro k
  exact nV (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hne (col_rot k) d₁ d₂)

/-- The third point of a proper angle is not its vertex. -/
theorem ne_of_ncol3 (ax : G.Abs) {B U Z : P} (n : ¬ G.Col B U Z) : Z ≠ B := fun e =>
  n (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 U B)))

/-- A chosen bisector point of the angle abc. -/
noncomputable def bisPt (ax : G.Abs) (A B C : P) : P := Classical.choose (angle_bisect_exists ax A B C)

theorem bisPt_spec (ax : G.Abs) {A B C : P} (n : ¬ G.Col B A C) :
    G.InAngle (bisPt ax A B C) A B C ∧ G.CongA A B (bisPt ax A B C) (bisPt ax A B C) B C ∧
      ¬ G.Col B A (bisPt ax A B C) :=
  Classical.choose_spec (angle_bisect_exists ax A B C) n

/-- An **angle frame**: a right angle a₀oe₀, the unit of angle measure, and a point a₀' with o
between a₀ and a₀' (so a₀oa₀' is the straight angle). -/
structure AFrame (G : Tarski P) where
  O : P
  A0 : P
  E0 : P
  Ap : P
  per : G.Per A0 O E0
  nE : ¬ G.Col O A0 E0
  bA : G.Bet A0 O Ap
  hAp : Ap ≠ O

namespace AFrame

variable (ax : G.Abs) (F : G.AFrame)
include ax

/-- **The protractor**: at level n the points `W n k`, k = 0 … 2ⁿ⁺¹, mark the rays from o at
k·(right angle / 2ⁿ) from oa₀, on e₀'s side.  Level 0 is a₀, e₀, a₀'; level n + 1 keeps the
rays of level n (even k) and adds the bisectors between neighbours (odd k). -/
noncomputable def W : ℕ → ℕ → P
  | 0, k => if k = 0 then F.A0 else if k = 1 then F.E0 else F.Ap
  | n + 1, k => if k % 2 = 0 then W n (k / 2)
      else bisPt ax (W n (k / 2)) F.O (W n (k / 2 + 1))

theorem W_zero_zero : F.W ax 0 0 = F.A0 := by simp [W]
theorem W_zero_one : F.W ax 0 1 = F.E0 := by simp [W]
theorem W_zero_two : F.W ax 0 2 = F.Ap := by simp [W]

/-- The rays of level n stay at level n + 1. -/
theorem W_even (n k : ℕ) : F.W ax (n + 1) (2 * k) = F.W ax n k := by
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  simp only [W, h1, h2, ↓reduceIte]

/-- The new rays of level n + 1 are the bisectors. -/
theorem W_odd (n k : ℕ) : F.W ax (n + 1) (2 * k + 1) =
    bisPt ax (F.W ax n k) F.O (F.W ax n (k + 1)) := by
  have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [W, h1, h2, ↓reduceIte]

theorem W_odd_spec (n k : ℕ) (h : ¬ G.Col F.O (F.W ax n k) (F.W ax n (k + 1))) :
    G.InAngle (F.W ax (n + 1) (2 * k + 1)) (F.W ax n k) F.O (F.W ax n (k + 1)) ∧
      G.CongA (F.W ax n k) F.O (F.W ax (n + 1) (2 * k + 1)) (F.W ax (n + 1) (2 * k + 1)) F.O (F.W ax n (k + 1)) ∧
      ¬ G.Col F.O (F.W ax n k) (F.W ax (n + 1) (2 * k + 1)) := by
  rw [F.W_odd ax n k]
  exact bisPt_spec ax h

/-- The first ray is oa₀ at every level. -/
theorem W_first (n : ℕ) : F.W ax n 0 = F.A0 := by
  induction n with
  | zero => exact F.W_zero_zero ax
  | succ n ih =>
    have e := F.W_even ax n 0
    rw [Nat.mul_zero] at e
    rw [e, ih]

/-- The ray 2ⁿ of level n is oe₀ (the right angle). -/
theorem W_mid (n : ℕ) : F.W ax n (2 ^ n) = F.E0 := by
  induction n with
  | zero => exact F.W_zero_one ax
  | succ n ih => rw [pow_succ, Nat.mul_comm, F.W_even ax n, ih]

/-- The last ray 2ⁿ⁺¹ of level n is oa₀' (the straight angle). -/
theorem W_last (n : ℕ) : F.W ax n (2 ^ (n + 1)) = F.Ap := by
  induction n with
  | zero => exact F.W_zero_two ax
  | succ n ih => rw [pow_succ, Nat.mul_comm, F.W_even ax n, ih]

/-- e₀ is off the line a₀a₀'. -/
theorem ncol_E0_Ap : ¬ G.Col F.O F.E0 F.Ap := by
  intro k
  have hOAp : F.O ≠ F.Ap := Ne.symm F.hAp
  have c := col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hOAp
    (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))) (Or.inr (Or.inr F.bA))
  exact F.nE (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot c)))

/-- **Every step of the protractor is a proper angle**: o, W n k, W n (k + 1) are not collinear
for k < 2ⁿ⁺¹. -/
theorem step_ncol (n : ℕ) : ∀ k, k < 2 ^ (n + 1) → ¬ G.Col F.O (F.W ax n k) (F.W ax n (k + 1)) := by
  induction n with
  | zero =>
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by norm_num at hk; omega
    rcases hk' with rfl | rfl
    · show ¬ G.Col F.O (F.W ax 0 0) (F.W ax 0 1)
      rw [F.W_zero_zero ax, F.W_zero_one ax]; exact F.nE
    · show ¬ G.Col F.O (F.W ax 0 1) (F.W ax 0 2)
      rw [F.W_zero_one ax, F.W_zero_two ax]; exact F.ncol_E0_Ap ax
  | succ n ih =>
    intro k hk
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hj : j < 2 ^ (n + 1) := by
        rw [pow_succ] at hk; generalize 2 ^ (n + 1) = t at hk ⊢; omega
      rw [F.W_even ax n j]
      exact (F.W_odd_spec ax n j (ih j hj)).2.2
    · have hj : j < 2 ^ (n + 1) := by
        rw [pow_succ] at hk; generalize 2 ^ (n + 1) = t at hk ⊢; omega
      have s := F.W_odd_spec ax n j (ih j hj)
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, F.W_even ax n (j + 1)]
      exact ncol_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 s.2.1) s.2.2

theorem hA0 : F.A0 ≠ F.O := Ne.symm (ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 F.nE)

theorem hE0 : F.E0 ≠ F.O := fun e =>
  F.nE (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 F.A0 F.O)))

/-- e₀oa₀' is a right angle too. -/
theorem per_E0_Ap : G.Per F.E0 F.O F.Ap :=
  per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 F.per (F.hA0 ax)
      (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 F.bA))))

/-- **All steps of one level are equal**: the angle from ray k to ray k + 1 equals the first
step, from oa₀ to ray 1.  (Level 0: two right angles; level n + 1: halves of equal steps,
`half_conga`.)  Footprint: A1–A9. -/
theorem step_conga (h9 : G.A9) (n : ℕ) : ∀ k, k < 2 ^ (n + 1) →
    G.CongA (F.W ax n k) F.O (F.W ax n (k + 1)) (F.W ax n 0) F.O (F.W ax n 1) := by
  induction n with
  | zero =>
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by norm_num at hk; omega
    rcases hk' with rfl | rfl
    · show G.CongA (F.W ax 0 0) F.O (F.W ax 0 1) (F.W ax 0 0) F.O (F.W ax 0 1)
      rw [F.W_zero_zero ax, F.W_zero_one ax]
      exact conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (F.hA0 ax) (F.hE0 ax)
    · show G.CongA (F.W ax 0 1) F.O (F.W ax 0 2) (F.W ax 0 0) F.O (F.W ax 0 1)
      rw [F.W_zero_zero ax, F.W_zero_one ax, F.W_zero_two ax]
      exact l11_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (F.hE0 ax) F.hAp (F.hA0 ax) (F.hE0 ax)
        (F.per_E0_Ap ax) F.per
  | succ n ih =>
    intro k hk
    have h0 := F.step_ncol ax n 0 (by positivity)
    have s0 := F.W_odd_spec ax n 0 h0
    have e0 : F.W ax (n + 1) 0 = F.W ax n 0 := by
      have := F.W_even ax n 0
      rwa [Nat.mul_zero] at this
    rw [e0]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hj : j < 2 ^ (n + 1) := by
        rw [pow_succ] at hk; generalize 2 ^ (n + 1) = t at hk ⊢; omega
      have s := F.W_odd_spec ax n j (F.step_ncol ax n j hj)
      rw [F.W_even ax n j]
      exact half_conga ax h9 (F.step_ncol ax n j hj) h0 s.2.2 s0.2.2 s.1 s.2.1 s0.1 s0.2.1 (ih j hj)
    · have hj : j < 2 ^ (n + 1) := by
        rw [pow_succ] at hk; generalize 2 ^ (n + 1) = t at hk ⊢; omega
      have s := F.W_odd_spec ax n j (F.step_ncol ax n j hj)
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, F.W_even ax n (j + 1)]
      exact conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 s.2.1)
        (half_conga ax h9 (F.step_ncol ax n j hj) h0 s.2.2 s0.2.2 s.1 s.2.1 s0.1 s0.2.1 (ih j hj))

/-- **The protractor is in order**: at level n every inner ray (0 < k < 2ⁿ⁺¹) is off the line
a₀a₀', and each ray k lies inside the angle from oa₀ to ray k + 1.  Level n + 1 from level n:
the new bisector m between rays x, y of level n is inside a₀oy and off the line (were it on oa₀,
x would lie inside moy and m inside xoy, so the rays ox, om would coincide); and x is inside
a₀om.  The first and last steps (x = a₀, y = a₀') are read directly.  Footprint: A1–A8. -/
theorem proto (n : ℕ) :
    (∀ k, 0 < k → k < 2 ^ (n + 1) → ¬ G.Col F.O F.A0 (F.W ax n k)) ∧
      (∀ j, j < 2 ^ (n + 1) → G.InAngle (F.W ax n j) F.A0 F.O (F.W ax n (j + 1))) := by
  have perm : ∀ {X Y Z : P}, ¬ G.Col X Y Z → ¬ G.Col X Z Y := fun n k =>
    n (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
  have cA : G.Col F.O F.A0 F.Ap := Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 F.bA))
  induction n with
  | zero =>
    constructor
    · intro k hk0 hk
      have e : k = 1 := by norm_num at hk; omega
      subst e
      rw [F.W_zero_one ax]
      exact F.nE
    · intro j hj
      have e : j = 0 ∨ j = 1 := by norm_num at hj; omega
      rcases e with rfl | rfl
      · show G.InAngle (F.W ax 0 0) F.A0 F.O (F.W ax 0 1)
        rw [F.W_zero_zero ax, F.W_zero_one ax]
        exact inangle_self ax (F.hA0 ax) (F.hE0 ax)
      · show G.InAngle (F.W ax 0 1) F.A0 F.O (F.W ax 0 2)
        rw [F.W_zero_one ax, F.W_zero_two ax]
        exact inangle_straight (F.hA0 ax) F.hAp (F.hE0 ax) F.bA
  | succ n ih =>
    obtain ⟨ihN, ihL⟩ := ih
    have key : ∀ j, j < 2 ^ (n + 1) →
        ¬ G.Col F.O F.A0 (F.W ax (n + 1) (2 * j + 1)) ∧
          G.InAngle (F.W ax n j) F.A0 F.O (F.W ax (n + 1) (2 * j + 1)) ∧
          G.InAngle (F.W ax (n + 1) (2 * j + 1)) F.A0 F.O (F.W ax n (j + 1)) := by
      intro j hj
      have st := F.step_ncol ax n j hj
      have s := F.W_odd_spec ax n j st
      have nMY : ¬ G.Col F.O (F.W ax (n + 1) (2 * j + 1)) (F.W ax n (j + 1)) :=
        ncol_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 s.2.1) s.2.2
      have hMO : F.W ax (n + 1) (2 * j + 1) ≠ F.O := fun e =>
        s.2.2 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have e : F.W ax n 0 = F.A0 := F.W_first ax n
        rw [e] at s
        exact ⟨s.2.2, by rw [e]; exact inangle_self ax (F.hA0 ax) hMO, s.1⟩
      · by_cases htop : j + 1 = 2 ^ (n + 1)
        · have eY : F.W ax n (j + 1) = F.Ap := by rw [htop]; exact F.W_last ax n
          rw [eY] at s nMY
          refine ⟨fun k => nMY (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
            (Ne.symm (F.hA0 ax)) k cA), ?_, ?_⟩
          · exact inangle_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (perm nMY)
              (inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 s.1) (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 F.bA) (F.hA0 ax)
          · rw [eY]
            exact inangle_straight (F.hA0 ax) F.hAp hMO F.bA
        · have hY : j + 1 < 2 ^ (n + 1) := by omega
          have nX := ihN j hj0 hj
          have nY := ihN (j + 1) (by omega) hY
          have L := ihL j hj
          have nYX := perm st
          have nYA := perm nY
          have hMY : G.InAngle (F.W ax (n + 1) (2 * j + 1)) F.A0 F.O (F.W ax n (j + 1)) :=
            inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 (inangle_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
              nYX (inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 L) (inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 s.1))
          have no : ¬ G.Out F.O (F.W ax (n + 1) (2 * j + 1)) F.A0 := by
            intro o
            have i₁ := inangle_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nY L (out_symm o)
            have o₂ := inangle_antisym ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nYX
              (inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 s.1) (inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 i₁)
            exact perm nX (col_of_out ax.h3 ax.h4 ax.h6 ax.h7
              (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm o₂) o))
          refine ⟨inangle_ncol ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nYA
            (inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 hMY) no, ?_, hMY⟩
          exact inangle_order_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nYX nYA
            (fun o => perm nX (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o)) L s.1
    constructor
    · intro k hk0 hk
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
      · have hj : j < 2 ^ (n + 1) := by
          rw [pow_succ] at hk; generalize 2 ^ (n + 1) = t at hk ⊢; omega
        rw [F.W_even ax n j]
        exact ihN j (by omega) hj
      · have hj : j < 2 ^ (n + 1) := by
          rw [pow_succ] at hk; generalize 2 ^ (n + 1) = t at hk ⊢; omega
        exact (key j hj).1
    · intro i hi
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · have hj : j < 2 ^ (n + 1) := by
          rw [pow_succ] at hi; generalize 2 ^ (n + 1) = t at hi ⊢; omega
        rw [F.W_even ax n j]
        exact (key j hj).2.1
      · have hj : j < 2 ^ (n + 1) := by
          rw [pow_succ] at hi; generalize 2 ^ (n + 1) = t at hi ⊢; omega
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, F.W_even ax n (j + 1)]
        exact (key j hj).2.2

/-- Refining keeps the rays: W (n + i) (2ⁱ k) = W n k. -/
theorem W_scale (n i k : ℕ) : F.W ax (n + i) (2 ^ i * k) = F.W ax n k := by
  induction i with
  | zero => rw [Nat.add_zero, pow_zero, Nat.one_mul]
  | succ i ih =>
    rw [show 2 ^ (i + 1) * k = 2 * (2 ^ i * k) by ring, show n + (i + 1) = n + i + 1 by omega,
      F.W_even ax (n + i), ih]

/-- **One more step**: a₀o(ray j) + a₀o(ray 1) = a₀o(ray j + 1).  Footprint: A1–A9. -/
theorem step_sum (h9 : G.A9) (n j : ℕ) (hj : j < 2 ^ (n + 1)) :
    G.SumA F.A0 F.O (F.W ax n j) F.A0 F.O (F.W ax n 1) F.A0 F.O (F.W ax n (j + 1)) := by
  have s := sumA_of_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ((F.proto ax n).2 j hj)
  have c := F.step_conga ax h9 n j hj
  rw [F.W_first ax n] at c
  exact sumA_conga_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 s c

/-- **Steps add up**: a₀o(ray j) + a₀o(ray k) = a₀o(ray j + k) for k ≥ 1 with j + k below the
straight angle (j = 0 allowed: the zero angle).  Footprint: A1–A9. -/
theorem proto_sum (h9 : G.A9) (n j : ℕ) : ∀ k, 0 < k → j + k < 2 ^ (n + 1) →
    G.SumA F.A0 F.O (F.W ax n j) F.A0 F.O (F.W ax n k) F.A0 F.O (F.W ax n (j + k)) := by
  intro k
  induction k with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ k ih =>
    intro _ hk
    have T : ∀ m, m ≤ j + k + 1 → m < 2 ^ (n + 1) := fun m hm => lt_of_le_of_lt hm hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact F.step_sum ax h9 n j (T j (by omega))
    · have N := (F.proto ax n).1
      exact sumA_assoc ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9
        (N k hk0 (T k (by omega))) (N (j + k) (by omega) (T (j + k) (by omega)))
        (N 1 (by omega) (T 1 (by omega))) (N (j + k + 1) (by omega) hk)
        (ih hk0 (T (j + k) (by omega))) (F.step_sum ax h9 n (j + k) (T (j + k) (by omega)))
        (F.step_sum ax h9 n k (T k (by omega)))

/-- **The protractor angles increase**: a₀o(ray j) < a₀o(ray k) for j < k < 2ⁿ⁺¹.
Footprint: A1–A9. -/
theorem proto_lt (h9 : G.A9) {n j k : ℕ} (hjk : j < k) (hk : k < 2 ^ (n + 1)) :
    G.LtA F.A0 F.O (F.W ax n j) F.A0 F.O (F.W ax n k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  have N := (F.proto ax n).1
  exact sumA_lta ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (N (d + 1) (by omega) (lt_of_le_of_lt (by omega) hk)) (N (j + d + 1) (by omega) hk)
    (F.proto_sum ax h9 n j (d + 1) (by omega) hk)

/-! ### The measure of an angle -/

/-- The dyadic numbers k/2ⁿ whose protractor angle a₀o(ray k) is at most abc (k below the
straight angle; k = 0 always counts). -/
def aSet (A B C : P) : Set ℝ :=
  {r | ∃ n k : ℕ, r = (k : ℝ) / 2 ^ n ∧ (k = 0 ∨ (k < 2 ^ (n + 1) ∧
    (G.LtA F.A0 F.O (F.W ax n k) A B C ∨ G.CongA F.A0 F.O (F.W ax n k) A B C)))}

/-- **The measure of the angle abc**, in right angles: the least upper bound of the dyadic
numbers that fit. -/
noncomputable def ameas (A B C : P) : ℝ := sSup (F.aSet ax A B C)

theorem zero_mem_aSet (A B C : P) : (0 : ℝ) ∈ F.aSet ax A B C :=
  ⟨0, 0, by simp, Or.inl rfl⟩

theorem aSet_le_two (A B C : P) : ∀ r ∈ F.aSet ax A B C, r ≤ 2 := by
  rintro r ⟨n, k, rfl, h⟩
  rcases h with rfl | ⟨hk, -⟩
  · rw [Nat.cast_zero, zero_div]
    norm_num
  · have hk' : (k : ℝ) < 2 ^ (n + 1) := by exact_mod_cast hk
    rw [pow_succ] at hk'
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem bddAbove_aSet (A B C : P) : BddAbove (F.aSet ax A B C) := ⟨2, F.aSet_le_two ax A B C⟩

theorem le_ameas {A B C : P} {r : ℝ} (h : r ∈ F.aSet ax A B C) : r ≤ F.ameas ax A B C :=
  le_csSup (F.bddAbove_aSet ax A B C) h

theorem ameas_nonneg (A B C : P) : 0 ≤ F.ameas ax A B C := F.le_ameas ax (F.zero_mem_aSet ax A B C)

/-- **No angle measures more than a straight angle.** -/
theorem ameas_le_two (A B C : P) : F.ameas ax A B C ≤ 2 :=
  csSup_le ⟨0, F.zero_mem_aSet ax A B C⟩ (F.aSet_le_two ax A B C)

theorem aSet_sub_conga {A B C D E F' : P} (nC : ¬ G.Col B A C) (c : G.CongA A B C D E F') :
    F.aSet ax A B C ⊆ F.aSet ax D E F' := by
  rintro r ⟨n, k, hr, h⟩
  refine ⟨n, k, hr, ?_⟩
  rcases h with h | ⟨hk, l | l⟩
  · exact Or.inl h
  · exact Or.inr ⟨hk, Or.inl (lta_conga_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nC l c)⟩
  · exact Or.inr ⟨hk, Or.inr (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l c)⟩

/-- **Equal angles have equal measure** (proper angles). -/
theorem ameas_conga {A B C D E F' : P} (nC : ¬ G.Col B A C) (c : G.CongA A B C D E F') :
    F.ameas ax A B C = F.ameas ax D E F' := by
  have nF : ¬ G.Col E D F' :=
    ncol_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 c) nC
  unfold ameas
  rw [Set.Subset.antisymm (F.aSet_sub_conga ax nC c) (F.aSet_sub_conga ax nF (conga_symm ax.h1 ax.h2 c))]

theorem W_ne_O {n k : ℕ} (hk0 : 0 < k) (hk : k < 2 ^ (n + 1)) : F.W ax n k ≠ F.O := fun e =>
  (F.proto ax n).1 k hk0 hk (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 F.A0 F.O)))

/-- **The protractor angles measure what they should**: a₀o(ray k) measures k/2ⁿ right angles
(0 < k < 2ⁿ⁺¹).  Compare at the common level n + n' (`W_scale`, `proto_lt`).  Footprint: A1–A9. -/
theorem ameas_proto (h9 : G.A9) {n k : ℕ} (hk0 : 0 < k) (hk : k < 2 ^ (n + 1)) :
    F.ameas ax F.A0 F.O (F.W ax n k) = k / 2 ^ n := by
  have N := fun m => (F.proto ax m).1
  refine _root_.le_antisymm (csSup_le ⟨0, F.zero_mem_aSet ax _ _ _⟩ ?_) (F.le_ameas ax
    ⟨n, k, rfl, Or.inr ⟨hk, Or.inr (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      (F.hA0 ax) (F.W_ne_O ax hk0 hk))⟩⟩)
  rintro r ⟨n', k', rfl, h⟩
  rcases h with rfl | ⟨hk', l⟩
  · rw [Nat.cast_zero, zero_div]
    positivity
  have key : 2 ^ n * k' ≤ 2 ^ n' * k := by
    rcases Nat.lt_or_ge (2 ^ n' * k) (2 ^ n * k') with hlt | hge
    · exfalso
      have hk'0 : 0 < k' := by
        rcases Nat.eq_zero_or_pos k' with e | e
        · rw [e, Nat.mul_zero] at hlt; exact absurd hlt (Nat.not_lt_zero _)
        · exact e
      have b : 2 ^ n * k' < 2 ^ (n' + n + 1) := by
        have := mul_lt_mul_of_pos_left hk' (pow_pos (by norm_num : (0 : ℕ) < 2) n)
        rwa [← pow_add, show n + (n' + 1) = n' + n + 1 by omega] at this
      have lt₁ := F.proto_lt ax h9 hlt b
      rw [F.W_scale ax n' n k', Nat.add_comm n' n, F.W_scale ax n n' k] at lt₁
      have nk := N n k hk0 hk
      have nk' := N n' k' hk'0 hk'
      rcases l with l | c
      · exact lta_asym ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nk nk' lt₁ l
      · exact lta_not_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nk' lt₁ (conga_symm ax.h1 ax.h2 c)
    · exact hge
  have key' : (2 : ℝ) ^ n * k' ≤ 2 ^ n' * k := by exact_mod_cast key
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_comm ((2 : ℝ) ^ n) (k' : ℝ), mul_comm ((2 : ℝ) ^ n') (k : ℝ)]

/-- **The right angle measures 1.** -/
theorem ameas_right (h9 : G.A9) : F.ameas ax F.A0 F.O F.E0 = 1 := by
  have h := F.ameas_proto ax h9 (n := 0) (k := 1) (by norm_num) (by norm_num)
  rw [F.W_zero_one ax] at h
  rw [h]
  norm_num

/-! ### The tail of the protractor and the bound on sums -/

/-- Inner rays are off the line also when read from a₀'. -/
theorem ncol_Ap {n j : ℕ} (hj0 : 0 < j) (hj : j < 2 ^ (n + 1)) :
    ¬ G.Col F.O (F.W ax n j) F.Ap := by
  intro k
  have c := col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm F.hAp)
    (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))) (Or.inr (Or.inr F.bA))
  exact (F.proto ax n).1 j hj0 hj (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot c)))

/-- **The tail of the protractor**: from ray j to a₀' there are d = 2ⁿ⁺¹ − j steps, and the
angle (ray j) o a₀' equals a₀o(ray d).  (Downward induction: the tail from j is one step plus
the tail from j + 1; compare with 1 + (d − 1) = d steps from a₀, `sumA_unique`.)
Footprint: A1–A9. -/
theorem tail (h9 : G.A9) (n : ℕ) : ∀ d j, j + d = 2 ^ (n + 1) → 0 < j → 0 < d →
    G.CongA (F.W ax n j) F.O F.Ap F.A0 F.O (F.W ax n d) := by
  intro d
  induction d with
  | zero => intro _ _ _ h; exact absurd h (lt_irrefl 0)
  | succ d ih =>
    intro j h hj0 _
    have hjt : j < 2 ^ (n + 1) := by omega
    have c := F.step_conga ax h9 n j hjt
    rw [F.W_first ax n] at c
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [show j + 1 = 2 ^ (n + 1) by omega, F.W_last ax n] at c
      exact c
    · have N := (F.proto ax n).1
      have hj1 : j + 1 < 2 ^ (n + 1) := by omega
      have ih' := ih (j + 1) (by omega) (by omega) hd0
      have inT : G.InAngle (F.W ax n (j + 1)) (F.W ax n j) F.O F.Ap :=
        inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 (inangle_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
          (N j hj0 hjt) ((F.proto ax n).2 j hjt) F.bA F.hAp)
      have s := sumA_conga_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
        (sumA_of_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 inT) ih'
      have s₂ := sumA_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9
        (F.step_ncol ax n j hjt) (F.ncol_Ap ax hj0 hjt) s c
      have p := F.proto_sum ax h9 n 1 d hd0 (by omega)
      rw [Nat.add_comm 1 d] at p
      exact sumA_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9
        (N 1 (by omega) (by omega)) (N d hd0 (by omega)) s₂ p

/-- **Protractor angles add to a proper angle only below the straight angle**: if a₀o(ray j) +
a₀o(ray k) is a proper angle (0 < j, k), then j + k < 2ⁿ⁺¹.  Otherwise a₀o(ray j) plus the tail
d = 2ⁿ⁺¹ − j ≤ k would be proper too; but laying the tail off at ray j on the far side from a₀
gives the ray oa₀' itself (`conga_os_out`), a straight angle.  Footprint: A1–A9. -/
theorem sum_bound (h9 : G.A9) {n j k : ℕ} (hj0 : 0 < j) (hk0 : 0 < k) (hj : j < 2 ^ (n + 1))
    (hk : k < 2 ^ (n + 1)) {G0 H I : P}
    (s : G.SumA F.A0 F.O (F.W ax n j) F.A0 F.O (F.W ax n k) G0 H I) (nI : ¬ G.Col H G0 I) :
    j + k < 2 ^ (n + 1) := by
  by_contra hge
  have N := (F.proto ax n).1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hj
  have hdk : d + 1 ≤ k := by omega
  have le : G.LtA F.A0 F.O (F.W ax n (d + 1)) F.A0 F.O (F.W ax n k) ∨
      G.CongA F.A0 F.O (F.W ax n (d + 1)) F.A0 F.O (F.W ax n k) := by
    rcases Nat.lt_or_ge (d + 1) k with h | h
    · exact Or.inl (F.proto_lt ax h9 h hk)
    · rw [show d + 1 = k by omega]
      exact Or.inr (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (F.hA0 ax) (F.W_ne_O ax hk0 hk))
  obtain ⟨K, sK, -, nK⟩ := sumA_le_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (N j hj0 hj) (N k hk0 hk) nI (N (d + 1) (by omega) (by omega)) s le
  obtain ⟨J, inJ, cJ, gJ⟩ := sK
  have tl := F.tail ax h9 n (d + 1) j (by omega) hj0 (by omega)
  have nJ : ¬ G.Col F.O F.A0 J :=
    ncol_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 gJ nK
  have nWJ : ¬ G.Col F.O (F.W ax n j) J :=
    ncol_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cJ (N (d + 1) (by omega) (by omega))
  have nWA : ¬ G.Col F.O (F.W ax n j) F.A0 := fun c =>
    N j hj0 hj (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot c)))
  have t₁ : G.TS F.O (F.W ax n j) F.A0 J := inangle_ts ax.h3 ax.h4 ax.h6 ax.h7 nWA nWJ inJ
  have t₂ : G.TS F.O (F.W ax n j) F.A0 F.Ap :=
    ⟨nWA, F.ncol_Ap ax hj0 hj, F.O, Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)), F.bA⟩
  have os : G.OS F.O (F.W ax n j) J F.Ap :=
    ⟨F.A0, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t₁, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t₂⟩
  have o := conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9
    (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cJ (conga_symm ax.h1 ax.h2 tl)) os
  have c₁ := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
  have c₂ := col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm F.hAp)
    (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot c₁))) (Or.inr (Or.inr F.bA))
  exact nJ (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot c₂)))

/-! ### Additivity, first half -/

/-- A smaller angle has fewer fitting dyadic numbers. -/
theorem aSet_sub_le {A B C D E F' : P} (nF : ¬ G.Col E D F') (nC : ¬ G.Col B A C)
    (l : G.LtA D E F' A B C ∨ G.CongA D E F' A B C) : F.aSet ax D E F' ⊆ F.aSet ax A B C := by
  rintro r ⟨n, k, hr, h⟩
  refine ⟨n, k, hr, ?_⟩
  rcases h with h | ⟨hk, l'⟩
  · exact Or.inl h
  · exact Or.inr ⟨hk, lec_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nF nC l' l⟩

/-- **Fitting parts add up**: if r₁ fits abx and r₂ fits xbc (x inside the proper angle abc),
then r₁ + r₂ fits abc.  At a common level the two protractor angles add (`sumA_le_right`,
`sumA_le_left`) to a proper angle at most abc; `sum_bound` keeps the sum below the straight
angle, and `proto_sum` identifies it.  Footprint: A1–A9. -/
theorem aSet_add (h9 : G.A9) {A B C X : P} (nC : ¬ G.Col B A C) (nX : ¬ G.Col B A X)
    (nX' : ¬ G.Col B X C) (inX : G.InAngle X A B C) {r₁ r₂ : ℝ} (h₁ : r₁ ∈ F.aSet ax A B X)
    (h₂ : r₂ ∈ F.aSet ax X B C) : r₁ + r₂ ∈ F.aSet ax A B C := by
  have s := sumA_of_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 inX
  have lt₁ : G.LtA A B X A B C := sumA_lta ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nX' nC s
  have lt₂ : G.LtA X B C A B C := sumA_lta ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nX nC
    (sumA_comm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nX' nC s)
  obtain ⟨n₁, k₁, rfl, f₁⟩ := h₁
  obtain ⟨n₂, k₂, rfl, f₂⟩ := h₂
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁0
  · rw [Nat.cast_zero, zero_div, zero_add]
    exact F.aSet_sub_le ax nX' nC (Or.inl lt₂) ⟨n₂, k₂, rfl, f₂⟩
  rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂0
  · rw [Nat.cast_zero, zero_div, add_zero]
    exact F.aSet_sub_le ax nX nC (Or.inl lt₁) ⟨n₁, k₁, rfl, f₁⟩
  obtain ⟨hk₁, l₁⟩ := f₁.resolve_left (Nat.pos_iff_ne_zero.mp hk₁0)
  obtain ⟨hk₂, l₂⟩ := f₂.resolve_left (Nat.pos_iff_ne_zero.mp hk₂0)
  have e₁ : F.W ax (n₁ + n₂) (2 ^ n₂ * k₁) = F.W ax n₁ k₁ := F.W_scale ax n₁ n₂ k₁
  have e₂ : F.W ax (n₁ + n₂) (2 ^ n₁ * k₂) = F.W ax n₂ k₂ := by
    rw [Nat.add_comm]; exact F.W_scale ax n₂ n₁ k₂
  have b₁ : 2 ^ n₂ * k₁ < 2 ^ (n₁ + n₂ + 1) := by
    have := mul_lt_mul_of_pos_left hk₁ (pow_pos (by norm_num : (0 : ℕ) < 2) n₂)
    rwa [← pow_add, show n₂ + (n₁ + 1) = n₁ + n₂ + 1 by omega] at this
  have b₂ : 2 ^ n₁ * k₂ < 2 ^ (n₁ + n₂ + 1) := by
    have := mul_lt_mul_of_pos_left hk₂ (pow_pos (by norm_num : (0 : ℕ) < 2) n₁)
    rwa [← pow_add, show n₁ + (n₂ + 1) = n₁ + n₂ + 1 by omega] at this
  have p₁ : 0 < 2 ^ n₂ * k₁ := Nat.mul_pos (pow_pos (by norm_num) _) hk₁0
  have p₂ : 0 < 2 ^ n₁ * k₂ := Nat.mul_pos (pow_pos (by norm_num) _) hk₂0
  have l₁' : G.LtA F.A0 F.O (F.W ax (n₁ + n₂) (2 ^ n₂ * k₁)) A B X ∨
      G.CongA F.A0 F.O (F.W ax (n₁ + n₂) (2 ^ n₂ * k₁)) A B X := by rw [e₁]; exact l₁
  have l₂' : G.LtA F.A0 F.O (F.W ax (n₁ + n₂) (2 ^ n₁ * k₂)) X B C ∨
      G.CongA F.A0 F.O (F.W ax (n₁ + n₂) (2 ^ n₁ * k₂)) X B C := by rw [e₂]; exact l₂
  have N := (F.proto ax (n₁ + n₂)).1
  have nj₁ := N _ p₁ b₁
  have nj₂ := N _ p₂ b₂
  obtain ⟨K, sK, leK, nK⟩ := sumA_le_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    nX nX' nC nj₂ s l₂'
  obtain ⟨G1, H1, I1, sG, leG, nG⟩ := sumA_le_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9
    nX nj₂ nK nj₁ sK l₁'
  have hb := F.sum_bound ax h9 p₁ p₂ b₁ b₂ sG nG
  have c := sumA_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nj₁ nj₂
    (F.proto_sum ax h9 (n₁ + n₂) _ _ p₂ hb) sG
  have le₁ := lec_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nG nK (Or.inr c) leG
  have le₂ := lec_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nK nC le₁ leK
  refine ⟨n₁ + n₂, 2 ^ n₂ * k₁ + 2 ^ n₁ * k₂, ?_, Or.inr ⟨hb, le₂⟩⟩
  rw [div_add_div _ _ (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero), pow_add]
  push_cast
  ring

/-- **Superadditivity of angle measure**: for x inside the proper angle abc (with abx, xbc
proper), ameas abx + ameas xbc ≤ ameas abc.  Footprint: A1–A9. -/
theorem ameas_add_le (h9 : G.A9) {A B C X : P} (nC : ¬ G.Col B A C) (nX : ¬ G.Col B A X)
    (nX' : ¬ G.Col B X C) (inX : G.InAngle X A B C) :
    F.ameas ax A B X + F.ameas ax X B C ≤ F.ameas ax A B C := by
  have s₁ : ∀ r₂ ∈ F.aSet ax X B C, F.ameas ax A B X ≤ F.ameas ax A B C - r₂ := fun r₂ h₂ =>
    csSup_le ⟨0, F.zero_mem_aSet ax A B X⟩ (fun r₁ h₁ => by
      have := F.le_ameas ax (F.aSet_add ax h9 nC nX nX' inX h₁ h₂)
      linarith)
  have s₂ : F.ameas ax X B C ≤ F.ameas ax A B C - F.ameas ax A B X :=
    csSup_le ⟨0, F.zero_mem_aSet ax X B C⟩ (fun r₂ h₂ => by
      have := s₁ r₂ h₂
      linarith)
  linarith

/-! ### Additivity, second half -/

/-- **The integer part at level n**: for a proper angle def some a has a₀o(ray a) ≤ def (or
a = 0) and def < a₀o(ray a + 1) unless a + 1 is the straight angle.  Footprint: A1–A9. -/
theorem afloor (h9 : G.A9) (n : ℕ) {D E F' : P} (nF : ¬ G.Col E D F') :
    ∃ a, (a = 0 ∨ (a < 2 ^ (n + 1) ∧ (G.LtA F.A0 F.O (F.W ax n a) D E F' ∨
      G.CongA F.A0 F.O (F.W ax n a) D E F'))) ∧
      (a + 1 < 2 ^ (n + 1) → G.LtA D E F' F.A0 F.O (F.W ax n (a + 1))) := by
  have N := (F.proto ax n).1
  by_contra hne
  have all : ∀ j, j < 2 ^ (n + 1) → (j = 0 ∨ (j < 2 ^ (n + 1) ∧
      (G.LtA F.A0 F.O (F.W ax n j) D E F' ∨ G.CongA F.A0 F.O (F.W ax n j) D E F'))) := by
    intro j
    induction j with
    | zero => intro _; exact Or.inl rfl
    | succ j ih =>
      intro hj
      have fj := ih (by omega)
      by_cases hl : G.LtA D E F' F.A0 F.O (F.W ax n (j + 1))
      · exact (hne ⟨j, fj, fun _ => hl⟩).elim
      · exact Or.inr ⟨hj, not_lta_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nF
          (N (j + 1) (by omega) hj) hl⟩
  have hp : 0 < 2 ^ (n + 1) := by positivity
  exact hne ⟨2 ^ (n + 1) - 1, all _ (by omega), fun h => absurd h (by omega)⟩

/-- At level n, a protractor angle k/2ⁿ that fits abc exceeds ameas abx + ameas xbc by at most
two steps.  Footprint: A1–A9. -/
theorem abound_add (h9 : G.A9) {A B C X : P} (nC : ¬ G.Col B A C) (nX : ¬ G.Col B A X)
    (nX' : ¬ G.Col B X C) (inX : G.InAngle X A B C) {n k : ℕ} (hk : k < 2 ^ (n + 1))
    (l : G.LtA F.A0 F.O (F.W ax n k) A B C ∨ G.CongA F.A0 F.O (F.W ax n k) A B C) :
    (k : ℝ) / 2 ^ n ≤ F.ameas ax A B X + F.ameas ax X B C + 2 / 2 ^ n := by
  have N := (F.proto ax n).1
  obtain ⟨a, fa, ha⟩ := F.afloor ax h9 n nX
  obtain ⟨b, fb, hb⟩ := F.afloor ax h9 n nX'
  have hk' : k ≤ a + b + 2 := by
    by_contra hlt
    have hk0 : 0 < k := by omega
    have s := sumA_of_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 inX
    have p := F.proto_sum ax h9 n (a + 1) (b + 1) (by omega) (by omega)
    have nS := N (a + 1 + (b + 1)) (by omega) (by omega)
    obtain ⟨G1, H1, I1, sG, leG, nG⟩ := sumA_le_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9
      (N (a + 1) (by omega) (by omega)) (N (b + 1) (by omega) (by omega)) nS nX p
      (Or.inl (ha (by omega)))
    obtain ⟨K, sK, leK, nK⟩ := sumA_le_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      nX (N (b + 1) (by omega) (by omega)) nG nX' sG (Or.inl (hb (by omega)))
    have c := sumA_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nX nX' s sK
    have le₁ := lec_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nK nG (Or.inr c) leK
    have le₂ := lec_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nG nS le₁ leG
    have le₃ := lec_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nC nS l le₂
    have lt := F.proto_lt ax h9 (show a + 1 + (b + 1) < k by omega) hk
    rcases le₃ with l' | c'
    · exact lta_asym ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nS (N k hk0 hk) lt l'
    · exact lta_not_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (N k hk0 hk) lt
        (conga_symm ax.h1 ax.h2 c')
  have ha' := F.le_ameas ax (show (a : ℝ) / 2 ^ n ∈ F.aSet ax A B X from ⟨n, a, rfl, fa⟩)
  have hb' := F.le_ameas ax (show (b : ℝ) / 2 ^ n ∈ F.aSet ax X B C from ⟨n, b, rfl, fb⟩)
  have hk'' : (k : ℝ) ≤ (a : ℝ) + b + 2 := by exact_mod_cast hk'
  have hd : (k : ℝ) / 2 ^ n ≤ ((a : ℝ) + b + 2) / 2 ^ n := by gcongr
  rw [add_div, add_div] at hd
  linarith

/-- **Subadditivity of angle measure**: ameas abc ≤ ameas abx + ameas xbc (each fitting k/2ⁿ,
read at ever finer levels, exceeds the sum by less than any ε).  Footprint: A1–A9. -/
theorem ameas_le_add (h9 : G.A9) {A B C X : P} (nC : ¬ G.Col B A C) (nX : ¬ G.Col B A X)
    (nX' : ¬ G.Col B X C) (inX : G.InAngle X A B C) :
    F.ameas ax A B C ≤ F.ameas ax A B X + F.ameas ax X B C := by
  have z₁ := F.ameas_nonneg ax A B X
  have z₂ := F.ameas_nonneg ax X B C
  refine csSup_le ⟨0, F.zero_mem_aSet ax A B C⟩ ?_
  rintro r ⟨n, k, rfl, h⟩
  rcases h with rfl | ⟨hk, l⟩
  · rw [Nat.cast_zero, zero_div]
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hkm : 2 ^ m * k < 2 ^ (n + m + 1) := by
    have := mul_lt_mul_of_pos_left hk (pow_pos (by norm_num : (0 : ℕ) < 2) m)
    rwa [← pow_add, show m + (n + 1) = n + m + 1 by omega] at this
  have l' : G.LtA F.A0 F.O (F.W ax (n + m) (2 ^ m * k)) A B C ∨
      G.CongA F.A0 F.O (F.W ax (n + m) (2 ^ m * k)) A B C := by rw [F.W_scale ax n m k]; exact l
  have key := F.abound_add ax h9 nC nX nX' inX hkm l'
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

/-- **Additivity of angle measure**: for x inside the proper angle abc (abx, xbc proper),
ameas abc = ameas abx + ameas xbc.  Footprint: A1–A9. -/
theorem ameas_add (h9 : G.A9) {A B C X : P} (nC : ¬ G.Col B A C) (nX : ¬ G.Col B A X)
    (nX' : ¬ G.Col B X C) (inX : G.InAngle X A B C) :
    F.ameas ax A B C = F.ameas ax A B X + F.ameas ax X B C :=
  _root_.le_antisymm (F.ameas_le_add ax h9 nC nX nX' inX) (F.ameas_add_le ax h9 nC nX nX' inX)

/-! ### Positivity and order -/

omit ax in
theorem two_lt_top (n : ℕ) : 2 < 2 ^ (n + 1 + 1) := by
  have : 4 ≤ 2 ^ (n + 1 + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

omit ax in
theorem one_lt_top (n : ℕ) : 1 < 2 ^ (n + 1) := by
  calc 1 < 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Archimedes for angles**: every proper angle holds some half-step a₀o(ray 1) of level n.
Otherwise abc is below every half-step, and so is its double, and its double, …: the angles
below every half-step, marked on the crossbar a₀e₀ (`place_crossbar`), would form a set closed
under doubling — impossible (`angle_dbl_bound`, from Dedekind's axiom).  Footprint: A1–A9 and
A11. -/
theorem apos_exists (h9 : G.A9) {A B C : P} (nC : ¬ G.Col B A C) :
    ∃ n, G.LtA F.A0 F.O (F.W ax n 1) A B C ∨ G.CongA F.A0 F.O (F.W ax n 1) A B C := by
  by_contra hc
  have N := fun m => (F.proto ax m).1
  have lt : ∀ n, G.LtA A B C F.A0 F.O (F.W ax n 1) := fun n => by
    rcases lta_trichotomy ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9
        (N n 1 (by norm_num) (one_lt_top n)) nC with l | c | l
    · exact (hc ⟨n, Or.inl l⟩).elim
    · exact (hc ⟨n, Or.inr c⟩).elim
    · exact l
  have nV : ¬ G.Col F.O F.A0 F.E0 := F.nE
  have lt₀ := lt 0
  rw [F.W_zero_one ax] at lt₀
  obtain ⟨Z0, bZ0, hZ0, cZ0⟩ := place_crossbar ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nV nC (Or.inl lt₀)
  have ncZ : ∀ Z, G.Bet F.A0 Z F.E0 → Z ≠ F.A0 → ¬ G.Col F.O F.A0 Z := fun Z b hZ k =>
    F.nE (col_rot (col_rot (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hZ)
      (Or.inl b) (col_rot k))))
  refine angle_dbl_bound ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 nV
    {Z | G.Bet F.A0 Z F.E0 ∧ (Z ≠ F.A0 → ∀ n, G.LtA F.A0 F.O Z F.A0 F.O (F.W ax n 1))}
    (fun Z hZ => hZ.1)
    ⟨bZ0, fun _ n => lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      (conga_symm ax.h1 ax.h2 cZ0) (lt n)⟩ hZ0 ?_
  intro Z hZ hZU
  have ltZ := hZ.2 hZU
  have nZ := ncZ Z hZ.1 hZU
  have dbl : ∀ n, ∃ G1 H1 I1, G.SumA F.A0 F.O Z F.A0 F.O Z G1 H1 I1 ∧
      (G.LtA G1 H1 I1 F.A0 F.O (F.W ax (n + 1) (1 + 1)) ∨ G.CongA G1 H1 I1 F.A0 F.O (F.W ax (n + 1) (1 + 1))) ∧
      ¬ G.Col H1 G1 I1 := fun n => by
    have n1 := N (n + 1) 1 (by norm_num) (one_lt_top (n + 1))
    have n2 := N (n + 1) (1 + 1) (by norm_num) (two_lt_top n)
    have s := F.proto_sum ax h9 (n + 1) 1 1 (by norm_num) (two_lt_top n)
    obtain ⟨K, sK, leK, nK⟩ := sumA_le_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      n1 n1 n2 nZ s (Or.inl (ltZ (n + 1)))
    obtain ⟨G1, H1, I1, sG, leG, nG⟩ := sumA_le_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9
      n1 nZ nK nZ sK (Or.inl (ltZ (n + 1)))
    exact ⟨G1, H1, I1, sG, lec_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nK n2 leG leK, nG⟩
  obtain ⟨G1, H1, I1, sG, -, nG⟩ := dbl 0
  have Dlt : ∀ n, G.LtA G1 H1 I1 F.A0 F.O (F.W ax n 1) := fun n => by
    obtain ⟨G2, H2, I2, sG2, le2, nG2⟩ := dbl (n + 1)
    have c := sumA_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nZ nZ sG sG2
    have n2 := N (n + 1 + 1) (1 + 1) (by norm_num) (two_lt_top (n + 1))
    have le := lec_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nG2 n2 (Or.inr c) le2
    rw [show (1 : ℕ) + 1 = 2 * 1 by norm_num, F.W_even ax (n + 1) 1] at le
    have lt' := F.proto_lt ax h9 (n := n + 1) (j := 1) (k := 2 * 1) (by norm_num) (two_lt_top n)
    rw [F.W_even ax n 1] at lt'
    rcases le with l | c'
    · exact lta_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
        (N (n + 1) 1 (by norm_num) (one_lt_top (n + 1))) (N n 1 (by norm_num) (one_lt_top n)) l lt'
    · exact lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c' lt'
  have D0 := Dlt 0
  rw [F.W_zero_one ax] at D0
  obtain ⟨W, bW, hW, cW⟩ := place_crossbar ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nV nG (Or.inl D0)
  refine ⟨W, W, ⟨bW, fun _ n => lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_symm ax.h1 ax.h2 cW) (Dlt n)⟩, bet_trivial ax.h3 ax.h4 F.A0 W, hW, ?_⟩
  obtain ⟨J, iJ, c₁, c₂⟩ := sG
  exact ⟨J, iJ, c₁, conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c₂ cW⟩

/-- **A proper angle has positive measure.**  Footprint: A1–A9 and A11. -/
theorem ameas_pos (h9 : G.A9) {A B C : P} (nC : ¬ G.Col B A C) : 0 < F.ameas ax A B C := by
  obtain ⟨n, l⟩ := F.apos_exists ax h9 nC
  have m : (1 : ℝ) / 2 ^ n ∈ F.aSet ax A B C := ⟨n, 1, by norm_num, Or.inr ⟨one_lt_top n, l⟩⟩
  exact lt_of_lt_of_le (by positivity) (F.le_ameas ax m)

/-- A smaller or equal angle has smaller or equal measure. -/
theorem ameas_mono {A B C D E F' : P} (nF : ¬ G.Col E D F') (nC : ¬ G.Col B A C)
    (l : G.LtA D E F' A B C ∨ G.CongA D E F' A B C) : F.ameas ax D E F' ≤ F.ameas ax A B C :=
  csSup_le_csSup (F.bddAbove_aSet ax A B C) ⟨0, F.zero_mem_aSet ax D E F'⟩ (F.aSet_sub_le ax nF nC l)

/-- **A smaller angle has smaller measure**: def < abc gives ameas def < ameas abc (the rest
pbc of abc has positive measure).  Footprint: A1–A9 and A11. -/
theorem ameas_lt (h9 : G.A9) {A B C D E F' : P} (nF : ¬ G.Col E D F') (nC : ¬ G.Col B A C)
    (l : G.LtA D E F' A B C) : F.ameas ax D E F' < F.ameas ax A B C := by
  obtain ⟨Q, inQ, noQ, cQ⟩ := l
  have nQ : ¬ G.Col B A Q :=
    ncol_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 cQ) nF
  have nQ' : ¬ G.Col B Q C := fun k =>
    inangle_ncol ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nC inQ noQ
      (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
  rw [F.ameas_add ax h9 nC nQ nQ' inQ, F.ameas_conga ax nF cQ]
  linarith [F.ameas_pos ax h9 nQ']

/-- **Comparing angles is comparing measures** (proper angles).  Footprint: A1–A9 and A11. -/
theorem lec_iff_ameas_le (h9 : G.A9) {A B C D E F' : P} (nF : ¬ G.Col E D F') (nC : ¬ G.Col B A C) :
    (G.LtA D E F' A B C ∨ G.CongA D E F' A B C) ↔ F.ameas ax D E F' ≤ F.ameas ax A B C := by
  constructor
  · exact F.ameas_mono ax nF nC
  · intro h
    rcases lta_trichotomy ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nF nC with l | c | l
    · exact Or.inl l
    · exact Or.inr c
    · exact absurd h (not_le.mpr (F.ameas_lt ax h9 nC nF l))

/-- **Equal angles exactly when equal measure** (proper angles).  Footprint: A1–A9 and A11. -/
theorem conga_iff_ameas_eq (h9 : G.A9) {A B C D E F' : P} (nF : ¬ G.Col E D F') (nC : ¬ G.Col B A C) :
    G.CongA D E F' A B C ↔ F.ameas ax D E F' = F.ameas ax A B C := by
  constructor
  · exact F.ameas_conga ax nF
  · intro h
    rcases lta_trichotomy ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nF nC with l | c | l
    · exact absurd h (ne_of_lt (F.ameas_lt ax h9 nF nC l))
    · exact c
    · exact absurd h (ne_of_gt (F.ameas_lt ax h9 nC nF l))

/-! ### Every measure in between is taken -/

/-- **Intermediate values** (Dedekind): for a proper angle ubv and 0 < y < ameas ubv, some z on
the crossbar uv has ameas ubz = y.  Dedekind's axiom cuts the crossbar between the points below
y and those above; a small half-step laid off from the cut point b₀ (`place_crossbar`), towards
v or towards u, contradicts the cut unless ameas ub₀ = y.  Footprint: A1–A9 and A11. -/
theorem ameas_ivt (h9 : G.A9) {U B V : P} (nV : ¬ G.Col B U V) {y : ℝ} (hy0 : 0 < y)
    (hy : y < F.ameas ax U B V) : ∃ Z, G.Bet U Z V ∧ Z ≠ U ∧ F.ameas ax U B Z = y := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm ax.h3 ax.h4 ax.h6 ax.h7 h
  have hUV : U ≠ V := fun e => nV (by rw [e]; exact Or.inl (bet_trivial ax.h3 ax.h4 B V))
  have hUB : U ≠ B := Ne.symm (ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nV)
  have pr : ∀ Z, G.Bet U Z V → Z ≠ U → ¬ G.Col B U Z := fun Z b h => ncol_seg ax nV b h
  have bV : G.Bet U V V := bet_trivial ax.h3 ax.h4 U V
  have small : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, (1 : ℝ) / 2 ^ n < ε := fun ε hε => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    rw [one_div_pow] at hn
    exact ⟨n, hn⟩
  have mα : ∀ n : ℕ, F.ameas ax F.A0 F.O (F.W ax n 1) = 1 / 2 ^ n := fun n => by
    rw [F.ameas_proto ax h9 (n := n) (k := 1) (by norm_num) (one_lt_top n)]
    norm_num
  have place : ∀ X Y : P, ∀ n : ℕ, ¬ G.Col B X Y → (1 : ℝ) / 2 ^ n < F.ameas ax X B Y →
      ∃ Z, G.Bet X Z Y ∧ Z ≠ X ∧ F.ameas ax X B Z = 1 / 2 ^ n := by
    intro X Y n nXY h
    have Nn := (F.proto ax n).1 1 (by norm_num) (one_lt_top n)
    have l := (F.lec_iff_ameas_le ax h9 Nn nXY).2 (by rw [mα]; exact h.le)
    obtain ⟨Z, bZ, hZ, cZ⟩ := place_crossbar ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nXY Nn l
    refine ⟨Z, bZ, hZ, ?_⟩
    rw [← F.ameas_conga ax Nn cZ, mα]
  have inS : ∀ {X Z : P}, G.Bet U X Z → X ≠ B → Z ≠ B → G.InAngle X U B Z := fun b hX hZ =>
    ⟨hUB, hZ, hX, _, b, Or.inr (out_refl ax.h3 ax.h4 hX)⟩
  obtain ⟨B0, hB0⟩ := ax.h11 {Z | G.Bet U Z V ∧ (Z = U ∨ F.ameas ax U B Z < y)}
    {Z | G.Bet U Z V ∧ Z ≠ U ∧ y < F.ameas ax U B Z} ⟨U, fun z₁ h₁ z₂ h₂ => by
      rcases h₁.2 with e | l₁
      · rw [e]; exact bet_trivial_left ax.h3 ax.h4 ax.h6 ax.h7 U z₂
      · rcases l5_3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h₁.1 h₂.1 with b | b
        · exact b
        · exfalso
          by_cases e : z₂ = z₁
          · rw [e] at h₂; linarith [h₂.2.2]
          have hz₁ : z₁ ≠ U := fun e' => h₂.2.1 (by rw [e'] at b; exact (ax.h6 _ _ b).symm)
          have n₁ := pr z₁ h₁.1 hz₁
          have n₂ := pr z₂ h₂.1 h₂.2.1
          have n₁₂ := ncol_seg2 ax nV h₂.1 h₁.1 e
          have a := F.ameas_add ax h9 n₁ n₂ n₁₂ (inS b (ne_of_ncol3 ax n₂) (ne_of_ncol3 ax n₁))
          linarith [F.ameas_nonneg ax z₂ B z₁, h₂.2.2]⟩
  have hS₂V : G.Bet U V V ∧ V ≠ U ∧ y < F.ameas ax U B V := ⟨bV, Ne.symm hUV, hy⟩
  have bB0 : G.Bet U B0 V :=
    hB0 U ⟨bet_trivial_left ax.h3 ax.h4 ax.h6 ax.h7 U V, Or.inl rfl⟩ V hS₂V
  have hB0U : B0 ≠ U := by
    intro e
    obtain ⟨n, hn⟩ := small (min y (F.ameas ax U B V)) (lt_min hy0 (lt_trans hy0 hy))
    obtain ⟨Z, bZ, hZ, mZ⟩ := place U V n nV (lt_of_lt_of_le hn (min_le_right _ _))
    have b := hB0 Z ⟨bZ, Or.inr (by rw [mZ]; exact lt_of_lt_of_le hn (min_le_left _ _))⟩ V hS₂V
    rw [e] at b
    exact hZ (bet_antisymm ax.h6 ax.h7 b bZ)
  have nB0 := pr B0 bB0 hB0U
  refine ⟨B0, bB0, hB0U, ?_⟩
  rcases lt_trichotomy (F.ameas ax U B B0) y with hlt | heq | hgt
  · -- b₀ is too near u: a small step towards v stays below y, yet lies past the cut
    exfalso
    have hB0V : B0 ≠ V := fun e => by rw [e] at hlt; linarith
    have nB0V := ncol_seg2 ax nV bB0 bV hB0V
    have aV := F.ameas_add ax h9 nV nB0 nB0V (inS bB0 (ne_of_ncol3 ax nB0) (ne_of_ncol3 ax nV))
    obtain ⟨n, hn⟩ := small (min (y - F.ameas ax U B B0) (F.ameas ax B0 B V)) (lt_min (by linarith) (by linarith))
    obtain ⟨Z, bZ, hZ, mZ⟩ := place B0 V n nB0V (lt_of_lt_of_le hn (min_le_right _ _))
    have bUZ : G.Bet U Z V := bet_exch2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 bB0 bZ
    have bUB0Z : G.Bet U B0 Z := bet_inner_trans ax.h3 ax.h4 ax.h6 ax.h7 bB0 bZ
    have hZU : Z ≠ U := fun e => hB0U (by rw [e] at bUB0Z; exact (ax.h6 _ _ bUB0Z).symm)
    have nZ := pr Z bUZ hZU
    have nB0Z := ncol_seg2 ax nV bB0 bUZ (Ne.symm hZ)
    have aZ := F.ameas_add ax h9 nZ nB0 nB0Z (inS bUB0Z (ne_of_ncol3 ax nB0) (ne_of_ncol3 ax nZ))
    have hZ₁ : F.ameas ax U B Z < y := by
      rw [aZ, mZ]
      linarith [min_le_left (y - F.ameas ax U B B0) (F.ameas ax B0 B V)]
    have b := hB0 Z ⟨bUZ, Or.inr hZ₁⟩ V hS₂V
    exact hZ (bet_antisymm ax.h6 ax.h7 b bZ)
  · exact heq
  · -- b₀ is too far from u: a small step back towards u stays above y, yet lies before the cut
    exfalso
    have nB0U : ¬ G.Col B B0 U := fun k => nB0 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
    have eq := F.ameas_conga ax nB0
      (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUB (ne_of_ncol3 ax nB0))
    obtain ⟨n, hn⟩ := small (min (F.ameas ax U B B0 - y) (F.ameas ax U B B0)) (lt_min (by linarith) (by linarith))
    obtain ⟨Z, bZ, hZ, mZ⟩ := place B0 U n nB0U (by rw [← eq]; exact lt_of_lt_of_le hn (min_le_right _ _))
    have bUZB0 : G.Bet U Z B0 := bs bZ
    have bUZ : G.Bet U Z V := bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 bUZB0 bB0
    have hZU : Z ≠ U := by
      intro e
      rw [e] at mZ
      linarith [min_le_left (F.ameas ax U B B0 - y) (F.ameas ax U B B0)]
    have nZ := pr Z bUZ hZU
    have nZB0 := ncol_seg2 ax nV bUZ bB0 hZ
    have aB0 := F.ameas_add ax h9 nB0 nZ nZB0 (inS bUZB0 (ne_of_ncol3 ax nZ) (ne_of_ncol3 ax nB0))
    have eZ := F.ameas_conga ax nZB0
      (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ne_of_ncol3 ax nZ) (ne_of_ncol3 ax nB0))
    have hZ₂ : y < F.ameas ax U B Z := by
      linarith [min_le_left (F.ameas ax U B B0 - y) (F.ameas ax U B B0)]
    have b := hB0 U ⟨bet_trivial_left ax.h3 ax.h4 ax.h6 ax.h7 U V, Or.inl rfl⟩ Z ⟨bUZ, hZU, hZ₂⟩
    exact hZ (bet_antisymm ax.h6 ax.h7 (bs b) bZ)

/-- e₀oa₀' measures 1 as well. -/
theorem ameas_E0_Ap : F.ameas ax F.E0 F.O F.Ap = F.ameas ax F.A0 F.O F.E0 :=
  F.ameas_conga ax (F.ncol_E0_Ap ax)
    (l11_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (F.hE0 ax) F.hAp (F.hA0 ax) (F.hE0 ax)
      (F.per_E0_Ap ax) F.per)

/-- **Every measure between 0 and 2 is taken**: for 0 < x < 2 there is a proper angle a₀oz with
ameas a₀oz = x — on the crossbar a₀e₀ for x < 1, at e₀ for x = 1, and for x > 1 the right angle
a₀oe₀ plus a part of the right angle e₀oa₀' of measure x − 1 (`ameas_ivt`, `ameas_add`).
Footprint: A1–A9 and A11. -/
theorem ameas_surj (h9 : G.A9) {x : ℝ} (hx0 : 0 < x) (hx : x < 2) :
    ∃ Z, ¬ G.Col F.O F.A0 Z ∧ F.ameas ax F.A0 F.O Z = x := by
  have hR := F.ameas_right ax h9
  rcases lt_trichotomy x 1 with h | h | h
  · obtain ⟨Z, bZ, hZ, mZ⟩ := F.ameas_ivt ax h9 F.nE hx0 (by rw [hR]; exact h)
    exact ⟨Z, ncol_seg ax F.nE bZ hZ, mZ⟩
  · exact ⟨F.E0, F.nE, by rw [hR, h]⟩
  · have nV := F.ncol_E0_Ap ax
    have m1 : F.ameas ax F.E0 F.O F.Ap = 1 := by rw [F.ameas_E0_Ap ax, hR]
    obtain ⟨Z, bZ, hZ, mZ⟩ := F.ameas_ivt ax h9 nV (y := x - 1) (by linarith) (by rw [m1]; linarith)
    have hZAp : Z ≠ F.Ap := by
      intro e
      rw [e, m1] at mZ
      linarith
    have nV' : ¬ G.Col F.O F.Ap F.E0 := fun k => nV (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
    have nApZ := ncol_seg ax nV' (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bZ) hZAp
    have nZ : ¬ G.Col F.O F.A0 Z := fun k =>
      nApZ (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot
        (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm (F.hA0 ax)) k
          (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 F.bA)))))))
    have inE : G.InAngle F.E0 F.A0 F.O Z :=
      inangle_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nApZ
        ⟨F.hAp, F.hE0 ax, ne_of_ncol3 ax nApZ, Z, bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bZ,
          Or.inr (out_refl ax.h3 ax.h4 (ne_of_ncol3 ax nApZ))⟩
        (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 F.bA) (F.hA0 ax)
    refine ⟨Z, nZ, ?_⟩
    rw [F.ameas_add ax h9 nZ F.nE (ncol_seg ax nV bZ hZ) inE, hR, mZ]
    ring

end AFrame

/-! ## Arcs of L

Bolyai's §23–§24 compare arcs of L-lines.  On one L-line two arcs are equal exactly when their
chords are, so arcs are measured by chords: a unit arc is halved again and again (the arc
midpoint lies on the axis through the chord's midpoint, §8) and laid off along L by reflecting in
the axes — the reflection of space in an axis of F (a half-turn about it, Bolyai's turning of F,
§17) keeps F and every plane through that axis, so it keeps L.  First that reflection. -/

section Arcs

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax

/-- A point of a line is its own mirror image. -/
theorem reflectL_on_line {U V X Y : P} (r : G.ReflectL U V X Y) (c : G.Col U V X) : Y = X := by
  obtain ⟨-, -, -, e⟩ := r
  exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 (e X c))).symm

include hup hn in
/-- **Reflecting in an axis keeps F**: if xn is an axis of F (x = a with n = m, or xn ≏ am),
the mirror image q of a point p of F in the line xn is in F.  The midpoint k of pq is the foot of
p on xn, and q lies on the perpendicular from k opposite to p at the same distance: Bolyai's
turning of F about its axis (`bolyai_17_turn`, and `corr_copy3` for the axis am itself).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem reflect_axis_F {A M X Nx Pp Q : P} (hax : (X = A ∧ Nx = M) ∨ G.Corr X Nx A M)
    (r : G.ReflectL X Nx Pp Q) (hP : G.FSurf A M Pp) : G.FSurf A M Q := by
  by_cases cP : G.Col X Nx Pp
  · rw [reflectL_on_line ax r cP]; exact hP
  obtain ⟨K, cK, mK, eK⟩ := r
  have hPK : Pp ≠ K := fun e => cP (by rw [e]; exact cK)
  have hQK : Q ≠ K := fun e => hPK (by rw [e] at mK; exact ax.h3 _ _ _ mK.2)
  have fX : ∀ U, G.Col X Nx U → G.Per U K Pp := fun U cU => ⟨Q, mK, eK U cU⟩
  have fZ : ∀ U, G.Col X Nx U → G.Per U K Q := fun U cU =>
    ⟨Pp, midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 mK, cong_symm ax.h1 ax.h2 (eK U cU)⟩
  have hKQ : G.Cong K Q K Pp := cong_symm ax.h1 ax.h2 (cong_left_comm ax.h1 ax.h2 mK.2)
  have cX : G.Col X Nx X := Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 Nx X))
  rcases hax with ⟨rfl, rfl⟩ | hC
  · rcases hP with e | ⟨N, c⟩
    · exact absurd (by rw [e]; exact cX) cP
    obtain ⟨Y', N', oY, eY, cY⟩ := corr_copy3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn
      c cK fX fZ hQK
    have e := out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oY
      (cong_trans ax.h1 ax.h2 eY (cong_symm ax.h1 ax.h2 hKQ))
    rw [← e]
    exact Or.inr ⟨N', cY⟩
  · have hPX : Pp ≠ X := fun e => cP (by rw [e]; exact cX)
    obtain ⟨X', oX, eX, fX'⟩ := bolyai_17_turn ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11
      hup hn hC hP hPX cK fX fZ hQK
    have e := out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oX
      (cong_trans ax.h1 ax.h2 eX (cong_symm ax.h1 ax.h2 hKQ))
    rw [← e]
    exact fX'

/-- **Reflecting in a line of a plane keeps the plane.**  Footprint: A1–A7. -/
theorem reflect_plane {P0 Q0 X Nx Pp Q : P} (hXN : X ≠ Nx) (hX : G.Cong X P0 X Q0)
    (hN : G.Cong Nx P0 Nx Q0) (hP : G.Cong Pp P0 Pp Q0) (r : G.ReflectL X Nx Pp Q) :
    G.Cong Q P0 Q Q0 := by
  obtain ⟨K, cK, mK, -⟩ := r
  have hK := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cK hXN hX hN
  by_cases hPK : Pp = K
  · rw [hPK] at mK
    rw [← ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mK.2)]
    exact hK
  · exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl mK.1) hPK hP hK

include hup hn in
/-- **Reflecting in an axis keeps L**: in a plane through the axis xn of F, the mirror image of a
point of L is in L, at the same distance from x.  Footprint: A1–A8, A11, `Upper3` and
`Normal3`. -/
theorem reflect_axis_L {P0 Q0 A M X Nx Pp Q : P} (hax : (X = A ∧ Nx = M) ∨ G.Corr X Nx A M)
    (hXN : X ≠ Nx) (hX : G.Cong X P0 X Q0) (hN : G.Cong Nx P0 Nx Q0)
    (r : G.ReflectL X Nx Pp Q) (hP : G.LCurve A M P0 Q0 Pp) :
    G.LCurve A M P0 Q0 Q ∧ G.Cong X Pp X Q := by
  refine ⟨⟨reflect_axis_F ax hup hn hax r hP.1, reflect_plane ax hXN hX hN hP.2 r⟩, ?_⟩
  obtain ⟨-, -, -, e⟩ := r
  exact e X (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 Nx X)))

/-- Every point of L has an axis in the plane of L: am itself at a, otherwise its parallel xn ≏ am
(which lies in the plane: `par_in_plane`).  Stated for all x, to be chosen uniformly. -/
theorem axis_exists {A M P0 Q0 : P} (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0) (hAM : A ≠ M)
    (X : P) : ∃ N, G.LCurve A M P0 Q0 X →
      ((X = A ∧ N = M) ∨ G.Corr X N A M) ∧ X ≠ N ∧ G.Cong N P0 N Q0 := by
  by_cases hX : X = A
  · exact ⟨M, fun _ => ⟨Or.inl ⟨hX, rfl⟩, by rw [hX]; exact hAM, hM⟩⟩
  by_cases hL : G.LCurve A M P0 Q0 X
  · obtain ⟨hF, hXp⟩ := hL
    rcases hF with e | ⟨N, c⟩
    · exact absurd e hX
    · exact ⟨N, fun _ => ⟨Or.inr c, Ne.symm c.1.2.1,
        par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA hM hXp c.1⟩⟩
  · exact ⟨X, fun h => absurd h hL⟩

include hup hn in
/-- **The midpoint of an arc**: for b ≠ a on L, the axis through the midpoint of the chord ab
(§8, `corr_bisector`) carries a point h of F (§11), in the plane of L, with ha ≡ hb.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem arcmid_exists {A M P0 Q0 : P} (hPQ : P0 ≠ Q0) (hA : G.Cong A P0 A Q0)
    (hM : G.Cong M P0 M Q0) (B : P) : ∃ H, (G.LCurve A M P0 Q0 B ∧ B ≠ A) →
      G.LCurve A M P0 Q0 H ∧ G.Cong H A H B := by
  by_cases hB : G.LCurve A M P0 Q0 B ∧ B ≠ A
  · obtain ⟨⟨hF, hBp⟩, hBA⟩ := hB
    rcases hF with e | ⟨N, c⟩
    · exact absurd e hBA
    obtain ⟨D, X, hD, hX, eD, eX, par, -⟩ := corr_bisector ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      ax.h11 hup hPQ hA hM hBp c
    obtain ⟨⟨H, cH, fH⟩, -⟩ := bolyai_11 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn par
    have hDX : D ≠ X := Ne.symm par.2.1
    exact ⟨H, fun _ => ⟨⟨fH, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cH hDX hD hX⟩,
      plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cH hDX eD eX⟩⟩
  · exact ⟨B, fun h => absurd h hB⟩

include hup hn in
/-- **A point of L is fixed by its distance and its side**: two points x, y of L (seen from its
point b with axis bn, in the plane of L), on the same side of bn and equally far from b, are the
same.  The chord fixes the angle with the axis (`corr_angle_eq`, in the plane), so bx and by are
one ray (`conga_os_out3`).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem L_unique {P0 Q0 B N X Y : P} (hPQ : P0 ≠ Q0) (hB0 : G.Cong B P0 B Q0)
    (hN0 : G.Cong N P0 N Q0) (hX : G.LCurve B N P0 Q0 X) (hY : G.LCurve B N P0 Q0 Y)
    (hXB : X ≠ B) (hYB : Y ≠ B) (os : G.OS B N X Y) (e : G.Cong B X B Y) : X = Y := by
  obtain ⟨fX, hX0⟩ := hX
  obtain ⟨fY, hY0⟩ := hY
  rcases fX with eX | ⟨Nx, cX⟩
  · exact absurd eX hXB
  rcases fY with eY | ⟨Ny, cY⟩
  · exact absurd eY hYB
  have hNx := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hB0 hN0 hX0 cX.1
  have hNy := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hB0 hN0 hY0 cY.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    plane_axioms ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hB0 hN0 hX0 cX.1.1
  have cang : G.CongA X B N Y B N :=
    (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).1
      (corr_angle_eq a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨B, hB0⟩) (M := ⟨N, hN0⟩) (B := ⟨X, hX0⟩)
        (N := ⟨Nx, hNx⟩) (A' := ⟨B, hB0⟩) (M' := ⟨N, hN0⟩) (B' := ⟨Y, hY0⟩) (N' := ⟨Ny, hNy⟩)
        ⟨par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cX.1,
          (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 cX.2⟩
        ⟨par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cY.1,
          (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 cY.2⟩ e)
  have o := conga_os_out3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn
    (conga_comm ax.h1 ax.h2 cang) os
  exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o e

end Arcs

/-- An **L-frame**: an L-line (of the axis am, in the plane of p₀, q₀ through am) with a unit arc
from a to e. -/
structure LFrame (G : Tarski P) where
  A : P
  M : P
  P0 : P
  Q0 : P
  E : P
  hPQ : P0 ≠ Q0
  hAM : A ≠ M
  hA : G.Cong A P0 A Q0
  hM : G.Cong M P0 M Q0
  hE : G.LCurve A M P0 Q0 E
  hEA : E ≠ A

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax

/-- A chosen axis of a point of L. -/
noncomputable def axis (X : P) : P := Classical.choose (axis_exists ax L.hA L.hM L.hAM X)

theorem axis_spec {X : P} (h : G.LCurve L.A L.M L.P0 L.Q0 X) :
    ((X = L.A ∧ L.axis ax X = L.M) ∨ G.Corr X (L.axis ax X) L.A L.M) ∧ X ≠ L.axis ax X ∧
      G.Cong (L.axis ax X) L.P0 (L.axis ax X) L.Q0 :=
  Classical.choose_spec (axis_exists ax L.hA L.hM L.hAM X) h

/-- A chosen mirror image in a line. -/
noncomputable def refl (U V C : P) : P :=
  Classical.choose (reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 U V C)

theorem refl_spec (U V C : P) : G.ReflectL U V C (refl ax U V C) :=
  Classical.choose_spec (reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 U V C)

/-- A chosen arc midpoint of a and b. -/
noncomputable def amid (B : P) : P := Classical.choose (arcmid_exists ax hup hn L.hPQ L.hA L.hM B)

/-- `hpt n`: the unit arc ae halved n times (its end point). -/
noncomputable def hpt : ℕ → P
  | 0 => L.E
  | n + 1 => L.amid ax hup hn (hpt n)

/-- **The graduation of L** at level n: g n 0 = a, g n 1 = hpt n, and each next point is the
mirror image of the one before the last in the axis of the last. -/
noncomputable def g (n : ℕ) : ℕ → P
  | 0 => L.A
  | 1 => L.hpt ax hup hn n
  | k + 2 => refl ax (g n (k + 1)) (L.axis ax (g n (k + 1))) (g n k)

omit ax in
theorem A_L : G.LCurve L.A L.M L.P0 L.Q0 L.A := ⟨Or.inl rfl, L.hA⟩

/-- The halvings are points of L other than a. -/
theorem hpt_spec (n : ℕ) : G.LCurve L.A L.M L.P0 L.Q0 (L.hpt ax hup hn n) ∧ L.hpt ax hup hn n ≠ L.A := by
  induction n with
  | zero => exact ⟨L.hE, L.hEA⟩
  | succ n ih =>
    have s := Classical.choose_spec (arcmid_exists ax hup hn L.hPQ L.hA L.hM (L.hpt ax hup hn n)) ih
    refine ⟨s.1, fun e => ih.2 ?_⟩
    have s2 := s.2
    change G.Cong (L.hpt ax hup hn (n + 1)) L.A (L.hpt ax hup hn (n + 1)) (L.hpt ax hup hn n) at s2
    rw [e] at s2
    exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 s2)).symm

/-- The next halving is equally far from a and from the previous one (the arc midpoint). -/
theorem hpt_mid (n : ℕ) :
    G.Cong (L.hpt ax hup hn (n + 1)) L.A (L.hpt ax hup hn (n + 1)) (L.hpt ax hup hn n) :=
  (Classical.choose_spec (arcmid_exists ax hup hn L.hPQ L.hA L.hM (L.hpt ax hup hn n))
    (L.hpt_spec ax hup hn n)).2

include hup hn in
/-- **The graduation stays on L.** -/
theorem g_L (n : ℕ) : ∀ k, G.LCurve L.A L.M L.P0 L.Q0 (L.g ax hup hn n k) ∧
    G.LCurve L.A L.M L.P0 L.Q0 (L.g ax hup hn n (k + 1)) := by
  intro k
  induction k with
  | zero => exact ⟨L.A_L, (L.hpt_spec ax hup hn n).1⟩
  | succ k ih =>
    have sp := L.axis_spec ax ih.2
    exact ⟨ih.2, (reflect_axis_L ax hup hn sp.1 sp.2.1 ih.2.2 sp.2.2
      (refl_spec ax _ _ _) ih.1).1⟩

include hup hn in
/-- **The steps of the graduation are equal chords**: g n k to g n (k + 1) is as long as a to
hpt n. -/
theorem g_step (n : ℕ) : ∀ k, G.Cong (L.g ax hup hn n k) (L.g ax hup hn n (k + 1)) L.A (L.hpt ax hup hn n) := by
  intro k
  induction k with
  | zero => exact cong_refl ax.h1 ax.h2 _ _
  | succ k ih =>
    have gl := L.g_L ax hup hn n k
    have sp := L.axis_spec ax gl.2
    have r := (reflect_axis_L ax hup hn sp.1 sp.2.1 gl.2.2 sp.2.2 (refl_spec ax _ _ _) gl.1).2
    exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 r)
      (cong_trans ax.h1 ax.h2 (ax.h1 _ _) ih)

/-! ### §23 for the graduation: carrying L to a concentric L′ -/

include hup hn in
/-- Neighbouring points of the graduation differ. -/
theorem step_ne (n k : ℕ) : L.g ax hup hn n k ≠ L.g ax hup hn n (k + 1) := fun e =>
  (L.hpt_spec ax hup hn n).2 (by
    have s := L.g_step ax hup hn n k
    rw [e] at s
    exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 s)).symm)

include hup hn in
/-- A point of L is off the axis line of any other point of L (§11: each parallel carries one
point of F). -/
theorem not_on_axis {X Y : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hY : G.LCurve L.A L.M L.P0 L.Q0 Y)
    (hXY : X ≠ Y) : ¬ G.Col Y (L.axis ax Y) X := by
  intro k
  rcases (L.axis_spec ax hY).1 with ⟨eY, eN⟩ | c
  · rw [eN, eY] at k
    rcases hX.1 with eX | ⟨Nx, cX⟩
    · exact hXY (eX.trans eY.symm)
    · exact cX.1.1 k
  · obtain ⟨-, uniq⟩ := bolyai_11 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c.1
    exact hXY (uniq X Y k (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) hX.1 hY.1)

include hup hn in
/-- **The axes of two points of L correspond** (§10, `bolyai_10`; at a, its axis am). -/
theorem axis_corr {X Y : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hY : G.LCurve L.A L.M L.P0 L.Q0 Y)
    (hXY : X ≠ Y) : G.Corr Y (L.axis ax Y) X (L.axis ax X) := by
  rcases (L.axis_spec ax hX).1 with ⟨eX, eNX⟩ | cX
  · rw [eNX, eX]
    rcases (L.axis_spec ax hY).1 with ⟨eY, -⟩ | cY
    · exact absurd (eX.trans eY.symm) hXY
    · exact cY
  · rcases (L.axis_spec ax hY).1 with ⟨eY, eNY⟩ | cY
    · rw [eNY, eY]
      exact corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cX
    · exact bolyai_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cY cX (L.not_on_axis ax hup hn hX hY hXY)

include hup hn in
/-- The points two steps apart lie on opposite sides of the axis between them (the second is the
mirror image of the first). -/
theorem ts_step (n k : ℕ) :
    G.TS (L.g ax hup hn n (k + 1)) (L.axis ax (L.g ax hup hn n (k + 1)))
      (L.g ax hup hn n k) (L.g ax hup hn n (k + 2)) := by
  have gl := L.g_L ax hup hn n k
  have gl2 := L.g_L ax hup hn n (k + 1)
  obtain ⟨K, cK, mK, -⟩ := refl_spec ax (L.g ax hup hn n (k + 1)) (L.axis ax (L.g ax hup hn n (k + 1)))
    (L.g ax hup hn n k)
  exact ⟨L.not_on_axis ax hup hn gl.1 gl.2 (L.step_ne ax hup hn n k),
    L.not_on_axis ax hup hn gl2.2 gl.2 (Ne.symm (L.step_ne ax hup hn n (k + 1))), K, cK, mK.1⟩

/-- Carrying along the axis: the point on the axis of x at distance ac from x. -/
theorem carry_exists (C X : P) : ∃ D, (G.LCurve L.A L.M L.P0 L.Q0 X ∧ L.A ≠ C) →
    G.Out X D (L.axis ax X) ∧ G.Cong X D L.A C := by
  by_cases h : G.LCurve L.A L.M L.P0 L.Q0 X ∧ L.A ≠ C
  · obtain ⟨D, o, e⟩ := out_construct ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm (L.axis_spec ax h.1).2.1) h.2
    exact ⟨D, fun _ => ⟨o, e⟩⟩
  · exact ⟨X, fun h' => absurd h' h⟩

/-- **Bolyai's carrying** (§22): x of L goes to the point of its axis at distance ac. -/
noncomputable def carry (C X : P) : P := Classical.choose (L.carry_exists ax C X)

theorem carry_spec {C X : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hC : L.A ≠ C) :
    G.Out X (L.carry ax C X) (L.axis ax X) ∧ G.Cong X (L.carry ax C X) L.A C :=
  Classical.choose_spec (L.carry_exists ax C X) ⟨hX, hC⟩

include hup hn in
/-- **The carried points lie on L′** (§22): for c between a and m, the carried point of any x of
L is on L of cm.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem carry_L {C X : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (hX : G.LCurve L.A L.M L.P0 L.Q0 X) : G.LCurve C L.M L.P0 L.Q0 (L.carry ax C X) := by
  have s := L.carry_spec ax hX (Ne.symm hCA)
  refine (bolyai_22 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn L.hPQ L.hA L.hM bC hCA hCM _).2 ?_
  rcases (L.axis_spec ax hX).1 with ⟨eX, eN⟩ | c
  · subst eX
    left
    rw [eN] at s
    have oC : G.Out L.A C L.M := ⟨hCA, Ne.symm L.hAM, Or.inl bC⟩
    exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
      (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 s.1 (out_symm oC)) s.2
  · exact Or.inr ⟨X, L.axis ax X, hX, c, s.1, s.2⟩

include hup hn in
/-- **§23, equal steps, for the graduation**: carrying three consecutive points of the
graduation gives two equal chords (`bolyai_23`).  Footprint: A1–A8, A11, `Upper3` and
`Normal3`. -/
theorem carry_step {C : P} (hC : L.A ≠ C) (n k : ℕ) :
    G.Cong (L.carry ax C (L.g ax hup hn n k)) (L.carry ax C (L.g ax hup hn n (k + 1)))
      (L.carry ax C (L.g ax hup hn n (k + 1))) (L.carry ax C (L.g ax hup hn n (k + 2))) := by
  have gl := L.g_L ax hup hn n k
  have gl2 := L.g_L ax hup hn n (k + 1)
  have c₀ := L.carry_spec ax gl.1 hC
  have c₁ := L.carry_spec ax gl.2 hC
  have c₂ := L.carry_spec ax gl2.2 hC
  exact bolyai_23 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn L.hPQ gl.1.2 (L.axis_spec ax gl.1).2.2 gl.2.2 gl2.2.2
    (L.axis_corr ax hup hn gl.1 gl.2 (L.step_ne ax hup hn n k))
    (L.axis_corr ax hup hn gl2.1 gl2.2 (L.step_ne ax hup hn n (k + 1)))
    (L.ts_step ax hup hn n k)
    (cong_trans ax.h1 ax.h2 (L.g_step ax hup hn n k) (cong_symm ax.h1 ax.h2 (L.g_step ax hup hn n (k + 1))))
    c₀.1 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 c₁.1))))
    c₂.1 (cong_trans ax.h1 ax.h2 c₀.2 (cong_symm ax.h1 ax.h2 c₂.2))

include hup hn in
/-- **The graduation of L goes to a graduation of L′** (Bolyai §23, "erit manifesto cd = df", for
every level): carrying the points of the n-th graduation of L to L′ gives points with all chords
equal to the first.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem carry_graduation {C : P} (hC : L.A ≠ C) (n : ℕ) : ∀ k,
    G.Cong (L.carry ax C (L.g ax hup hn n k)) (L.carry ax C (L.g ax hup hn n (k + 1)))
      (L.carry ax C (L.g ax hup hn n 0)) (L.carry ax C (L.g ax hup hn n 1)) := by
  intro k
  induction k with
  | zero => exact cong_refl ax.h1 ax.h2 _ _
  | succ k ih =>
    exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 (L.carry_step ax hup hn hC n k)) ih

include hup hn in
/-- The arc midpoint differs from the end it halves. -/
theorem hpt_ne_succ (n : ℕ) : L.hpt ax hup hn n ≠ L.hpt ax hup hn (n + 1) := fun e => by
  have m := L.hpt_mid ax hup hn n
  rw [← e] at m
  exact (L.hpt_spec ax hup hn n).2 (ax.h3 _ _ _ m)

include hup hn in
/-- **The ends of a halved arc lie on opposite sides of the midpoint's axis**: both are points of
L equally far from the midpoint, so on one side they would coincide (`L_unique`, seen from the
midpoint by §12).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem hpt_ts (n : ℕ) :
    G.TS (L.hpt ax hup hn (n + 1)) (L.axis ax (L.hpt ax hup hn (n + 1))) L.A (L.hpt ax hup hn n) := by
  have sH := L.hpt_spec ax hup hn (n + 1)
  have sh := L.hpt_spec ax hup hn n
  have hne := L.hpt_ne_succ ax hup hn n
  have nA := L.not_on_axis ax hup hn (L.A_L) sH.1 (Ne.symm sH.2)
  have nB := L.not_on_axis ax hup hn sh.1 sH.1 hne
  have spH := L.axis_spec ax sH.1
  rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ sH.1.2 spH.2.2 L.hA sh.1.2 nA nB with ts | os
  · exact ts
  · exfalso
    rcases spH.1 with ⟨e, -⟩ | c
    · exact sH.2 e
    have tr := bolyai_12_L ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (P0 := L.P0) (Q0 := L.Q0) c
    exact sh.2 (L_unique ax hup hn L.hPQ sH.1.2 spH.2.2 ((tr _).1 (L.A_L)) ((tr _).1 sh.1)
      (Ne.symm sH.2) hne os (L.hpt_mid ax hup hn n)).symm

/-- At a, the carried point is c itself. -/
theorem carry_A {C : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) : L.carry ax C L.A = C := by
  have s := L.carry_spec ax (L.A_L) (Ne.symm hCA)
  rcases (L.axis_spec ax (L.A_L)).1 with ⟨-, eN⟩ | c
  · rw [eN] at s
    have oC : G.Out L.A C L.M := ⟨hCA, Ne.symm L.hAM, Or.inl bC⟩
    exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 s.1 (out_symm oC)) s.2
  · exact absurd (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) c.1.1

include hup hn in
/-- **Carrying keeps the halving** (§23 for the arc midpoints): the carried midpoint of an arc
is equally far from the carried ends (`bolyai_23`).  Footprint: A1–A8, A11, `Upper3` and
`Normal3`. -/
theorem carry_halving {C : P} (hC : L.A ≠ C) (n : ℕ) :
    G.Cong (L.carry ax C L.A) (L.carry ax C (L.hpt ax hup hn (n + 1)))
      (L.carry ax C (L.hpt ax hup hn (n + 1))) (L.carry ax C (L.hpt ax hup hn n)) := by
  have sH := L.hpt_spec ax hup hn (n + 1)
  have sh := L.hpt_spec ax hup hn n
  have hne := L.hpt_ne_succ ax hup hn n
  have c₀ := L.carry_spec ax (L.A_L) hC
  have c₁ := L.carry_spec ax sH.1 hC
  have c₂ := L.carry_spec ax sh.1 hC
  exact bolyai_23 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn L.hPQ L.hA (L.axis_spec ax (L.A_L)).2.2 sH.1.2 sh.1.2
    (L.axis_corr ax hup hn (L.A_L) sH.1 (Ne.symm sH.2))
    (L.axis_corr ax hup hn sH.1 sh.1 (Ne.symm hne))
    (L.hpt_ts ax hup hn n)
    (cong_left_comm ax.h1 ax.h2 (L.hpt_mid ax hup hn n))
    c₀.1 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 c₁.1))))
    c₂.1 (cong_trans ax.h1 ax.h2 c₀.2 (cong_symm ax.h1 ax.h2 c₂.2))

include hup hn in
/-- **Bolyai, Appendix §23, for dyadic arcs**: let c lie between a and m, and carry L of am to
L′ = L of cm along the axes (§22).  Then the whole dyadic structure of L goes over to L′: the
carried graduation lies on L′, its steps at level n are all equal to the chord from c to the
carried n-th halving, and that halving is again the arc midpoint of c and the carried
(n − 1)-th.  So an arc of k steps of level n of L goes to an arc of k equal steps of level n of
L′ — the arcs of L and L′ cut off by the same axes stand in one fixed dyadic relation, Bolyai's
"ab : cd = X" before any measure.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_23_dyadic {C : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M) (n k : ℕ) :
    G.LCurve C L.M L.P0 L.Q0 (L.carry ax C (L.g ax hup hn n k)) ∧
      G.Cong (L.carry ax C (L.g ax hup hn n k)) (L.carry ax C (L.g ax hup hn n (k + 1)))
        C (L.carry ax C (L.hpt ax hup hn n)) ∧
      G.Cong C (L.carry ax C (L.hpt ax hup hn (n + 1)))
        (L.carry ax C (L.hpt ax hup hn (n + 1))) (L.carry ax C (L.hpt ax hup hn n)) := by
  have eA := L.carry_A ax bC hCA
  have hC : L.A ≠ C := Ne.symm hCA
  refine ⟨L.carry_L ax hup hn bC hCA hCM (L.g_L ax hup hn n k).1, ?_, ?_⟩
  · have s := L.carry_graduation ax hup hn hC n k
    change G.Cong _ _ (L.carry ax C L.A) (L.carry ax C (L.hpt ax hup hn n)) at s
    rwa [eA] at s
  · have s := L.carry_halving ax hup hn hC n
    rwa [eA] at s

end LFrame

/-! ## Axiom audit -/

#print axioms Frame.len_unit
#print axioms Frame.cong_iff_len_eq
#print axioms Frame.len_eq_zero_iff
#print axioms Frame.len_add
#print axioms Frame.le_iff_len_le
#print axioms Frame.len_surj
#print axioms AFrame.ameas_right
#print axioms AFrame.conga_iff_ameas_eq
#print axioms AFrame.lec_iff_ameas_le
#print axioms AFrame.ameas_pos
#print axioms AFrame.ameas_add
#print axioms AFrame.ameas_surj

end Tarski
end Bolyai.Absolute
