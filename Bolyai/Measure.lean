import Bolyai.Absolute

/-!
# Measure: real lengths from Tarski's axioms and Dedekind's axiom

STATUS: compiles through §24 complete (Y = X^(y/x); X = 1 in Σ, X > 1 in S) (2026-12-15); R2 compiled.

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

/-- One side of a line, with the line's two points named the other way round. -/
theorem os_swapline (ax : G.Abs) {U V A B : P} (h : G.OS U V A B) : G.OS V U A B := by
  have cs : ∀ {X Y Z : P}, G.Col X Y Z → G.Col Y X Z := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 k
  obtain ⟨C, ⟨nA, nC, T, cT, bT⟩, ⟨nB, nC', T', cT', bT'⟩⟩ := h
  exact ⟨C, ⟨fun k => nA (cs k), fun k => nC (cs k), T, cs cT, bT⟩,
    ⟨fun k => nB (cs k), fun k => nC' (cs k), T', cs cT', bT'⟩⟩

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

/-! ### Supplementary angles; the angle of a corresponding pair -/

/-- **A ray on e₀'s side splits the straight angle into two angles measuring 2 together.**
Footprint: A1–A9 and A11. -/
theorem frame_supp (h9 : G.A9) {Z : P} (nZ : ¬ G.Col F.O F.A0 Z) (os : G.OS F.O F.A0 Z F.E0) :
    F.ameas ax F.A0 F.O Z + F.ameas ax Z F.O F.Ap = 2 := by
  have hR := F.ameas_right ax h9
  have hR' : F.ameas ax F.E0 F.O F.Ap = 1 := by rw [F.ameas_E0_Ap ax, hR]
  have perm : ∀ {X Y W : P}, ¬ G.Col X Y W → ¬ G.Col X W Y := fun n k =>
    n (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
  have cperm : ∀ {X Y W : P}, G.Col X Y W → G.Col X W Y := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have cA : G.Col F.O F.Ap F.A0 := Or.inr (Or.inr F.bA)
  have toAp : ∀ {W : P}, ¬ G.Col F.O F.A0 W → ¬ G.Col F.O W F.Ap := fun n k =>
    n (cperm (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm F.hAp) (cperm k) cA))
  have nE := F.nE
  have nZAp := toAp nZ
  have nEAp := F.ncol_E0_Ap ax
  by_cases o : G.Out F.O Z F.E0
  · have c₁ : G.CongA F.A0 F.O Z F.A0 F.O F.E0 :=
      conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (F.hA0 ax) (F.hE0 ax)) (out_refl ax.h3 ax.h4 (F.hA0 ax)) o
        (out_refl ax.h3 ax.h4 (F.hA0 ax)) (out_refl ax.h3 ax.h4 (F.hE0 ax))
    have c₂ : G.CongA Z F.O F.Ap F.E0 F.O F.Ap :=
      conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (F.hE0 ax) F.hAp) o (out_refl ax.h3 ax.h4 F.hAp)
        (out_refl ax.h3 ax.h4 (F.hE0 ax)) (out_refl ax.h3 ax.h4 F.hAp)
    rw [F.ameas_conga ax nZ c₁, F.ameas_conga ax nZAp c₂, hR, hR']
    norm_num
  rcases os_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nZ nE os with o' | i | i
  · exact absurd o' o
  · have nZE : ¬ G.Col F.O Z F.E0 := fun k =>
      inangle_ncol ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nE i o (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
    have a₁ := F.ameas_add ax h9 nE nZ nZE i
    have i₂ : G.InAngle F.E0 Z F.O F.Ap := inangle_symm ax.h3 ax.h4 ax.h6 ax.h7
      (inangle_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ i F.bA F.hAp)
    have a₂ := F.ameas_add ax h9 nZAp nZE nEAp i₂
    rw [hR] at a₁
    rw [hR'] at a₂
    linarith
  · have o₂ : ¬ G.Out F.O F.E0 Z := fun k => o (out_symm k)
    have nEZ : ¬ G.Col F.O F.E0 Z := perm (inangle_ncol ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ i o₂)
    have a₁ := F.ameas_add ax h9 nZ nE nEZ i
    have i₂ : G.InAngle Z F.E0 F.O F.Ap := inangle_symm ax.h3 ax.h4 ax.h6 ax.h7
      (inangle_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nE i F.bA F.hAp)
    have a₂ := F.ameas_add ax h9 nEAp nEZ nZAp i₂
    rw [hR] at a₁
    rw [hR'] at a₂
    linarith

/-- **Supplementary angles measure 2 together**: for d with b between a and d, ameas abc +
ameas cbd = 2.  Copy abc onto the frame on e₀'s side (`l11_15`); the supplements are equal
(`conga_supp`).  Footprint: A1–A9 and A11. -/
theorem ameas_supp (h9 : G.A9) {A B C D : P} (nC : ¬ G.Col B A C) (b : G.Bet A B D) (hDB : D ≠ B) :
    F.ameas ax A B C + F.ameas ax C B D = 2 := by
  have perm : ∀ {X Y W : P}, ¬ G.Col X Y W → ¬ G.Col X W Y := fun n k =>
    n (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
  have cperm : ∀ {X Y W : P}, G.Col X Y W → G.Col X W Y := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  obtain ⟨Z, c, os⟩ := l11_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nC (F.hA0 ax) F.nE
  have os' := os
  obtain ⟨_, t, -⟩ := os'
  have nZ : ¬ G.Col F.O F.A0 Z := t.1
  have hAB : A ≠ B := Ne.symm (ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nC)
  have hCB : C ≠ B := ne_of_ncol3 ax nC
  have nCD : ¬ G.Col B C D := fun k =>
    nC (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hDB) (Or.inr (Or.inr b)) (cperm k))
  have cA : G.Col F.O F.Ap F.A0 := Or.inr (Or.inr F.bA)
  have nZAp : ¬ G.Col F.O F.Ap Z := fun k =>
    nZ (cperm (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm F.hAp) k cA))
  have c₂ := conga_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c b hDB F.bA F.hAp
  have e₁ := F.ameas_conga ax nC c
  have e₂ := F.ameas_conga ax nCD (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCB hDB)
  have e₃ := F.ameas_conga ax (perm nCD) c₂
  have e₄ := F.ameas_conga ax nZAp (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 F.hAp (ne_of_ncol3 ax nZ))
  have s := F.frame_supp ax h9 nZ os
  linarith

/-- **The angle of a corresponding pair is at most a right angle**: for bn ≏ am, ameas abn ≤ 1.
The pair's angle sum is 2R or less (`sum_le_2R`) and its two angles are equal.
Footprint: A1–A9 and A11. -/
theorem corr_le_one (h9 : G.A9) {A M B N : P} (h : G.Corr B N A M) : F.ameas ax A B N ≤ 1 := by
  have perm : ∀ {X Y W : P}, ¬ G.Col X Y W → ¬ G.Col X W Y := fun n k =>
    n (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
  obtain ⟨nABN, -⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.1
  have nBAN : ¬ G.Col B A N := fun k => nABN (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  have nABM : ¬ G.Col A B M := perm h.1.1
  have e := F.ameas_conga ax nBAN h.2
  have hMA : M ≠ A := ne_of_ncol3 ax nABM
  have nAX : ∀ X, G.Bet B A X → X ≠ A → ¬ G.Col A X M := fun X b hX k =>
    nABM (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hX) (Or.inr (Or.inr b)) k)
  rcases sum_le_2R ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h.1 with ⟨X, b, hX, c⟩ | ⟨X, b, hX, l⟩
  · have s := F.ameas_supp ax h9 nABM b hX
    have e₂ := F.ameas_conga ax (nAX X b hX) c
    have e₃ := F.ameas_conga ax (perm (nAX X b hX)) (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hMA hX)
    linarith
  · have s := F.ameas_supp ax h9 nABM b hX
    have lt := F.ameas_lt ax h9 nBAN (nAX X b hX) l
    have e₃ := F.ameas_conga ax (perm (nAX X b hX)) (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hMA hX)
    linarith

/-- **A proper angle measures less than 2** (its supplement has positive measure).
Footprint: A1–A9 and A11. -/
theorem ameas_lt_two (h9 : G.A9) {A B C : P} (nC : ¬ G.Col B A C) : F.ameas ax A B C < 2 := by
  have hAB : A ≠ B := Ne.symm (ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nC)
  obtain ⟨D, b, e⟩ := ax.h4 A B A B
  have hDB : D ≠ B := fun h => hAB (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 (by rw [h] at e; exact e)))
  have nD : ¬ G.Col B C D := fun k =>
    nC (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hDB) (Or.inr (Or.inr b)) (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))))
  have s := F.ameas_supp ax h9 nC b hDB
  linarith [F.ameas_pos ax h9 nD]

include F in
/-- **The chord of two corresponding points passes the axis between them on its forward side**
(convexity of L, in the plane): let xn ≏ am and yq ≏ xn, with a, x, y not collinear, and let
the segment ay cross the line xn at t.  Then t = x or t lies on the ray xn.  Otherwise t is behind
x, and the angles axt and txy — supplements of axn and yxn, which are at most right
(`corr_le_one`) — would each measure at least 1, though together they make the proper angle
axy (< 2).  Footprint: A1–A9 and A11. -/
theorem chord_ahead (h9 : G.A9) {A M X N Y Q T : P} (hX : G.Corr X N A M) (hY : G.Corr Y Q X N)
    (nAXY : ¬ G.Col X A Y) (cT : G.Col X N T) (bT : G.Bet A T Y) (hTA : T ≠ A) (hTY : T ≠ Y) :
    T = X ∨ G.Out X T N := by
  have perm : ∀ {U V W : P}, ¬ G.Col U V W → ¬ G.Col U W V := fun n k =>
    n (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
  by_contra hne
  have hTX : T ≠ X := fun e => hne (Or.inl e)
  have hNX : N ≠ X := hX.1.2.1
  have bTXN : G.Bet T X N := by
    rcases cT with b | b | b
    · exact absurd (Or.inr ⟨hTX, hNX, Or.inr b⟩) hne
    · exact absurd (Or.inr ⟨hTX, hNX, Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b)⟩) hne
    · exact b
  have bNXT := bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bTXN
  obtain ⟨nAXN, -⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hX.1
  have nXNA : ¬ G.Col X N A := fun k => nAXN (col_rot (col_rot k))
  have nXNY : ¬ G.Col X N Y := hY.1.1
  have hAX : A ≠ X := Ne.symm (ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nAXY)
  have hYX : Y ≠ X := ne_of_ncol3 ax nAXY
  -- the angles at x towards a and towards y, on t's side, are each at least right
  have sA := F.ameas_supp ax h9 nXNA bNXT hTX
  have eA := F.ameas_conga ax nXNA (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hNX hAX)
  have lA := F.corr_le_one ax h9 hX
  have sY := F.ameas_supp ax h9 nXNY bNXT hTX
  have eY := F.ameas_conga ax nXNY (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hNX hYX)
  have nYXQ : ¬ G.Col Y X Q := by
    obtain ⟨n', -⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hY.1
    exact fun k => n' (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  have eY' := F.ameas_conga ax nYXQ hY.2
  have lY := F.corr_le_one ax h9 hY
  -- t is inside axy, and the two parts are proper
  have nXAT : ¬ G.Col X A T := fun k =>
    nAXY (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hTA) (col_rot k) (Or.inl bT)))
  have nXTY : ¬ G.Col X T Y := fun k =>
    nAXY (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hTY (col_rot k) (Or.inr (Or.inr bT)) (Or.inl (bet_trivial ax.h3 ax.h4 T Y)))
  have inT : G.InAngle T A X Y := ⟨hAX, hYX, hTX, T, bT, Or.inr (out_refl ax.h3 ax.h4 hTX)⟩
  have a := F.ameas_add ax h9 nAXY nXAT nXTY inT
  have eT := F.ameas_conga ax (perm nXTY) (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hYX hTX)
  have lt := F.ameas_lt_two ax h9 nAXY
  linarith

include F in
/-- **The chord from a grows along L** (in the plane): let xn ≏ am and yq ≏ xn, with a and y on
opposite sides of the axis line xn.  Then ax < ay.  The chord ay crosses xn at t, ahead of x
(`chord_ahead`); t lies inside xyq, so xyt < xyq ≡ yxn ≡ yxt, and in the triangle xyt the side xt
is shorter than yt (`lt_of_lta`).  So ax ≤ at + tx < at + ty = ay (`tri_ineq`).
Footprint: A1–A9 and A11. -/
theorem chord_grows (h9 : G.A9) {A M X N Y Q : P} (hX : G.Corr X N A M) (hY : G.Corr Y Q X N)
    (ts : G.TS X N A Y) : G.Lt A X A Y := by
  have bs : ∀ {U V W : P}, G.Bet U V W → G.Bet W V U := fun h => bet_symm ax.h3 ax.h4 ax.h6 ax.h7 h
  have cperm : ∀ {U V W : P}, G.Col U V W → G.Col U W V := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  obtain ⟨nA, nY, T, cT, bT⟩ := ts
  have hTA : T ≠ A := fun e => nA (by rw [← e]; exact cT)
  have hTY : T ≠ Y := fun e => nY (by rw [← e]; exact cT)
  have ltbet : ∀ {Z : P}, G.Bet A Z Y → Z ≠ Y → G.Lt A Z A Y := fun b hZ =>
    ⟨le_of_bet ax.h1 ax.h2 b, fun c => hZ (between_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 b c)⟩
  have hXY : X ≠ Y := fun e => nY (by rw [← e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 N X)))
  by_cases hTX : T = X
  · rw [hTX] at bT
    exact ltbet bT hXY
  have hXT : X ≠ T := Ne.symm hTX
  have cXTN : G.Col X T N := cperm cT
  have nAXY : ¬ G.Col X A Y := by
    intro k
    have hAY : A ≠ Y := fun e => hTA (by rw [← e] at bT; exact (ax.h6 _ _ bT).symm)
    have c₁ : G.Col X T A := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAY (col_rot k) (Or.inr (Or.inl (bs bT)))
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 Y A)))
    exact nA (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXT cXTN c₁)
  rcases F.chord_ahead ax h9 hX hY nAXY cT bT hTA hTY with e | oT
  · exact absurd e hTX
  obtain ⟨nXYQ, osQN⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hY.1
  have os₁ : G.OS X Y Q T := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 osQN (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 Y X))) (out_symm oT)
  have os₂ : G.OS Y X T Q := os_swapline ax (os_symm os₁)
  have nYXT : ¬ G.Col Y X T := fun k => nY (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXT cXTN (col_rot k))
  have nYXQ : ¬ G.Col Y X Q := fun k => nXYQ (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  have offYQ : ∀ Z, G.Col Y Q Z → ¬ G.Col X N Z := fun Z h => bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 hY.1 h
  have nOut : ¬ G.Out Y T Q := fun o => offYQ T (cperm (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o)) cT
  have inT : G.InAngle T X Y Q := by
    rcases os_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nYXT nYXQ os₂ with o | i | i
    · exact absurd o nOut
    · exact i
    · exfalso
      obtain ⟨-, -, -, Z, bZ, hZ⟩ := i
      have cZ : G.Col X N Z := col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXT cXTN (Or.inr (Or.inl (bs bZ)))
      rcases hZ with e | o
      · rw [e] at cZ; exact nY cZ
      · exact offYQ Z (cperm (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o)) cZ
  have lt₁ := lta_of_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 inT nOut
  have hYX' : Y ≠ X := Ne.symm hXY
  have hNX : N ≠ X := hX.1.2.1
  have c₂ : G.CongA Y X T Y X N :=
    conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hYX' hNX) (out_refl ax.h3 ax.h4 hYX') oT
      (out_refl ax.h3 ax.h4 hYX') (out_refl ax.h3 ax.h4 hNX)
  have lt₂ : G.LtA X Y T Y X T :=
    lta_conga_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nYXQ lt₁ (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hY.2 (conga_symm ax.h1 ax.h2 c₂))
  have nXYT : ¬ G.Col X Y T := fun k => nYXT (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  have lt₃ : G.LtA T Y X T X Y :=
    lta_conga_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nXYT
      (lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hTY hXY) lt₂)
      (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hYX' hTX)
  have nYTX : ¬ G.Col Y T X := fun k => nYXT (cperm k)
  have ltTX : G.Lt T X T Y := lt_of_lta ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nYTX lt₃
  -- ax ≤ at + tx < at + ty = ay
  obtain ⟨D, bD, eD⟩ := ax.h4 A T T X
  have le₁ := tri_ineq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 bD eD
  have leTD : G.Le T D T Y := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ltTX.1 (cong_symm ax.h1 ax.h2 eD) (cong_refl ax.h1 ax.h2 T Y)
  have nTD : ¬ G.Cong T D T Y := fun c =>
    ltTX.2 (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 eD) c)
  obtain ⟨y', by', ey'⟩ := leTD
  have bAy' : G.Bet A T y' := bet_inner_trans ax.h3 ax.h4 ax.h6 ax.h7 bT by'
  have eDy : D = y' := construction_unique ax.h1 ax.h2 ax.h3 ax.h5 (Ne.symm hTA) bD
    (cong_refl ax.h1 ax.h2 T D) bAy' (cong_symm ax.h1 ax.h2 ey')
  rw [← eDy] at by'
  have bADY : G.Bet A D Y := bet_exch2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 bT by'
  have hDY : D ≠ Y := fun e => nTD (by rw [e]; exact cong_refl ax.h1 ax.h2 T Y)
  have ltD := ltbet bADY hDY
  exact ⟨le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 le₁ ltD.1, fun c => ltD.2 (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ltD.1
    (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 le₁ c (cong_refl ax.h1 ax.h2 A D)))⟩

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

/-- **Every plane has an angle frame**: three points off a line (A8), a perpendicular
(`l10_15`) and a point beyond.  Footprint: A1–A8. -/
theorem aframe_exists : Nonempty G.AFrame := by
  obtain ⟨O, A0, C, b₁, b₂, b₃⟩ := ax.h8
  have nC : ¬ G.Col O A0 C := fun k => by
    rcases k with b | b | b
    · exact b₁ b
    · exact b₂ b
    · exact b₃ b
  obtain ⟨E0, per, os⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nC
  obtain ⟨_, -, t⟩ := os
  have hA0O : A0 ≠ O := Ne.symm (ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nC)
  obtain ⟨Ap, b, e⟩ := ax.h4 A0 O A0 O
  have hAp : Ap ≠ O := fun h => hA0O (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 (by rw [h] at e; exact e)))
  exact ⟨⟨O, A0, E0, Ap, per, t.1, b, hAp⟩⟩

include hup in
/-- **`chord_grows` in a plane of space**: for xn ≏ am, yq ≏ xn in the plane, with a and y on
opposite sides of xn, ax < ay.  Footprint: A1–A8, A11 and `Upper3`. -/
theorem chord_grows3 {P0 Q0 A M X N Y Q : P} (hPQ : P0 ≠ Q0) (hA0 : G.Cong A P0 A Q0)
    (hM0 : G.Cong M P0 M Q0) (hX0 : G.Cong X P0 X Q0) (hN0 : G.Cong N P0 N Q0)
    (hY0 : G.Cong Y P0 Y Q0) (hQ0 : G.Cong Q P0 Q Q0) (hX : G.Corr X N A M) (hY : G.Corr Y Q X N)
    (ts : G.TS X N A Y) : G.Lt A X A Y := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ hA0 hM0 hX0 hX.1.1
  have axP : (G.planeG P0 Q0).Abs := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a11⟩
  obtain ⟨Fr⟩ := aframe_exists axP
  have cX : (G.planeG P0 Q0).Corr ⟨X, hX0⟩ ⟨N, hN0⟩ ⟨A, hA0⟩ ⟨M, hM0⟩ :=
    ⟨par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hX.1, (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 hX.2⟩
  have cY : (G.planeG P0 Q0).Corr ⟨Y, hY0⟩ ⟨Q, hQ0⟩ ⟨X, hX0⟩ ⟨N, hN0⟩ :=
    ⟨par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hY.1, (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 hY.2⟩
  obtain ⟨nA, nY, T, cT, bT⟩ := ts
  have hT0 : G.Cong T P0 T Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT (Ne.symm hX.1.2.1) hX0 hN0
  have ts' : (G.planeG P0 Q0).TS ⟨X, hX0⟩ ⟨N, hN0⟩ ⟨A, hA0⟩ ⟨Y, hY0⟩ := ⟨nA, nY, ⟨T, hT0⟩, cT, bT⟩
  exact lt_of_T (Fr.chord_grows axP a9 cX cY ts')

include hup in
/-- A ray parallel to cm (c between a and m) is parallel to am (`bolyai_par_tgt`, in the plane).
Footprint: A1–A8 and `Upper3`. -/
theorem par_tgt3 {P0 Q0 A C M K N : P} (hPQ : P0 ≠ Q0) (hA : G.Cong A P0 A Q0)
    (hC : G.Cong C P0 C Q0) (hM : G.Cong M P0 M Q0) (hK : G.Cong K P0 K Q0)
    (h : G.BolyaiPar K N C M) (b : G.Bet A C M) (hMA : M ≠ A) (hMC : M ≠ C) : G.BolyaiPar K N A M := by
  have hN := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hC hM hK h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hC hM hK h.1
  exact par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ (bolyai_par_tgt a1 a2 a3 a4 a5 a6 a7 a8 a9 (B := ⟨K, hK⟩) (N := ⟨N, hN⟩)
    (A := ⟨C, hC⟩) (M := ⟨M, hM⟩) (E := ⟨A, hA⟩) (W := ⟨M, hM⟩) (par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h)
    (out_T.2 (out_refl ax.h3 ax.h4 hMC)) (Or.inr b) (fun e => hMA (congrArg Subtype.val e)))

/-- Two sides of a line, read from other points of the same line. -/
theorem ts_sameline {U V U' V' X Y : P} (hUV : U ≠ V) (hU'V' : U' ≠ V') (cU : G.Col U V U')
    (cV : G.Col U V V') (ts : G.TS U V X Y) : G.TS U' V' X Y := by
  have cU' : G.Col U' V' U := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV cU cV (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have cV' : G.Col U' V' V := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV cU cV (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  obtain ⟨nX, nY, T, cT, bT⟩ := ts
  exact ⟨fun k => nX (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hU'V' cU' cV' k), fun k => nY (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hU'V' cU' cV' k), T,
    col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV cU cV cT, bT⟩


include hup hn in
/-- **A unit congruent to ae on L′** (for comparing arcs of different L-lines, §23–§24): for
en ≏ am in a plane through am and c between a and m, there is e′ in the plane, on e's side of
am, with ce′ ≡ ae and an axis e′v ≏ cm.  Copy the angle eam at c and lay off ae on it, copy aen
at e′; the copied figure keeps the parallel (`par_cong3`), and its two angles stay equal.
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem unit_copy {P0 Q0 A M E N C : P} (hC0 : G.Cong C P0 C Q0) (hM0 : G.Cong M P0 M Q0)
    (hE0 : G.Cong E P0 E Q0) (h : G.Corr E N A M) (bC : G.Bet A C M) (hCM : C ≠ M) :
    ∃ E' V, G.Cong E' P0 E' Q0 ∧ G.Cong C E' A E ∧ G.Corr E' V C M ∧ G.OS C M E' E := by
  have nE : ¬ G.Col A M E := h.1.1
  have hAM : A ≠ M := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nE
  have nCME : ¬ G.Col C M E := fun k => nE (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM
    (Or.inr (Or.inr bC)) (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) k)
  have hEA : E ≠ A := fun e => nE (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  obtain ⟨R, cR, osR⟩ := l11_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nE (Ne.symm hCM) nCME
  have hRC : R ≠ C := cR.2.2.2.1
  obtain ⟨E', oE', eE'⟩ := out_construct ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hRC (Ne.symm hEA)
  have hE'C : E' ≠ C := oE'.1
  have cP : G.CongA E A M E' C M := conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_comm ax.h1 ax.h2 cR) (out_refl ax.h3 ax.h4 hEA) (out_refl ax.h3 ax.h4 (Ne.symm hAM)) oE'
    (out_refl ax.h3 ax.h4 (Ne.symm hCM))
  have osE : G.OS C M E' E := os_symm (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm osR)
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (out_symm oE'))
  have hE'0 : G.Cong E' P0 E' Q0 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hCM hC0 hM0 hE0 osE
  have nCME' : ¬ G.Col C M E' := by
    obtain ⟨_, t, -⟩ := osE
    exact t.1
  have nAEN := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.1).1
  obtain ⟨V, cV, osV⟩ := l11_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (fun k => nAEN (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)) (Ne.symm hE'C) (fun k => nCME' (col_rot k))
  have par := par_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn h.1
    (cong_symm ax.h1 ax.h2 eE') cP cV (os_symm (os_swapline ax osV))
  exact ⟨E', V, hE'0, eE', ⟨par, conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 cV) h.2) cP⟩, osE⟩


/-- **A chord carried along two parallels is not longer** (in a plane; the core of Bolyai's
X ≥ 1): for en ∥ am, c between a and m, and k on the ray en with ek ≡ ac, the chord ck is at most
ea — equal when the pair of parallels at c and e has angle sum 2R (Σ), shorter when it is < 2R
(S).  The pair's angle sum is never more than 2R (`sum_le_2R`), so the angle cek is at most the
angle eca (its supplement's vertical angle); then the hinge theorem (Euclid I.24) in the
triangles eca and cek, which share ce and have ek ≡ ca.  Footprint: A1–A9. -/
theorem par_chord (h9 : G.A9) {A M E N C K : P} (h : G.BolyaiPar E N A M) (bC : G.Bet A C M)
    (hCA : C ≠ A) (hCM : C ≠ M) (oK : G.Out E K N) (eK : G.Cong E K A C) :
    G.Le C K E A ∧ (G.Sum2R E C M C E N → G.Cong C K E A) ∧
      (G.SumLt2R E C M C E N → G.Lt C K E A) := by
  have hMA : M ≠ A := fun e => by
    rw [e] at bC
    exact hCA (ax.h6 _ _ bC).symm
  have hc : G.BolyaiPar E N C M := bolyai_par_tgt ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h
    (out_refl ax.h3 ax.h4 hMA) (Or.inl bC) (Ne.symm hCM)
  have nE : ¬ G.Col C M E := hc.1
  have hEC : E ≠ C := fun e => nE (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have nECA : ¬ G.Col E C A := fun k => nE (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCA
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC)))
    (col_rot k))
  have hKE : K ≠ E := oK.1
  have hNE : N ≠ E := oK.2.1
  have cK : G.CongA C E K C E N := conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hEC) hNE)
    (out_refl ax.h3 ax.h4 (Ne.symm hEC)) oK (out_refl ax.h3 ax.h4 (Ne.symm hEC)) (out_refl ax.h3 ax.h4 hNE)
  have vert : ∀ {X : P}, G.Bet E C X → X ≠ C → G.CongA X C M E C A := fun bX hX =>
    l11_14 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bX)
      (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC) hX (Ne.symm hCM) hEC (Ne.symm hCA)
  have hSig : G.Sum2R E C M C E N → G.Cong C K E A := by
    rintro ⟨X, bX, hX, cX⟩
    obtain ⟨-, -, -, -, k⟩ := conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cK
      (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 cX) (vert bX hX))
    exact k C K E A (out_refl ax.h3 ax.h4 (Ne.symm hEC)) (out_refl ax.h3 ax.h4 hKE)
      (out_refl ax.h3 ax.h4 hEC) (out_refl ax.h3 ax.h4 (Ne.symm hCA))
      (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 E C)) (cong_right_comm ax.h1 ax.h2 eK)
  have hS : G.SumLt2R E C M C E N → G.Lt C K E A := by
    rintro ⟨X, bX, hX, lt⟩
    have nX : ¬ G.Col C X M := fun k => nE (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hX)
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) k (Or.inr (Or.inr bX)))
    exact hinge ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nECA
      (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 C E))
      (cong_left_comm ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 eK))
      (lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cK
        (lta_conga_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nX lt (vert bX hX)))
  refine ⟨?_, hSig, hS⟩
  rcases sum_le_2R ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 hc with s | s
  · exact ⟨A, bet_trivial ax.h3 ax.h4 _ _, hSig s⟩
  · exact (hS s).1

include hup in
/-- `par_chord` in a plane of space.  Footprint: A1–A8, A11 and `Upper3`. -/
theorem par_chord3 {P0 Q0 A M E N C K : P} (hPQ : P0 ≠ Q0) (hA0 : G.Cong A P0 A Q0)
    (hM0 : G.Cong M P0 M Q0) (hE0 : G.Cong E P0 E Q0) (hN0 : G.Cong N P0 N Q0)
    (hC0 : G.Cong C P0 C Q0) (hK0 : G.Cong K P0 K Q0) (h : G.BolyaiPar E N A M) (bC : G.Bet A C M)
    (hCA : C ≠ A) (hCM : C ≠ M) (oK : G.Out E K N) (eK : G.Cong E K A C) : G.Le C K E A := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ hA0 hM0 hE0 h.1
  have axP : (G.planeG P0 Q0).Abs := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a11⟩
  exact le_of_T (par_chord axP a9 (A := ⟨A, hA0⟩) (M := ⟨M, hM0⟩) (E := ⟨E, hE0⟩) (N := ⟨N, hN0⟩)
    (C := ⟨C, hC0⟩) (K := ⟨K, hK0⟩) (par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h) bC
    (fun e => hCA (congrArg Subtype.val e)) (fun e => hCM (congrArg Subtype.val e)) (out_T.2 oK) eK).1


/-- An angle sum 2R of a pair of parallels, read from the other point (supplements of equal
angles are equal, `conga_supp`).  Footprint: A1–A8. -/
theorem sum2R_swap {A B M N : P} (hAB : A ≠ B) (h : G.Sum2R B A M A B N) : G.Sum2R A B N B A M := by
  obtain ⟨_, bX, -, cX⟩ := h
  obtain ⟨Y, bY, hBY⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 A B
  exact ⟨Y, bY, Ne.symm hBY, conga_symm ax.h1 ax.h2 (conga_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6
    ax.h7 ax.h8 cX (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bX) (Ne.symm hAB) bY (Ne.symm hBY))⟩

/-- An angle sum < 2R of a pair of parallels, read from the other point (supplements reverse the
comparison, `lta_supp`).  Footprint: A1–A8. -/
theorem sumLt2R_swap {A B M N : P} (nN : ¬ G.Col A B N) (h : G.SumLt2R B A M A B N) :
    G.SumLt2R A B N B A M := by
  obtain ⟨_, bX, -, lt⟩ := h
  have hAB : A ≠ B := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nN
  obtain ⟨Y, bY, hBY⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 A B
  exact ⟨Y, bY, Ne.symm hBY, lta_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (fun k => nN (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)) lt bY (Ne.symm hBY)
    (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bX) (Ne.symm hAB)⟩

include hup in
/-- A parallel to am is a parallel to cm, for c between a and m (`bolyai_par_tgt`, in the plane).
Footprint: A1–A8 and `Upper3`. -/
theorem par_fwd3 {P0 Q0 A M E N C : P} (hPQ : P0 ≠ Q0) (hA0 : G.Cong A P0 A Q0)
    (hM0 : G.Cong M P0 M Q0) (hE0 : G.Cong E P0 E Q0) (hC0 : G.Cong C P0 C Q0)
    (h : G.BolyaiPar E N A M) (bC : G.Bet A C M) (hCA : C ≠ A) (hCM : C ≠ M) : G.BolyaiPar E N C M := by
  have hN := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA0 hM0 hE0 h
  have hMA : M ≠ A := fun e => by
    rw [e] at bC
    exact hCA (ax.h6 _ _ bC).symm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    plane_axioms ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hA0 hM0 hE0 h.1
  exact par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ (bolyai_par_tgt a1 a2 a3 a4 a5 a6 a7 a8 a9
    (B := ⟨E, hE0⟩) (N := ⟨N, hN⟩) (A := ⟨A, hA0⟩) (M := ⟨M, hM0⟩) (E := ⟨C, hC0⟩) (W := ⟨M, hM0⟩)
    (par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h) (out_T.2 (out_refl ax.h3 ax.h4 hMA)) (Or.inl bC)
    (fun e => hCM (congrArg Subtype.val e).symm))

/-- **With angle sum 2R the carried chord is equal** (the Σ half of `par_chord`, in space too):
for c between a and m, k on the ray en with ek ≡ ac, and the pair at c and e of angle sum 2R,
ck ≡ ea (SAS in the triangles cek and eca).  Footprint: A1–A8. -/
theorem sum2R_chord {A M E N C K : P} (bC : G.Bet A C M) (hCA : C ≠ A) (hCM : C ≠ M) (hEC : E ≠ C)
    (oK : G.Out E K N) (eK : G.Cong E K A C) (s : G.Sum2R E C M C E N) : G.Cong C K E A := by
  obtain ⟨X, bX, hX, cX⟩ := s
  have hKE : K ≠ E := oK.1
  have hNE : N ≠ E := oK.2.1
  have cK : G.CongA C E K C E N := conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hEC) hNE)
    (out_refl ax.h3 ax.h4 (Ne.symm hEC)) oK (out_refl ax.h3 ax.h4 (Ne.symm hEC)) (out_refl ax.h3 ax.h4 hNE)
  have vert : G.CongA X C M E C A := l11_14 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bX) (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC) hX (Ne.symm hCM) hEC (Ne.symm hCA)
  obtain ⟨-, -, -, -, k⟩ := conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cK
    (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 cX) vert)
  exact k C K E A (out_refl ax.h3 ax.h4 (Ne.symm hEC)) (out_refl ax.h3 ax.h4 hKE)
    (out_refl ax.h3 ax.h4 hEC) (out_refl ax.h3 ax.h4 (Ne.symm hCA))
    (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 E C)) (cong_right_comm ax.h1 ax.h2 eK)


include hup in
/-- **With angle sum < 2R the carried chord is shorter** (the S half of `par_chord`, in a plane of
space).  Footprint: A1–A8, A11 and `Upper3`. -/
theorem sumLt2R_chord3 {P0 Q0 A M E N C K : P} (hPQ : P0 ≠ Q0) (hA0 : G.Cong A P0 A Q0)
    (hM0 : G.Cong M P0 M Q0) (hE0 : G.Cong E P0 E Q0) (hN0 : G.Cong N P0 N Q0)
    (hC0 : G.Cong C P0 C Q0) (hK0 : G.Cong K P0 K Q0) (h : G.BolyaiPar E N A M) (bC : G.Bet A C M)
    (hCA : C ≠ A) (hCM : C ≠ M) (oK : G.Out E K N) (eK : G.Cong E K A C)
    (s : G.SumLt2R E C M C E N) : G.Lt C K E A := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ hA0 hM0 hE0 h.1
  have axP : (G.planeG P0 Q0).Abs := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a11⟩
  have nCME : ¬ G.Col C M E := fun k => h.1 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM
    (Or.inr (Or.inr bC)) (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) k)
  have hEC : E ≠ C := fun e => nCME (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  obtain ⟨X, bX, hX, lt⟩ := s
  have hX0 : G.Cong X P0 X Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bX) hEC hE0 hC0
  have nX : ¬ G.Col C X M := fun k => nCME (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hX)
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) k (Or.inr (Or.inr bX)))
  have sP : (G.planeG P0 Q0).SumLt2R ⟨E, hE0⟩ ⟨C, hC0⟩ ⟨M, hM0⟩ ⟨C, hC0⟩ ⟨E, hE0⟩ ⟨N, hN0⟩ :=
    ⟨⟨X, hX0⟩, bX, fun e => hX (congrArg Subtype.val e),
      lta_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨C, hC0⟩) (b := ⟨E, hE0⟩) (c := ⟨N, hN0⟩)
        (d := ⟨X, hX0⟩) (e := ⟨C, hC0⟩) (f := ⟨M, hM0⟩) nX lt⟩
  exact lt_of_T ((par_chord axP a9 (A := ⟨A, hA0⟩) (M := ⟨M, hM0⟩) (E := ⟨E, hE0⟩) (N := ⟨N, hN0⟩)
    (C := ⟨C, hC0⟩) (K := ⟨K, hK0⟩) (par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h) bC
    (fun e => hCA (congrArg Subtype.val e)) (fun e => hCM (congrArg Subtype.val e)) (out_T.2 oK) eK).2.2 sP)


/-- **On a line, a reflection in a perpendicular is the point reflection about the foot**: for
oq ⊥ om at o, x on the line om and x′ symmetric to x about o, the reflection in oq takes x to x′.
Footprint: A1–A7. -/
theorem reflectL_perp {O M Q X X' : P} (hQO : Q ≠ O) (pQ : G.Per M O Q) (hOM : O ≠ M)
    (cX : G.Col O M X) (mX : G.Midpoint O X X') : G.ReflectL O Q X X' := by
  refine ⟨O, Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)), mX, fun W cW => ?_⟩
  have p1 : G.Per W O M := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ) hQO cW
  have p2 : G.Per X O W := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1) (Ne.symm hOM) cX
  obtain ⟨X'', m'', e''⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2
  rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mX m'']
  exact e''

/-- **A translation along am in a plane** (Bolyai's "manifestly": the L-lines along one axis are
congruent): for c between a and m, and e a third point of the plane, there is a map τ — the
reflection in the perpendicular to am at a, then the reflection in the perpendicular at the
midpoint of ac — that keeps distances, betweenness, sides, corresponding parallels and the plane,
takes a to c, and takes the ray am into the ray cm.  Footprint: A1–A8. -/
theorem translation_exists {P0 Q0 A M C E : P} (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0)
    (hE0 : G.Cong E P0 E Q0) (nE : ¬ G.Col A M E) (bC : G.Bet A C M) (hCA : C ≠ A) (hCM : C ≠ M) :
    ∃ τ : P → P, (∀ X Y, G.Cong X Y (τ X) (τ Y)) ∧ τ A = C ∧
      (∀ X, G.Cong X P0 X Q0 → G.Cong (τ X) P0 (τ X) Q0) ∧
      (∀ B N A' M', G.Corr B N A' M' → G.Corr (τ B) (τ N) (τ A') (τ M')) ∧
      (∀ K L X Y, G.OS K L X Y → G.OS (τ K) (τ L) (τ X) (τ Y)) ∧
      (∀ X Y Z, G.Bet X Y Z → G.Bet (τ X) (τ Y) (τ Z)) ∧
      (∀ X, G.Out A X M → G.Out C (τ X) M) := by
  have hAM : A ≠ M := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nE
  obtain ⟨Q1, p1, o1⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nE
  have n1 : ¬ G.Col A M Q1 := by
    obtain ⟨_, -, t⟩ := o1
    exact t.1
  have hQ1 : Q1 ≠ A := fun e => n1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have hQ10 : G.Cong Q1 P0 Q1 Q0 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAM hA0 hM0 hE0
    (os_symm o1)
  obtain ⟨H, mH⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A C
  have hHA : H ≠ A := fun e => by
    have c := mH.2
    rw [e] at c
    exact hCA (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c)).symm
  have cAMH : G.Col A M H := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hCA)
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (Or.inl bC)
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mH.1)))
  have toAM : ∀ {W : P}, G.Col H A W → G.Col A M W := fun k =>
    col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hHA (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
      (col_rot (col_rot cAMH)) k
  have nHE : ¬ G.Col H A E := fun k => nE (toAM k)
  have hH0 : G.Cong H P0 H Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cAMH hAM hA0 hM0
  obtain ⟨Q2, p2, o2⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nHE
  have n2 : ¬ G.Col H A Q2 := by
    obtain ⟨_, -, t⟩ := o2
    exact t.1
  have hQ2 : Q2 ≠ H := fun e => n2 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have hQ20 : G.Cong Q2 P0 Q2 Q0 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hHA hH0 hA0 hE0
    (os_symm o2)
  choose σ1 s1 using fun X => reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A Q1 X
  choose σ2 s2 using fun X => reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 H Q2 X
  have u1 : A ≠ Q1 := Ne.symm hQ1
  have u2 : H ≠ Q2 := Ne.symm hQ2
  have cong : ∀ X Y, G.Cong X Y (σ2 (σ1 X)) (σ2 (σ1 Y)) := fun X Y =>
    cong_trans ax.h1 ax.h2 (l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1 (s1 X) (s1 Y))
      (l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (s2 (σ1 X)) (s2 (σ1 Y)))
  have eA1 : σ1 A = A := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s1 A)
    (reflectL_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))))
  have eAC : σ2 (σ1 A) = C := by
    rw [eA1]
    exact reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s2 A)
      (reflectL_perp ax hQ2 p2 hHA (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) mH)
  refine ⟨fun X => σ2 (σ1 X), cong, eAC,
    fun X hX => reflect_plane ax u2 hH0 hQ20 (reflect_plane ax u1 hA0 hQ10 hX (s1 X)) (s2 (σ1 X)),
    fun B N A' M' h => reflectL_corr ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (s2 _) (s2 _) (s2 _) (s2 _)
      (reflectL_corr ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1 (s1 B) (s1 N) (s1 A') (s1 M') h),
    fun K L X Y h => reflectL_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (s2 _) (s2 _) (s2 _) (s2 _)
      (reflectL_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1 (s1 K) (s1 L) (s1 X) (s1 Y) h),
    fun X Y Z h => reflectL_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (s2 _) (s2 _) (s2 _)
      (reflectL_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1 (s1 X) (s1 Y) (s1 Z) h), ?_⟩
  intro X oX
  have cAX : G.Col A X M := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  obtain ⟨X1, m1⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A X
  have cAMX : G.Col A M X := col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot cAX))
  have e1 : σ1 X = X1 := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s1 X)
    (reflectL_perp ax hQ1 p1 hAM cAMX m1)
  have bC1 : G.Bet C A X1 := bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oX (out_symm ⟨hCA, Ne.symm hAM, Or.inl bC⟩)) m1.1
  have cAMX1 : G.Col A M X1 := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm oX.1)
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) cAX
    (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 m1.1)))
  have cHA : G.Col H A X1 := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM cAMH
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) cAMX1
  obtain ⟨Y, mY⟩ := reflect_exists ax.h1 ax.h2 ax.h4 H X1
  have e2 : σ2 X1 = Y := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s2 X1)
    (reflectL_perp ax hQ2 p2 hHA cHA mY)
  have bY : G.Bet A C Y := l7_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 mH) mH mY bC1
  have cXY := cong X A
  show G.Out C (σ2 (σ1 X)) M
  rw [eAC, e1, e2] at cXY
  rw [e1, e2]
  have hYC : Y ≠ C := fun e => by
    rw [e] at cXY
    exact oX.1 (ax.h3 _ _ _ cXY)
  exact out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hYC (Ne.symm hCM) (Ne.symm hCA)
    (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bY) (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC)


/-- Corresponding to the ray am means corresponding to any ray am′ = am. -/
theorem corr_out {B N A M M' : P} (h : G.Corr B N A M) (o : G.Out A M M') : G.Corr B N A M' :=
  ⟨bolyai_par_tgt_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.1 o,
    conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.2 (out_refl ax.h3 ax.h4 h.2.1)
      (out_refl ax.h3 ax.h4 h.2.2.1) (out_refl ax.h3 ax.h4 h.2.2.2.1) (out_symm o)⟩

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

/-! ### Order of the graduation -/

include hup hn in
/-- **The graduation moves away from a**: for k ≥ 1 the point k is not a, and a and the point
k + 1 lie on opposite sides of the axis of the point k.  Induction: a stays on the side of
point k with respect to the next axis (the two axes are parallel, so the whole axis of point k
— with the crossing of the chord from a — is on one side of it), while point k + 2 is the mirror
image of point k.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem grad_ts (n : ℕ) : ∀ k, 0 < k → L.g ax hup hn n k ≠ L.A ∧
    G.TS (L.g ax hup hn n k) (L.axis ax (L.g ax hup hn n k)) L.A (L.g ax hup hn n (k + 1)) := by
  have bs : ∀ {U V W : P}, G.Bet U V W → G.Bet W V U := fun h => bet_symm ax.h3 ax.h4 ax.h6 ax.h7 h
  have cperm : ∀ {U V W : P}, G.Col U V W → G.Col U W V := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  intro k hk
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨(L.hpt_spec ax hup hn n).2, L.ts_step ax hup hn n 0⟩
    obtain ⟨-, tsA⟩ := ih hk0
    have gl := L.g_L ax hup hn n k
    have hXY := L.step_ne ax hup hn n k
    have cYX := L.axis_corr ax hup hn gl.1 gl.2 hXY
    have spX := L.axis_spec ax gl.1
    have spY := L.axis_spec ax gl.2
    have hYA : L.g ax hup hn n (k + 1) ≠ L.A := by
      intro e
      obtain ⟨nA, -, T, cT, bT⟩ := tsA
      rw [e] at bT
      have e' := ax.h6 _ _ bT
      rw [← e'] at cT
      exact nA cT
    refine ⟨hYA, ?_⟩
    obtain ⟨nA, nY, T, cT, bT⟩ := tsA
    have offT : ¬ G.Col (L.g ax hup hn n (k + 1)) (L.axis ax (L.g ax hup hn n (k + 1))) T := fun k' =>
      par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ gl.1.2 spX.2.2 gl.2.2 cYX.1 k' cT
    have nXY := L.not_on_axis ax hup hn gl.1 gl.2 hXY
    have hT0 : G.Cong T L.P0 T L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT spX.2.1 gl.1.2 spX.2.2
    have osXT : G.OS (L.g ax hup hn n (k + 1)) (L.axis ax (L.g ax hup hn n (k + 1)))
        (L.g ax hup hn n k) T := by
      rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ gl.2.2 spY.2.2 gl.1.2 hT0 nXY offT with t | o
      · exfalso
        obtain ⟨-, -, W, cW, bW⟩ := t
        by_cases hXT : L.g ax hup hn n k = T
        · rw [← hXT] at bW
          have e' := ax.h6 _ _ bW
          rw [← e'] at cW
          exact nXY cW
        · have cW' := col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXT (cperm cT) (Or.inr (Or.inl (bs bW)))
          exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ gl.1.2 spX.2.2 gl.2.2 cYX.1 cW cW'
      · exact o
    have hTY : T ≠ L.g ax hup hn n (k + 1) := fun e => nY (by rw [← e]; exact cT)
    have oTA : G.Out (L.g ax hup hn n (k + 1)) T L.A := ⟨hTY, Ne.symm hYA, Or.inl (bs bT)⟩
    have osTA := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 offT) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) oTA
    exact l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (L.ts_step ax hup hn n k) (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 osXT osTA)

include hup hn in
/-- **Each step of the graduation lengthens the chord from a.**  Footprint: A1–A8, A11,
`Upper3` and `Normal3`. -/
theorem grad_lt (n k : ℕ) : G.Lt L.A (L.g ax hup hn n k) L.A (L.g ax hup hn n (k + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨le_zero ax.h3 ax.h4 ax.h6 ax.h7 _ _ _,
      fun c => (L.hpt_spec ax hup hn n).2 (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c)).symm⟩
  obtain ⟨hXA, ts⟩ := L.grad_ts ax hup hn n k hk
  have gl := L.g_L ax hup hn n k
  have spX := L.axis_spec ax gl.1
  rcases spX.1 with ⟨e, -⟩ | cX
  · exact absurd e hXA
  exact chord_grows3 ax hup L.hPQ L.hA L.hM gl.1.2 spX.2.2 gl.2.2 (L.axis_spec ax gl.2).2.2 cX
    (L.axis_corr ax hup hn gl.1 gl.2 (L.step_ne ax hup hn n k)) ts

theorem lt_trans_seg {A B C D E F' : P} (h : G.Lt A B C D) (h' : G.Lt C D E F') : G.Lt A B E F' :=
  ⟨le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.1 h'.1, fun c => h'.2 (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h'.1 (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.1 c (cong_refl ax.h1 ax.h2 C D)))⟩

include hup hn in
/-- **The chord from a grows along the whole graduation.** -/
theorem grad_mono (n j : ℕ) : ∀ d, G.Lt L.A (L.g ax hup hn n j) L.A (L.g ax hup hn n (j + d + 1)) := by
  intro d
  induction d with
  | zero => exact L.grad_lt ax hup hn n j
  | succ d ih => exact lt_trans_seg ax ih (L.grad_lt ax hup hn n (j + d + 1))

include hup hn in
/-- **The graduation orders like the numbers**: a·(point j) ≤ a·(point k) iff j ≤ k. -/
theorem grad_le_iff (n j k : ℕ) :
    G.Le L.A (L.g ax hup hn n j) L.A (L.g ax hup hn n k) ↔ j ≤ k := by
  constructor
  · intro l
    by_contra hjk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show k < j by omega)
    have lt := L.grad_mono ax hup hn n k d
    rw [← hd] at lt
    exact lt.2 (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 lt.1 l)
  · intro hjk
    rcases Nat.lt_or_ge j k with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact (L.grad_mono ax hup hn n j d).1
    · rw [show j = k by omega]
      exact le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _

/-! ### The levels of the graduation agree -/

include hup hn in
/-- L, seen from any of its points (with that point's axis). -/
theorem L_from {W : P} (hW : G.LCurve L.A L.M L.P0 L.Q0 W) :
    ∀ X, G.LCurve L.A L.M L.P0 L.Q0 X → G.LCurve W (L.axis ax W) L.P0 L.Q0 X := by
  rcases (L.axis_spec ax hW).1 with ⟨e, eN⟩ | c
  · intro X hX
    rw [eN, e]
    exact hX
  · intro X hX
    exact (bolyai_12_L ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (P0 := L.P0) (Q0 := L.Q0) c X).1 hX

include hup hn in
/-- **At a given distance from a point w of L there are only two points of L**, one on each
side of the axis of w: if y, z are such points on opposite sides, any x of L as far from w is y
or z (`L_unique`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem at_dist {W X Y Z : P} (hW : G.LCurve L.A L.M L.P0 L.Q0 W) (hX : G.LCurve L.A L.M L.P0 L.Q0 X)
    (hY : G.LCurve L.A L.M L.P0 L.Q0 Y) (hZ : G.LCurve L.A L.M L.P0 L.Q0 Z)
    (ts : G.TS W (L.axis ax W) Y Z) (eX : G.Cong W X W Z) (eY : G.Cong W Y W Z) (hXW : X ≠ W) :
    X = Y ∨ X = Z := by
  have sp := L.axis_spec ax hW
  have tr := L.L_from ax hup hn hW
  have ts' := ts
  obtain ⟨nY, nZ, -⟩ := ts'
  have hYW : Y ≠ W := fun e => nY (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have hZW : Z ≠ W := fun e => nZ (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have nX := L.not_on_axis ax hup hn hX hW hXW
  rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ hW.2 sp.2.2 hX.2 hZ.2 nX nZ with t | o
  · left
    exact L_unique ax hup hn L.hPQ hW.2 sp.2.2 (tr X hX) (tr Y hY) hXW hYW (l9_8_1 t ts)
      (cong_trans ax.h1 ax.h2 eX (cong_symm ax.h1 ax.h2 eY))
  · right
    exact L_unique ax hup hn L.hPQ hW.2 sp.2.2 (tr X hX) (tr Z hZ) hXW hZW o eX

include hup hn in
/-- **The graduation is symmetric about each of its points**: the mirror image of point a in the
axis of point c = a + d is point c + d.  (Two-step induction on d: the image of point a lies on L
one step from point c + d − 1, so it is point c + d or point c + d − 2 (`at_dist`); the latter is
already the image of point a + 2.)  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem grad_sym (n c : ℕ) : ∀ d, (∀ a, a + d = c →
    G.ReflectL (L.g ax hup hn n c) (L.axis ax (L.g ax hup hn n c)) (L.g ax hup hn n a) (L.g ax hup hn n (c + d))) ∧
    (∀ a, a + (d + 1) = c →
    G.ReflectL (L.g ax hup hn n c) (L.axis ax (L.g ax hup hn n c)) (L.g ax hup hn n a) (L.g ax hup hn n (c + (d + 1)))) := by
  intro d
  induction d with
  | zero =>
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [Nat.add_zero] at ha
      subst ha
      rw [Nat.add_zero]
      exact reflectL_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
    · subst ha
      exact refl_spec ax _ _ _
  | succ d ih =>
    refine ⟨ih.2, fun a ha => ?_⟩
    have glc := (L.g_L ax hup hn n c).1
    have spc := L.axis_spec ax glc
    have R1 := ih.2 (a + 1) (by omega)
    have R0 := ih.1 (a + 2) (by omega)
    obtain ⟨Pp, r⟩ := reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (L.g ax hup hn n c) (L.axis ax (L.g ax hup hn n c)) (L.g ax hup hn n a)
    have hP := (reflect_axis_L ax hup hn spc.1 spc.2.1 glc.2 spc.2.2 r (L.g_L ax hup hn n a).1).1
    have eStep := l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 spc.2.1 r R1
    have eX : G.Cong (L.g ax hup hn n (c + d + 1)) Pp (L.g ax hup hn n (c + d + 1)) (L.g ax hup hn n (c + d + 1 + 1)) :=
      cong_trans ax.h1 ax.h2 (cong_left_comm ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 eStep))
        (cong_trans ax.h1 ax.h2 (L.g_step ax hup hn n a) (cong_symm ax.h1 ax.h2 (L.g_step ax hup hn n (c + d + 1))))
    have eY : G.Cong (L.g ax hup hn n (c + d + 1)) (L.g ax hup hn n (c + d)) (L.g ax hup hn n (c + d + 1)) (L.g ax hup hn n (c + d + 1 + 1)) :=
      cong_trans ax.h1 ax.h2 (cong_left_comm ax.h1 ax.h2 (L.g_step ax hup hn n (c + d)))
        (cong_symm ax.h1 ax.h2 (L.g_step ax hup hn n (c + d + 1)))
    have hPW : Pp ≠ L.g ax hup hn n (c + d + 1) := fun e => L.step_ne ax hup hn n (c + d + 1)
      (by rw [e] at eX; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eX))
    rcases L.at_dist ax hup hn (L.g_L ax hup hn n (c + d)).2 hP (L.g_L ax hup hn n (c + d)).1
        (L.g_L ax hup hn n (c + d + 1)).2 (L.ts_step ax hup hn n (c + d)) eX eY hPW with e | e
    · exfalso
      rw [e] at r
      have u := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 r)
        (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 R0)
      have lt := L.grad_mono ax hup hn n a 1
      rw [show a + 1 + 1 = a + 2 by omega, ← u] at lt
      exact lt.2 (cong_refl ax.h1 ax.h2 _ _)
    · rw [e] at r
      exact r

include hup hn in
/-- At level n + 1, two steps make one step of level n (the second point of level n + 1 is the
first halving's end, `at_dist` about the arc midpoint). -/
theorem double_one (n : ℕ) : L.g ax hup hn (n + 1) 2 = L.g ax hup hn n 1 := by
  have mid := L.hpt_mid ax hup hn n
  have st := L.g_step ax hup hn (n + 1) 1
  have c₁ : G.Cong (L.hpt ax hup hn (n + 1)) L.A L.A (L.hpt ax hup hn (n + 1)) := ax.h1 _ _
  have eY : G.Cong (L.hpt ax hup hn (n + 1)) L.A (L.hpt ax hup hn (n + 1)) (L.g ax hup hn (n + 1) 2) :=
    cong_trans ax.h1 ax.h2 c₁ (cong_symm ax.h1 ax.h2 st)
  have eX : G.Cong (L.hpt ax hup hn (n + 1)) (L.hpt ax hup hn n) (L.hpt ax hup hn (n + 1)) (L.g ax hup hn (n + 1) 2) :=
    cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 mid) eY
  rcases L.at_dist ax hup hn (L.hpt_spec ax hup hn (n + 1)).1 (L.hpt_spec ax hup hn n).1 (L.A_L)
      (L.g_L ax hup hn (n + 1) 1).2 (L.ts_step ax hup hn (n + 1) 0) eX eY (L.hpt_ne_succ ax hup hn n) with e | e
  · exact absurd e (L.hpt_spec ax hup hn n).2
  · exact e.symm

include hup hn in
/-- **The levels agree**: point 2k of level n + 1 is point k of level n.  (Induction, two points
at a time: point 2k + 4 is the mirror image of point 2k in the axis of point 2k + 2 (`grad_sym`),
as point k + 2 of level n is of point k in the axis of point k + 1.)  Footprint: A1–A8, A11,
`Upper3` and `Normal3`. -/
theorem grad_double (n : ℕ) : ∀ k, L.g ax hup hn (n + 1) (2 * k) = L.g ax hup hn n k ∧
    L.g ax hup hn (n + 1) (2 * k + 2) = L.g ax hup hn n (k + 1) := by
  intro k
  induction k with
  | zero => exact ⟨rfl, L.double_one ax hup hn n⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have R := (L.grad_sym ax hup hn (n + 1) (2 * k + 2) 2).1 (2 * k) (by omega)
    rw [ih.2, ih.1] at R
    exact reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 R (refl_spec ax _ _ _)

include hup hn in
/-- **Refining keeps the points**: point 2ⁱk of level n + i is point k of level n. -/
theorem grad_scale (n i k : ℕ) : L.g ax hup hn (n + i) (2 ^ i * k) = L.g ax hup hn n k := by
  induction i with
  | zero => rw [Nat.add_zero, pow_zero, Nat.one_mul]
  | succ i ih =>
    rw [show 2 ^ (i + 1) * k = 2 * (2 ^ i * k) by ring, show n + (i + 1) = n + i + 1 by omega,
      (L.grad_double ax hup hn (n + i) _).1, ih]

/-! ### The arc measure

An arc ax of L (from the frame's point a) is measured, in units of the arc ae, by the dyadic
numbers k/2ⁿ (k ≤ 2ⁿ) whose graduation point is not farther from a than x.  That the arcs have
no gaps — the halvings' chords become shorter than any segment — is the arc analogue of §4's
angle continuity: it rests on the Legendre-type theory of thin triangles, not formalized here, and
is stated as the explicit hypothesis `ArcCont`, used only where named. -/

/-- **Arc continuity** (explicit hypothesis, like `AngleCont`): the n-th halving of the unit arc
is, for some n, at most any given segment. -/
def ArcCont : Prop := ∀ U V : P, U ≠ V → ∃ n, G.Le L.A (L.hpt ax hup hn n) U V

/-- The dyadic numbers k/2ⁿ (k ≤ 2ⁿ) whose graduation point is not farther from a than x. -/
def aSetL (X : P) : Set ℝ :=
  {r | ∃ n k : ℕ, r = (k : ℝ) / 2 ^ n ∧ k ≤ 2 ^ n ∧ G.Le L.A (L.g ax hup hn n k) L.A X}

/-- **The measure of the arc ax**, in units of the arc ae (for x up to e). -/
noncomputable def alen (X : P) : ℝ := sSup (L.aSetL ax hup hn X)

theorem zero_mem_aSetL (X : P) : (0 : ℝ) ∈ L.aSetL ax hup hn X :=
  ⟨0, 0, by simp, Nat.zero_le _, le_zero ax.h3 ax.h4 ax.h6 ax.h7 _ _ _⟩

theorem aSetL_le_one (X : P) : ∀ r ∈ L.aSetL ax hup hn X, r ≤ 1 := by
  rintro r ⟨n, k, rfl, hk, -⟩
  have hk' : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
  rw [div_le_one (by positivity)]
  exact hk'

theorem le_alen {X : P} {r : ℝ} (h : r ∈ L.aSetL ax hup hn X) : r ≤ L.alen ax hup hn X :=
  le_csSup ⟨1, L.aSetL_le_one ax hup hn X⟩ h

theorem alen_nonneg (X : P) : 0 ≤ L.alen ax hup hn X := L.le_alen ax hup hn (L.zero_mem_aSetL ax hup hn X)

theorem alen_le_one (X : P) : L.alen ax hup hn X ≤ 1 :=
  csSup_le ⟨0, L.zero_mem_aSetL ax hup hn X⟩ (L.aSetL_le_one ax hup hn X)

/-- **A farther point has the larger arc.** -/
theorem alen_mono {X Y : P} (l : G.Le L.A X L.A Y) : L.alen ax hup hn X ≤ L.alen ax hup hn Y := by
  refine csSup_le_csSup ⟨1, L.aSetL_le_one ax hup hn Y⟩ ⟨0, L.zero_mem_aSetL ax hup hn X⟩ ?_
  rintro r ⟨n, k, hr, hk, l'⟩
  exact ⟨n, k, hr, hk, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l' l⟩

include hup hn in
/-- The end of the unit arc is the point 2ⁿ of every level. -/
theorem g_unit (n : ℕ) : L.g ax hup hn n (2 ^ n) = L.E := by
  have h := L.grad_scale ax hup hn 0 n 1
  rw [Nat.zero_add, Nat.mul_one] at h
  exact h

include hup hn in
/-- **The graduation points have their dyadic measure**: alen (point k of level n) = k/2ⁿ for
k ≤ 2ⁿ (compare at a common level: `grad_scale`, `grad_le_iff`). -/
theorem alen_grad {n k : ℕ} (hk : k ≤ 2 ^ n) : L.alen ax hup hn (L.g ax hup hn n k) = k / 2 ^ n := by
  refine _root_.le_antisymm (csSup_le ⟨0, L.zero_mem_aSetL ax hup hn _⟩ ?_)
    (L.le_alen ax hup hn ⟨n, k, rfl, hk, le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _⟩)
  rintro r ⟨n', k', rfl, -, l⟩
  have e₁ := L.grad_scale ax hup hn n' n k'
  have e₂ := L.grad_scale ax hup hn n n' k
  rw [Nat.add_comm n n'] at e₂
  rw [← e₁, ← e₂, L.grad_le_iff ax hup hn] at l
  have key : (2 : ℝ) ^ n * k' ≤ 2 ^ n' * k := by exact_mod_cast l
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_comm ((2 : ℝ) ^ n) (k' : ℝ), mul_comm ((2 : ℝ) ^ n') (k : ℝ)]

include hup hn in
/-- **The unit arc measures 1.** -/
theorem alen_unit : L.alen ax hup hn L.E = 1 := by
  have h := L.alen_grad ax hup hn (n := 0) (k := 1) (by norm_num)
  rw [show L.g ax hup hn 0 1 = L.E from rfl] at h
  rw [h]
  norm_num

include hup hn in
/-- **Under arc continuity, every arc from a to another point has positive measure.** -/
theorem alen_pos (hc : L.ArcCont ax hup hn) {X : P} (hX : X ≠ L.A) : 0 < L.alen ax hup hn X := by
  obtain ⟨n, l⟩ := hc L.A X (Ne.symm hX)
  have m : (1 : ℝ) / 2 ^ n ∈ L.aSetL ax hup hn X :=
    ⟨n, 1, by norm_num, Nat.one_le_pow _ _ (by norm_num), l⟩
  exact lt_of_lt_of_le (by positivity) (L.le_alen ax hup hn m)

/-! ### Order along L, for any points -/

/-- The axis of a point x ≠ a of L corresponds to am. -/
theorem corr_of_ne {X : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hXA : X ≠ L.A) :
    G.Corr X (L.axis ax X) L.A L.M := by
  rcases (L.axis_spec ax hX).1 with ⟨e, -⟩ | c
  · exact absurd e hXA
  · exact c

include hup hn in
/-- Of two points p₁, p₂ of L, with the ray ap₂ inside the angle p₁am: either the chord ap₂
crosses the axis of p₁, or a and p₁ lie on opposite sides of the axis of p₂.  (The ray ap₂ meets
the axis of p₁, as am ∥ p₁n₁; if beyond p₂, the axis of p₂ separates a from that point, and
the whole axis of p₁ lies on p₁'s side of it.) -/
theorem one_side {P1 P2 : P} (h1 : G.LCurve L.A L.M L.P0 L.Q0 P1) (h2 : G.LCurve L.A L.M L.P0 L.Q0 P2)
    (hA1 : P1 ≠ L.A) (hA2 : P2 ≠ L.A) (h12 : P1 ≠ P2) (inA : G.InAngle P2 P1 L.A L.M)
    (nP2 : ¬ G.Col L.A L.M P2) :
    G.TS P1 (L.axis ax P1) L.A P2 ∨ G.TS P2 (L.axis ax P2) L.A P1 := by
  have cperm : ∀ {U V W : P}, G.Col U V W → G.Col U W V := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have c1 := L.corr_of_ne ax h1 hA1
  have sp1 := L.axis_spec ax h1
  have sp2 := L.axis_spec ax h2
  have par := (corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c1).1
  obtain ⟨Z, rA, rP⟩ := par.2.2.2 P2 inA (fun o => nP2 (cperm (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o)))
  have cZ1 : G.Col P1 (L.axis ax P1) Z := by
    rcases rP with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
    · exact cperm (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o)
  have nA1 := L.not_on_axis ax hup hn (L.A_L) h1 (Ne.symm hA1)
  have n21 := L.not_on_axis ax hup hn h2 h1 (Ne.symm h12)
  rcases rA with e | oZ
  · exact absurd (by rw [← e]; exact cZ1) nA1
  rcases oZ.2.2 with b | b
  · exact Or.inl ⟨nA1, n21, Z, cZ1, b⟩
  · right
    have c21 := L.axis_corr ax hup hn h1 h2 h12
    have n2A := L.not_on_axis ax hup hn (L.A_L) h2 (Ne.symm hA2)
    have n2P1 := L.not_on_axis ax hup hn h1 h2 h12
    have disj : ∀ W, G.Col P2 (L.axis ax P2) W → G.Col P1 (L.axis ax P1) W → False := fun W k k' =>
      par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ h1.2 sp1.2.2 h2.2 c21.1 k k'
    have n2Z : ¬ G.Col P2 (L.axis ax P2) Z := fun k => disj Z k cZ1
    have tsAZ : G.TS P2 (L.axis ax P2) L.A Z :=
      ⟨n2A, n2Z, P2, Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)), b⟩
    have hZ0 : G.Cong Z L.P0 Z L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cZ1 sp1.2.1 h1.2 sp1.2.2
    have osZP1 : G.OS P2 (L.axis ax P2) Z P1 := by
      by_cases hZP : Z = P1
      · rw [hZP]; exact os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n2P1
      rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ h2.2 sp2.2.2 hZ0 h1.2 n2Z n2P1 with t | o
      · exfalso
        obtain ⟨-, -, W, cW, bW⟩ := t
        exact disj W cW (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hZP) (cperm cZ1) (Or.inr (Or.inl bW)))
      · exact o
    exact ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 tsAZ) osZP1)

include hup hn in
/-- **Of two points of L on one side of am, one lies beyond the other's axis (seen from a).**
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem order_cases {P1 P2 : P} (h1 : G.LCurve L.A L.M L.P0 L.Q0 P1) (h2 : G.LCurve L.A L.M L.P0 L.Q0 P2)
    (hA1 : P1 ≠ L.A) (hA2 : P2 ≠ L.A) (h12 : P1 ≠ P2) (os : G.OS L.A L.M P1 P2) :
    G.TS P1 (L.axis ax P1) L.A P2 ∨ G.TS P2 (L.axis ax P2) L.A P1 := by
  have n1 := (L.corr_of_ne ax h1 hA1).1.1
  have n2 := (L.corr_of_ne ax h2 hA2).1.1
  have nA1 := L.not_on_axis ax hup hn (L.A_L) h1 (Ne.symm hA1)
  have nA2 := L.not_on_axis ax hup hn (L.A_L) h2 (Ne.symm hA2)
  rcases os_inangle3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hM L.hA h1.2 h2.2 n1 n2 os with o | i | i
  · rcases o.2.2 with b | b
    · exact Or.inl ⟨nA1, L.not_on_axis ax hup hn h2 h1 (Ne.symm h12), P1,
        Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)), b⟩
    · exact Or.inr ⟨nA2, L.not_on_axis ax hup hn h1 h2 h12, P2,
        Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)), b⟩
  · exact (L.one_side ax hup hn h2 h1 hA2 hA1 (Ne.symm h12)
      (inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 i) n1).symm
  · exact L.one_side ax hup hn h1 h2 hA1 hA2 h12 (inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 i) n2

include hup in
/-- A point beyond the axis of x (seen from a) is on x's side of am. -/
theorem beyond_os {X Y : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hXA : X ≠ L.A)
    (ts : G.TS X (L.axis ax X) L.A Y) : G.OS L.A L.M X Y := by
  have cperm : ∀ {U V W : P}, G.Col U V W → G.Col U W V := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have c := L.corr_of_ne ax hX hXA
  have sp := L.axis_spec ax hX
  obtain ⟨nA, -, T, cT, bT⟩ := ts
  have disj : ∀ W, G.Col X (L.axis ax X) W → G.Col L.A L.M W → False := fun W k k' =>
    par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hA L.hM hX.2 c.1 k k'
  have nT : ¬ G.Col L.A L.M T := fun k => disj T cT k
  have nX : ¬ G.Col L.A L.M X := c.1.1
  have hT0 : G.Cong T L.P0 T L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT sp.2.1 hX.2 sp.2.2
  have osXT : G.OS L.A L.M X T := by
    by_cases hXT : X = T
    · rw [← hXT]; exact os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nX
    rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hA L.hM hX.2 hT0 nX nT with t | o
    · exfalso
      obtain ⟨-, -, W, cW, bW⟩ := t
      exact disj W (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXT (cperm cT) (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bW)))) cW
    · exact o
  have hTA : T ≠ L.A := fun e => nA (by rw [← e]; exact cT)
  have hYA : Y ≠ L.A := fun e => by
    rw [e] at bT
    exact hTA (ax.h6 _ _ bT).symm
  have oTY : G.Out L.A T Y := ⟨hTA, hYA, Or.inl bT⟩
  exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 osXT (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nT) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) oTY)

include hup hn in
/-- **The whole graduation (beyond a) lies on one side of am**, the side of its first point. -/
theorem grad_os (n : ℕ) : ∀ k, 0 < k → G.OS L.A L.M (L.g ax hup hn n 1) (L.g ax hup hn n k) := by
  intro k hk
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (L.corr_of_ne ax (L.hpt_spec ax hup hn n).1 (L.hpt_spec ax hup hn n).2).1.1
    obtain ⟨hXA, ts⟩ := L.grad_ts ax hup hn n k hk0
    exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ih hk0) (L.beyond_os ax hup (L.g_L ax hup hn n k).1 hXA ts)

/-! ### Carrying keeps the order -/

include hup hn in
/-- **The axis of a carried point**: for x ≠ a on L, the carried point k (on L′, c between a and
m) has an axis kn′ ≏ cm lying on the axis line of x (`par_tgt3`, `omega_on_line`). -/
theorem carry_axis {C X : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hXA : X ≠ L.A) :
    ∃ N', G.Corr (L.carry ax C X) N' C L.M ∧ G.Col X (L.axis ax X) (L.carry ax C X) ∧
      G.Col X (L.axis ax X) N' ∧ L.carry ax C X ≠ N' := by
  have cperm : ∀ {U V W : P}, G.Col U V W → G.Col U W V := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have cX := L.corr_of_ne ax hX hXA
  have s := L.carry_spec ax hX (Ne.symm hCA)
  have hK := L.carry_L ax hup hn bC hCA hCM hX
  have cK : G.Col X (L.axis ax X) (L.carry ax C X) := cperm (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 s.1)
  have hC0 : G.Cong C L.P0 C L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) L.hAM L.hA L.hM
  rcases hK.1 with e | ⟨N', c⟩
  · exfalso
    rw [e] at cK
    exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hA L.hM hX.2 cX.1 cK (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC)))
  have pA := par_tgt3 ax hup L.hPQ L.hA hC0 L.hM hK.2 c.1 bC (Ne.symm L.hAM) (Ne.symm hCM)
  exact ⟨N', c, cK, omega_on_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cX.1 cK pA, Ne.symm c.1.2.1⟩

include hup hn in
/-- **Carrying keeps "beyond"**: if p₂ lies beyond the axis of p₁ (seen from a), the carried
points satisfy c·k₁ < c·k₂.  (Both carried points keep their axis lines; c stays on a's side of
the axis line of p₁ and k₂ on p₂'s side, since parallel lines do not meet; then `chord_grows3`
on L′.)  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem carry_lt {C P1 P2 : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (h1 : G.LCurve L.A L.M L.P0 L.Q0 P1) (h2 : G.LCurve L.A L.M L.P0 L.Q0 P2)
    (hA1 : P1 ≠ L.A) (hA2 : P2 ≠ L.A) (ts : G.TS P1 (L.axis ax P1) L.A P2) :
    G.Lt C (L.carry ax C P1) C (L.carry ax C P2) := by
  have cperm : ∀ {U V W : P}, G.Col U V W → G.Col U W V := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have h12 : P1 ≠ P2 := fun e => by
    obtain ⟨-, n2, -⟩ := ts
    rw [← e] at n2
    exact n2 (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have sp1 := L.axis_spec ax h1
  have sp2 := L.axis_spec ax h2
  have c1 := L.corr_of_ne ax h1 hA1
  have c21 := L.axis_corr ax hup hn h1 h2 h12
  obtain ⟨N1, k1, cK1, cN1, hKN1⟩ := L.carry_axis ax hup hn bC hCA hCM h1 hA1
  obtain ⟨N2, k2, cK2, cN2, hKN2⟩ := L.carry_axis ax hup hn bC hCA hCM h2 hA2
  have hC0 : G.Cong C L.P0 C L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) L.hAM L.hA L.hM
  have hK1 := L.carry_L ax hup hn bC hCA hCM h1
  have hK2 := L.carry_L ax hup hn bC hCA hCM h2
  have hN1 : G.Cong N1 L.P0 N1 L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cN1 sp1.2.1 h1.2 sp1.2.2
  have hN2 : G.Cong N2 L.P0 N2 L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cN2 sp2.2.1 h2.2 sp2.2.2
  have disj1 : ∀ W, G.Col P1 (L.axis ax P1) W → G.Col L.A L.M W → False := fun W k k' =>
    par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hA L.hM h1.2 c1.1 k k'
  have disj12 : ∀ W, G.Col P2 (L.axis ax P2) W → G.Col P1 (L.axis ax P1) W → False := fun W k k' =>
    par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ h1.2 sp1.2.2 h2.2 c21.1 k k'
  have nA := ts.1
  have nP2 := ts.2.1
  have nC : ¬ G.Col P1 (L.axis ax P1) C := fun k => disj1 C k (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC)))
  have nK2 : ¬ G.Col P1 (L.axis ax P1) (L.carry ax C P2) := fun k => disj12 _ cK2 k
  -- c on a's side, k₂ on p₂'s side of the axis line of p₁
  have osCA : G.OS P1 (L.axis ax P1) C L.A := by
    rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ h1.2 sp1.2.2 hC0 L.hA nC nA with t | o
    · exfalso
      obtain ⟨-, -, W, cW, bW⟩ := t
      exact disj1 W cW (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hCA) (Or.inl bC) (Or.inr (Or.inl bW)))
    · exact o
  have osKP : G.OS P1 (L.axis ax P1) (L.carry ax C P2) P2 := by
    by_cases hKP : L.carry ax C P2 = P2
    · rw [hKP]; exact os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nP2
    rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ h1.2 sp1.2.2 hK2.2 h2.2 nK2 nP2 with t | o
    · exfalso
      obtain ⟨-, -, W, cW, bW⟩ := t
      exact disj12 W (col_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hKP) (cperm cK2) (Or.inr (Or.inl bW))) cW
    · exact o
  have tsCP : G.TS P1 (L.axis ax P1) C P2 := l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ts (os_symm osCA)
  have tsCK : G.TS P1 (L.axis ax P1) C (L.carry ax C P2) :=
    ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 tsCP) (os_symm osKP))
  have tsL := ts_sameline ax sp1.2.1 hKN1 cK1 cN1 tsCK
  -- the carried axes correspond
  have cKP2 : G.Col (L.carry ax C P2) N2 P2 := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 sp2.2.1 cK2 cN2 (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have cKn2 : G.Col (L.carry ax C P2) N2 (L.axis ax P2) := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 sp2.2.1 cK2 cN2 (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  have nK21 : ¬ G.Col (L.carry ax C P2) N2 (L.carry ax C P1) := fun k =>
    disj12 _ (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hKN2 cKP2 cKn2 k) cK1
  have k21 := bolyai_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn k2 k1 nK21
  exact chord_grows3 ax hup L.hPQ hC0 L.hM hK1.2 hN1 hK2.2 hN2 k1 k21 tsL

/-! ### §23: corresponding arcs have one ratio -/

omit ax in
/-- The points of L on e's side of am, together with a. -/
def Side (X : P) : Prop := G.LCurve L.A L.M L.P0 L.Q0 X ∧ (X = L.A ∨ G.OS L.A L.M L.E X)

include hup hn in
/-- **Two points of L on e's side compare the same way before and after carrying**: the chords
from a and the carried chords from c are ordered alike (`order_cases`, `chord_grows3`,
`carry_lt`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem side_order {C P1 P2 : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (s1 : L.Side P1) (s2 : L.Side P2) (h12 : P1 ≠ P2) :
    (G.Lt L.A P1 L.A P2 ∧ G.Lt C (L.carry ax C P1) C (L.carry ax C P2)) ∨
    (G.Lt L.A P2 L.A P1 ∧ G.Lt C (L.carry ax C P2) C (L.carry ax C P1)) := by
  have colC : G.Col L.A L.M C := Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))
  have fromA : ∀ {X : P}, G.LCurve L.A L.M L.P0 L.Q0 X → X ≠ L.A →
      G.Lt L.A L.A L.A X ∧ G.Lt C (L.carry ax C L.A) C (L.carry ax C X) := by
    intro X hX hXA
    obtain ⟨-, -, cK, -, -⟩ := L.carry_axis ax hup hn bC hCA hCM hX hXA
    have hKC : L.carry ax C X ≠ C := fun e => by
      rw [e] at cK
      exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hA L.hM hX.2
        (L.corr_of_ne ax hX hXA).1 cK colC
    rw [L.carry_A ax bC hCA]
    exact ⟨⟨le_zero ax.h3 ax.h4 ax.h6 ax.h7 _ _ _, fun c => hXA (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c)).symm⟩,
      ⟨le_zero ax.h3 ax.h4 ax.h6 ax.h7 _ _ _, fun c => hKC (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c)).symm⟩⟩
  obtain ⟨h1, e1⟩ := s1
  obtain ⟨h2, e2⟩ := s2
  by_cases hA1 : P1 = L.A
  · subst hA1
    exact Or.inl (fromA h2 (Ne.symm h12))
  by_cases hA2 : P2 = L.A
  · subst hA2
    exact Or.inr (fromA h1 h12)
  have os : G.OS L.A L.M P1 P2 := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (os_symm (e1.resolve_left hA1)) (e2.resolve_left hA2)
  rcases L.order_cases ax hup hn h1 h2 hA1 hA2 h12 os with t | t
  · exact Or.inl ⟨chord_grows3 ax hup L.hPQ L.hA L.hM h1.2 (L.axis_spec ax h1).2.2 h2.2
      (L.axis_spec ax h2).2.2 (L.corr_of_ne ax h1 hA1) (L.axis_corr ax hup hn h1 h2 h12) t,
      L.carry_lt ax hup hn bC hCA hCM h1 h2 hA1 hA2 t⟩
  · exact Or.inr ⟨chord_grows3 ax hup L.hPQ L.hA L.hM h2.2 (L.axis_spec ax h2).2.2 h1.2
      (L.axis_spec ax h1).2.2 (L.corr_of_ne ax h2 hA2) (L.axis_corr ax hup hn h2 h1 (Ne.symm h12)) t,
      L.carry_lt ax hup hn bC hCA hCM h2 h1 hA2 hA1 t⟩

include hup hn in
/-- **Carrying keeps the comparison of chords, both ways**: for points of L on e's side,
a·p₁ ≤ a·p₂ iff c·k₁ ≤ c·k₂.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem carry_le_iff {C P1 P2 : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (s1 : L.Side P1) (s2 : L.Side P2) :
    G.Le L.A P1 L.A P2 ↔ G.Le C (L.carry ax C P1) C (L.carry ax C P2) := by
  by_cases h12 : P1 = P2
  · subst h12
    exact ⟨fun _ => le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _, fun _ => le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _⟩
  rcases L.side_order ax hup hn bC hCA hCM s1 s2 h12 with ⟨l, l'⟩ | ⟨l, l'⟩
  · exact ⟨fun _ => l'.1, fun _ => l.1⟩
  · exact ⟨fun k => absurd (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l.1 k) l.2,
      fun k => absurd (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l'.1 k) l'.2⟩

include hup hn in
/-- The graduation lies on e's side (e is the point 2ⁿ of every level: `g_unit`, `grad_os`). -/
theorem grad_side (n k : ℕ) : L.Side (L.g ax hup hn n k) := by
  refine ⟨(L.g_L ax hup hn n k).1, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl rfl
  · have hE := L.grad_os ax hup hn n (2 ^ n) (by positivity)
    rw [L.g_unit ax hup hn n] at hE
    exact Or.inr (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm hE)
      (L.grad_os ax hup hn n k hk))

/-- The unit end e is on its own side. -/
theorem E_side : L.Side L.E :=
  ⟨L.hE, Or.inr (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (L.corr_of_ne ax L.hE L.hEA).1.1)⟩

/-- The dyadic numbers k/2ⁿ (k ≤ 2ⁿ) whose carried graduation point is not farther from c than y:
the graduation of L′ carried over from L. -/
def aSetC (C Y : P) : Set ℝ :=
  {r | ∃ n k : ℕ, r = (k : ℝ) / 2 ^ n ∧ k ≤ 2 ^ n ∧ G.Le C (L.carry ax C (L.g ax hup hn n k)) C Y}

/-- **The measure of the arc cy of L′**, in units of the carried unit arc c·κe. -/
noncomputable def alenC (C Y : P) : ℝ := sSup (L.aSetC ax hup hn C Y)

include hup hn in
/-- **Bolyai's §23, the ratio of corresponding arcs.**  For c between a and m and x on L (on e's
side), the carried arc c·κx of L′, measured in the carried unit arc, has the same measure as the
arc ax of L in the unit arc ae.  So corresponding arcs of L and L′ stand in one fixed ratio.  No
continuity hypothesis is used.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_23_ratio {C X : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (sX : L.Side X) : L.alenC ax hup hn C (L.carry ax C X) = L.alen ax hup hn X := by
  show sSup (L.aSetC ax hup hn C (L.carry ax C X)) = sSup (L.aSetL ax hup hn X)
  congr 1
  ext r
  constructor
  · rintro ⟨n, k, hr, hk, l⟩
    exact ⟨n, k, hr, hk, (L.carry_le_iff ax hup hn bC hCA hCM (L.grad_side ax hup hn n k) sX).2 l⟩
  · rintro ⟨n, k, hr, hk, l⟩
    exact ⟨n, k, hr, hk, (L.carry_le_iff ax hup hn bC hCA hCM (L.grad_side ax hup hn n k) sX).1 l⟩

include hup hn in
/-- **The carried unit arc measures 1.** -/
theorem alenC_unit {C : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M) :
    L.alenC ax hup hn C (L.carry ax C L.E) = 1 := by
  rw [L.bolyai_23_ratio ax hup hn bC hCA hCM (L.E_side ax), L.alen_unit ax hup hn]

/-! ### §24: carrying composes -/

include hup hn in
/-- A carried point of x ≠ a is not c: it lies on the axis line of x, which misses am. -/
theorem carry_ne {C X : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hXA : X ≠ L.A) : L.carry ax C X ≠ C := by
  obtain ⟨-, -, cK, -, -⟩ := L.carry_axis ax hup hn bC hCA hCM hX hXA
  intro e
  rw [e] at cK
  exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hA L.hM hX.2
    (L.corr_of_ne ax hX hXA).1 cK (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC)))

/-- **L′ as a frame of its own** (§22): L of cm in the same plane, with the carried unit end κe. -/
noncomputable def shift (C : P) (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M) :
    G.LFrame where
  A := C
  M := L.M
  P0 := L.P0
  Q0 := L.Q0
  E := L.carry ax C L.E
  hPQ := L.hPQ
  hAM := hCM
  hA := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) L.hAM L.hA L.hM
  hM := L.hM
  hE := L.carry_L ax hup hn bC hCA hCM L.hE
  hEA := L.carry_ne ax hup hn bC hCA hCM L.hE L.hEA

include hup hn in
/-- **Carrying composes** (§24: "x = ac = cg = gh …, cd ∥ gk ∥ hl"): carrying L to L′ by ac and
then L′ on by cg is carrying L by ag.  The parallel to cm from the carried point d runs along the
axis line of x, beyond d (`corr_shift`, `omega_unique`), so the two steps add up on one ray.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem carry_comp {C C2 X : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (bG : G.Bet C C2 L.M) (hGC : C2 ≠ C) (hX : G.LCurve L.A L.M L.P0 L.Q0 X) :
    (L.shift ax hup hn C bC hCA hCM).carry ax C2 (L.carry ax C X) = L.carry ax C2 X := by
  have bAC2 : G.Bet L.A C C2 := bet_inner_trans ax.h3 ax.h4 ax.h6 ax.h7 bC bG
  have bA2 : G.Bet L.A C2 L.M :=
    bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 bAC2 bG (Ne.symm hGC)
  have h2A : C2 ≠ L.A := fun e => by
    rw [e] at bAC2
    exact hCA (ax.h6 _ _ bAC2).symm
  by_cases hXA : X = L.A
  · subst hXA
    rw [L.carry_A ax bC hCA, L.carry_A ax bA2 h2A]
    exact (L.shift ax hup hn C bC hCA hCM).carry_A ax bG hGC
  have cX := L.corr_of_ne ax hX hXA
  have s := L.carry_spec ax hX (Ne.symm hCA)
  have hD := L.carry_L ax hup hn bC hCA hCM hX
  have hDC := L.carry_ne ax hup hn bC hCA hCM hX hXA
  have hXD : X ≠ L.carry ax C X := fun e => by
    have c := s.2
    rw [← e] at c
    exact hCA (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c)).symm
  obtain ⟨N1, c1, -, b1⟩ := corr_shift ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn
    cX bC hCA hCM s.1 (cong_symm ax.h1 ax.h2 s.2)
  have c2 : G.Corr (L.carry ax C X) ((L.shift ax hup hn C bC hCA hCM).axis ax (L.carry ax C X)) C L.M := by
    rcases ((L.shift ax hup hn C bC hCA hCM).axis_spec ax hD).1 with ⟨e, -⟩ | c
    · exact absurd e hDC
    · exact c
  have oN := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn c2.1 c1.1
  have s' := (L.shift ax hup hn C bC hCA hCM).carry_spec ax hD (Ne.symm hGC)
  generalize (L.shift ax hup hn C bC hCA hCM).carry ax C2 (L.carry ax C X) = K at s' ⊢
  have oK := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 s'.1 oN
  have bK : G.Bet X (L.carry ax C X) K := bet_symm ax.h3 ax.h4 ax.h6 ax.h7
    (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm oK) (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b1))
  have eK : G.Cong X K L.A C2 := seg_add ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 bK bAC2 s.2 s'.2
  have hKX : K ≠ X := fun e => by
    rw [e] at bK
    exact hXD (ax.h6 _ _ bK)
  have oXK : G.Out X K (L.axis ax X) :=
    out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hKX, Ne.symm hXD, Or.inr bK⟩ s.1
  have s2 := L.carry_spec ax hX (Ne.symm h2A)
  exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oXK (out_symm s2.1))
    (cong_trans ax.h1 ax.h2 eK (cong_symm ax.h1 ax.h2 s2.2))

omit ax in
/-- Two frames with the same points are the same frame. -/
theorem ext_pts {L1 L2 : G.LFrame} (hA : L1.A = L2.A) (hM : L1.M = L2.M) (hP : L1.P0 = L2.P0)
    (hQ : L1.Q0 = L2.Q0) (hE : L1.E = L2.E) : L1 = L2 := by
  rcases L1 with ⟨a1, m1, p1, q1, e1, _, _, _, _, _, _⟩
  rcases L2 with ⟨a2, m2, p2, q2, e2, _, _, _, _, _, _⟩
  change a1 = a2 at hA
  change m1 = m2 at hM
  change p1 = p2 at hP
  change q1 = q2 at hQ
  change e1 = e2 at hE
  subst hA hM hP hQ hE
  rfl

include hup hn in
/-- **The frames compose**: L′ (by ac) carried on by cg is L carried by ag — the same L-line with
the same unit end.  So the chain L, L′, L″, … of §24 ("cd ∥ gk ∥ hl") is one family of frames.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem shift_shift {C C2 : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (bG : G.Bet C C2 L.M) (hGC : C2 ≠ C) (hGM : C2 ≠ L.M) (bA2 : G.Bet L.A C2 L.M) (h2A : C2 ≠ L.A) :
    (L.shift ax hup hn C bC hCA hCM).shift ax hup hn C2 bG hGC hGM = L.shift ax hup hn C2 bA2 h2A hGM :=
  ext_pts rfl rfl rfl rfl (L.carry_comp ax hup hn bC hCA hCM bG hGC L.hE)


/-! ### §24: a unit on L′ congruent to the unit of L -/

include hup hn in
/-- On L′ (c between a and m) there is a unit end e′ with ce′ ≡ ae, on e's side of am. -/
theorem unit_exists {C : P} (bC : G.Bet L.A C L.M) (hCM : C ≠ L.M) :
    ∃ E', G.LCurve C L.M L.P0 L.Q0 E' ∧ E' ≠ C ∧ G.Cong C E' L.A L.E ∧ G.OS C L.M E' L.E := by
  have hC0 : G.Cong C L.P0 C L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) L.hAM L.hA L.hM
  obtain ⟨E', V, h0, e, c, os⟩ := unit_copy ax hup hn hC0 L.hM L.hE.2 (L.corr_of_ne ax L.hE L.hEA) bC hCM
  have nC : ¬ G.Col C L.M E' := by
    obtain ⟨_, t, -⟩ := os
    exact t.1
  exact ⟨E', ⟨Or.inr ⟨V, c⟩, h0⟩,
    fun k => nC (by rw [k]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))), e, os⟩

/-- The chosen unit end e′ on L′. -/
noncomputable def unitPt (C : P) (bC : G.Bet L.A C L.M) (hCM : C ≠ L.M) : P :=
  Classical.choose (L.unit_exists ax hup hn bC hCM)

theorem unitPt_spec {C : P} (bC : G.Bet L.A C L.M) (hCM : C ≠ L.M) :
    G.LCurve C L.M L.P0 L.Q0 (L.unitPt ax hup hn C bC hCM) ∧ L.unitPt ax hup hn C bC hCM ≠ C ∧
      G.Cong C (L.unitPt ax hup hn C bC hCM) L.A L.E ∧ G.OS C L.M (L.unitPt ax hup hn C bC hCM) L.E :=
  Classical.choose_spec (L.unit_exists ax hup hn bC hCM)

/-- **L′ with a unit congruent to ae**: the frame in which carried arcs are compared with the
arcs of L (Bolyai's X = ab : cd). -/
noncomputable def shiftU (C : P) (bC : G.Bet L.A C L.M) (hCM : C ≠ L.M) : G.LFrame where
  A := C
  M := L.M
  P0 := L.P0
  Q0 := L.Q0
  E := L.unitPt ax hup hn C bC hCM
  hPQ := L.hPQ
  hAM := hCM
  hA := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) L.hAM L.hA L.hM
  hM := L.hM
  hE := (L.unitPt_spec ax hup hn bC hCM).1
  hEA := (L.unitPt_spec ax hup hn bC hCM).2.1


/-! ### §24: carrying never lengthens a chord (X ≥ 1) -/

include hup hn in
/-- **Carrying never lengthens the chord from a** (§24, "X = 1 in Σ, X > 1 in S", in chord form):
for x on L and c between a and m, c·κx ≤ a·x (`par_chord3`, with the axis of x).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem carry_chord_le {C X : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (hX : G.LCurve L.A L.M L.P0 L.Q0 X) : G.Le C (L.carry ax C X) L.A X := by
  by_cases hXA : X = L.A
  · subst hXA
    rw [L.carry_A ax bC hCA]
    exact le_zero ax.h3 ax.h4 ax.h6 ax.h7 _ _ _
  have sp := L.axis_spec ax hX
  have s := L.carry_spec ax hX (Ne.symm hCA)
  have hC0 : G.Cong C L.P0 C L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) L.hAM L.hA L.hM
  have l := par_chord3 ax hup L.hPQ L.hA L.hM hX.2 sp.2.2 hC0 (L.carry_L ax hup hn bC hCA hCM hX).2
    (L.corr_of_ne ax hX hXA).1 bC hCA hCM s.1 s.2
  exact le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l
    (cong_refl ax.h1 ax.h2 _ _) (ax.h1 _ _)


include hup hn in
/-- **The carried unit end lies on the congruent unit arc of L′**: κe is on e′'s side of cm (the
axis line of e never meets am), and c·κe ≤ c·e′ (`carry_chord_le`, ce′ ≡ ae).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem carry_E_in_unit {C : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M) :
    (L.shiftU ax hup hn C bC hCM).Side (L.carry ax C L.E) ∧
      G.Le C (L.carry ax C L.E) C (L.unitPt ax hup hn C bC hCM) := by
  have cperm : ∀ {U V W : P}, G.Col U V W → G.Col U W V := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have cE := L.corr_of_ne ax L.hE L.hEA
  have s := L.carry_spec ax L.hE (Ne.symm hCA)
  have u := L.unitPt_spec ax hup hn bC hCM
  have hC0 : G.Cong C L.P0 C L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) L.hAM L.hA L.hM
  have hK := L.carry_L ax hup hn bC hCA hCM L.hE
  have toAM : ∀ {W : P}, G.Col C L.M W → G.Col L.A L.M W := fun k =>
    col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM (Or.inr (Or.inr bC))
      (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) k
  have cK : G.Col L.E (L.axis ax L.E) (L.carry ax C L.E) := cperm (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 s.1)
  have disj : ∀ W, G.Col L.E (L.axis ax L.E) W → G.Col L.A L.M W → False := fun W k k' =>
    par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hA L.hM L.hE.2 cE.1 k k'
  have nK : ¬ G.Col C L.M (L.carry ax C L.E) := fun k => disj _ cK (toAM k)
  have nE : ¬ G.Col C L.M L.E := fun k => cE.1.1 (toAM k)
  have hKE : L.carry ax C L.E ≠ L.E := s.1.1
  have osKE : G.OS C L.M (L.carry ax C L.E) L.E := by
    rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ hC0 L.hM hK.2 L.hE.2 nK nE with t | o
    · exfalso
      obtain ⟨-, -, T, cT, bT⟩ := t
      exact disj T (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hKE)
        (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 s.1)
        (Or.inr (Or.inl bT))) (toAM cT)
    · exact o
  refine ⟨⟨hK, Or.inr (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u.2.2.2 (os_symm osKE))⟩, ?_⟩
  exact le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (L.carry_chord_le ax hup hn bC hCA hCM L.hE)
    (cong_refl ax.h1 ax.h2 _ _) (cong_symm ax.h1 ax.h2 u.2.2.1)

/-- **cd : ab for the distance ac** (§23–§24): the carried unit arc c·κe, measured in the unit
ce′ ≡ ae of L′.  (`carry_E_in_unit`: κe lies on that unit arc, so the measure is genuine and
not cut off at 1.)  Bolyai's X is its reciprocal. -/
noncomputable def ratio (C : P) (bC : G.Bet L.A C L.M) (hCM : C ≠ L.M) : ℝ :=
  (L.shiftU ax hup hn C bC hCM).alen ax hup hn (L.carry ax C L.E)

/-- **Bolyai's X** = ab : cd, for the distance x = ac (§23). -/
noncomputable def bigX (C : P) (bC : G.Bet L.A C L.M) (hCM : C ≠ L.M) : ℝ :=
  1 / L.ratio ax hup hn C bC hCM

theorem ratio_le_one {C : P} (bC : G.Bet L.A C L.M) (hCM : C ≠ L.M) :
    L.ratio ax hup hn C bC hCM ≤ 1 :=
  (L.shiftU ax hup hn C bC hCM).alen_le_one ax hup hn _

include hup hn in
/-- cd is a positive arc, under arc continuity on L′ (`alen_pos`). -/
theorem ratio_pos {C : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (hc : (L.shiftU ax hup hn C bC hCM).ArcCont ax hup hn) : 0 < L.ratio ax hup hn C bC hCM :=
  (L.shiftU ax hup hn C bC hCM).alen_pos ax hup hn hc (L.carry_ne ax hup hn bC hCA hCM L.hE L.hEA)

include hup hn in
/-- **X ≥ 1** (§24: "in Σ, X = 1; in S, X > 1"), under arc continuity on L′. -/
theorem bigX_ge_one {C : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (hc : (L.shiftU ax hup hn C bC hCM).ArcCont ax hup hn) : 1 ≤ L.bigX ax hup hn C bC hCM := by
  have hp := L.ratio_pos ax hup hn bC hCA hCM hc
  show 1 ≤ 1 / L.ratio ax hup hn C bC hCM
  rw [le_div_iff₀ hp, one_mul]
  exact L.ratio_le_one ax hup hn bC hCM


/-! ### §24: X = 1 in Σ -/

include hup hn in
/-- Two points of L on e's side at the same distance from a coincide (`order_cases`,
`chord_grows3`). -/
theorem side_cong_eq {P1 P2 : P} (s1 : L.Side P1) (s2 : L.Side P2) (e : G.Cong L.A P1 L.A P2) :
    P1 = P2 := by
  by_contra h12
  obtain ⟨h1, e1⟩ := s1
  obtain ⟨h2, e2⟩ := s2
  by_cases hA1 : P1 = L.A
  · subst hA1
    exact h12 (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 e))
  by_cases hA2 : P2 = L.A
  · subst hA2
    exact h12 (ax.h3 _ _ _ e).symm
  have os : G.OS L.A L.M P1 P2 := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (os_symm (e1.resolve_left hA1)) (e2.resolve_left hA2)
  rcases L.order_cases ax hup hn h1 h2 hA1 hA2 h12 os with t | t
  · exact (chord_grows3 ax hup L.hPQ L.hA L.hM h1.2 (L.axis_spec ax h1).2.2 h2.2
      (L.axis_spec ax h2).2.2 (L.corr_of_ne ax h1 hA1) (L.axis_corr ax hup hn h1 h2 h12) t).2 e
  · exact (chord_grows3 ax hup L.hPQ L.hA L.hM h2.2 (L.axis_spec ax h2).2.2 h1.2
      (L.axis_spec ax h1).2.2 (L.corr_of_ne ax h2 hA2) (L.axis_corr ax hup hn h2 h1 (Ne.symm h12)) t).2
      (cong_symm ax.h1 ax.h2 e)

include hup hn in
/-- **In Σ the carried unit end is the congruent unit end**: κe = e′.  The pair of parallels at
c and e has angle sum 2R (§13 in space), so c·κe ≡ ae ≡ c·e′ (`sum2R_chord`), and both points are
on e′'s side of cm (`carry_E_in_unit`, `side_cong_eq`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem sigma_carry_E {C : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (hS : G.SigmaPar) : L.carry ax C L.E = L.unitPt ax hup hn C bC hCM := by
  obtain ⟨A0, B0, M0, N0, p0, s0⟩ := hS
  have cE := L.corr_of_ne ax L.hE L.hEA
  have s := L.carry_spec ax L.hE (Ne.symm hCA)
  have u := L.unitPt_spec ax hup hn bC hCM
  have hC0 : G.Cong C L.P0 C L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) L.hAM L.hA L.hM
  have hEC : L.E ≠ C := fun e => cE.1.1 (by rw [e]; exact Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC)))
  have pc := par_fwd3 ax hup L.hPQ L.hA L.hM L.hE.2 hC0 cE.1 bC hCA hCM
  have s2 : G.Sum2R L.E C L.M C L.E (L.axis ax L.E) := sum2R_swap ax hEC
    (bolyai_13_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn p0 s0 pc)
  have eq := sum2R_chord ax bC hCA hCM hEC s.1 s.2 s2
  have e2 : G.Cong C (L.carry ax C L.E) C (L.unitPt ax hup hn C bC hCM) :=
    cong_trans ax.h1 ax.h2 eq (cong_trans ax.h1 ax.h2 (ax.h1 L.E L.A) (cong_symm ax.h1 ax.h2 u.2.2.1))
  exact (L.shiftU ax hup hn C bC hCM).side_cong_eq ax hup hn (L.carry_E_in_unit ax hup hn bC hCA hCM).1
    ((L.shiftU ax hup hn C bC hCM).E_side ax) e2

include hup hn in
/-- **§24: in Σ, X = 1 for every x** ("in Σ pro quovis x esse X = 1").  No continuity
hypothesis.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bigX_sigma {C : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (hS : G.SigmaPar) : L.bigX ax hup hn C bC hCM = 1 := by
  show 1 / (L.shiftU ax hup hn C bC hCM).alen ax hup hn (L.carry ax C L.E) = 1
  rw [L.sigma_carry_E ax hup hn bC hCA hCM hS,
    show L.unitPt ax hup hn C bC hCM = (L.shiftU ax hup hn C bC hCM).E from rfl,
    (L.shiftU ax hup hn C bC hCM).alen_unit ax hup hn]
  norm_num


/-! ### §24: X > 1 in S -/

theorem seg_lt_le {A B C D E F' : P} (h : G.Lt A B C D) (h' : G.Le C D E F') : G.Lt A B E F' :=
  ⟨le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.1 h', fun c => h.2
    (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.1
      (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h' (cong_refl ax.h1 ax.h2 C D) (cong_symm ax.h1 ax.h2 c)))⟩

theorem seg_le_lt {A B C D E F' : P} (h : G.Le A B C D) (h' : G.Lt C D E F') : G.Lt A B E F' :=
  ⟨le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h h'.1, fun c => h'.2
    (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h'.1
      (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h c (cong_refl ax.h1 ax.h2 C D)))⟩

include hup hn in
/-- **The axis of a middle point separates the ends**: for w before y before z on e's side (by
their chords from a), the axis of y separates z from w.  It separates a from z (`order_cases`)
and keeps w on a's side (else `chord_grows3` would put w beyond y).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem between_ts {W Y Z : P} (sW : L.Side W) (sY : L.Side Y) (sZ : L.Side Z)
    (l1 : G.Lt L.A W L.A Y) (l2 : G.Lt L.A Y L.A Z) : G.TS Y (L.axis ax Y) Z W := by
  have hW := sW.1
  have hY := sY.1
  have hZ := sZ.1
  have ne : ∀ {U V : P}, G.Lt L.A U L.A V → V ≠ L.A := fun l e => by
    rw [e] at l
    obtain ⟨_, b, c⟩ := l.1
    rw [← ax.h6 _ _ b] at c
    exact l.2 c
  have hYA := ne l1
  have hZA := ne l2
  have hYZ : Y ≠ Z := fun e => l2.2 (by rw [e]; exact cong_refl ax.h1 ax.h2 _ _)
  have hWY : W ≠ Y := fun e => l1.2 (by rw [e]; exact cong_refl ax.h1 ax.h2 _ _)
  have spY := L.axis_spec ax hY
  have osYZ : G.OS L.A L.M Y Z := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (os_symm (sY.2.resolve_left hYA)) (sZ.2.resolve_left hZA)
  have tsYZ : G.TS Y (L.axis ax Y) L.A Z := by
    rcases L.order_cases ax hup hn hY hZ hYA hZA hYZ osYZ with t | t
    · exact t
    · exfalso
      exact l2.2 (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l2.1
        (chord_grows3 ax hup L.hPQ L.hA L.hM hZ.2 (L.axis_spec ax hZ).2.2 hY.2 spY.2.2
          (L.corr_of_ne ax hZ hZA) (L.axis_corr ax hup hn hZ hY (Ne.symm hYZ)) t).1)
  have tsZW : G.TS Y (L.axis ax Y) Z W := by
    by_cases hWA : W = L.A
    · rw [hWA]
      exact ts_symm ax.h3 ax.h4 ax.h6 ax.h7 tsYZ
    · have nA := L.not_on_axis ax hup hn (L.A_L) hY (Ne.symm hYA)
      have nW := L.not_on_axis ax hup hn hW hY hWY
      rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ hY.2 spY.2.2 L.hA hW.2 nA nW with t | o
      · exfalso
        exact l1.2 (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l1.1
          (chord_grows3 ax hup L.hPQ L.hA L.hM hY.2 spY.2.2 hW.2 (L.axis_spec ax hW).2.2
            (L.corr_of_ne ax hY hYA) (L.axis_corr ax hup hn hY hW (Ne.symm hWY)) t).1)
      · exact ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 tsYZ o)
  exact tsZW

include hup hn in
/-- **Chords from the far end shrink**: for w before y before z on e's side (by their chords
from a), z·y < z·w (`between_ts`, then `chord_grows3` seen from z).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem far_chord_lt {W Y Z : P} (sW : L.Side W) (sY : L.Side Y) (sZ : L.Side Z)
    (l1 : G.Lt L.A W L.A Y) (l2 : G.Lt L.A Y L.A Z) : G.Lt Z Y Z W := by
  have hYZ : Y ≠ Z := fun e => l2.2 (by rw [e]; exact cong_refl ax.h1 ax.h2 _ _)
  have hWY : W ≠ Y := fun e => l1.2 (by rw [e]; exact cong_refl ax.h1 ax.h2 _ _)
  exact chord_grows3 ax hup L.hPQ sZ.1.2 (L.axis_spec ax sZ.1).2.2 sY.1.2 (L.axis_spec ax sY.1).2.2 sW.1.2
    (L.axis_spec ax sW.1).2.2 (L.axis_corr ax hup hn sZ.1 sY.1 (Ne.symm hYZ))
    (L.axis_corr ax hup hn sY.1 sW.1 (Ne.symm hWY)) (L.between_ts ax hup hn sW sY sZ l1 l2)

include hup hn in
/-- **Chords from the near end grow**: for w before y before z on e's side (by their chords
from a), w·y < w·z (`between_ts`, then `chord_grows3` seen from w).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem near_chord_lt {W Y Z : P} (sW : L.Side W) (sY : L.Side Y) (sZ : L.Side Z)
    (l1 : G.Lt L.A W L.A Y) (l2 : G.Lt L.A Y L.A Z) : G.Lt W Y W Z := by
  have hYZ : Y ≠ Z := fun e => l2.2 (by rw [e]; exact cong_refl ax.h1 ax.h2 _ _)
  have hWY : W ≠ Y := fun e => l1.2 (by rw [e]; exact cong_refl ax.h1 ax.h2 _ _)
  exact chord_grows3 ax hup L.hPQ sW.1.2 (L.axis_spec ax sW.1).2.2 sY.1.2 (L.axis_spec ax sY.1).2.2 sZ.1.2
    (L.axis_spec ax sZ.1).2.2 (L.axis_corr ax hup hn sW.1 sY.1 hWY)
    (L.axis_corr ax hup hn sY.1 sZ.1 hYZ)
    (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (L.between_ts ax hup hn sW sY sZ l1 l2))

include hup hn in
/-- **An arc short of the unit measures less than 1** (under arc continuity): for y on e's side
with a·y < a·e, take a halving step shorter than the chord y·e; then the last point of that level
before e lies beyond y (`far_chord_lt`), so alen y ≤ 1 − 1/2ⁿ⁺¹.
Footprint: A1–A8, A11, `Upper3`, `Normal3` and `ArcCont`. -/
theorem alen_lt_one (hc : L.ArcCont ax hup hn) {Y : P} (sY : L.Side Y) (lt : G.Lt L.A Y L.A L.E) :
    L.alen ax hup hn Y < 1 := by
  have hYE : Y ≠ L.E := fun e => lt.2 (by rw [e]; exact cong_refl ax.h1 ax.h2 _ _)
  obtain ⟨n, ln⟩ := hc Y L.E hYE
  have c : G.Lt L.A (L.hpt ax hup hn (n + 1)) L.A (L.hpt ax hup hn n) := by
    have h : G.Lt L.A (L.g ax hup hn (n + 1) 1) L.A (L.g ax hup hn (n + 1) 2) := L.grad_lt ax hup hn (n + 1) 1
    rw [L.double_one ax hup hn n] at h
    exact h
  have st := L.g_step ax hup hn (n + 1) (2 ^ (n + 1) - 1)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, L.g_unit ax hup hn (n + 1)] at st
  have sW := L.grad_side ax hup hn (n + 1) (2 ^ (n + 1) - 1)
  have key : G.Lt L.A Y L.A (L.g ax hup hn (n + 1) (2 ^ (n + 1) - 1)) := by
    by_contra hnot
    have lWY : G.Le L.A (L.g ax hup hn (n + 1) (2 ^ (n + 1) - 1)) L.A Y := by
      rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A
          (L.g ax hup hn (n + 1) (2 ^ (n + 1) - 1)) L.A Y with l | l
      · exact l
      · exact ⟨Y, bet_trivial ax.h3 ax.h4 _ _,
          cong_symm ax.h1 ax.h2 (Classical.byContradiction fun nc => hnot ⟨l, nc⟩)⟩
    have lEY : G.Le L.E Y L.E (L.g ax hup hn (n + 1) (2 ^ (n + 1) - 1)) := by
      by_cases hWY : L.g ax hup hn (n + 1) (2 ^ (n + 1) - 1) = Y
      · rw [hWY]
        exact le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _
      · exact (L.far_chord_lt ax hup hn sW sY (L.E_side ax)
          ⟨lWY, fun e => hWY (L.side_cong_eq ax hup hn sW sY e)⟩ lt).1
    have b : G.Le L.E (L.g ax hup hn (n + 1) (2 ^ (n + 1) - 1)) L.A (L.hpt ax hup hn (n + 1)) :=
      ⟨L.hpt ax hup hn (n + 1), bet_trivial ax.h3 ax.h4 _ _, cong_left_comm ax.h1 ax.h2 st⟩
    have x := seg_lt_le ax (seg_le_lt ax (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 lEY b) c) ln
    exact x.2 (ax.h1 L.E Y)
  have hk : 2 ^ (n + 1) - 1 ≤ 2 ^ (n + 1) := Nat.sub_le _ _
  calc L.alen ax hup hn Y ≤ L.alen ax hup hn (L.g ax hup hn (n + 1) (2 ^ (n + 1) - 1)) :=
        L.alen_mono ax hup hn key.1
    _ = ((2 ^ (n + 1) - 1 : ℕ) : ℝ) / 2 ^ (n + 1) := L.alen_grad ax hup hn hk
    _ < 1 := by
      rw [div_lt_one (by positivity)]
      have h' : 2 ^ (n + 1) - 1 < 2 ^ (n + 1) := Nat.sub_lt (by positivity) one_pos
      exact_mod_cast h'

include hup hn in
/-- **In S the carried unit arc is shorter than the congruent unit**: cd < ab as measures
(under arc continuity on L′).  The pair of parallels at c and e has angle sum < 2R (§14 in
space), so c·κe < ae ≡ c·e′ (`sumLt2R_chord3`); then `alen_lt_one`.
Footprint: A1–A8, A11, `Upper3`, `Normal3` and `ArcCont` on L′. -/
theorem ratio_lt_one {C : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (hS : G.SPar) (hc : (L.shiftU ax hup hn C bC hCM).ArcCont ax hup hn) :
    L.ratio ax hup hn C bC hCM < 1 := by
  obtain ⟨A0, B0, M0, N0, p0, s0⟩ := hS
  have cE := L.corr_of_ne ax L.hE L.hEA
  have sp := L.axis_spec ax L.hE
  have s := L.carry_spec ax L.hE (Ne.symm hCA)
  have u := L.unitPt_spec ax hup hn bC hCM
  have hC0 : G.Cong C L.P0 C L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) L.hAM L.hA L.hM
  have nCME : ¬ G.Col C L.M L.E := fun k => cE.1.1 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM
    (Or.inr (Or.inr bC)) (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) k)
  have pc := par_fwd3 ax hup L.hPQ L.hA L.hM L.hE.2 hC0 cE.1 bC hCA hCM
  have s2 : G.SumLt2R L.E C L.M C L.E (L.axis ax L.E) := sumLt2R_swap ax (fun k => nCME (col_rot k))
    (bolyai_14_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn p0 s0 pc)
  have lt1 := sumLt2R_chord3 ax hup L.hPQ L.hA L.hM L.hE.2 sp.2.2 hC0
    (L.carry_L ax hup hn bC hCA hCM L.hE).2 cE.1 bC hCA hCM s.1 s.2 s2
  have lt2 : G.Lt C (L.carry ax C L.E) C (L.unitPt ax hup hn C bC hCM) := seg_lt_le ax lt1
    ⟨L.unitPt ax hup hn C bC hCM, bet_trivial ax.h3 ax.h4 _ _,
      cong_trans ax.h1 ax.h2 (ax.h1 L.E L.A) (cong_symm ax.h1 ax.h2 u.2.2.1)⟩
  exact (L.shiftU ax hup hn C bC hCM).alen_lt_one ax hup hn hc (L.carry_E_in_unit ax hup hn bC hCA hCM).1 lt2

include hup hn in
/-- **§24: in S, X > 1 for every x** ("in S vero X > 1"), under arc continuity on L′.
Footprint: A1–A8, A11, `Upper3`, `Normal3` and `ArcCont` on L′. -/
theorem bigX_S {C : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (hS : G.SPar) (hc : (L.shiftU ax hup hn C bC hCM).ArcCont ax hup hn) :
    1 < L.bigX ax hup hn C bC hCM := by
  have hp := L.ratio_pos ax hup hn bC hCA hCM hc
  show 1 < 1 / L.ratio ax hup hn C bC hCM
  rw [lt_div_iff₀ hp, one_mul]
  exact L.ratio_lt_one ax hup hn bC hCA hCM hS hc


/-! ### §24: additivity of arc measure along L -/

include hup hn in
/-- **The graduation is translation-invariant**: points i and i + k are as far apart as a and
point k.  One reflection at the next level, in the axis of point i + k, takes a to point 2(i + k)
and point 2k to point 2i (`grad_sym`), and reflections keep distances (`l10_10`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem grad_translate (n i k : ℕ) :
    G.Cong (L.g ax hup hn n i) (L.g ax hup hn n (i + k)) L.A (L.g ax hup hn n k) := by
  have dbl : ∀ j, L.g ax hup hn (n + 1) (2 * j) = L.g ax hup hn n j := fun j =>
    (L.grad_double ax hup hn n j).1
  have sp := L.axis_spec ax (L.g_L ax hup hn (n + 1) (i + k)).1
  have r0 := (L.grad_sym ax hup hn (n + 1) (i + k) (i + k)).1 0 (by omega)
  have r1 : G.ReflectL (L.g ax hup hn (n + 1) (i + k)) (L.axis ax (L.g ax hup hn (n + 1) (i + k)))
      (L.g ax hup hn (n + 1) (2 * k)) (L.g ax hup hn (n + 1) (2 * i)) := by
    rcases le_total k i with h | h
    · have r := (L.grad_sym ax hup hn (n + 1) (i + k) (i - k)).1 (2 * k) (by omega)
      rw [show i + k + (i - k) = 2 * i by omega] at r
      exact r
    · have r := (L.grad_sym ax hup hn (n + 1) (i + k) (k - i)).1 (2 * i) (by omega)
      rw [show i + k + (k - i) = 2 * k by omega] at r
      exact reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 r
  have e := l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 sp.2.1 r0 r1
  rw [show i + k + (i + k) = 2 * (i + k) by omega, dbl, dbl, dbl] at e
  exact cong_left_comm ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 e)


include hup hn in
/-- **Laying arcs end to end keeps their order**: if x ≤ z ≤ w and the chord xy is at most the
chord zw (all on e's side, ≤ by chords from a), then y ≤ w.  Were w < y: z·w < z·y (from z,
`near_chord_lt`) and z·y ≤ x·y (from y, `far_chord_lt`), against xy ≤ zw.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem add_mono {X Y Z W : P} (sX : L.Side X) (sY : L.Side Y) (sZ : L.Side Z) (sW : L.Side W)
    (hXZ : G.Le L.A X L.A Z) (hZW : G.Le L.A Z L.A W) (hc : G.Le X Y Z W) : G.Le L.A Y L.A W := by
  have strict : ∀ {U V : P}, L.Side U → L.Side V → G.Le L.A U L.A V → U ≠ V → G.Lt L.A U L.A V :=
    fun sU sV l ne => ⟨l, fun c => ne (L.side_cong_eq ax hup hn sU sV c)⟩
  by_contra hnot
  have lt : G.Lt L.A W L.A Y :=
    ⟨(le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A Y L.A W).resolve_left hnot,
      fun c => hnot ⟨W, bet_trivial ax.h3 ax.h4 _ _, cong_symm ax.h1 ax.h2 c⟩⟩
  have ltZY := seg_le_lt ax hZW lt
  have hZY : Z ≠ Y := fun e => ltZY.2 (by rw [e]; exact cong_refl ax.h1 ax.h2 _ _)
  have c1 : G.Lt Z W Z Y := by
    by_cases e : Z = W
    · rw [← e]
      exact ⟨le_zero ax.h3 ax.h4 ax.h6 ax.h7 _ _ _, fun c => hZY (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c))⟩
    · exact L.near_chord_lt ax hup hn sZ sW sY (strict sZ sW hZW e) lt
  have c2 : G.Le Z Y X Y := by
    by_cases e : X = Z
    · rw [e]
      exact le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _
    · exact le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
        (L.far_chord_lt ax hup hn sX sZ sY (strict sX sZ hXZ e) ltZY).1 (ax.h1 Y Z) (ax.h1 Y X)
  have x := seg_lt_le ax c1 c2
  exact x.2 (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 x.1 hc)

theorem alen_grad_le (n j : ℕ) : L.alen ax hup hn (L.g ax hup hn n j) ≤ (j : ℝ) / 2 ^ n := by
  by_cases h : j ≤ 2 ^ n
  · exact (L.alen_grad ax hup hn h).le
  · have h1 : (1 : ℝ) ≤ j / 2 ^ n := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (not_le.mp h).le
    exact _root_.le_trans (L.alen_le_one ax hup hn _) h1

include hup hn in
/-- **The grid around a point**: for x on e's side, up to e, and each level n, there is i ≤ 2ⁿ
with point i ≤ x ≤ point i + 1 (the largest i with point i ≤ x, `Nat.findGreatest`), so
i/2ⁿ ≤ alen x ≤ (i + 1)/2ⁿ.  (The bracket comes from the order of chords, not from the measure:
without continuity a point may measure exactly i/2ⁿ yet lie before point i.) -/
theorem grid_bracket (n : ℕ) {X : P} (hXE : G.Le L.A X L.A L.E) :
    ∃ i, i ≤ 2 ^ n ∧ G.Le L.A (L.g ax hup hn n i) L.A X ∧ G.Le L.A X L.A (L.g ax hup hn n (i + 1)) ∧
      (i : ℝ) / 2 ^ n ≤ L.alen ax hup hn X ∧ L.alen ax hup hn X ≤ ((i : ℝ) + 1) / 2 ^ n := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.findGreatest (fun j => G.Le L.A (L.g ax hup hn n j) L.A X) (2 ^ n) :=
    ⟨_, rfl⟩
  have hle : i ≤ 2 ^ n := by
    rw [hi]
    exact Nat.findGreatest_le _
  have gi : G.Le L.A (L.g ax hup hn n i) L.A X := by
    rw [hi]
    exact Nat.findGreatest_spec (P := fun j => G.Le L.A (L.g ax hup hn n j) L.A X) (Nat.zero_le _)
      (show G.Le L.A L.A L.A X from le_zero ax.h3 ax.h4 ax.h6 ax.h7 _ _ _)
  have gi1 : G.Le L.A X L.A (L.g ax hup hn n (i + 1)) := by
    rcases lt_or_eq_of_le hle with h | h
    · have nl : ¬ G.Le L.A (L.g ax hup hn n (i + 1)) L.A X := by
        rw [hi] at h ⊢
        exact Nat.findGreatest_is_greatest (P := fun j => G.Le L.A (L.g ax hup hn n j) L.A X)
          (Nat.lt_succ_self _) h
      exact (le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A X L.A
        (L.g ax hup hn n (i + 1))).resolve_right nl
    · rw [h]
      have g2 := (L.grad_le_iff ax hup hn n (2 ^ n) (2 ^ n + 1)).2 (Nat.le_succ _)
      rw [L.g_unit ax hup hn n] at g2
      exact le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXE g2
  refine ⟨i, hle, gi, gi1, L.le_alen ax hup hn ⟨n, i, rfl, hle, gi⟩, ?_⟩
  have u := _root_.le_trans (L.alen_mono ax hup hn gi1) (L.alen_grad_le ax hup hn n (i + 1))
  push_cast at u
  exact u

omit ax in
/-- Two reals that agree up to 2/2ⁿ for every n. -/
theorem dyadic_le {a b : ℝ} (h : ∀ n : ℕ, a ≤ b + 2 / 2 ^ n) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  have hba : b < a := not_le.mp hab
  exfalso
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (a - b) / 2 by linarith [hba])
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have e : (2 : ℝ) / 2 ^ n = 2 * (1 / 2) ^ n := by
    rw [one_div_pow]
    ring
  have := h n
  linarith

include hup hn in
/-- **Arc measure is additive along L** (no continuity hypothesis): for x ≤ y up to e and r on
e's side with chord xy ≡ chord ar, alen y = alen x + alen r.  With the grid brackets of x and r
at level n, the arc from point i laid along k steps (`grad_translate`) ends before y, and the arc
from point i + 1 along k + 1 steps ends beyond it (`add_mono`); so alen y is within 2/2ⁿ of
alen x + alen r.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem alen_add {X Y R : P} (sX : L.Side X) (sY : L.Side Y) (sR : L.Side R)
    (hXY : G.Le L.A X L.A Y) (e : G.Cong X Y L.A R) (hYE : G.Le L.A Y L.A L.E) :
    L.alen ax hup hn Y = L.alen ax hup hn X + L.alen ax hup hn R := by
  have sA : L.Side L.A := ⟨L.A_L, Or.inl rfl⟩
  have hXE := le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXY hYE
  have hRY : G.Le L.A R L.A Y := L.add_mono ax hup hn sA sR sX sY (le_zero ax.h3 ax.h4 ax.h6 ax.h7 _ _ _) hXY
    ⟨Y, bet_trivial ax.h3 ax.h4 _ _, cong_symm ax.h1 ax.h2 e⟩
  have hRE := le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hRY hYE
  refine _root_.le_antisymm (dyadic_le fun n => ?_) (dyadic_le fun n => ?_)
  · obtain ⟨i, -, -, gi1, bi, -⟩ := L.grid_bracket ax hup hn n hXE
    obtain ⟨k, -, -, gk1, bk, -⟩ := L.grid_bracket ax hup hn n hRE
    have tr := L.grad_translate ax hup hn n (i + 1) (k + 1)
    have m := L.add_mono ax hup hn sX sY (L.grad_side ax hup hn n (i + 1))
      (L.grad_side ax hup hn n (i + 1 + (k + 1))) gi1 ((L.grad_le_iff ax hup hn n _ _).2 (by omega))
      (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 gk1 (cong_symm ax.h1 ax.h2 e)
        (cong_symm ax.h1 ax.h2 tr))
    have u := _root_.le_trans (L.alen_mono ax hup hn m) (L.alen_grad_le ax hup hn n (i + 1 + (k + 1)))
    push_cast at u
    have h2 : ((i : ℝ) + 1 + (k + 1)) / 2 ^ n = i / 2 ^ n + k / 2 ^ n + 2 / 2 ^ n := by ring
    linarith
  · obtain ⟨i, -, gi, -, -, bi⟩ := L.grid_bracket ax hup hn n hXE
    obtain ⟨k, -, gk, -, -, bk⟩ := L.grid_bracket ax hup hn n hRE
    have tr := L.grad_translate ax hup hn n i k
    have m := L.add_mono ax hup hn (L.grad_side ax hup hn n i) (L.grad_side ax hup hn n (i + k)) sX sY gi hXY
      (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 gk (cong_symm ax.h1 ax.h2 tr)
        (cong_symm ax.h1 ax.h2 e))
    have hle : i + k ≤ 2 ^ n := by
      have hE := hYE
      rw [← L.g_unit ax hup hn n] at hE
      exact (L.grad_le_iff ax hup hn n _ _).1 (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 m hE)
    have u := L.le_alen ax hup hn
      (show ((i + k : ℕ) : ℝ) / 2 ^ n ∈ L.aSetL ax hup hn Y from ⟨n, i + k, rfl, hle, m⟩)
    push_cast at u
    have h2 : ((i : ℝ) + 1) / 2 ^ n + ((k : ℝ) + 1) / 2 ^ n = (i + k) / 2 ^ n + 2 / 2 ^ n := by ring
    linarith


/-! ### §24: change of unit on one L-line -/

omit ax in
/-- **The same L-line with another unit end** e′ (a point of L other than a). -/
def withUnit (E' : P) (hE' : G.LCurve L.A L.M L.P0 L.Q0 E') (hE'A : E' ≠ L.A) : G.LFrame where
  A := L.A
  M := L.M
  P0 := L.P0
  Q0 := L.Q0
  E := E'
  hPQ := L.hPQ
  hAM := L.hAM
  hA := L.hA
  hM := L.hM
  hE := hE'
  hEA := hE'A

/-- With the new unit end on e's side, the two frames have the same side. -/
theorem side_withUnit {E' X : P} (hE' : G.LCurve L.A L.M L.P0 L.Q0 E') (hE'A : E' ≠ L.A)
    (sE' : L.Side E') : (L.withUnit E' hE' hE'A).Side X ↔ L.Side X := by
  have o := sE'.2.resolve_left hE'A
  constructor
  · rintro ⟨h, k⟩
    exact ⟨h, k.imp id fun o' => os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o o'⟩
  · rintro ⟨h, k⟩
    exact ⟨h, k.imp id fun o' => os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm o) o'⟩

theorem alen_A : L.alen ax hup hn L.A = 0 := by
  have h := L.alen_grad ax hup hn (n := 0) (k := 0) (Nat.zero_le _)
  rw [show L.g ax hup hn 0 0 = L.A from rfl] at h
  simpa using h

include hup hn in
/-- **The other unit's graduation, measured in the unit e**: for a unit end e′ on e's side with
a·e′ ≤ a·e, point k of level n of e′ measures k/2ⁿ of alen e′ (`alen_add`, one step at a time,
since the steps all have the chord of the first point).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem alen_unit_grad {E' : P} (hE' : G.LCurve L.A L.M L.P0 L.Q0 E') (hE'A : E' ≠ L.A)
    (sE' : L.Side E') (hle : G.Le L.A E' L.A L.E) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    L.alen ax hup hn ((L.withUnit E' hE' hE'A).g ax hup hn n k) = (k : ℝ) / 2 ^ n * L.alen ax hup hn E' := by
  have side : ∀ {X : P}, (L.withUnit E' hE' hE'A).Side X → L.Side X := fun h => (L.side_withUnit ax hE' hE'A sE').mp h
  have step : ∀ j, j ≤ 2 ^ n → L.alen ax hup hn ((L.withUnit E' hE' hE'A).g ax hup hn n j) =
      j * L.alen ax hup hn ((L.withUnit E' hE' hE'A).g ax hup hn n 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_mul]
      exact L.alen_A ax hup hn
    | succ j ih =>
      intro hj
      have hYE : G.Le L.A ((L.withUnit E' hE' hE'A).g ax hup hn n (j + 1)) L.A L.E := by
        have h := ((L.withUnit E' hE' hE'A).grad_le_iff ax hup hn n (j + 1) (2 ^ n)).2 hj
        rw [(L.withUnit E' hE' hE'A).g_unit ax hup hn n] at h
        exact le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h hle
      rw [L.alen_add ax hup hn (side ((L.withUnit E' hE' hE'A).grad_side ax hup hn n j)) (side ((L.withUnit E' hE' hE'A).grad_side ax hup hn n (j + 1)))
        (side ((L.withUnit E' hE' hE'A).grad_side ax hup hn n 1)) ((L.withUnit E' hE' hE'A).grad_lt ax hup hn n j).1 ((L.withUnit E' hE' hE'A).g_step ax hup hn n j) hYE,
        ih (by omega)]
      push_cast
      ring
  have top : L.alen ax hup hn E' = (2 : ℝ) ^ n * L.alen ax hup hn ((L.withUnit E' hE' hE'A).g ax hup hn n 1) := by
    have h := step (2 ^ n) le_rfl
    rw [(L.withUnit E' hE' hE'A).g_unit ax hup hn n] at h
    push_cast at h
    exact h
  rw [step k hk, top]
  field_simp

include hup hn in
/-- **Change of unit on one L-line** (no continuity hypothesis): for a unit end e′ on e's side
with a·e′ ≤ a·e, and y on that side with a·y ≤ a·e′, alen y = alen e′ · alen′ y — the measure in
the unit ae is the measure of e′ times the measure in the unit ae′.  The grid of e′ around y
(`grid_bracket`) gives alen y within alen e′/2ⁿ of both.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem alen_change_unit {E' Y : P} (hE' : G.LCurve L.A L.M L.P0 L.Q0 E') (hE'A : E' ≠ L.A)
    (sE' : L.Side E') (hle : G.Le L.A E' L.A L.E) (hY : G.Le L.A Y L.A E') :
    L.alen ax hup hn Y = L.alen ax hup hn E' * (L.withUnit E' hE' hE'A).alen ax hup hn Y := by
  have hr0 := L.alen_nonneg ax hup hn E'
  have hr1 := L.alen_le_one ax hup hn E'
  have gk := L.alen_unit_grad ax hup hn hE' hE'A sE' hle
  refine _root_.le_antisymm (dyadic_le fun n => ?_) (dyadic_le fun n => ?_)
  · obtain ⟨i, -, -, gi1, bi, -⟩ := (L.withUnit E' hE' hE'A).grid_bracket ax hup hn n hY
    have ub : L.alen ax hup hn Y ≤ ((i : ℝ) + 1) / 2 ^ n * L.alen ax hup hn E' := by
      by_cases h : i + 1 ≤ 2 ^ n
      · have u := L.alen_mono ax hup hn gi1
        rw [gk n (i + 1) h] at u
        push_cast at u
        exact u
      · have h1 : (1 : ℝ) ≤ ((i : ℝ) + 1) / 2 ^ n := by
          rw [le_div_iff₀ (by positivity), one_mul]
          exact_mod_cast (not_le.mp h).le
        exact _root_.le_trans (L.alen_mono ax hup hn hY) (le_mul_of_one_le_left hr0 h1)
    have m1 : (i : ℝ) / 2 ^ n * L.alen ax hup hn E' ≤ L.alen ax hup hn E' * (L.withUnit E' hE' hE'A).alen ax hup hn Y := by
      rw [mul_comm (L.alen ax hup hn E')]
      exact mul_le_mul_of_nonneg_right bi hr0
    have small : L.alen ax hup hn E' / 2 ^ n ≤ 2 / 2 ^ n := by
      gcongr
      linarith [hr1]
    have key : ((i : ℝ) + 1) / 2 ^ n * L.alen ax hup hn E' =
        (i : ℝ) / 2 ^ n * L.alen ax hup hn E' + L.alen ax hup hn E' / 2 ^ n := by ring
    linarith [ub, m1, small, key]
  · obtain ⟨i, hi, gi, -, -, bi1⟩ := (L.withUnit E' hE' hE'A).grid_bracket ax hup hn n hY
    have lb := L.alen_mono ax hup hn gi
    rw [gk n i hi] at lb
    have m2 : L.alen ax hup hn E' * (L.withUnit E' hE' hE'A).alen ax hup hn Y ≤ ((i : ℝ) + 1) / 2 ^ n * L.alen ax hup hn E' := by
      rw [mul_comm (L.alen ax hup hn E')]
      exact mul_le_mul_of_nonneg_right bi1 hr0
    have small : L.alen ax hup hn E' / 2 ^ n ≤ 2 / 2 ^ n := by
      gcongr
      linarith [hr1]
    have key : ((i : ℝ) + 1) / 2 ^ n * L.alen ax hup hn E' =
        (i : ℝ) / 2 ^ n * L.alen ax hup hn E' + L.alen ax hup hn E' / 2 ^ n := by ring
    linarith [lb, m2, small, key]


/-! ### §24: equal-step chains are unique; transporting the measure -/

include hup hn in
/-- `add_mono`, strictly: if x ≤ z < w and xy < zw, then y < w. -/
theorem add_mono_lt {X Y Z W : P} (sX : L.Side X) (sY : L.Side Y) (sZ : L.Side Z) (sW : L.Side W)
    (hXZ : G.Le L.A X L.A Z) (hZW : G.Lt L.A Z L.A W) (hc : G.Lt X Y Z W) : G.Lt L.A Y L.A W := by
  refine ⟨L.add_mono ax hup hn sX sY sZ sW hXZ hZW.1 hc.1, fun c => ?_⟩
  have eYW := L.side_cong_eq ax hup hn sY sW c
  subst eYW
  have c2 : G.Le Z Y X Y := by
    by_cases e : X = Z
    · rw [e]
      exact le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _
    · exact le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
        (L.far_chord_lt ax hup hn sX sZ sY ⟨hXZ, fun c' => e (L.side_cong_eq ax hup hn sX sZ c')⟩ hZW).1
        (ax.h1 Y Z) (ax.h1 Y X)
  exact hc.2 (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hc.1 c2)

include hup hn in
/-- **Equal division of an arc is unique**: two increasing chains p₀ = a, …, p_N and
q₀ = a, …, q_N on e's side, each of equal steps, with p_N = q_N, coincide.  A shorter first step
stays behind all the way (`add_mono_lt`), so the first steps are equal; then each next point is
the one at that distance beyond (`add_mono` both ways).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem chain_unique (N : ℕ) (p q : ℕ → P) (sp : ∀ k, k ≤ N → L.Side (p k))
    (sq : ∀ k, k ≤ N → L.Side (q k)) (p0 : p 0 = L.A) (q0 : q 0 = L.A) (pN : p N = q N)
    (pinc : ∀ k, k < N → G.Lt L.A (p k) L.A (p (k + 1)))
    (qinc : ∀ k, k < N → G.Lt L.A (q k) L.A (q (k + 1)))
    (pst : ∀ k, k < N → G.Cong (p k) (p (k + 1)) L.A (p 1))
    (qst : ∀ k, k < N → G.Cong (q k) (q (k + 1)) L.A (q 1)) :
    ∀ k, k ≤ N → p k = q k := by
  have nlt : ∀ a b : ℕ → P, (∀ k, k ≤ N → L.Side (a k)) → (∀ k, k ≤ N → L.Side (b k)) → a N = b N →
      (∀ k, k < N → G.Lt L.A (b k) L.A (b (k + 1))) → (∀ k, k < N → G.Cong (a k) (a (k + 1)) L.A (a 1)) →
      (∀ k, k < N → G.Cong (b k) (b (k + 1)) L.A (b 1)) → 1 ≤ N → ¬ G.Lt L.A (a 1) L.A (b 1) := by
    intro a b sa sb aN binc ast bst hN l1
    have grow : ∀ k, 1 ≤ k → k ≤ N → G.Lt L.A (a k) L.A (b k) := by
      intro k hk1 hkN
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact l1
        · have ihk := ih (by omega) (by omega)
          have hc : G.Lt (a k) (a (k + 1)) (b k) (b (k + 1)) :=
            seg_le_lt ax ⟨a 1, bet_trivial ax.h3 ax.h4 _ _, ast k (by omega)⟩
              (seg_lt_le ax l1 ⟨b (k + 1), bet_trivial ax.h3 ax.h4 _ _, cong_symm ax.h1 ax.h2 (bst k (by omega))⟩)
          exact L.add_mono_lt ax hup hn (sa k (by omega)) (sa (k + 1) hkN) (sb k (by omega)) (sb (k + 1) hkN)
            ihk.1 (binc k (by omega)) hc
    have g := grow N hN le_rfl
    rw [aN] at g
    exact g.2 (cong_refl ax.h1 ax.h2 _ _)
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [p0, q0]
  have c1 : G.Cong L.A (p 1) L.A (q 1) := by
    by_contra hc
    rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A (p 1) L.A (q 1) with l | l
    · exact nlt p q sp sq pN qinc pst qst hN ⟨l, hc⟩
    · exact nlt q p sq sp pN.symm pinc qst pst hN ⟨l, fun c => hc (cong_symm ax.h1 ax.h2 c)⟩
  intro k hk
  induction k with
  | zero => rw [p0, q0]
  | succ k ih =>
    have e := ih (by omega)
    have st : G.Cong (p k) (p (k + 1)) (q k) (q (k + 1)) := cong_trans ax.h1 ax.h2 (pst k (by omega))
      (cong_trans ax.h1 ax.h2 c1 (cong_symm ax.h1 ax.h2 (qst k (by omega))))
    have l1 : G.Le L.A (p (k + 1)) L.A (q (k + 1)) := L.add_mono ax hup hn (sp k (by omega)) (sp (k + 1) hk)
      (sq k (by omega)) (sq (k + 1) hk) (by rw [e]; exact le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _)
      (qinc k (by omega)).1 ⟨q (k + 1), bet_trivial ax.h3 ax.h4 _ _, st⟩
    have l2 : G.Le L.A (q (k + 1)) L.A (p (k + 1)) := L.add_mono ax hup hn (sq k (by omega)) (sq (k + 1) hk)
      (sp k (by omega)) (sp (k + 1) hk) (by rw [e]; exact le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _)
      (pinc k (by omega)).1 ⟨p (k + 1), bet_trivial ax.h3 ax.h4 _ _, cong_symm ax.h1 ax.h2 st⟩
    exact L.side_cong_eq ax hup hn (sp (k + 1) hk) (sq (k + 1) hk)
      (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l1 l2)

include hup hn in
/-- **Transporting the measure**: a map φ from L (with unit e) to another frame F′, taking a to
a′ and e to e′, e's side into the side of F′, keeping the order of chords from a both ways, and
keeping the equal steps of the graduation equal, takes the graduation of L to that of F′
(`chain_unique`) — so it keeps arc measure: alen′ (φ x) = alen x.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem transport (F' : G.LFrame) (φ : P → P) (hA : φ L.A = F'.A) (hE : φ L.E = F'.E)
    (side : ∀ X, L.Side X → F'.Side (φ X))
    (mono : ∀ X Y, L.Side X → L.Side Y → (G.Le L.A X L.A Y ↔ G.Le F'.A (φ X) F'.A (φ Y)))
    (steps : ∀ n k, G.Cong (φ (L.g ax hup hn n k)) (φ (L.g ax hup hn n (k + 1))) F'.A
      (φ (L.g ax hup hn n 1))) :
    (∀ n k, k ≤ 2 ^ n → F'.g ax hup hn n k = φ (L.g ax hup hn n k)) ∧
      ∀ X, L.Side X → F'.alen ax hup hn (φ X) = L.alen ax hup hn X := by
  have ltφ : ∀ X Y, L.Side X → L.Side Y → G.Lt L.A X L.A Y → G.Lt F'.A (φ X) F'.A (φ Y) :=
    fun X Y sX sY l => ⟨(mono X Y sX sY).1 l.1, fun c => l.2 (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6
      ax.h7 ax.h8 l.1 ((mono Y X sY sX).2 ⟨φ X, bet_trivial ax.h3 ax.h4 _ _, cong_symm ax.h1 ax.h2 c⟩))⟩
  have grad : ∀ n k, k ≤ 2 ^ n → F'.g ax hup hn n k = φ (L.g ax hup hn n k) := fun n =>
    F'.chain_unique ax hup hn (2 ^ n) (F'.g ax hup hn n) (fun k => φ (L.g ax hup hn n k))
      (fun k _ => F'.grad_side ax hup hn n k) (fun k _ => side _ (L.grad_side ax hup hn n k)) rfl hA
      (by
        show F'.g ax hup hn n (2 ^ n) = φ (L.g ax hup hn n (2 ^ n))
        rw [F'.g_unit ax hup hn n, L.g_unit ax hup hn n, hE])
      (fun k _ => F'.grad_lt ax hup hn n k)
      (fun k _ => ltφ _ _ (L.grad_side ax hup hn n k) (L.grad_side ax hup hn n (k + 1)) (L.grad_lt ax hup hn n k))
      (fun k _ => F'.g_step ax hup hn n k) (fun k _ => steps n k)
  refine ⟨grad, fun X sX => ?_⟩
  show sSup (F'.aSetL ax hup hn (φ X)) = sSup (L.aSetL ax hup hn X)
  congr 1
  ext r
  constructor
  · rintro ⟨n, k, hr, hk, l⟩
    rw [grad n k hk] at l
    exact ⟨n, k, hr, hk, (mono _ _ (L.grad_side ax hup hn n k) sX).2 l⟩
  · rintro ⟨n, k, hr, hk, l⟩
    refine ⟨n, k, hr, hk, ?_⟩
    rw [grad n k hk]
    exact (mono _ _ (L.grad_side ax hup hn n k) sX).1 l

/-- One side of a line, read from other points of the same line. -/
theorem os_sameline {U V U' V' X Y : P} (hUV : U ≠ V) (hU'V' : U' ≠ V') (cU : G.Col U V U')
    (cV : G.Col U V V') (os : G.OS U V X Y) : G.OS U' V' X Y := by
  obtain ⟨T, t1, t2⟩ := os
  exact ⟨T, ts_sameline ax hUV hU'V' cU cV t1, ts_sameline ax hUV hU'V' cU cV t2⟩

include hup hn in
/-- A carried point stays on its own side of am (its axis line never meets am). -/
theorem carry_os {C X : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hXA : X ≠ L.A) : G.OS C L.M (L.carry ax C X) X := by
  have cperm : ∀ {U V W : P}, G.Col U V W → G.Col U W V := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have cX := L.corr_of_ne ax hX hXA
  have s := L.carry_spec ax hX (Ne.symm hCA)
  have hC0 : G.Cong C L.P0 C L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) L.hAM L.hA L.hM
  have hK := L.carry_L ax hup hn bC hCA hCM hX
  have toAM : ∀ {W : P}, G.Col C L.M W → G.Col L.A L.M W := fun k =>
    col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM (Or.inr (Or.inr bC))
      (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) k
  have cK : G.Col X (L.axis ax X) (L.carry ax C X) := cperm (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 s.1)
  have disj : ∀ W, G.Col X (L.axis ax X) W → G.Col L.A L.M W → False := fun W k k' =>
    par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hA L.hM hX.2 cX.1 k k'
  have nK : ¬ G.Col C L.M (L.carry ax C X) := fun k => disj _ cK (toAM k)
  have nX : ¬ G.Col C L.M X := fun k => cX.1.1 (toAM k)
  have hKX : L.carry ax C X ≠ X := s.1.1
  rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ hC0 L.hM hK.2 hX.2 nK nX with t | o
  · exfalso
    obtain ⟨-, -, T, cT, bT⟩ := t
    exact disj T (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hKX)
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 s.1)
      (Or.inr (Or.inl bT))) (toAM cT)
  · exact o

include hup hn in
/-- Carrying takes e's side of L to the side of L′ (`carry_os`). -/
theorem shift_side {C X : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M) (sX : L.Side X) :
    (L.shift ax hup hn C bC hCA hCM).Side (L.carry ax C X) := by
  refine ⟨L.carry_L ax hup hn bC hCA hCM sX.1, ?_⟩
  by_cases hXA : X = L.A
  · left
    rw [hXA]
    exact L.carry_A ax bC hCA
  · right
    have oE : G.OS C L.M L.E X := os_sameline ax L.hAM hCM
      (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
      (sX.2.resolve_left hXA)
    exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (L.carry_os ax hup hn bC hCA hCM L.hE L.hEA) oE)
      (os_symm (L.carry_os ax hup hn bC hCA hCM sX.1 hXA))

include hup hn in
/-- **L′'s own measure is the carried one** (§23 for the frame L′ itself): the graduation of L′
is the carried graduation (`transport`, with `carry_le_iff` and `bolyai_23_dyadic`), so
alen′ (κx) = alen x.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem shift_alen {C X : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M) (sX : L.Side X) :
    (L.shift ax hup hn C bC hCA hCM).alen ax hup hn (L.carry ax C X) = L.alen ax hup hn X :=
  (L.transport ax hup hn (L.shift ax hup hn C bC hCA hCM) (L.carry ax C) (L.carry_A ax bC hCA) rfl
    (fun _ sY => L.shift_side ax hup hn bC hCA hCM sY)
    (fun _ _ sY sZ => L.carry_le_iff ax hup hn bC hCA hCM sY sZ)
    (fun n k => (L.bolyai_23_dyadic ax hup hn bC hCA hCM n k).2.1)).2 X sX


/-! ### §24: L-lines along one axis are congruent -/

include hup hn in
/-- **The isometry taking L to the L-line through c with its congruent unit**: for c between a
and m there is a map φ keeping distances, the plane, corresponding parallels and sides, taking a
to c, the ray am into the ray cm, and e to the congruent unit end e′.  (The translation τ along
am takes e to a point of the L-line through c at the chord of ae from c: e′ itself, or its mirror
in am — then follow τ by the reflection in am.)  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem translate_to {C : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M) :
    ∃ φ : P → P, (∀ X Y, G.Cong X Y (φ X) (φ Y)) ∧ φ L.A = C ∧
      (∀ X, G.Cong X L.P0 X L.Q0 → G.Cong (φ X) L.P0 (φ X) L.Q0) ∧
      (∀ B N A' M', G.Corr B N A' M' → G.Corr (φ B) (φ N) (φ A') (φ M')) ∧
      (∀ K L' X Y, G.OS K L' X Y → G.OS (φ K) (φ L') (φ X) (φ Y)) ∧
      (∀ X, G.Out L.A X L.M → G.Out C (φ X) L.M) ∧ φ L.E = L.unitPt ax hup hn C bC hCM := by
  have cE := L.corr_of_ne ax L.hE L.hEA
  have hC0 : G.Cong C L.P0 C L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) L.hAM L.hA L.hM
  have u := L.unitPt_spec ax hup hn bC hCM
  have nU : ¬ G.Col C L.M (L.unitPt ax hup hn C bC hCM) := by
    obtain ⟨_, t, -⟩ := u.2.2.2
    exact t.1
  obtain ⟨τ, iso, hτA, pl, corr, os, -, ray⟩ :=
    translation_exists ax L.hA L.hM L.hE.2 cE.1.1 bC hCA hCM
  have rM : G.Out C (τ L.M) L.M := ray L.M (out_refl ax.h3 ax.h4 (Ne.symm L.hAM))
  have cT : G.Corr (τ L.E) (τ (L.axis ax L.E)) C L.M := by
    have c1 := corr _ _ _ _ cE
    rw [hτA] at c1
    exact corr_out ax c1 rM
  have eT : G.Cong C (τ L.E) C (L.unitPt ax hup hn C bC hCM) := by
    have i := iso L.A L.E
    rw [hτA] at i
    exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 i) (cong_symm ax.h1 ax.h2 u.2.2.1)
  have hT0 := pl _ L.hE.2
  rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ hC0 L.hM u.1.2 hT0 nU cT.1.1 with
    t | o
  · -- τ e is the mirror of e′ in am: follow τ by the reflection in am
    choose ρ sρ using fun X => reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 C L.M X
    have fix : ∀ X, G.Col C L.M X → ρ X = X := fun X k => reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5
      ax.h6 ax.h7 (sρ X) (reflectL_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k)
    have fC := fix C (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
    have fM := fix L.M (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
    have cR : G.Corr (ρ (τ L.E)) (ρ (τ (L.axis ax L.E))) C L.M := by
      have c1 := reflectL_corr ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM (sρ _) (sρ _) (sρ C) (sρ L.M) cT
      rw [fC, fM] at c1
      exact c1
    have tsR : G.TS C L.M (τ L.E) (ρ (τ L.E)) := by
      obtain ⟨K, cK, mK, -⟩ := sρ (τ L.E)
      exact ⟨cT.1.1, cR.1.1, K, cK, mK.1⟩
    have side : (L.shiftU ax hup hn C bC hCM).Side (ρ (τ L.E)) :=
      ⟨⟨Or.inr ⟨_, cR⟩, reflect_plane ax hCM hC0 L.hM hT0 (sρ _)⟩,
        Or.inr ⟨τ L.E, t, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 tsR⟩⟩
    have eR : G.Cong C (ρ (τ L.E)) C (L.unitPt ax hup hn C bC hCM) := by
      have i := l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM (sρ C) (sρ (τ L.E))
      rw [fC] at i
      exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 i) eT
    refine ⟨fun X => ρ (τ X), fun X Y => cong_trans ax.h1 ax.h2 (iso X Y)
        (l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM (sρ _) (sρ _)), ?_,
      fun X hX => reflect_plane ax hCM hC0 L.hM (pl X hX) (sρ _),
      fun B N A' M' h => reflectL_corr ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM (sρ _) (sρ _)
        (sρ _) (sρ _) (corr B N A' M' h),
      fun K L' X Y h => reflectL_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM (sρ _) (sρ _)
        (sρ _) (sρ _) (os K L' X Y h), fun X oX => ?_, ?_⟩
    · show ρ (τ L.A) = C
      rw [hτA, fC]
    · show G.Out C (ρ (τ X)) L.M
      have o' := ray X oX
      rw [fix _ (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o'))))]
      exact o'
    · exact (L.shiftU ax hup hn C bC hCM).side_cong_eq ax hup hn side
        ((L.shiftU ax hup hn C bC hCM).E_side ax) eR
  · refine ⟨τ, iso, hτA, pl, corr, os, ray, ?_⟩
    exact (L.shiftU ax hup hn C bC hCM).side_cong_eq ax hup hn
      ⟨⟨Or.inr ⟨_, cT⟩, hT0⟩, Or.inr o⟩ ((L.shiftU ax hup hn C bC hCM).E_side ax) eT

include hup hn in
/-- **An isometry keeps arc measure**: a map φ keeping distances, corresponding parallels, sides
and the plane, taking L's a, e to a frame's a′, e′ and the ray am into the ray a′m′, takes
alen to alen′ (`transport`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem iso_transport (F' : G.LFrame) (φ : P → P) (iso : ∀ X Y, G.Cong X Y (φ X) (φ Y))
    (hA : φ L.A = F'.A) (hE : φ L.E = F'.E)
    (plane : ∀ X, G.Cong X L.P0 X L.Q0 → G.Cong (φ X) F'.P0 (φ X) F'.Q0)
    (corr : ∀ B N A' M', G.Corr B N A' M' → G.Corr (φ B) (φ N) (φ A') (φ M'))
    (os : ∀ K L' X Y, G.OS K L' X Y → G.OS (φ K) (φ L') (φ X) (φ Y))
    (ray : G.Out F'.A (φ L.M) F'.M) :
    ∀ X, L.Side X → F'.alen ax hup hn (φ X) = L.alen ax hup hn X := by
  have isoA : ∀ X, G.Cong L.A X F'.A (φ X) := fun X => by
    have i := iso L.A X
    rw [hA] at i
    exact i
  refine (L.transport ax hup hn F' φ hA hE ?_ ?_ ?_).2
  · rintro X ⟨⟨hF, h0⟩, hs⟩
    refine ⟨⟨?_, plane X h0⟩, ?_⟩
    · rcases hF with e | ⟨N, c⟩
      · left
        rw [e, hA]
      · right
        have c1 := corr _ _ _ _ c
        rw [hA] at c1
        exact ⟨_, corr_out ax c1 ray⟩
    · rcases hs with e | o
      · left
        rw [e, hA]
      · right
        have o1 := os _ _ _ _ o
        rw [hA, hE] at o1
        exact os_sameline ax ray.1.symm F'.hAM (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
          (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 ray) o1
  · intro X Y _ _
    exact ⟨fun l => le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l (isoA X) (isoA Y),
      fun l => le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l (cong_symm ax.h1 ax.h2 (isoA X))
        (cong_symm ax.h1 ax.h2 (isoA Y))⟩
  · intro n k
    exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 (iso _ _))
      (cong_trans ax.h1 ax.h2 (L.g_step ax hup hn n k) (isoA _))

include hup hn in
/-- **The L-line through c, with the congruent unit, measures exactly like L**: the isometry of
`translate_to` keeps arc measure (`iso_transport`).  Footprint: A1–A8, A11, `Upper3` and
`Normal3`. -/
theorem shiftU_iso {C : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M) :
    ∃ φ : P → P, (∀ X Y, G.Cong X Y (φ X) (φ Y)) ∧ φ L.A = C ∧
      (∀ X, G.Cong X L.P0 X L.Q0 → G.Cong (φ X) L.P0 (φ X) L.Q0) ∧
      (∀ B N A' M', G.Corr B N A' M' → G.Corr (φ B) (φ N) (φ A') (φ M')) ∧
      (∀ K L' X Y, G.OS K L' X Y → G.OS (φ K) (φ L') (φ X) (φ Y)) ∧
      (∀ X, G.Out L.A X L.M → G.Out C (φ X) L.M) ∧ φ L.E = L.unitPt ax hup hn C bC hCM ∧
      ∀ X, L.Side X → (L.shiftU ax hup hn C bC hCM).alen ax hup hn (φ X) = L.alen ax hup hn X := by
  obtain ⟨φ, iso, hA, pl, corr, os, ray, hE⟩ := L.translate_to ax hup hn bC hCA hCM
  exact ⟨φ, iso, hA, pl, corr, os, ray, hE, L.iso_transport ax hup hn (L.shiftU ax hup hn C bC hCM) φ iso hA hE
    pl corr os (ray L.M (out_refl ax.h3 ax.h4 (Ne.symm L.hAM)))⟩


include hup hn in
/-- **Bolyai's X depends only on the distance** (§24: X is a function of x alone): measured from
c₁ (on the L-line through c₁, with its congruent unit) over the step c₁c₂, it is L's X over an
equal step ac′.  The isometry φ of `shiftU_iso` takes c′ to c₂, commutes with carrying (the
parallel from φx to cm is unique, `omega_unique`), takes the congruent unit at c′ to the one at
c₂ (`side_cong_eq`), and so keeps the measure of the carried unit arc (`iso_transport`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem ratio_shift_invariant {C1 C2 C' : P} (bC1 : G.Bet L.A C1 L.M) (hC1A : C1 ≠ L.A)
    (hC1M : C1 ≠ L.M) (bC2 : G.Bet C1 C2 L.M) (hC2C1 : C2 ≠ C1) (hC2M : C2 ≠ L.M)
    (bC' : G.Bet L.A C' L.M) (hC'A : C' ≠ L.A) (hC'M : C' ≠ L.M) (e : G.Cong L.A C' C1 C2) :
    (L.shiftU ax hup hn C1 bC1 hC1M).ratio ax hup hn C2 bC2 hC2M = L.ratio ax hup hn C' bC' hC'M := by
  obtain ⟨φ, iso, hA, pl, corr, os, ray, hE, -⟩ := L.shiftU_iso ax hup hn bC1 hC1A hC1M
  have isoBet : ∀ X Y Z, G.Bet X Y Z → G.Bet (φ X) (φ Y) (φ Z) := fun X Y Z b =>
    bet_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b ⟨iso X Y, iso X Z, iso Y Z⟩
  have isoNe : ∀ X Y, X ≠ Y → φ X ≠ φ Y := fun X Y h e' => h (by
    have c := iso X Y
    rw [e'] at c
    exact ax.h3 _ _ _ c)
  have isoOut : ∀ {O X Y : P}, G.Out O X Y → G.Out (φ O) (φ X) (φ Y) := fun o =>
    ⟨isoNe _ _ o.1, isoNe _ _ o.2.1, o.2.2.imp (isoBet _ _ _) (isoBet _ _ _)⟩
  have isoA : ∀ X, G.Cong L.A X C1 (φ X) := fun X => by
    have i := iso L.A X
    rw [hA] at i
    exact i
  have oC2 : G.Out C1 C2 L.M := ⟨hC2C1, Ne.symm hC1M, Or.inl bC2⟩
  have hφC' : φ C' = C2 := out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ray C' ⟨hC'A, Ne.symm L.hAM, Or.inl bC'⟩)
      (out_symm oC2))
    (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 (isoA C')) e)
  have hφMC2 : φ L.M ≠ C2 := by
    rw [← hφC']
    exact isoNe _ _ (Ne.symm hC'M)
  have bφM : G.Bet C1 C2 (φ L.M) := by
    have b := isoBet _ _ _ bC'
    rw [hA, hφC'] at b
    exact b
  have rM2 : G.Out C2 (φ L.M) L.M := out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hφMC2
    (Ne.symm hC2M) (Ne.symm hC2C1) (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bφM) (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC2)
  -- φ commutes with carrying
  have carry_comm : ∀ X, G.LCurve L.A L.M L.P0 L.Q0 X →
      φ (L.carry ax C' X) = (L.shiftU ax hup hn C1 bC1 hC1M).carry ax C2 (φ X) := by
    intro X hX
    by_cases hXA : X = L.A
    · rw [hXA, L.carry_A ax bC' hC'A, hφC', hA]
      exact ((L.shiftU ax hup hn C1 bC1 hC1M).carry_A ax bC2 hC2C1).symm
    · have cX := L.corr_of_ne ax hX hXA
      have s := L.carry_spec ax hX (Ne.symm hC'A)
      have c1 := corr _ _ _ _ cX
      rw [hA] at c1
      have cφ := corr_out ax c1 (ray L.M (out_refl ax.h3 ax.h4 (Ne.symm L.hAM)))
      have hφX : G.LCurve C1 L.M L.P0 L.Q0 (φ X) := ⟨Or.inr ⟨_, cφ⟩, pl X hX.2⟩
      have hφXC : φ X ≠ C1 := by
        rw [← hA]
        exact isoNe _ _ hXA
      have s' := (L.shiftU ax hup hn C1 bC1 hC1M).carry_spec ax hφX (Ne.symm hC2C1)
      have cU : G.Corr (φ X) ((L.shiftU ax hup hn C1 bC1 hC1M).axis ax (φ X)) C1 L.M := by
        rcases ((L.shiftU ax hup hn C1 bC1 hC1M).axis_spec ax hφX).1 with ⟨e', -⟩ | c
        · exact absurd e' hφXC
        · exact c
      have oN := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn cφ.1 cU.1
      have oK := isoOut s.1
      exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
        (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
          (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oK oN) (out_symm s'.1))
        (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 (iso X (L.carry ax C' X)))
          (cong_trans ax.h1 ax.h2 s.2 (cong_trans ax.h1 ax.h2 e (cong_symm ax.h1 ax.h2 s'.2))))
  -- φ takes the congruent unit at c′ to the one at c₂
  have u' := L.unitPt_spec ax hup hn bC' hC'M
  have w := (L.shiftU ax hup hn C1 bC1 hC1M).unitPt_spec ax hup hn bC2 hC2M
  have hU : φ (L.unitPt ax hup hn C' bC' hC'M) = (L.shiftU ax hup hn C1 bC1 hC1M).unitPt ax hup hn C2 bC2 hC2M := by
    obtain ⟨_, cu⟩ := u'.1.1.resolve_left u'.2.1
    have c1 := corr _ _ _ _ cu
    rw [hφC'] at c1
    have cφ := corr_out ax c1 rM2
    have side : ((L.shiftU ax hup hn C1 bC1 hC1M).shiftU ax hup hn C2 bC2 hC2M).Side (φ (L.unitPt ax hup hn C' bC' hC'M)) := by
      refine ⟨⟨Or.inr ⟨_, cφ⟩, pl _ u'.1.2⟩, Or.inr ?_⟩
      have o1 := os _ _ _ _ u'.2.2.2
      rw [hφC', hE] at o1
      have o2 := os_sameline ax (Ne.symm hφMC2) hC2M (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
        (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 rM2) o1
      exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 w.2.2.2 (os_symm o2)
    have ch : G.Cong C2 (φ (L.unitPt ax hup hn C' bC' hC'M)) C2 ((L.shiftU ax hup hn C1 bC1 hC1M).unitPt ax hup hn C2 bC2 hC2M) := by
      have i := iso C' (L.unitPt ax hup hn C' bC' hC'M)
      rw [hφC'] at i
      have j := isoA L.E
      rw [hE] at j
      exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 i)
        (cong_trans ax.h1 ax.h2 u'.2.2.1 (cong_trans ax.h1 ax.h2 j (cong_symm ax.h1 ax.h2 w.2.2.1)))
    exact ((L.shiftU ax hup hn C1 bC1 hC1M).shiftU ax hup hn C2 bC2 hC2M).side_cong_eq ax hup hn side
      (((L.shiftU ax hup hn C1 bC1 hC1M).shiftU ax hup hn C2 bC2 hC2M).E_side ax) ch
  have key := (L.shiftU ax hup hn C' bC' hC'M).iso_transport ax hup hn
    ((L.shiftU ax hup hn C1 bC1 hC1M).shiftU ax hup hn C2 bC2 hC2M) φ iso hφC' hU pl corr os rM2 _
    (L.carry_E_in_unit ax hup hn bC' hC'A hC'M).1
  rw [carry_comm _ L.hE, hE] at key
  exact key


include hup hn in
/-- **The ratio is multiplicative** (§24: "X = ab : cd = cd : gk"): carrying from a to c₁ and
then from c₁ to c₂ multiplies the ratios — cd : ab for ac₂ is the product of those for ac₁ and
for c₁c₂ (measured from c₁).  Carrying composes (`carry_comp`); on the L-line through c₂ the
congruent units coincide, the unit carried from c₁ lies within them (`carry_E_in_unit`), and the
change of unit (`alen_change_unit`) with L′'s own measure (`shift_alen`) gives the product.  No
continuity hypothesis.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem ratio_mul {C1 C2 : P} (bC1 : G.Bet L.A C1 L.M) (hC1A : C1 ≠ L.A) (hC1M : C1 ≠ L.M)
    (bC2 : G.Bet C1 C2 L.M) (hC2C1 : C2 ≠ C1) (hC2M : C2 ≠ L.M) (bA2 : G.Bet L.A C2 L.M) :
    L.ratio ax hup hn C2 bA2 hC2M =
      L.ratio ax hup hn C1 bC1 hC1M * (L.shiftU ax hup hn C1 bC1 hC1M).ratio ax hup hn C2 bC2 hC2M := by
  have u1 := L.unitPt_spec ax hup hn bC1 hC1M
  have u2 := L.unitPt_spec ax hup hn bA2 hC2M
  have w := (L.shiftU ax hup hn C1 bC1 hC1M).unitPt_spec ax hup hn bC2 hC2M
  have oE : G.OS C2 L.M (L.unitPt ax hup hn C1 bC1 hC1M) L.E := os_sameline ax hC1M hC2M
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC2))) (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) u1.2.2.2
  have hw : (L.shiftU ax hup hn C1 bC1 hC1M).unitPt ax hup hn C2 bC2 hC2M = L.unitPt ax hup hn C2 bA2 hC2M :=
    (L.shiftU ax hup hn C2 bA2 hC2M).side_cong_eq ax hup hn
      ⟨w.1, Or.inr (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2.2.2.2
        (os_symm (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 w.2.2.2 oE)))⟩
      ((L.shiftU ax hup hn C2 bA2 hC2M).E_side ax)
      (cong_trans ax.h1 ax.h2 w.2.2.1 (cong_trans ax.h1 ax.h2 u1.2.2.1 (cong_symm ax.h1 ax.h2 u2.2.2.1)))
  have hW : (L.shiftU ax hup hn C1 bC1 hC1M).shiftU ax hup hn C2 bC2 hC2M = (L.shiftU ax hup hn C2 bA2 hC2M) := ext_pts rfl rfl rfl rfl hw
  have hY : L.carry ax C2 L.E = (L.shiftU ax hup hn C1 bC1 hC1M).carry ax C2 (L.carry ax C1 L.E) :=
    (L.carry_comp ax hup hn bC1 hC1A hC1M bC2 hC2C1 L.hE).symm
  have sK1 := L.carry_E_in_unit ax hup hn bC1 hC1A hC1M
  have vin := (L.shiftU ax hup hn C1 bC1 hC1M).carry_E_in_unit ax hup hn bC2 hC2C1 hC2M
  have sv := vin.1
  rw [hW] at sv
  have lv := vin.2
  rw [hw] at lv
  have lY := ((L.shiftU ax hup hn C1 bC1 hC1M).carry_le_iff ax hup hn bC2 hC2C1 hC2M sK1.1 ((L.shiftU ax hup hn C1 bC1 hC1M).E_side ax)).1 sK1.2
  have hE' := (L.shiftU ax hup hn C1 bC1 hC1M).carry_L ax hup hn bC2 hC2C1 hC2M (L.shiftU ax hup hn C1 bC1 hC1M).hE
  have hE'A := (L.shiftU ax hup hn C1 bC1 hC1M).carry_ne ax hup hn bC2 hC2C1 hC2M (L.shiftU ax hup hn C1 bC1 hC1M).hE (L.shiftU ax hup hn C1 bC1 hC1M).hEA
  have cu := (L.shiftU ax hup hn C2 bA2 hC2M).alen_change_unit ax hup hn hE' hE'A sv lv lY
  have eV : (L.shiftU ax hup hn C2 bA2 hC2M).withUnit ((L.shiftU ax hup hn C1 bC1 hC1M).carry ax C2 (L.shiftU ax hup hn C1 bC1 hC1M).E) hE' hE'A = (L.shiftU ax hup hn C1 bC1 hC1M).shift ax hup hn C2 bC2 hC2C1 hC2M :=
    ext_pts rfl rfl rfl rfl rfl
  have sa := (L.shiftU ax hup hn C1 bC1 hC1M).shift_alen ax hup hn bC2 hC2C1 hC2M sK1.1
  show (L.shiftU ax hup hn C2 bA2 hC2M).alen ax hup hn (L.carry ax C2 L.E) =
    (L.shiftU ax hup hn C1 bC1 hC1M).alen ax hup hn (L.carry ax C1 L.E) *
      ((L.shiftU ax hup hn C1 bC1 hC1M).shiftU ax hup hn C2 bC2 hC2M).alen ax hup hn ((L.shiftU ax hup hn C1 bC1 hC1M).carry ax C2 (L.shiftU ax hup hn C1 bC1 hC1M).E)
  rw [hY, cu, eV, sa, hW]
  ring


/-! ### §24: monotone multiplicative functions are powers (real analysis) -/

omit ax in
/-- Two reals that agree up to c/2ⁿ⁺ⁿ⁰ for every n. -/
theorem dyadic_le_c {a b c : ℝ} (n0 : ℕ) (hc : 0 ≤ c) (h : ∀ n : ℕ, a ≤ b + c / 2 ^ (n + n0)) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  have hba : b < a := not_le.mp hab
  exfalso
  have hc1 : (0 : ℝ) < c + 1 := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (a - b) / (c + 1) from div_pos (by linarith [hba]) hc1)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hn' : (1 / 2 : ℝ) ^ n * (c + 1) < a - b := by
    have h' := hn
    rw [lt_div_iff₀ hc1] at h'
    exact h'
  have h2 : (1 : ℝ) ≤ 2 ^ n0 := by exact_mod_cast Nat.one_le_two_pow
  have e1 : c / 2 ^ (n + n0) ≤ c / 2 ^ n := by
    rw [pow_add]
    exact div_le_div_of_nonneg_left hc (by positivity) (le_mul_of_one_le_right (by positivity) h2)
  have e2 : c / 2 ^ n = (1 / 2 : ℝ) ^ n * c := by
    rw [one_div_pow]
    ring
  have e3 : (1 / 2 : ℝ) ^ n * c ≤ (1 / 2 : ℝ) ^ n * (c + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have := h n
  linarith [e1, e2, e3, hn']

omit ax in
/-- **An additive, non-increasing function on an interval is linear**: if h(s + t) = h s + h t
and h is non-increasing on (0, a), then h t = (t/s)·h s.  (Cut s into N = 2ⁿ equal parts u;
t lies between k·u and (k + 1)·u, so h t is within −h u = −h s/N of (t/s)·h s.) -/
theorem additive_mono_linear {a : ℝ} (h : ℝ → ℝ)
    (hadd : ∀ s t, 0 < s → 0 < t → s + t < a → h (s + t) = h s + h t)
    (hmono : ∀ s t, 0 < s → s ≤ t → t < a → h t ≤ h s) {s t : ℝ} (hs : 0 < s) (hsa : s < a)
    (ht : 0 < t) (hta : t < a) : h t = t / s * h s := by
  have hs0 : s ≠ 0 := hs.ne'
  have hmul : ∀ m : ℕ, 1 ≤ m → ∀ u, 0 < u → (m : ℝ) * u < a → h (m * u) = m * h u := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro u _ _
      simp
    | succ k hk ih =>
      intro u hu hk1
      have hkpos : 0 < (k : ℝ) * u := mul_pos (by exact_mod_cast (show 0 < k by omega)) hu
      have e : ((k + 1 : ℕ) : ℝ) * u = k * u + u := by
        push_cast
        ring
      have hk1' : (k : ℝ) * u < a := by
        rw [e] at hk1
        linarith
      rw [e, hadd _ _ hkpos hu (by rw [← e]; exact hk1), ih u hu hk1']
      push_cast
      ring
  have hsn : h s ≤ 0 := by
    have e := hadd (s / 2) (s / 2) (by linarith) (by linarith) (by linarith)
    rw [add_halves] at e
    have m := hmono (s / 2) s (by linarith) (by linarith) hsa
    linarith
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one
    (show 0 < min t ((a - t) / 2) / s from div_pos (lt_min ht (by linarith)) hs)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have bounds : ∀ n : ℕ, h t ≤ t / s * h s + -h s / 2 ^ (n + n0) ∧
      t / s * h s ≤ h t + -h s / 2 ^ (n + n0) := by
    intro n
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ (n + n0) := ⟨_, rfl⟩
    have hNr : (N : ℝ) = 2 ^ (n + n0) := by
      rw [hN, Nat.cast_pow, Nat.cast_ofNat]
    have hNpos : (0 : ℝ) < N := by
      rw [hNr]
      positivity
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = s / N := ⟨_, rfl⟩
    have hupos : 0 < u := by
      rw [hu]
      exact div_pos hs hNpos
    have hsN : (N : ℝ) * u = s := by
      rw [hu]
      field_simp [hN0]
    have hu_small : u < min t ((a - t) / 2) := by
      have h1 : u = s * (1 / 2) ^ (n + n0) := by
        rw [hu, hNr, one_div_pow]
        ring
      have h2 : (1 / 2 : ℝ) ^ (n + n0) ≤ (1 / 2) ^ n0 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [h1]
      calc s * (1 / 2) ^ (n + n0) ≤ s * (1 / 2) ^ n0 := mul_le_mul_of_nonneg_left h2 hs.le
        _ < s * (min t ((a - t) / 2) / s) := mul_lt_mul_of_pos_left hn0 hs
        _ = min t ((a - t) / 2) := by field_simp [hs0]
    have hut : u ≤ t := _root_.le_trans hu_small.le (min_le_left _ _)
    have hua : u < (a - t) / 2 := lt_of_lt_of_le hu_small (min_le_right _ _)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊t / u⌋₊ := ⟨_, rfl⟩
    have hk1 : (k : ℝ) ≤ t / u := by
      rw [hk]
      exact Nat.floor_le (div_pos ht hupos).le
    have hk2 : t / u < k + 1 := by
      rw [hk]
      exact Nat.lt_floor_add_one _
    have hkge : 1 ≤ k := by
      rw [hk]
      exact Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hupos, one_mul]; exact hut)
    have hku : (k : ℝ) * u ≤ t := by
      have h' := hk1
      rw [le_div_iff₀ hupos] at h'
      exact h'
    have hk1u : t < ((k + 1 : ℕ) : ℝ) * u := by
      push_cast
      have h' := hk2
      rw [div_lt_iff₀ hupos] at h'
      exact h'
    have hk1a : ((k + 1 : ℕ) : ℝ) * u < a := by
      have e : ((k + 1 : ℕ) : ℝ) * u = k * u + u := by
        push_cast
        ring
      rw [e]
      linarith [hku, hua]
    have hkpos : 0 < (k : ℝ) * u := mul_pos (by exact_mod_cast (show 0 < k by omega)) hupos
    have eN := hmul N (by rw [hN]; exact Nat.one_le_two_pow) u hupos (by rw [hsN]; exact hsa)
    rw [hsN] at eN
    have eK := hmul k hkge u hupos (by linarith)
    have eK1 := hmul (k + 1) (by omega) u hupos hk1a
    have m1 := hmono _ _ hkpos hku hta
    have m2 := hmono _ _ ht hk1u.le hk1a
    rw [eK] at m1
    rw [eK1] at m2
    push_cast at m2
    have hu0 : h u ≤ 0 := by
      have e2 := hadd u u hupos hupos (by linarith)
      have m := hmono u (u + u) hupos (by linarith) (by linarith)
      linarith [e2, m]
    have ets : t / s * h s = t / u * h u := by
      rw [eN, ← hsN]
      field_simp [hN0, hupos.ne']
    have hhu : -h u = -h s / 2 ^ (n + n0) := by
      rw [eN, ← hNr]
      field_simp [hN0]
    have A1 := mul_le_mul_of_nonpos_right (show t / u - 1 ≤ (k : ℝ) by linarith) hu0
    have A2 := mul_le_mul_of_nonpos_right (show (k : ℝ) + 1 ≤ t / u + 1 by linarith) hu0
    have f1 : (t / u - 1) * h u = t / u * h u - h u := by ring
    have f2 : (t / u + 1) * h u = t / u * h u + h u := by ring
    constructor
    · linarith [m1, A1, f1, ets, hhu]
    · linarith [m2, A2, f2, ets, hhu]
  exact _root_.le_antisymm (dyadic_le_c n0 (by linarith [hsn]) fun n => (bounds n).1)
    (dyadic_le_c n0 (by linarith [hsn]) fun n => (bounds n).2)

omit ax in
/-- **A positive, multiplicative, non-increasing function on an interval is a power**:
g t = (g s)^(t/s) (`additive_mono_linear` for log g). -/
theorem mul_mono_pow {a : ℝ} (g : ℝ → ℝ) (hpos : ∀ s, 0 < s → s < a → 0 < g s)
    (hmul : ∀ s t, 0 < s → 0 < t → s + t < a → g (s + t) = g s * g t)
    (hmono : ∀ s t, 0 < s → s ≤ t → t < a → g t ≤ g s) {s t : ℝ} (hs : 0 < s) (hsa : s < a)
    (ht : 0 < t) (hta : t < a) : g t = g s ^ (t / s) := by
  have hl : Real.log (g t) = t / s * Real.log (g s) :=
    additive_mono_linear (a := a) (fun x => Real.log (g x))
      (fun x y hx hy hxy => by
        show Real.log (g (x + y)) = Real.log (g x) + Real.log (g y)
        rw [hmul x y hx hy hxy, Real.log_mul (hpos x hx (by linarith)).ne' (hpos y hy (by linarith)).ne'])
      (fun x y hx hxy hya => Real.log_le_log (hpos y (by linarith) hya) (hmono x y hx hxy hya))
      hs hsa ht hta
  rw [Real.rpow_def_of_pos (hpos s hs hsa), mul_comm, ← hl, Real.exp_log (hpos t ht hta)]


/-! ### §24: Y = X^(y/x) -/

/-- **A length frame on the axis line am**: lengths along am, in units of am. -/
noncomputable def amFrame : G.Frame where
  Q := Classical.choose (extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 L.M L.A)
  O := L.A
  E := L.M
  bQ := bet_symm ax.h3 ax.h4 ax.h6 ax.h7
    (Classical.choose_spec (extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 L.M L.A)).1
  hQO := Ne.symm (Classical.choose_spec (extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 L.M L.A)).2
  hOE := L.hAM

theorem am_out {X : P} (bX : G.Bet (L.amFrame ax).Q L.A X) (hXA : X ≠ L.A) : G.Out L.A X L.M :=
  out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hXA (Ne.symm L.hAM) (L.amFrame ax).hQO
    (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bX) (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 (L.amFrame ax).bQ)

theorem am_lt_bet {X Y : P} (o : G.Out L.A X Y) (l : (L.amFrame ax).len ax L.A X < (L.amFrame ax).len ax L.A Y) :
    G.Bet L.A X Y := by
  rcases o.2.2 with b | b
  · exact b
  · exfalso
    have e := (L.amFrame ax).len_add ax b
    have n := (L.amFrame ax).len_nonneg ax Y X
    linarith [e, n, l]

/-- Every length strictly between 0 and 1 (in units of am) is the length ax of one point x of the
segment am (`len_surj`). -/
theorem am_point {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∃ X, G.Bet L.A X L.M ∧ X ≠ L.A ∧ X ≠ L.M ∧ (L.amFrame ax).len ax L.A X = x := by
  obtain ⟨X, bX, lX⟩ := (L.amFrame ax).len_surj ax h0.le
  have len1 : (L.amFrame ax).len ax L.A L.M = 1 := (L.amFrame ax).len_unit ax
  have lX' : (L.amFrame ax).len ax L.A X = x := lX
  have hXA : X ≠ L.A := fun e => by
    rw [e, (L.amFrame ax).len_self ax] at lX'
    linarith
  have bXM : G.Bet L.A X L.M := L.am_lt_bet ax (L.am_out ax bX hXA) (by rw [lX', len1]; exact h1)
  exact ⟨X, bXM, hXA, fun e => by rw [e, len1] at lX'; linarith, lX'⟩

theorem ratio_congr {X Y : P} (e : X = Y) (bX : G.Bet L.A X L.M) (hXM : X ≠ L.M)
    (bY : G.Bet L.A Y L.M) (hYM : Y ≠ L.M) : L.ratio ax hup hn X bX hXM = L.ratio ax hup hn Y bY hYM := by
  subst e
  rfl

include hup hn in
/-- **§24, the ratio as a power of the distance**: for c, d strictly between a and m, the ratio
cd : ab for ad is the ratio for ac raised to the power ad/ac (lengths along am).  The ratio, as a
function of the distance, is multiplicative (`ratio_mul`, `ratio_shift_invariant`), positive
(arc continuity on the L-lines along am, `ratio_pos`) and non-increasing (`ratio_le_one`), hence a
power (`mul_mono_pow`).  Footprint: A1–A8, A11, `Upper3`, `Normal3` and `ArcCont` on the L-lines
along am. -/
theorem bolyai_24_ratio
    (hc : ∀ C (bC : G.Bet L.A C L.M) (hCM : C ≠ L.M), (L.shiftU ax hup hn C bC hCM).ArcCont ax hup hn)
    {C D : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (bD : G.Bet L.A D L.M) (hDA : D ≠ L.A) (hDM : D ≠ L.M) :
    L.ratio ax hup hn D bD hDM =
      L.ratio ax hup hn C bC hCM ^ ((L.amFrame ax).len ax L.A D / (L.amFrame ax).len ax L.A C) := by
  have len1 : (L.amFrame ax).len ax L.A L.M = 1 := (L.amFrame ax).len_unit ax
  have lpos : ∀ X, G.Bet L.A X L.M → X ≠ L.A → X ≠ L.M →
      0 < (L.amFrame ax).len ax L.A X ∧ (L.amFrame ax).len ax L.A X < 1 := by
    intro X bX hXA hXM
    have e := (L.amFrame ax).len_add ax bX
    have n1 := (L.amFrame ax).len_nonneg ax L.A X
    have n2 := (L.amFrame ax).len_nonneg ax X L.M
    have z1 : (L.amFrame ax).len ax L.A X ≠ 0 := fun h => hXA (((L.amFrame ax).len_eq_zero_iff ax).1 h).symm
    have z2 : (L.amFrame ax).len ax X L.M ≠ 0 := fun h => hXM (((L.amFrame ax).len_eq_zero_iff ax).1 h)
    have p2 := lt_of_le_of_ne n2 (Ne.symm z2)
    exact ⟨lt_of_le_of_ne n1 (Ne.symm z1), by linarith [e, len1, p2]⟩
  choose Pt hPt using fun (x : ℝ) (h0 : 0 < x) (h1 : x < 1) => L.am_point ax h0 h1
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ x (h0 : 0 < x) (h1 : x < 1),
      g x = L.ratio ax hup hn (Pt x h0 h1) (hPt x h0 h1).1 (hPt x h0 h1).2.2.1 :=
    ⟨fun x => if h : 0 < x ∧ x < 1 then
        L.ratio ax hup hn (Pt x h.1 h.2) (hPt x h.1 h.2).1 (hPt x h.1 h.2).2.2.1 else 1,
      fun x h0 h1 => by simp [h0, h1]⟩
  have same : ∀ X Y, G.Bet L.A X L.M → X ≠ L.A → G.Bet L.A Y L.M → Y ≠ L.A →
      (L.amFrame ax).len ax L.A X = (L.amFrame ax).len ax L.A Y → X = Y := by
    intro X Y bX hXA bY hYA e
    have oX : G.Out L.A X L.M := ⟨hXA, Ne.symm L.hAM, Or.inl bX⟩
    have oY : G.Out L.A Y L.M := ⟨hYA, Ne.symm L.hAM, Or.inl bY⟩
    exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
      (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oX (out_symm oY)) (((L.amFrame ax).cong_iff_len_eq ax).2 e)
  have gval : ∀ X (bX : G.Bet L.A X L.M) (hXA : X ≠ L.A) (hXM : X ≠ L.M),
      g ((L.amFrame ax).len ax L.A X) = L.ratio ax hup hn X bX hXM := by
    intro X bX hXA hXM
    have hl := lpos X bX hXA hXM
    rw [hg _ hl.1 hl.2]
    have sp := hPt _ hl.1 hl.2
    exact L.ratio_congr ax hup hn (same _ _ sp.1 sp.2.1 bX hXA sp.2.2.2) _ _ _ _
  have hpos : ∀ x, 0 < x → x < 1 → 0 < g x := by
    intro x h0 h1
    rw [hg x h0 h1]
    have sp := hPt x h0 h1
    exact L.ratio_pos ax hup hn sp.1 sp.2.1 sp.2.2.1 (hc _ _ _)
  have hmulg : ∀ s t, 0 < s → 0 < t → s + t < 1 → g (s + t) = g s * g t := by
    intro s t hs ht hst
    have h1s : s < 1 := by linarith
    have h1t : t < 1 := by linarith
    have hst0 : 0 < s + t := by linarith
    have p1 := hPt s hs h1s
    have p2 := hPt (s + t) hst0 hst
    have p' := hPt t ht h1t
    rw [hg s hs h1s, hg (s + t) hst0 hst, hg t ht h1t]
    have o1 : G.Out L.A (Pt s hs h1s) L.M := ⟨p1.2.1, Ne.symm L.hAM, Or.inl p1.1⟩
    have o2 : G.Out L.A (Pt (s + t) hst0 hst) L.M := ⟨p2.2.1, Ne.symm L.hAM, Or.inl p2.1⟩
    have b12 : G.Bet L.A (Pt s hs h1s) (Pt (s + t) hst0 hst) :=
      L.am_lt_bet ax (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o1 (out_symm o2))
        (by rw [p1.2.2.2, p2.2.2.2]; linarith)
    have bC12 := bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 b12 p2.1
    have h21 : Pt (s + t) hst0 hst ≠ Pt s hs h1s := fun e => by
      have l2 := p2.2.2.2
      rw [e, p1.2.2.2] at l2
      linarith
    have ec : G.Cong L.A (Pt t ht h1t) (Pt s hs h1s) (Pt (s + t) hst0 hst) := by
      apply ((L.amFrame ax).cong_iff_len_eq ax).2
      have e := (L.amFrame ax).len_add ax b12
      rw [p'.2.2.2]
      linarith [e, p1.2.2.2, p2.2.2.2]
    rw [L.ratio_mul ax hup hn p1.1 p1.2.1 p1.2.2.1 bC12 h21 p2.2.2.1 p2.1,
      L.ratio_shift_invariant ax hup hn p1.1 p1.2.1 p1.2.2.1 bC12 h21 p2.2.2.1 p'.1 p'.2.1 p'.2.2.1 ec]
  have hmonog : ∀ s t, 0 < s → s ≤ t → t < 1 → g t ≤ g s := by
    intro s t hs hst ht1
    rcases eq_or_lt_of_le hst with e | hlt
    · subst e
      exact le_rfl
    · have hd : 0 < t - s := by linarith
      have e := hmulg s (t - s) hs hd (by linarith)
      rw [show s + (t - s) = t by ring] at e
      rw [e]
      have g1 : g (t - s) ≤ 1 := by
        rw [hg _ hd (by linarith)]
        exact L.ratio_le_one ax hup hn _ _
      exact mul_le_of_le_one_right (hpos s hs (by linarith)).le g1
  have lC := lpos C bC hCA hCM
  have lD := lpos D bD hDA hDM
  have r := mul_mono_pow (a := 1) g hpos hmulg hmonog lC.1 lC.2 lD.1 lD.2
  rw [gval D bD hDA hDM, gval C bC hCA hCM] at r
  exact r

include hup hn in
/-- **Bolyai's §24: Y = X^(y/x)** ("Y = X^(y/x)"): for distances x = ac and y = ad along the axis,
the ratios X = ab : cd and Y of corresponding arcs satisfy Y = X^(y/x) — the commensurable case by
`ratio_mul` and its incommensurable extension ("Idem ad casum incommensurabilitatis facile
extenditur") by monotonicity (`mul_mono_pow`).  Together with `bigX_sigma` (X = 1 in Σ) and
`bigX_S` (X > 1 in S) this is all of §24.  Footprint: A1–A8, A11, `Upper3`, `Normal3` and
`ArcCont` on the L-lines along am. -/
theorem bolyai_24
    (hc : ∀ C (bC : G.Bet L.A C L.M) (hCM : C ≠ L.M), (L.shiftU ax hup hn C bC hCM).ArcCont ax hup hn)
    {C D : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (bD : G.Bet L.A D L.M) (hDA : D ≠ L.A) (hDM : D ≠ L.M) :
    L.bigX ax hup hn D bD hDM =
      L.bigX ax hup hn C bC hCM ^ ((L.amFrame ax).len ax L.A D / (L.amFrame ax).len ax L.A C) := by
  have hp := L.ratio_pos ax hup hn bC hCA hCM (hc _ _ _)
  show 1 / L.ratio ax hup hn D bD hDM = (1 / L.ratio ax hup hn C bC hCM) ^ ((L.amFrame ax).len ax L.A D / (L.amFrame ax).len ax L.A C)
  rw [L.bolyai_24_ratio ax hup hn hc bC hCA hCM bD hDA hDM, one_div, one_div, Real.inv_rpow hp.le]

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
#print axioms LFrame.bolyai_23_dyadic
#print axioms LFrame.carry_le_iff
#print axioms LFrame.bolyai_23_ratio
#print axioms LFrame.carry_comp
#print axioms LFrame.shift_shift
#print axioms unit_copy
#print axioms par_chord
#print axioms LFrame.carry_chord_le
#print axioms LFrame.carry_E_in_unit
#print axioms LFrame.bigX_sigma
#print axioms LFrame.bigX_S
#print axioms LFrame.alen_add
#print axioms LFrame.alen_change_unit
#print axioms LFrame.chain_unique
#print axioms LFrame.shift_alen
#print axioms translation_exists
#print axioms LFrame.shiftU_iso
#print axioms LFrame.ratio_shift_invariant
#print axioms LFrame.ratio_mul
#print axioms LFrame.bolyai_24

end Tarski
end Bolyai.Absolute
