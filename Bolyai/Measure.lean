import Bolyai.Absolute

/-!
# Measure: real lengths from Tarski's axioms and Dedekind's axiom

STATUS: compiles through §31 (2026-12-21); last round R10 (§31: the trigonometry of
right triangles).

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

/-- An **isometry carrying the parallel structure**: a map of space that keeps distances,
corresponding parallels and sides.  Half-turns about lines are such maps (`isIso_refl`), and so
are their composites; they carry each F, each L-line and its arc measure to another. -/
def IsIso (T : Tarski P) (φ : P → P) : Prop :=
  (∀ X Y, T.Cong X Y (φ X) (φ Y)) ∧
    (∀ B N A' M', T.Corr B N A' M' → T.Corr (φ B) (φ N) (φ A') (φ M')) ∧
    (∀ K L' X Y, T.OS K L' X Y → T.OS (φ K) (φ L') (φ X) (φ Y))

/-- **The leg point of a right L-triangle** (§25): on the F of am and in the plane α (of p₁, v₁)
through am, the point d of F whose axis passes through the foot b of c on α — so the L-line dc
lies in the plane through the axes of c and d perpendicular to α, and the L-angle at d is right.
-/
def IsLeg (T : Tarski P) (A M P1 V1 C D : P) : Prop :=
  T.FSurf A M D ∧ T.Cong D P1 D V1 ∧ ∃ B N, T.Cong B P1 B V1 ∧
    (∀ W, T.Cong W P1 W V1 → T.Per C B W) ∧ ((D = A ∧ N = M) ∨ T.Corr D N A M) ∧ T.Col D N B


/-- **A circle about an axis, on F** (§21, §25): c lies in the plane through a perpendicular to
am (am ⊥ ac), cp ∥ am, and e is the point of the line am on the F of cp.  The circle about am
through c is then the L-circle about e on that F, with L-radius ec: Bolyai reads ○ac through it. -/
def CircFig (T : Tarski P) (A M C E : P) : Prop :=
  T.Per M A C ∧ ¬ T.Col A M C ∧ T.Col A M E ∧ ∃ Pc, T.BolyaiPar C Pc A M ∧ T.FSurf C Pc E

/-- **A right L-triangle with its angle frame** (§25): on the F of am, the hypotenuse ac in the
plane β (of p₀, q₀) through am, the leg point d of c on the plane α (of p₁, v₁) through am, and
the perpendiculars ay in β (on c's side) and az in α to am at a — the L-angle at a is yaz (§20). -/
def RightL (T : Tarski P) (A M P0 Q0 P1 V1 C D Y Z : P) : Prop :=
  A ≠ M ∧ P0 ≠ Q0 ∧ P1 ≠ V1 ∧ T.Cong A P0 A Q0 ∧ T.Cong M P0 M Q0 ∧ T.Cong C P0 C Q0 ∧
    T.Cong Y P0 Y Q0 ∧ T.Cong A P1 A V1 ∧ T.Cong M P1 M V1 ∧ T.Cong Z P1 Z V1 ∧
    T.Per M A Y ∧ T.Per M A Z ∧ Y ≠ A ∧ Z ≠ A ∧ T.OS A M C Y ∧ ¬ T.Cong C P1 C V1 ∧
    T.FSurf A M C ∧ T.IsLeg A M P1 V1 C D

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



/-- One side of a line, read from other points of the same line. -/
theorem os_sameline {U V U' V' X Y : P} (hUV : U ≠ V) (hU'V' : U' ≠ V') (cU : G.Col U V U')
    (cV : G.Col U V V') (os : G.OS U V X Y) : G.OS U' V' X Y := by
  obtain ⟨T, t1, t2⟩ := os
  exact ⟨T, ts_sameline ax hUV hU'V' cU cV t1, ts_sameline ax hUV hU'V' cU cV t2⟩

include hup hn in
/-- **A translation along am keeps every plane through am** (§25: the planes of the pencil
through am are carried into themselves).  The translation τ of `translation_exists` — half-turns
about the perpendiculars to am in the plane β of p₀, q₀ at a and at the midpoint h of ac — also
keeps a second plane α through am.  Take z in α perpendicular to am at a; each half-turn moves it
to the other side of β, so τz is on z's side of β, perpendicular to am at c.  Its angle with the
perpendicular to am in β is that of z (isometry), which is the angle of α (`dihedral_move`); so τz
is on α's perpendicular at c (`conga_os_out3`, in the plane normal to am at c), and τ maps α onto
the plane through c, τm, τz — α itself (`plane_eq`).
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem axial_translation {P0 Q0 P1 V1 A M C E X0 : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ V1)
    (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0) (hE0 : G.Cong E P0 E Q0) (nE : ¬ G.Col A M E)
    (hA1 : G.Cong A P1 A V1) (hM1 : G.Cong M P1 M V1) (hX01 : G.Cong X0 P1 X0 V1)
    (nX0 : ¬ G.Col A M X0) (bC : G.Bet A C M) (hCA : C ≠ A) (hCM : C ≠ M) :
    ∃ τ : P → P, G.IsIso τ ∧ τ A = C ∧ G.Out C (τ M) M ∧
      (∀ X, G.Cong X P0 X Q0 → G.Cong (τ X) P0 (τ X) Q0) ∧
      (∀ X, G.Cong (τ X) P0 (τ X) Q0 → G.Cong X P0 X Q0) ∧
      (∀ X, G.OS A M E X → G.OS A M E (τ X)) ∧ (∀ X, G.OS A M E (τ X) → G.OS A M E X) ∧
      (∃ τ' : P → P, G.IsIso τ' ∧ ∀ X, τ (τ' X) = X) ∧
      ((∀ X, G.Cong X P1 X V1 → G.Cong (τ X) P1 (τ X) V1) ∧
        (∀ X, G.Cong (τ X) P1 (τ X) V1 → G.Cong X P1 X V1)) := by
  have hAM : A ≠ M := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nE
  obtain ⟨Q1, p1, o1⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nE
  have n1 : ¬ G.Col A M Q1 := by
    obtain ⟨_, -, t⟩ := o1
    exact t.1
  have hQ1 : Q1 ≠ A := fun e => n1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have hQ10 : G.Cong Q1 P0 Q1 Q0 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAM hA0 hM0 hE0 (os_symm o1)
  obtain ⟨H, mH⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A C
  have hHA : H ≠ A := fun e => by
    have c := mH.2
    rw [e] at c
    exact hCA (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c)).symm
  have cAMH : G.Col A M H := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hCA)
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (Or.inl bC)
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mH.1)))
  have toAM : ∀ {W : P}, G.Col H A W → G.Col A M W := fun k =>
    col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hHA (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) (col_rot (col_rot cAMH)) k
  have nHE : ¬ G.Col H A E := fun k => nE (toAM k)
  have hH0 : G.Cong H P0 H Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cAMH hAM hA0 hM0
  obtain ⟨Q2, p2, o2⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nHE
  have n2 : ¬ G.Col H A Q2 := by
    obtain ⟨_, -, t⟩ := o2
    exact t.1
  have hQ2 : Q2 ≠ H := fun e => n2 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have hQ20 : G.Cong Q2 P0 Q2 Q0 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hHA hH0 hA0 hE0 (os_symm o2)
  choose σ1 s1 using fun X => reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A Q1 X
  choose σ2 s2 using fun X => reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 H Q2 X
  have u1 : A ≠ Q1 := Ne.symm hQ1
  have u2 : H ≠ Q2 := Ne.symm hQ2
  have cong : ∀ X Y, G.Cong X Y (σ2 (σ1 X)) (σ2 (σ1 Y)) := fun X Y =>
    cong_trans ax.h1 ax.h2 (l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1 (s1 X) (s1 Y)) (l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (s2 (σ1 X)) (s2 (σ1 Y)))
  have eA1 : σ1 A = A := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s1 A)
    (reflectL_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))))
  have eQ1 : σ1 Q1 = Q1 := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s1 Q1)
    (reflectL_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have eQ2 : σ2 Q2 = Q2 := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s2 Q2)
    (reflectL_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have rAC : G.ReflectL H Q2 A C := reflectL_perp ax hQ2 p2 hHA (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) mH
  have e2A : σ2 A = C := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s2 A) rAC
  have e2C : σ2 C = A := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s2 C)
    (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 rAC)
  have eAC : σ2 (σ1 A) = C := by rw [eA1]; exact e2A
  have isoτ : G.IsIso (fun X => σ2 (σ1 X)) :=
    ⟨cong, fun B N A' M' h => reflectL_corr ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (s2 _) (s2 _) (s2 _) (s2 _)
      (reflectL_corr ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1 (s1 B) (s1 N) (s1 A') (s1 M') h),
    fun K L X Y h => reflectL_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (s2 _) (s2 _) (s2 _) (s2 _)
      (reflectL_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1 (s1 K) (s1 L) (s1 X) (s1 Y) h)⟩
  have plβ : ∀ X, G.Cong X P0 X Q0 → G.Cong (σ2 (σ1 X)) P0 (σ2 (σ1 X)) Q0 := fun X hX =>
    reflect_plane ax u2 hH0 hQ20 (reflect_plane ax u1 hA0 hQ10 hX (s1 X)) (s2 (σ1 X))
  -- the ray am goes into the ray cm
  have rayM : G.Out C (σ2 (σ1 M)) M := by
    obtain ⟨X1, m1⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A M
    have cAMM : G.Col A M M := Or.inl (bet_trivial ax.h3 ax.h4 _ _)
    have e1 : σ1 M = X1 := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s1 M) (reflectL_perp ax hQ1 p1 hAM cAMM m1)
    have oM : G.Out A M M := out_refl ax.h3 ax.h4 (Ne.symm hAM)
    have bC1 : G.Bet C A X1 := bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
      (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oM (out_symm ⟨hCA, Ne.symm hAM, Or.inl bC⟩)) m1.1
    have cAMX1 : G.Col A M X1 := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm oM.1)
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) cAMM
      (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 m1.1)))
    have cHA : G.Col H A X1 := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM cAMH (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) cAMX1
    obtain ⟨Y, mY⟩ := reflect_exists ax.h1 ax.h2 ax.h4 H X1
    have e2 : σ2 X1 = Y := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s2 X1) (reflectL_perp ax hQ2 p2 hHA cHA mY)
    have bY : G.Bet A C Y := l7_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 mH) mH mY bC1
    have cXY := cong M A
    rw [eAC, e1, e2] at cXY
    rw [e1, e2]
    have hYC : Y ≠ C := fun e => by
      rw [e] at cXY
      exact oM.1 (ax.h3 _ _ _ cXY)
    exact out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hYC (Ne.symm hCM) (Ne.symm hCA)
      (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bY) (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC)
  -- the plane β is carried onto itself
  have colrev : ∀ {X Y Z : P}, G.Col (σ2 (σ1 X)) (σ2 (σ1 Y)) (σ2 (σ1 Z)) → G.Col X Y Z := fun k => by
    have rv : ∀ {U V W : P}, G.Bet (σ2 (σ1 U)) (σ2 (σ1 V)) (σ2 (σ1 W)) → G.Bet U V W := fun b =>
      bet_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b ⟨cong_symm ax.h1 ax.h2 (cong _ _), cong_symm ax.h1 ax.h2 (cong _ _),
        cong_symm ax.h1 ax.h2 (cong _ _)⟩
    rcases k with b | b | b
    · exact Or.inl (rv b)
    · exact Or.inr (Or.inl (rv b))
    · exact Or.inr (Or.inr (rv b))
  have imgβ : ∀ {U : P}, G.Cong U P0 U Q0 →
      G.Cong (σ2 (σ1 U)) (σ2 (σ1 P0)) (σ2 (σ1 U)) (σ2 (σ1 Q0)) := fun hU =>
    cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 (cong _ _)) (cong_trans ax.h1 ax.h2 hU (cong _ _))
  have backβ : ∀ X, G.Cong (σ2 (σ1 X)) P0 (σ2 (σ1 X)) Q0 → G.Cong X P0 X Q0 := fun X hX => by
    have iA := imgβ hA0
    rw [eAC] at iA
    have hC0' : G.Cong C P0 C Q0 :=
      plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) hAM hA0 hM0
    have nCME : ¬ G.Col C (σ2 (σ1 M)) (σ2 (σ1 E)) := fun k => by
      rw [← eAC] at k
      exact nE (colrev k)
    have h' := plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hC0' (plβ M hM0) (plβ E hE0) iA (imgβ hM0) (imgβ hE0) nCME hX
    exact cong_trans ax.h1 ax.h2 (cong X P0) (cong_trans ax.h1 ax.h2 h' (cong_symm ax.h1 ax.h2 (cong X Q0)))
  -- each half-turn keeps e's side of am
  obtain ⟨M1, m1⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A M
  have eM1 : σ1 M = M1 := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s1 M)
    (reflectL_perp ax hQ1 p1 hAM (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) m1)
  have hM1A : A ≠ M1 := fun e => by
    have c := m1.2
    rw [← e] at c
    exact hAM (ax.h3 _ _ _ c).symm
  have oEQ2' : G.OS A M E Q2 := os_sameline ax hHA hAM (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) (col_rot (col_rot cAMH)) o2
  have cAMC' : G.Col A M C := Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))
  have f1 : ∀ Y, G.OS A M E Y → G.OS A M E (σ1 Y) := fun Y h => by
    have o := reflectL_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1 (s1 A) (s1 M) (s1 Q1) (s1 Y) (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm o1) h)
    rw [eA1, eQ1, eM1] at o
    exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o1 (os_sameline ax hM1A hAM
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (Or.inr (Or.inr m1.1)) o)
  have f2 : ∀ Y, G.OS A M E Y → G.OS A M E (σ2 Y) := fun Y h => by
    have h2 := os_sameline ax hAM (Ne.symm hCA) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) cAMC'
      (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oEQ2') h)
    have o := reflectL_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (s2 A) (s2 C) (s2 Q2) (s2 Y) h2
    rw [e2A, e2C, eQ2] at o
    exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oEQ2' (os_sameline ax hCA hAM (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) (col_rot (col_rot cAMC')) o)
  have inv1 : ∀ Y, σ1 (σ1 Y) = Y := fun Y =>
    reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s1 (σ1 Y)) (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 (s1 Y))
  have inv2 : ∀ Y, σ2 (σ2 Y) = Y := fun Y =>
    reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (s2 (σ2 Y)) (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 (s2 Y))
  have sideB : ∀ X, G.OS A M E (σ2 (σ1 X)) → G.OS A M E X := fun X h => by
    have h1 := f2 _ h
    rw [inv2] at h1
    have h0 := f1 _ h1
    rw [inv1] at h0
    exact h0
  have isoτ' : G.IsIso (fun X => σ1 (σ2 X)) :=
    ⟨fun X Y => cong_trans ax.h1 ax.h2 (l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (s2 X) (s2 Y)) (l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1 (s1 (σ2 X)) (s1 (σ2 Y))),
      fun B N A' M' h => reflectL_corr ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1 (s1 _) (s1 _) (s1 _) (s1 _)
        (reflectL_corr ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (s2 B) (s2 N) (s2 A') (s2 M') h),
      fun K L X Y h => reflectL_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1 (s1 _) (s1 _) (s1 _) (s1 _)
        (reflectL_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (s2 K) (s2 L) (s2 X) (s2 Y) h)⟩
  refine ⟨fun X => σ2 (σ1 X), isoτ, eAC, rayM, plβ, backβ, fun X h => f2 _ (f1 X h), sideB,
    ⟨fun X => σ1 (σ2 X), isoτ', fun X => by show σ2 (σ1 (σ1 (σ2 X))) = X; rw [inv1, inv2]⟩, ?_⟩
  -- the second plane α
  have cAMC : G.Col A M C := Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))
  have hC0 : G.Cong C P0 C Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cAMC hAM hA0 hM0
  have hC1 : G.Cong C P1 C V1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cAMC hAM hA1 hM1
  have cCMA : G.Col C M A := Or.inr (Or.inr bC)
  have cCMM : G.Col C M M := Or.inl (bet_trivial ax.h3 ax.h4 _ _)
  have toCM : ∀ {W : P}, G.Col A M W → G.Col C M W := fun k =>
    col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM cAMC (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) k
  have hτM : σ2 (σ1 M) ≠ C := rayM.1
  have cτM : G.Col A M (σ2 (σ1 M)) := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM cCMA cCMM
    (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 rayM))))
  by_cases hX00 : G.Cong X0 P0 X0 Q0
  · have toβ : ∀ {U : P}, G.Cong U P1 U V1 → G.Cong U P0 U Q0 := fun h =>
      plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 hA1 hM1 hX01 hA0 hM0 hX00 nX0 h
    have toα : ∀ {U : P}, G.Cong U P0 U Q0 → G.Cong U P1 U V1 := fun h =>
      plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hA0 hM0 hX00 hA1 hM1 hX01 nX0 h
    exact ⟨fun X hX => toα (plβ X (toβ hX)), fun X hX => toα (backβ X (toβ hX))⟩
  -- z ⊥ am at a in α, off β
  obtain ⟨Z, pZ, oZ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nX0
  have nZ : ¬ G.Col A M Z := by
    obtain ⟨_, -, t⟩ := oZ
    exact t.1
  have hZA : Z ≠ A := fun e => nZ (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have hZ1 : G.Cong Z P1 Z V1 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAM hA1 hM1 hX01 (os_symm oZ)
  have offβ : ∀ {W : P}, G.Cong W P1 W V1 → ¬ G.Col A M W → ¬ G.Cong W P0 W Q0 := fun hW nW h =>
    nW (plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 hA0 hM0 h hA1 hM1 hW hX01 hX00)
  have nZ0 := offβ hZ1 nZ
  -- the two half-turns move z to the other side of β and back
  have flip : ∀ {U V W W' : P}, U ≠ V → G.Cong U P0 U Q0 → G.Cong V P0 V Q0 → G.ReflectL U V W W' →
      ¬ G.Cong W P0 W Q0 → G.TSP P0 Q0 W W' := fun {U V W W'} hUV hU hV r nW => by
    have nW' : ¬ G.Cong W' P0 W' Q0 := fun h =>
      nW (reflect_plane ax hUV hU hV h (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 r))
    obtain ⟨K, cK, mK, -⟩ := r
    exact ⟨nW, nW', K, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cK hUV hU hV, mK.1⟩
  have t1 := flip u1 hA0 hQ10 (s1 Z) nZ0
  have t2 := flip u2 hH0 hQ20 (s2 (σ1 Z)) t1.2.1
  have oZZ2 : G.OSP P0 Q0 Z (σ2 (σ1 Z)) := ⟨σ1 Z, t1, tsp_symm ax.h3 ax.h4 ax.h6 ax.h7 t2⟩
  -- the angle of τz with the perpendicular in β is that of z
  have cQ : G.Cong A Q1 C (σ2 Q1) := by
    have c := cong A Q1
    rw [eAC, eQ1] at c
    exact c
  have cZ : G.Cong A Z C (σ2 (σ1 Z)) := by
    have c := cong A Z
    rw [eAC] at c
    exact c
  have cQZ : G.Cong Q1 Z (σ2 Q1) (σ2 (σ1 Z)) := by
    have c := cong Q1 Z
    rw [eQ1] at c
    exact c
  have hWC : σ2 Q1 ≠ C := fun e => by
    rw [e] at cQ
    exact u1 (ax.h3 _ _ _ cQ)
  have hZ2C : σ2 (σ1 Z) ≠ C := fun e => by
    rw [e] at cZ
    exact hZA (ax.h3 _ _ _ cZ).symm
  have ang : G.CongA Q1 A Z (σ2 Q1) C (σ2 (σ1 Z)) :=
    l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_refl ax.h3 ax.h4 hQ1) (out_refl ax.h3 ax.h4 hZA) (out_refl ax.h3 ax.h4 hWC)
      (out_refl ax.h3 ax.h4 hZ2C) cQ cZ cQZ
  -- perpendiculars to am at c
  have perC : ∀ {U : P}, G.Per M A U → G.Per M C (σ2 (σ1 U)) := fun {U} pU => by
    have q := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 pU ⟨cong M A, cong M U, cong A U⟩
    rw [eAC] at q
    exact per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q hτM (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 rayM)
  have pW : G.Per M C (σ2 Q1) := by
    have q := perC p1
    rw [eQ1] at q
    exact q
  have pZ2 := perC pZ
  -- α's perpendicular at c, on z's side
  have nCMZ : ¬ G.Col C M Z := fun k => nZ (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM cCMA cCMM k)
  obtain ⟨Zs, pZs, oZs⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nCMZ
  have hZsC : Zs ≠ C := fun e => by
    obtain ⟨_, -, t⟩ := oZs
    exact t.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have oZs' : G.OS A M Z Zs := os_sameline ax hCM hAM cCMA cCMM oZs
  have hZs1 : G.Cong Zs P1 Zs V1 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hCM hC1 hM1 hZ1 (os_symm oZs)
  have nZs0 : ¬ G.Cong Zs P0 Zs Q0 := offβ hZs1 (by obtain ⟨_, -, t⟩ := oZs'; exact t.1)
  -- q₁ and τq₁ on one side of am in β
  have oEQ2 : G.OS A M E Q2 := os_sameline ax hHA hAM (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
    (col_rot (col_rot cAMH)) o2
  have oQQ : G.OS A M Q2 Q1 := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oEQ2) o1
  have oQQ' : G.OS A C Q2 Q1 := os_sameline ax hAM (Ne.symm hCA)
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) cAMC oQQ
  have oW : G.OS C A Q2 (σ2 Q1) := by
    have o := reflectL_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (s2 A) (s2 C) (s2 Q2) (s2 Q1) oQQ'
    rw [e2A, e2C, eQ2] at o
    exact o
  have sY : G.OS A M Q1 (σ2 Q1) := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oQQ)
    (os_sameline ax hCA hAM (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) (col_rot (col_rot cAMC)) oW)
  have dm := dihedral_move ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hAM (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) cAMC
    (fun _ k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1 (Ne.symm hAM) k) (fun _ k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pZ (Ne.symm hAM) k)
    (fun _ k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pW (Ne.symm hCM) (toCM k))
    (fun _ k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pZs (Ne.symm hCM) (toCM k)) hQ1 hZA hWC hZsC sY oZs'
  have cg : G.CongA (σ2 Q1) C Zs (σ2 Q1) C (σ2 (σ1 Z)) :=
    conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 dm) ang
  -- in the plane normal to am at c, τz and α's perpendicular are on one side of cw
  obtain ⟨M2, mM2⟩ := reflect_exists ax.h1 ax.h2 ax.h4 C M
  have inN : ∀ {U : P}, G.Per M C U → G.Cong U M U M2 := fun pU => by
    obtain ⟨M', mM', e⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pU
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mM' mM2] at e
    exact e
  have hMM2 : M ≠ M2 := fun e => by
    have b := mM2.1
    rw [← e] at b
    exact hCM (ax.h6 _ _ b).symm
  have hW0 : G.Cong (σ2 Q1) P0 (σ2 Q1) Q0 := reflect_plane ax u2 hH0 hQ20 hQ10 (s2 Q1)
  have offCW : ∀ {U : P}, ¬ G.Cong U P0 U Q0 → ¬ G.Col C (σ2 Q1) U := fun nU k =>
    nU (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k (Ne.symm hWC) hC0 hW0)
  have nUVW : ¬ G.Col A M E := nE
  have osp : G.OSP P0 Q0 Zs (σ2 (σ1 Z)) := by
    have a := os_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAM hA0 hM0 nZ0 nZs0 oZs'
    obtain ⟨T, ta, tb⟩ := a
    exact osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hA0 hM0 hE0 nUVW ⟨T, tb, ta⟩ oZZ2
  have os : G.OS C (σ2 Q1) Zs (σ2 (σ1 Z)) := by
    rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hMM2 (cong_left_comm ax.h1 ax.h2 mM2.2) (inN pW) (inN pZs) (inN pZ2)
        (offCW nZs0) (offCW t2.2.1) with t | o
    · exact absurd (ts_tsp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Ne.symm hWC) hC0 hW0 nZs0 t2.2.1 t)
        (osp_not_tsp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hA0 hM0 hE0 nUVW osp)
    · exact o
  have oo := conga_os_out3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn cg os
  have hZ21 : G.Cong (σ2 (σ1 Z)) P1 (σ2 (σ1 Z)) V1 :=
    plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oo) (Ne.symm hZsC) hC1 hZs1
  -- τ maps α onto the plane through c, τm, τz: α itself
  have hτM1 : G.Cong (σ2 (σ1 M)) P1 (σ2 (σ1 M)) V1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cτM hAM hA1 hM1
  have nCτ : ¬ G.Col C (σ2 (σ1 M)) (σ2 (σ1 Z)) := fun k =>
    t2.2.1 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k (Ne.symm hτM) hC0 (plβ M hM0))
  have img : ∀ {U : P}, G.Cong U P1 U V1 →
      G.Cong (σ2 (σ1 U)) (σ2 (σ1 P1)) (σ2 (σ1 U)) (σ2 (σ1 V1)) := fun hU =>
    cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 (cong _ _)) (cong_trans ax.h1 ax.h2 hU (cong _ _))
  have hPQ' : σ2 (σ1 P1) ≠ σ2 (σ1 V1) := fun e => by
    have c := cong P1 V1
    rw [e] at c
    exact hPQ1 (ax.h3 _ _ _ c)
  have iA := img hA1
  rw [eAC] at iA
  refine ⟨fun X hX => plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ' iA (img hM1) (img hZ1) hC1 hτM1 hZ21 nCτ (img hX),
    fun X hX => ?_⟩
  have h' := plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 hC1 hτM1 hZ21 iA (img hM1) (img hZ1) nCτ hX
  exact cong_trans ax.h1 ax.h2 (cong X P1) (cong_trans ax.h1 ax.h2 h' (cong_symm ax.h1 ax.h2 (cong X V1)))

/-- Corresponding to the ray am means corresponding to any ray am′ = am. -/
theorem corr_out {B N A M M' : P} (h : G.Corr B N A M) (o : G.Out A M M') : G.Corr B N A M' :=
  ⟨bolyai_par_tgt_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.1 o,
    conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.2 (out_refl ax.h3 ax.h4 h.2.1)
      (out_refl ax.h3 ax.h4 h.2.2.1) (out_refl ax.h3 ax.h4 h.2.2.2.1) (out_symm o)⟩


include hup hn in
/-- **An L-line reaches every chord distance** (segment construction on F, for §21 and §25; from
Dedekind's axiom): for e off am in a plane and any segment cd, there is a point x of L of am in
that plane, on e's side, with ax ≡ cd.  Bolyai's §8 read backwards: x ≏ a exactly when the
perpendicular bisector of ax is parallel to am.  So take ah of half the length, the perpendicular
hq at h and the parallel as from a to it (§1, `par_exists3` — where continuity enters); copy the
angle has at a against am on e's side, with ah′ ≡ ah, and the perpendicular h′q′ at h′: the copy
keeps its parallel (`par_cong3`).  The reflection in h′q′ takes a to x (ah′ ≡ h′x) and am to a
parallel xn of h′q′, hence of am (§7), with equal angles: x ≏ a.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem chord_point {P0 Q0 A M E C D : P} (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0)
    (hE0 : G.Cong E P0 E Q0) (nE : ¬ G.Col A M E) (hCD : C ≠ D) :
    ∃ X, G.Cong X P0 X Q0 ∧ G.OS A M E X ∧ (∃ N, G.Corr X N A M) ∧ G.Cong A X C D := by
  have hAM : A ≠ M := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nE
  have hEA : E ≠ A := fun e => nE (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  -- half of cd
  obtain ⟨K, mK⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 C D
  have hCK : C ≠ K := fun e => by
    have c := mK.2
    rw [← e] at c
    exact hCD (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c))
  -- ah ≡ ck on the ray ae, the perpendicular hq, the parallel as to hq
  obtain ⟨H, oH, eH⟩ := out_construct ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hEA hCK
  have hHA : H ≠ A := oH.1
  have nHAM : ¬ G.Col H A M := fun k => nE (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hHA)
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
    (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH))
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nHAM
  have hQH : Q ≠ H := fun e => by
    obtain ⟨_, -, t⟩ := oQ
    exact t.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have nHQA : ¬ G.Col H Q A := fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ (col_rot (col_rot k)) with e | e
    · exact hHA e.symm
    · exact hQH e
  obtain ⟨S, pS⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nHQA
  have nS := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pS).1
  have hSA : S ≠ A := fun e => nS (by rw [e]; exact Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  -- copy the angle has at a against am, on e's side
  obtain ⟨R, cR, oR⟩ := l11_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (fun k => nS (col_rot (col_rot k))) (Ne.symm hAM) nE
  have hRA : R ≠ A := cR.2.2.2.1
  obtain ⟨H', oH', eH'⟩ := out_construct ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hRA (Ne.symm hHA)
  have hH'A : H' ≠ A := oH'.1
  have cA : G.CongA H A S H' A M := conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_comm ax.h1 ax.h2 cR) (out_refl ax.h3 ax.h4 hHA) (out_refl ax.h3 ax.h4 hSA) oH'
    (out_refl ax.h3 ax.h4 (Ne.symm hAM))
  have osH' : G.OS A M H' E := os_symm (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oR)
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (out_symm oH'))
  have nH'M : ¬ G.Col A M H' := by
    obtain ⟨_, t, -⟩ := osH'
    exact t.1
  -- the perpendicular h′q′ on m's side, parallel to am
  obtain ⟨Q', pQ', oQ'⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (fun k => nH'M (col_rot k))
  have hQ'H' : Q' ≠ H' := fun e => by
    obtain ⟨_, -, t⟩ := oQ'
    exact t.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  obtain ⟨P1, Q1, hPQ1, hH1, hQ1, hA1⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn H Q A
  have pS' := par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ1 hH1 hQ1 hA1 pS
  have pH' : G.BolyaiPar H' Q' A M := par_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn pS'
    (cong_symm ax.h1 ax.h2 eH') cA
    (l11_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hHA) hQH (Ne.symm hH'A) hQ'H' pQ pQ')
    (os_swapline ax oQ')
  -- x: a reflected in h′q′
  obtain ⟨X, mX⟩ := reflect_exists ax.h1 ax.h2 ax.h4 H' A
  have rAX : G.ReflectL H' Q' A X := reflectL_perp ax hQ'H' pQ' hH'A
    (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) mX
  have hXA : X ≠ A := fun e => by
    have b := mX.1
    rw [e] at b
    exact hH'A (ax.h6 _ _ b).symm
  have hu : H' ≠ Q' := Ne.symm hQ'H'
  obtain ⟨N, rMN⟩ := reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 H' Q' M
  have sH := reflectL_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (show G.Col H' Q' H' from Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have sQ := reflectL_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (show G.Col H' Q' Q' from Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  have pXN : G.BolyaiPar H' Q' X N :=
    reflectL_bolyai_par ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hu sH sQ rAX rMN pH'
  have oAX : G.Out A H' X := ⟨hH'A, hXA, Or.inl mX.1⟩
  have nXNA : ¬ G.Col X N A := fun k => by
    have k' := reflectL_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hu
      (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 rAX)
      (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 rMN) rAX k
    exact nH'M (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hXA)
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k')))
      (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oAX)))))
  obtain ⟨P2, Q2, hPQ2, hX2, hN2, hH2⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn X N H'
  obtain ⟨P3, Q3, hPQ3, hA3, hM3, hH3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M H'
  have par : G.BolyaiPar X N A M := bolyai_7_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn
    (par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ2 hX2 hN2 hH2 pXN)
    (par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ3 hA3 hM3 hH3 pH') nXNA
  have ang : G.CongA A X N X A M := conga_symm ax.h1 ax.h2
    (reflectL_conga_img ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hu
      (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 rAX) rAX rMN hXA (Ne.symm hAM))
  -- ax ≡ cd: twice ah′ ≡ twice ck
  have e1 : G.Cong A H' C K := cong_trans ax.h1 ax.h2 eH' eH
  have e2 : G.Cong H' X K D := cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 mX.2)
    (cong_trans ax.h1 ax.h2 e1 mK.2)
  have osX : G.OS A M E X := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm osH')
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) oAX
  exact ⟨X, os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAM hA0 hM0 hE0 (os_symm osX), osX,
    ⟨N, par, ang⟩, seg_add ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 mX.1 mK.1 e1 e2⟩

end Arcs

/-- A plane (of p₀, q₀) is **axial** for am if it contains am or some parallel of am: such a
plane contains the axis of each of its points (`par_closed_am`, `par_closed_par`), so it cuts
the F of am in an L-line. -/
def Axial (T : Tarski P) (A M P0 Q0 : P) : Prop :=
  (T.Cong A P0 A Q0 ∧ T.Cong M P0 M Q0) ∨
    ∃ U V, T.Cong U P0 U Q0 ∧ T.Cong V P0 V Q0 ∧ T.BolyaiPar U V A M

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


/-! ### §21 and §25: F as a plane — every chord distance is reached -/

include hup hn in
/-- **The L-line through two points of F** (§21).  Two points x ≠ y of the F of am lie on an
L-line based at x: the plane through the axis of x and through y.  Its points are exactly the
points of F in that plane, because by §12 the F of am is also the F of any of its axes.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem F_frame {A M X Y : P} (hAM : A ≠ M) (hX : G.FSurf A M X) (hY : G.FSurf A M Y) (hYX : Y ≠ X) :
    ∃ L : G.LFrame, L.A = X ∧ L.E = Y ∧ G.Axial A M L.P0 L.Q0 ∧
      ∀ Z, G.LCurve L.A L.M L.P0 L.Q0 Z ↔ (G.FSurf A M Z ∧ G.Cong Z L.P0 Z L.Q0) := by
  have key : ∃ N, X ≠ N ∧ (∀ Z, G.FSurf A M Z ↔ G.FSurf X N Z) ∧
      ((X = A ∧ N = M) ∨ G.BolyaiPar X N A M) := by
    rcases hX with e | ⟨N, c⟩
    · subst e
      exact ⟨M, hAM, fun _ => Iff.rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨N, c.2.2.1.symm,
        bolyai_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c, Or.inr c.1⟩
  obtain ⟨N, hXN, hiff, hax⟩ := key
  obtain ⟨P0, Q0, hPQ, hX0, hN0, hY0⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn X N Y
  have axl : G.Axial A M P0 Q0 := by
    rcases hax with ⟨e1, e2⟩ | p
    · rw [← e1, ← e2]
      exact Or.inl ⟨hX0, hN0⟩
    · exact Or.inr ⟨X, N, hX0, hN0, p⟩
  refine ⟨⟨X, N, P0, Q0, Y, hPQ, hXN, hX0, hN0, ⟨(hiff Y).mp hY, hY0⟩, hYX⟩, rfl, rfl, axl,
    fun Z => ?_⟩
  exact ⟨fun ⟨f, c⟩ => ⟨(hiff Z).mpr f, c⟩, fun ⟨f, c⟩ => ⟨(hiff Z).mp f, c⟩⟩

include hup hn in
/-- **Two points of F lie in only one axial plane** (§21).  Of the two points take one, w, other
than a; its axis wn lies in every axial plane through w, and the other point is off the line wn
(§11: an axis meets F once).  So both planes contain the three non-collinear points w, n and the
other point, and coincide (`plane_eq`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem F_plane_eq {A M X Y P0 Q0 P1 Q1 : P} (hX : G.FSurf A M X) (hY : G.FSurf A M Y) (hXY : X ≠ Y)
    (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1) (x0 : G.Cong X P0 X Q0) (y0 : G.Cong Y P0 Y Q0)
    (x1 : G.Cong X P1 X Q1) (y1 : G.Cong Y P1 Y Q1) (a0 : G.Axial A M P0 Q0)
    (a1 : G.Axial A M P1 Q1) : ∀ Z, G.Cong Z P0 Z Q0 → G.Cong Z P1 Z Q1 := by
  have pick : ∃ W V, G.FSurf A M V ∧ W ≠ V ∧ W ≠ A ∧ G.FSurf A M W ∧ G.Cong W P0 W Q0 ∧
      G.Cong V P0 V Q0 ∧ G.Cong W P1 W Q1 ∧ G.Cong V P1 V Q1 := by
    by_cases hXA : X = A
    · exact ⟨Y, X, hX, hXY.symm, fun e => hXY (hXA.trans e.symm), hY, y0, x0, y1, x1⟩
    · exact ⟨X, Y, hY, hXY, hXA, hX, x0, y0, x1, y1⟩
  obtain ⟨W, V, hV, hWV, hWA, hW, w0, v0, w1, v1⟩ := pick
  obtain ⟨N, c⟩ : ∃ N, G.Corr W N A M := hW.resolve_left hWA
  have inPlane : ∀ {R S : P}, R ≠ S → G.Cong W R W S → G.Axial A M R S → G.Cong N R N S :=
    fun hRS w a => by
      rcases a with ⟨a, m⟩ | ⟨U, U', u, u', p⟩
      · exact par_closed_am ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 a m W N w c.1
      · exact par_closed_par ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn hRS u u' p
          W N w c.1
  have nWNV : ¬ G.Col W N V := fun k =>
    hWV ((bolyai_11 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c.1).2 W V
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 N W))) k hW hV)
  exact fun Z hZ => plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ w0
    (inPlane hPQ w0 a0) v0 w1 (inPlane hPQ1 w1 a1) v1 nWNV hZ

include hup hn in
/-- **The L-line through two points of F is unique** (§21): two L-lines of F, in axial planes,
with two points in common, have the same points.  Footprint: A1–A8, A11, `Upper3` and
`Normal3`. -/
theorem F_curve_eq (L1 L2 : G.LFrame) {A M X Y : P}
    (s1 : ∀ Z, G.LCurve L1.A L1.M L1.P0 L1.Q0 Z ↔ (G.FSurf A M Z ∧ G.Cong Z L1.P0 Z L1.Q0))
    (s2 : ∀ Z, G.LCurve L2.A L2.M L2.P0 L2.Q0 Z ↔ (G.FSurf A M Z ∧ G.Cong Z L2.P0 Z L2.Q0))
    (a1 : G.Axial A M L1.P0 L1.Q0) (a2 : G.Axial A M L2.P0 L2.Q0) (hXY : X ≠ Y)
    (hX1 : G.LCurve L1.A L1.M L1.P0 L1.Q0 X) (hY1 : G.LCurve L1.A L1.M L1.P0 L1.Q0 Y)
    (hX2 : G.LCurve L2.A L2.M L2.P0 L2.Q0 X) (hY2 : G.LCurve L2.A L2.M L2.P0 L2.Q0 Y) :
    ∀ Z, G.LCurve L1.A L1.M L1.P0 L1.Q0 Z ↔ G.LCurve L2.A L2.M L2.P0 L2.Q0 Z := by
  obtain ⟨fX, x1⟩ := (s1 X).mp hX1
  obtain ⟨fY, y1⟩ := (s1 Y).mp hY1
  obtain ⟨_, x2⟩ := (s2 X).mp hX2
  obtain ⟨_, y2⟩ := (s2 Y).mp hY2
  intro Z
  constructor
  · intro h
    obtain ⟨f, c⟩ := (s1 Z).mp h
    exact (s2 Z).mpr ⟨f, F_plane_eq ax hup hn fX fY hXY L1.hPQ L2.hPQ x1 y1 x2 y2 a1 a2 Z c⟩
  · intro h
    obtain ⟨f, c⟩ := (s2 Z).mp h
    exact (s1 Z).mpr ⟨f, F_plane_eq ax hup hn fX fY hXY L2.hPQ L1.hPQ x2 y2 x1 y1 a2 a1 Z c⟩

include hup hn in
/-- **L reaches every chord distance from a** (`chord_point`), on e's side. -/
theorem side_at {C D : P} : ∃ X, L.Side X ∧ G.Cong L.A X C D := by
  by_cases hCD : C = D
  · rw [hCD]
    exact ⟨L.A, ⟨L.A_L, Or.inl rfl⟩, cong_null ax.h3 ax.h4 _ _⟩
  obtain ⟨X, h0, os, ⟨N, c⟩, e⟩ := chord_point ax hup hn L.hA L.hM L.hE.2 (L.corr_of_ne ax L.hE L.hEA).1.1 hCD
  exact ⟨X, ⟨⟨Or.inr ⟨N, c⟩, h0⟩, Or.inr os⟩, e⟩


/-! ### §21: betweenness along an L-line -/

/-- **Betweenness along L**: y lies between x and z on L when y is an end, or the axis of y
separates x from z in the plane of L.  (The axes of L are parallel lines that L crosses once
each, so they order its points.) -/
def LBet (X Y Z : P) : Prop :=
  G.LCurve L.A L.M L.P0 L.Q0 X ∧ G.LCurve L.A L.M L.P0 L.Q0 Y ∧ G.LCurve L.A L.M L.P0 L.Q0 Z ∧
    (Y = X ∨ Y = Z ∨ G.TS Y (L.axis ax Y) X Z)

theorem lbet_symm {X Y Z : P} (h : L.LBet ax X Y Z) : L.LBet ax Z Y X := by
  obtain ⟨hX, hY, hZ, h | h | h⟩ := h
  · exact ⟨hZ, hY, hX, Or.inr (Or.inl h)⟩
  · exact ⟨hZ, hY, hX, Or.inl h⟩
  · exact ⟨hZ, hY, hX, Or.inr (Or.inr (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 h))⟩

theorem lbet_trivial {X Y : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X)
    (hY : G.LCurve L.A L.M L.P0 L.Q0 Y) : L.LBet ax X Y Y :=
  ⟨hX, hY, hY, Or.inr (Or.inl rfl)⟩

/-- **Identity of betweenness along L** (A6 on L): nothing lies strictly between x and x. -/
theorem lbet_id {X Y : P} (h : L.LBet ax X Y X) : Y = X := by
  obtain ⟨-, -, -, h | h | ⟨nX, -, T, cT, b⟩⟩ := h
  · exact h
  · exact h
  · have e := ax.h6 _ _ b
    rw [← e] at cT
    exact absurd cT nX

include hup hn in
/-- **Order by chords from a is betweenness along L**: for w before y before z on e's side (by
their chords from a), y lies between w and z (`between_ts`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem lbet_of_lt {W Y Z : P} (sW : L.Side W) (sY : L.Side Y) (sZ : L.Side Z)
    (l1 : G.Lt L.A W L.A Y) (l2 : G.Lt L.A Y L.A Z) : L.LBet ax W Y Z :=
  ⟨sW.1, sY.1, sZ.1, Or.inr (Or.inr (ts_symm ax.h3 ax.h4 ax.h6 ax.h7
    (L.between_ts ax hup hn sW sY sZ l1 l2)))⟩


/-- The chosen axis of a is m (a point has no correspondent of itself). -/
theorem axis_A : L.axis ax L.A = L.M := by
  rcases (L.axis_spec ax L.A_L).1 with ⟨-, e⟩ | c
  · exact e
  · exact absurd rfl c.2.1

include hup hn in
/-- A point of L other than a is off the line am (§11). -/
theorem not_col_AM {X : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hXA : X ≠ L.A) :
    ¬ G.Col L.A L.M X := by
  have k := L.not_on_axis ax hup hn hX L.A_L hXA
  rw [L.axis_A ax] at k
  exact k

include hup hn in
/-- **Each point of L other than a is on e's side of am or on the other side.**
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem side_or_opp {X : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hXA : X ≠ L.A) :
    L.Side X ∨ G.TS L.A L.M L.E X := by
  rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hA L.hM L.hE.2 hX.2
      (L.not_col_AM ax hup hn L.hE L.hEA) (L.not_col_AM ax hup hn hX hXA) with t | o
  · exact Or.inr t
  · exact Or.inl ⟨hX, Or.inr o⟩

/-- **a lies between points of L on opposite sides of am** (its axis is am). -/
theorem lbet_A {X Y : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hY : G.LCurve L.A L.M L.P0 L.Q0 Y)
    (ts : G.TS L.A L.M X Y) : L.LBet ax X L.A Y :=
  ⟨hX, L.A_L, hY, Or.inr (Or.inr (by rw [L.axis_A ax]; exact ts))⟩


/-! ### §21: the order of an L-line -/

omit ax in
/-- The points of L on the other side of am from e. -/
def Opp (X : P) : Prop := G.LCurve L.A L.M L.P0 L.Q0 X ∧ G.TS L.A L.M L.E X

omit ax in
/-- **The order of L**: from the far end of the other side, through a, out along e's side.
On e's side (with a) points come in the order of their chords from a; on the other side, in
the reverse order. -/
def Before (X Y : P) : Prop :=
  (L.Side X ∧ L.Side Y ∧ G.Lt L.A X L.A Y) ∨ (L.Opp X ∧ L.Opp Y ∧ G.Lt L.A Y L.A X) ∨
    (L.Opp X ∧ L.Side Y)

theorem opp_ne {X : P} (o : L.Opp X) : X ≠ L.A := fun e =>
  o.2.2.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))

theorem side_not_opp {X : P} (s : L.Side X) (o : L.Opp X) : False := by
  rcases s.2 with e | os
  · exact L.opp_ne ax o e
  · exact l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o.2 os

include hup hn in
theorem side_or_opp_L {X : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) : L.Side X ∨ L.Opp X := by
  by_cases hXA : X = L.A
  · exact Or.inl ⟨hX, Or.inl hXA⟩
  rcases L.side_or_opp ax hup hn hX hXA with s | t
  · exact Or.inl s
  · exact Or.inr ⟨hX, t⟩

include hup hn in
/-- Two points of L on one side of am, equally far from a, coincide (`order_cases`,
`chord_grows3`). -/
theorem os_cong_eq {P1 P2 : P} (h1 : G.LCurve L.A L.M L.P0 L.Q0 P1)
    (h2 : G.LCurve L.A L.M L.P0 L.Q0 P2) (hA1 : P1 ≠ L.A) (hA2 : P2 ≠ L.A)
    (os : G.OS L.A L.M P1 P2) (e : G.Cong L.A P1 L.A P2) : P1 = P2 := by
  by_contra h12
  rcases L.order_cases ax hup hn h1 h2 hA1 hA2 h12 os with t | t
  · exact (chord_grows3 ax hup L.hPQ L.hA L.hM h1.2 (L.axis_spec ax h1).2.2 h2.2
      (L.axis_spec ax h2).2.2 (L.corr_of_ne ax h1 hA1) (L.axis_corr ax hup hn h1 h2 h12) t).2 e
  · exact (chord_grows3 ax hup L.hPQ L.hA L.hM h2.2 (L.axis_spec ax h2).2.2 h1.2
      (L.axis_spec ax h1).2.2 (L.corr_of_ne ax h2 hA2) (L.axis_corr ax hup hn h2 h1 (Ne.symm h12)) t).2
      (cong_symm ax.h1 ax.h2 e)

include hup hn in
theorem opp_cong_eq {X Y : P} (oX : L.Opp X) (oY : L.Opp Y) (e : G.Cong L.A X L.A Y) : X = Y :=
  L.os_cong_eq ax hup hn oX.1 oY.1 (L.opp_ne ax oX) (L.opp_ne ax oY)
    (l9_8_1 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 oX.2) (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 oY.2)) e

theorem before_irrefl (X : P) : ¬ L.Before X X := by
  rintro (⟨-, -, l⟩ | ⟨-, -, l⟩ | ⟨o, s⟩)
  · exact l.2 (cong_refl ax.h1 ax.h2 _ _)
  · exact l.2 (cong_refl ax.h1 ax.h2 _ _)
  · exact L.side_not_opp ax s o

theorem before_trans {X Y Z : P} (h : L.Before X Y) (h' : L.Before Y Z) : L.Before X Z := by
  rcases h with ⟨sX, sY, l⟩ | ⟨oX, oY, l⟩ | ⟨oX, sY⟩ <;>
    rcases h' with ⟨sY', sZ, l'⟩ | ⟨oY', oZ, l'⟩ | ⟨oY', sZ⟩
  · exact Or.inl ⟨sX, sZ, lt_trans_seg ax l l'⟩
  · exact (L.side_not_opp ax sY oY').elim
  · exact (L.side_not_opp ax sY oY').elim
  · exact (L.side_not_opp ax sY' oY).elim
  · exact Or.inr (Or.inl ⟨oX, oZ, lt_trans_seg ax l' l⟩)
  · exact Or.inr (Or.inr ⟨oX, sZ⟩)
  · exact Or.inr (Or.inr ⟨oX, sZ⟩)
  · exact (L.side_not_opp ax sY oY').elim
  · exact (L.side_not_opp ax sY oY').elim

include hup hn in
/-- **The order of L is total.**  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem before_total {X Y : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X)
    (hY : G.LCurve L.A L.M L.P0 L.Q0 Y) (hXY : X ≠ Y) : L.Before X Y ∨ L.Before Y X := by
  rcases L.side_or_opp_L ax hup hn hX with sX | oX <;>
    rcases L.side_or_opp_L ax hup hn hY with sY | oY
  · rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A X L.A Y with l | l
    · exact Or.inl (Or.inl ⟨sX, sY, l, fun c => hXY (L.side_cong_eq ax hup hn sX sY c)⟩)
    · exact Or.inr (Or.inl ⟨sY, sX, l, fun c => hXY (L.side_cong_eq ax hup hn sY sX c).symm⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨oY, sX⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨oX, sY⟩))
  · rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A X L.A Y with l | l
    · exact Or.inr (Or.inr (Or.inl ⟨oY, oX, l, fun c => hXY (L.opp_cong_eq ax hup hn oX oY c)⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨oX, oY, l, fun c => hXY (L.opp_cong_eq ax hup hn oY oX c).symm⟩))


theorem lt_zero {Y : P} (hYA : Y ≠ L.A) : G.Lt L.A L.A L.A Y :=
  ⟨le_zero ax.h3 ax.h4 ax.h6 ax.h7 L.A L.A Y,
    fun c => hYA (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c)).symm⟩

theorem opp_os_self {X : P} (o : L.Opp X) : G.OS L.A L.M X X :=
  ⟨L.E, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 o.2, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 o.2⟩

/-- With a unit end x on the other side, the points of that side are on the new unit side. -/
theorem side_unit_of_opp {X W : P} (oX : L.Opp X) (oW : L.Opp W) :
    (L.withUnit X oX.1 (L.opp_ne ax oX)).Side W :=
  ⟨oW.1, Or.inr (l9_8_1 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 oX.2) (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 oW.2))⟩

/-- … and the points of e's side other than a are on the new other side. -/
theorem opp_unit_of_side {X Z : P} (oX : L.Opp X) (sZ : L.Side Z) (hZA : Z ≠ L.A) :
    (L.withUnit X oX.1 (L.opp_ne ax oX)).Opp Z :=
  ⟨sZ.1, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oX.2 (sZ.2.resolve_left hZA))⟩

include hup hn in
/-- **The axis line of a point y of L lies on y's side of am** (the two lines are parallel, and
lie in one plane, `par_line3`). -/
theorem axis_line_os {Y T : P} (hY : G.LCurve L.A L.M L.P0 L.Q0 Y) (hYA : Y ≠ L.A)
    (cT : G.Col Y (L.axis ax Y) T) : G.OS L.A L.M Y T := by
  have sp := L.axis_spec ax hY
  have p := (L.corr_of_ne ax hY hYA).1
  have line : ∀ {S : P}, G.Col Y (L.axis ax Y) S → ¬ G.Col L.A L.M S := fun c k =>
    par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hA L.hM hY.2 p c k
  have tT := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT sp.2.1 hY.2 sp.2.2
  rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hA L.hM hY.2 tT (L.not_col_AM ax hup hn hY hYA) (line cT) with
    ⟨-, -, S, cS, b⟩ | o
  · exfalso
    by_cases hYT : Y = T
    · rw [← hYT] at b
      rw [← ax.h6 _ _ b] at cS
      exact L.not_col_AM ax hup hn hY hYA cS
    · have cYT : G.Col Y T (L.axis ax Y) :=
        col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot cT))
      have cS' : G.Col Y (L.axis ax Y) S := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hYT
        (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) cYT
        (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b)))
      exact line cS' cS
  · exact o

include hup hn in
/-- **a and a point of the other side lie on one side of the axis of a point y of e's side**:
were the axis of y between them, the crossing point (on the segment from a) would be on the
other side of am, yet on the axis of y, which lies on y's side (`axis_line_os`). -/
theorem opp_os_axis {X Y : P} (oX : L.Opp X) (sY : L.Side Y) (hYA : Y ≠ L.A) :
    G.OS Y (L.axis ax Y) L.A X := by
  have hY := sY.1
  have sp := L.axis_spec ax hY
  have nA := L.not_on_axis ax hup hn L.A_L hY (Ne.symm hYA)
  have hXY : X ≠ Y := fun e => L.side_not_opp ax sY (e ▸ oX)
  have nX := L.not_on_axis ax hup hn oX.1 hY hXY
  have tsXY : G.TS L.A L.M X Y := ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oX.2 (sY.2.resolve_left hYA))
  rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ hY.2 sp.2.2 L.hA oX.1.2 nA nX with ⟨-, -, T, cT, b⟩ | o
  · exfalso
    have hTA : T ≠ L.A := fun e => nA (e ▸ cT)
    have o1 : G.OS L.A L.M X T := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (L.opp_os_self ax oX)
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 L.M L.A))) ⟨L.opp_ne ax oX, hTA, Or.inr b⟩
    have o2 := L.axis_line_os ax hup hn hY hYA cT
    exact l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 tsXY (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o1 (os_symm o2))
  · exact o

include hup hn in
/-- **Betweenness across am**: x on the other side, y and z on e's side with y nearer to a; then
y lies between x and z.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem lbet_cross {X Y Z : P} (oX : L.Opp X) (sY : L.Side Y) (sZ : L.Side Z)
    (l : G.Lt L.A Y L.A Z) : L.LBet ax X Y Z := by
  by_cases hYA : Y = L.A
  · subst hYA
    have hZA : Z ≠ L.A := fun e => l.2 (by rw [e]; exact cong_refl ax.h1 ax.h2 _ _)
    exact L.lbet_A ax oX.1 sZ.1 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oX.2 (sZ.2.resolve_left hZA)))
  · have t := L.between_ts ax hup hn ⟨L.A_L, Or.inl rfl⟩ sY sZ (L.lt_zero ax hYA) l
    exact ⟨oX.1, sY.1, sZ.1, Or.inr (Or.inr (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t)
      (L.opp_os_axis ax hup hn oX sY hYA)))⟩

include hup hn in
/-- **The order of L gives betweenness along L**: if y comes between x and z in the order of L,
the axis of y separates them.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem before_lbet {X Y Z : P} (h : L.Before X Y) (h' : L.Before Y Z) : L.LBet ax X Y Z := by
  rcases h with ⟨sX, sY, l⟩ | ⟨oX, oY, l⟩ | ⟨oX, sY⟩ <;>
    rcases h' with ⟨sY', sZ, l'⟩ | ⟨oY', oZ, l'⟩ | ⟨oY', sZ⟩
  · exact L.lbet_of_lt ax hup hn sX sY sZ l l'
  · exact (L.side_not_opp ax sY oY').elim
  · exact (L.side_not_opp ax sY oY').elim
  · exact (L.side_not_opp ax sY' oY).elim
  · exact (L.withUnit X oX.1 (L.opp_ne ax oX)).lbet_symm ax
      ((L.withUnit X oX.1 (L.opp_ne ax oX)).lbet_of_lt ax hup hn (L.side_unit_of_opp ax oX oZ)
        (L.side_unit_of_opp ax oX oY) (L.side_unit_of_opp ax oX oX) l' l)
  · by_cases hZA : Z = L.A
    · subst hZA
      exact (L.withUnit X oX.1 (L.opp_ne ax oX)).lbet_symm ax
        ((L.withUnit X oX.1 (L.opp_ne ax oX)).lbet_of_lt ax hup hn ⟨L.A_L, Or.inl rfl⟩
          (L.side_unit_of_opp ax oX oY) (L.side_unit_of_opp ax oX oX)
          (L.lt_zero ax (L.opp_ne ax oY)) l)
    · exact (L.withUnit X oX.1 (L.opp_ne ax oX)).lbet_symm ax
        ((L.withUnit X oX.1 (L.opp_ne ax oX)).lbet_cross ax hup hn (L.opp_unit_of_side ax oX sZ hZA)
          (L.side_unit_of_opp ax oX oY) (L.side_unit_of_opp ax oX oX) l)
  · exact L.lbet_cross ax hup hn oX sY sZ l'
  · exact (L.side_not_opp ax sY oY').elim
  · exact (L.side_not_opp ax sY oY').elim


include hup in
/-- **A parallel line lies on one side**: in a plane, the whole line bn, parallel to am, lies on
b's side of am (were a point t of it across, the segment bt, inside the line bn, would meet am;
`par_line3`).  Footprint: A1–A8 and `Upper3`. -/
theorem par_line_os {P0 Q0 A M B N T : P} (hPQ : P0 ≠ Q0) (hA : G.Cong A P0 A Q0)
    (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0) (p : G.BolyaiPar B N A M)
    (cT : G.Col B N T) : G.OS A M B T := by
  have hN := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA hM hB p
  have hBN : B ≠ N := fun e => (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p).1
    (by rw [e]; exact Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  have line : ∀ {S : P}, G.Col B N S → ¬ G.Col A M S := fun c k =>
    par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hA hM hB p c k
  have tT := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT hBN hB hN
  rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hA hM hB tT (line (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))))
      (line cT) with ⟨nB, -, S, cS, b⟩ | o
  · exfalso
    by_cases hBT : B = T
    · rw [← hBT] at b
      rw [← ax.h6 _ _ b] at cS
      exact nB cS
    · have cBT : G.Col B T N := col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot cT))
      exact line (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBT (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) cBT
        (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b)))) cS
  · exact o

theorem lbet_ts {U V W : P} (h : L.LBet ax U V W) (h1 : V ≠ U) (h2 : V ≠ W) :
    G.TS V (L.axis ax V) U W := by
  obtain ⟨-, -, -, e | e | t⟩ := h
  · exact absurd e h1
  · exact absurd e h2
  · exact t

include hup hn in
/-- **Two points of L are not each between the other and a third** (A6-like): if the axis of v
separates u from w, the axis of u cannot separate v from w.  The axis of u lies on u's side of
the axis of v (`par_line_os`); its crossing with the segment vw would be on w's side. -/
theorem lbet_noswap {U V W : P} (hU : G.LCurve L.A L.M L.P0 L.Q0 U)
    (hV : G.LCurve L.A L.M L.P0 L.Q0 V) (hUV : U ≠ V) (t1 : G.TS V (L.axis ax V) U W)
    (t2 : G.TS U (L.axis ax U) V W) : False := by
  obtain ⟨nV', -, T, cT, b⟩ := t2
  have hTV : T ≠ V := fun e => nV' (e ▸ cT)
  have hWV : W ≠ V := fun e => t1.2.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have p := (L.axis_corr ax hup hn hV hU (Ne.symm hUV)).1
  have o1 := par_line_os ax hup L.hPQ hV.2 (L.axis_spec ax hV).2.2 hU.2 p cT
  have o2 : G.OS V (L.axis ax V) W T := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨U, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t1, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t1⟩
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) ⟨hWV, hTV, Or.inr b⟩
  exact l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t1 (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o1 (os_symm o2))

include hup hn in
/-- **Betweenness along L gives the order of L**: if the axis of y separates x from z, y comes
between them in the order of L (any other order puts another point in the middle,
`before_lbet`, against `lbet_noswap`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem lbet_before {X Y Z : P} (h : L.LBet ax X Y Z) (hYX : Y ≠ X) (hYZ : Y ≠ Z) :
    (L.Before X Y ∧ L.Before Y Z) ∨ (L.Before Z Y ∧ L.Before Y X) := by
  have t := L.lbet_ts ax h hYX hYZ
  have hXZ : X ≠ Z := by
    intro e
    subst e
    exact hYX (L.lbet_id ax h)
  obtain ⟨hX, hY, hZ, -⟩ := h
  rcases L.before_total ax hup hn hX hY hYX.symm with a | a <;>
    rcases L.before_total ax hup hn hY hZ hYZ with b | b
  · exact Or.inl ⟨a, b⟩
  · exfalso
    rcases L.before_total ax hup hn hX hZ hXZ with c | c
    · exact L.lbet_noswap ax hup hn hZ hY hYZ.symm (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t)
        (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (L.lbet_ts ax (L.before_lbet ax hup hn c b) hXZ.symm hYZ.symm))
    · exact L.lbet_noswap ax hup hn hX hY hYX.symm t
        (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (L.lbet_ts ax (L.before_lbet ax hup hn c a) hXZ hYX.symm))
  · exfalso
    rcases L.before_total ax hup hn hX hZ hXZ with c | c
    · exact L.lbet_noswap ax hup hn hX hY hYX.symm t
        (L.lbet_ts ax (L.before_lbet ax hup hn a c) hYX.symm hXZ)
    · exact L.lbet_noswap ax hup hn hZ hY hYZ.symm (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t)
        (L.lbet_ts ax (L.before_lbet ax hup hn b c) hYZ.symm hXZ.symm)
  · exact Or.inr ⟨b, a⟩


/-! ### §21: the order axioms along an L-line, from the linear order -/

omit ax in
/-- Betweenness of a strict order r: y is an end, or between in one direction or the other. -/
def OB (r : P → P → Prop) (X Y Z : P) : Prop :=
  Y = X ∨ Y = Z ∨ (r X Y ∧ r Y Z) ∨ (r Z Y ∧ r Y X)

omit ax in
theorem ob_inner {r : P → P → Prop} (irr : ∀ x, ¬ r x x) (tr : ∀ {x y z}, r x y → r y z → r x z)
    {X Y Z W : P} (h : OB r X Y W) (h' : OB r Y Z W) : OB r X Y Z := by
  rcases h with e | e | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl e
  · subst e
    rcases h' with e' | e' | ⟨c, d⟩ | ⟨c, d⟩
    · exact Or.inr (Or.inl e'.symm)
    · exact Or.inr (Or.inl e'.symm)
    · exact (irr _ (tr c d)).elim
    · exact (irr _ (tr c d)).elim
  · rcases h' with e' | e' | ⟨c, d⟩ | ⟨c, d⟩
    · exact Or.inr (Or.inl e'.symm)
    · subst e'
      exact Or.inr (Or.inr (Or.inl ⟨a, b⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨a, c⟩))
    · exact (irr _ (tr (tr b c) d)).elim
  · rcases h' with e' | e' | ⟨c, d⟩ | ⟨c, d⟩
    · exact Or.inr (Or.inl e'.symm)
    · subst e'
      exact Or.inr (Or.inr (Or.inr ⟨a, b⟩))
    · exact (irr _ (tr (tr a c) d)).elim
    · exact Or.inr (Or.inr (Or.inr ⟨d, b⟩))

omit ax in
theorem ob_outer {r : P → P → Prop} (irr : ∀ x, ¬ r x x) (tr : ∀ {x y z}, r x y → r y z → r x z)
    {X Y Z W : P} (h : OB r X Y Z) (h' : OB r Y Z W) (hYZ : Y ≠ Z) : OB r X Z W := by
  rcases h with e | e | ⟨a, b⟩ | ⟨a, b⟩
  · subst e
    exact h'
  · exact absurd e hYZ
  · rcases h' with e' | e' | ⟨c, d⟩ | ⟨c, d⟩
    · exact absurd e'.symm hYZ
    · exact Or.inr (Or.inl e')
    · exact Or.inr (Or.inr (Or.inl ⟨tr a b, d⟩))
    · exact (irr _ (tr b d)).elim
  · rcases h' with e' | e' | ⟨c, d⟩ | ⟨c, d⟩
    · exact absurd e'.symm hYZ
    · exact Or.inr (Or.inl e')
    · exact (irr _ (tr c a)).elim
    · exact Or.inr (Or.inr (Or.inr ⟨c, tr d b⟩))

omit ax in
theorem ob_three {r : P → P → Prop} {S : P → Prop} (irr : ∀ x, ¬ r x x)
    (tr : ∀ {x y z}, r x y → r y z → r x z) (tot : ∀ {x y}, S x → S y → x ≠ y → r x y ∨ r y x)
    {X Y Z : P} (hX : S X) (hY : S Y) (hZ : S Z) : OB r X Y Z ∨ OB r Y Z X ∨ OB r Z X Y := by
  by_cases hXY : X = Y
  · exact Or.inl (Or.inl hXY.symm)
  by_cases hYZ : Y = Z
  · exact Or.inl (Or.inr (Or.inl hYZ))
  by_cases hZX : Z = X
  · exact Or.inr (Or.inl (Or.inr (Or.inl hZX)))
  rcases tot hX hY hXY with a | a <;> rcases tot hY hZ hYZ with b | b <;>
    rcases tot hZ hX hZX with c | c
  · exact (irr _ (tr (tr a b) c)).elim
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨a, b⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, a⟩))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨c, b⟩))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨b, c⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, c⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨b, a⟩)))
  · exact (irr _ (tr (tr a c) b)).elim

include hup hn in
/-- **Betweenness along L is betweenness in the order of L.**
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem lbet_iff {X Y Z : P} : L.LBet ax X Y Z ↔ (G.LCurve L.A L.M L.P0 L.Q0 X ∧
    G.LCurve L.A L.M L.P0 L.Q0 Y ∧ G.LCurve L.A L.M L.P0 L.Q0 Z ∧ OB L.Before X Y Z) := by
  constructor
  · intro h
    have h0 := h
    obtain ⟨hX, hY, hZ, c⟩ := h
    refine ⟨hX, hY, hZ, ?_⟩
    rcases c with e | e | t
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · have hYX : Y ≠ X := fun e => t.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
      have hYZ : Y ≠ Z := fun e => t.2.1
        (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
      rcases L.lbet_before ax hup hn h0 hYX hYZ with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr (Or.inr (Or.inl ⟨a, b⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a, b⟩))
  · rintro ⟨hX, hY, hZ, e | e | ⟨a, b⟩ | ⟨a, b⟩⟩
    · exact ⟨hX, hY, hZ, Or.inl e⟩
    · exact ⟨hX, hY, hZ, Or.inr (Or.inl e)⟩
    · exact L.before_lbet ax hup hn a b
    · exact L.lbet_symm ax (L.before_lbet ax hup hn a b)

include hup hn in
/-- **Inner transitivity along L.**  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem lbet_inner {X Y Z W : P} (h : L.LBet ax X Y W) (h' : L.LBet ax Y Z W) :
    L.LBet ax X Y Z := by
  obtain ⟨hX, hY, _, o⟩ := (L.lbet_iff ax hup hn).mp h
  obtain ⟨_, hZ, _, o'⟩ := (L.lbet_iff ax hup hn).mp h'
  exact (L.lbet_iff ax hup hn).mpr
    ⟨hX, hY, hZ, ob_inner (L.before_irrefl ax) (L.before_trans ax) o o'⟩

include hup hn in
/-- **Outer transitivity along L.**  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem lbet_outer {X Y Z W : P} (h : L.LBet ax X Y Z) (h' : L.LBet ax Y Z W) (hYZ : Y ≠ Z) :
    L.LBet ax X Z W := by
  obtain ⟨hX, _, hZ, o⟩ := (L.lbet_iff ax hup hn).mp h
  obtain ⟨_, _, hW, o'⟩ := (L.lbet_iff ax hup hn).mp h'
  exact (L.lbet_iff ax hup hn).mpr
    ⟨hX, hZ, hW, ob_outer (L.before_irrefl ax) (L.before_trans ax) o o' hYZ⟩

include hup hn in
/-- **Of three points of L, one lies between the other two.**
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem lbet_three {X Y Z : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X)
    (hY : G.LCurve L.A L.M L.P0 L.Q0 Y) (hZ : G.LCurve L.A L.M L.P0 L.Q0 Z) :
    L.LBet ax X Y Z ∨ L.LBet ax Y Z X ∨ L.LBet ax Z X Y := by
  rcases ob_three (S := G.LCurve L.A L.M L.P0 L.Q0) (L.before_irrefl ax) (L.before_trans ax)
      (fun hx hy hxy => L.before_total ax hup hn hx hy hxy) hX hY hZ with o | o | o
  · exact Or.inl ((L.lbet_iff ax hup hn).mpr ⟨hX, hY, hZ, o⟩)
  · exact Or.inr (Or.inl ((L.lbet_iff ax hup hn).mpr ⟨hY, hZ, hX, o⟩))
  · exact Or.inr (Or.inr ((L.lbet_iff ax hup hn).mpr ⟨hZ, hX, hY, o⟩))


/-! ### §21: segment construction along an L-line (A4 on L) -/

include hup hn in
/-- A point of the F of the axis of y, in the plane of L, is on L (§12). -/
theorem curve_of_axis {Y Z : P} (hY : G.LCurve L.A L.M L.P0 L.Q0 Y)
    (f : G.FSurf Y (L.axis ax Y) Z) (hZ0 : G.Cong Z L.P0 Z L.Q0) : G.LCurve L.A L.M L.P0 L.Q0 Z := by
  rcases (L.axis_spec ax hY).1 with ⟨eY, eN⟩ | cY
  · rw [eN, eY] at f
    exact ⟨f, hZ0⟩
  · exact ⟨(bolyai_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cY Z).mpr f, hZ0⟩

include hup hn in
/-- **L reaches every distance beyond y, away from w**: for w ≠ y on L and c ≠ d there is z on L
with the axis of y between w and z, and yz ≡ cd.  Mirror w in y; `chord_point` (with the axis of
y as am) on the mirror image's side.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem seg_beyond {W Y C D : P} (hW : G.LCurve L.A L.M L.P0 L.Q0 W)
    (hY : G.LCurve L.A L.M L.P0 L.Q0 Y) (hWY : W ≠ Y) (hCD : C ≠ D) :
    ∃ Z, G.LCurve L.A L.M L.P0 L.Q0 Z ∧ G.TS Y (L.axis ax Y) W Z ∧ G.Cong Y Z C D := by
  have sp := L.axis_spec ax hY
  have nW := L.not_on_axis ax hup hn hW hY hWY
  obtain ⟨W', mW⟩ := reflect_exists ax.h1 ax.h2 ax.h4 Y W
  have hW'Y : W' ≠ Y := fun e => by
    have c := mW.2
    rw [e] at c
    exact hWY (ax.h3 _ _ _ c)
  have tW' := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl mW.1) hWY hW.2 hY.2
  have nW' : ¬ G.Col Y (L.axis ax Y) W' := fun k => nW (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hW'Y)
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
    (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))) (Or.inr (Or.inr mW.1)))
  have ts : G.TS Y (L.axis ax Y) W W' :=
    ⟨nW, nW', Y, Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)), mW.1⟩
  obtain ⟨Z, hZ0, os, ⟨N, c⟩, e⟩ := chord_point ax hup hn hY.2 sp.2.2 tW' nW' hCD
  exact ⟨Z, L.curve_of_axis ax hup hn hY (Or.inr ⟨N, c⟩) hZ0,
    ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 ts) os), e⟩

include hup hn in
/-- **Segment construction along L** (A4 on L): for x, y on L and any cd there is z on L with y
between x and z and yz ≡ cd.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem lbet_construct {X Y C D : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X)
    (hY : G.LCurve L.A L.M L.P0 L.Q0 Y) : ∃ Z, L.LBet ax X Y Z ∧ G.Cong Y Z C D := by
  by_cases hCD : C = D
  · rw [hCD]
    exact ⟨Y, L.lbet_trivial ax hX hY, cong_null ax.h3 ax.h4 _ _⟩
  have pick : ∃ W, G.LCurve L.A L.M L.P0 L.Q0 W ∧ W ≠ Y ∧ (X ≠ Y → W = X) := by
    by_cases hXY : X = Y
    · by_cases hYA : Y = L.A
      · exact ⟨L.E, L.hE, by rw [hYA]; exact L.hEA, fun h => absurd hXY h⟩
      · exact ⟨L.A, L.A_L, Ne.symm hYA, fun h => absurd hXY h⟩
    · exact ⟨X, hX, hXY, fun _ => rfl⟩
  obtain ⟨W, hW, hWY, hWX⟩ := pick
  obtain ⟨Z, hZ, ts, e⟩ := L.seg_beyond ax hup hn hW hY hWY hCD
  refine ⟨Z, ?_, e⟩
  by_cases hXY : X = Y
  · exact ⟨hX, hY, hZ, Or.inl hXY.symm⟩
  · rw [← hWX hXY]
    exact ⟨hW, hY, hZ, Or.inr (Or.inr ts)⟩


/-! ### §25, stage B: isometries carrying F -/

theorem isIso_comp {φ ψ : P → P} (h : G.IsIso φ) (h' : G.IsIso ψ) : G.IsIso (ψ ∘ φ) :=
  ⟨fun X Y => cong_trans ax.h1 ax.h2 (h.1 X Y) (h'.1 _ _),
    fun _ _ _ _ c => h'.2.1 _ _ _ _ (h.2.1 _ _ _ _ c),
    fun _ _ _ _ o => h'.2.2 _ _ _ _ (h.2.2 _ _ _ _ o)⟩

/-- **A half-turn about a line is an isometry carrying the parallel structure** (`l10_10`,
`reflectL_corr`, `reflectL_os`).  Footprint: A1–A8. -/
theorem isIso_refl {U V : P} (hUV : U ≠ V) : G.IsIso (fun X => refl ax U V X) :=
  ⟨fun X Y => l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV (refl_spec ax U V X) (refl_spec ax U V Y),
    fun B N A' M' c => reflectL_corr ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV (refl_spec ax U V B) (refl_spec ax U V N)
      (refl_spec ax U V A') (refl_spec ax U V M') c,
    fun K L' X Y o => reflectL_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV (refl_spec ax U V K) (refl_spec ax U V L')
      (refl_spec ax U V X) (refl_spec ax U V Y) o⟩

theorem iso_ne {φ : P → P} (h : G.IsIso φ) {X Y : P} (hXY : X ≠ Y) : φ X ≠ φ Y := fun e => by
  have c := h.1 X Y
  rw [e] at c
  exact hXY (ax.h3 _ _ _ c)

/-- An isometry keeps "equally far": planes go to planes. -/
theorem iso_cong {φ : P → P} (h : G.IsIso φ) {X Y Z W : P} (e : G.Cong X Y Z W) :
    G.Cong (φ X) (φ Y) (φ Z) (φ W) :=
  cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 (h.1 X Y)) (cong_trans ax.h1 ax.h2 e (h.1 Z W))

omit ax in
/-- An isometry carrying the parallel structure takes the F of am to the F of its image. -/
theorem iso_fsurf {φ : P → P} (h : G.IsIso φ) {A M X : P} (f : G.FSurf A M X) :
    G.FSurf (φ A) (φ M) (φ X) := by
  rcases f with e | ⟨N, c⟩
  · exact Or.inl (congrArg φ e)
  · exact Or.inr ⟨φ N, h.2.1 _ _ _ _ c⟩

/-- **The image of an L-frame** under an isometry carrying the parallel structure. -/
def image (φ : P → P) (h : G.IsIso φ) : G.LFrame where
  A := φ L.A
  M := φ L.M
  P0 := φ L.P0
  Q0 := φ L.Q0
  E := φ L.E
  hPQ := iso_ne ax h L.hPQ
  hAM := iso_ne ax h L.hAM
  hA := iso_cong ax h L.hA
  hM := iso_cong ax h L.hM
  hE := ⟨iso_fsurf h L.hE.1, iso_cong ax h L.hE.2⟩
  hEA := iso_ne ax h L.hEA

theorem image_curve {φ : P → P} (h : G.IsIso φ) {X : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) :
    G.LCurve (φ L.A) (φ L.M) (φ L.P0) (φ L.Q0) (φ X) :=
  ⟨iso_fsurf h hX.1, iso_cong ax h hX.2⟩

theorem image_side {φ : P → P} (h : G.IsIso φ) {X : P} (sX : L.Side X) :
    (L.image ax φ h).Side (φ X) := by
  refine ⟨L.image_curve ax h sX.1, ?_⟩
  rcases sX.2 with e | o
  · exact Or.inl (congrArg φ e)
  · exact Or.inr (h.2.2 _ _ _ _ o)

include hup hn in
/-- **An isometry carrying the parallel structure keeps arc measure** (`iso_transport`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem alen_image {φ : P → P} (h : G.IsIso φ) {X : P} (sX : L.Side X) :
    (L.image ax φ h).alen ax hup hn (φ X) = L.alen ax hup hn X :=
  L.iso_transport ax hup hn (L.image ax φ h) φ h.1 rfl rfl (fun _ hY => iso_cong ax h hY) h.2.1
    h.2.2 ⟨iso_ne ax h (Ne.symm L.hAM), iso_ne ax h (Ne.symm L.hAM),
      Or.inl (bet_trivial ax.h3 ax.h4 _ _)⟩ X sX


/-! ### §25, stage B: the half-turn of F about an axis -/

/-- The half-turn about the axis of a point x of L. -/
noncomputable def turn (X : P) : P → P := fun Y => refl ax X (L.axis ax X) Y

theorem turn_iso {X : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) : G.IsIso (L.turn ax X) :=
  isIso_refl ax (L.axis_spec ax hX).2.1

theorem turn_self {X : P} : L.turn ax X X = X :=
  reflectL_on_line ax (refl_spec ax _ _ _) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))

include hup hn in
/-- **The half-turn about the axis of x keeps L**, and keeps distances from x (§17: turning F
about its axis; `reflect_axis_L`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem turn_L {X Y : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hY : G.LCurve L.A L.M L.P0 L.Q0 Y) :
    G.LCurve L.A L.M L.P0 L.Q0 (L.turn ax X Y) ∧ G.Cong X Y X (L.turn ax X Y) :=
  have sp := L.axis_spec ax hX
  reflect_axis_L ax hup hn sp.1 sp.2.1 hX.2 sp.2.2 (refl_spec ax _ _ _) hY

include hup hn in
/-- **The half-turn about the axis of x reverses L at x**: a point y ≠ x of L and its image are
on opposite sides of the axis of x.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem turn_ts {X Y : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hY : G.LCurve L.A L.M L.P0 L.Q0 Y)
    (hYX : Y ≠ X) : G.TS X (L.axis ax X) Y (L.turn ax X Y) := by
  have nY := L.not_on_axis ax hup hn hY hX hYX
  have r := refl_spec ax X (L.axis ax X) Y
  have nY' : ¬ G.Col X (L.axis ax X) (L.turn ax X Y) := fun k =>
    nY (by rw [reflectL_on_line ax (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 r) k]; exact k)
  obtain ⟨K, cK, mK, -⟩ := r
  exact ⟨nY, nY', K, cK, mK.1⟩

include hup hn in
/-- **Any point of L goes to any other by a half-turn about an axis**: for x ≠ y on L, the
half-turn about the axis of the arc midpoint h of xy (`arcmid_exists`, from x) takes x to y — the
image of x is the point of L as far from h on the other side of h's axis (`at_dist`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem turn_mid {X Y : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hY : G.LCurve L.A L.M L.P0 L.Q0 Y)
    (hXY : X ≠ Y) : ∃ K, G.LCurve L.A L.M L.P0 L.Q0 K ∧ L.turn ax K X = Y := by
  have sp := L.axis_spec ax hX
  obtain ⟨K, hK⟩ := arcmid_exists ax hup hn L.hPQ hX.2 sp.2.2 Y
  obtain ⟨fK, eKY⟩ := hK ⟨L.L_from ax hup hn hX Y hY, Ne.symm hXY⟩
  have hKL := L.curve_of_axis ax hup hn hX fK.1 fK.2
  have hXK : X ≠ K := fun e => by
    rw [← e] at eKY
    exact hXY (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eKY))
  have hYK : Y ≠ K := fun e => by
    rw [e] at eKY
    exact hXY ((ax.h3 _ _ _ eKY).symm.trans e.symm)
  obtain ⟨hX', eX'⟩ := L.turn_L ax hup hn hKL hX
  have ts := L.turn_ts ax hup hn hKL hX hXK
  rcases L.at_dist ax hup hn hKL hY hX hX' ts
      (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 eKY) eX') eX' hYK with e | e
  · exact absurd e.symm hXY
  · exact ⟨K, hKL, e.symm⟩


include hup hn in
/-- The half-turn about the axis of a point of L keeps the F of am (`reflect_axis_F`). -/
theorem turn_F {X Z : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (f : G.FSurf L.A L.M Z) :
    G.FSurf L.A L.M (L.turn ax X Z) :=
  reflect_axis_F ax hup hn (L.axis_spec ax hX).1 (refl_spec ax _ _ _) f

/-- The half-turn about the axis of a point of L keeps the plane of L (`reflect_plane`). -/
theorem turn_plane {X Z : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (c : G.Cong Z L.P0 Z L.Q0) :
    G.Cong (L.turn ax X Z) L.P0 (L.turn ax X Z) L.Q0 :=
  reflect_plane ax (L.axis_spec ax hX).2.1 hX.2 (L.axis_spec ax hX).2.2 c (refl_spec ax _ _ _)

include hup hn in
/-- **The translations of F along L**: for x, y on L there is an isometry carrying the parallel
structure that takes x to y and keeps the F of am and the plane of L — the identity, or two
half-turns (`turn_mid`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem translate {X Y : P} (hX : G.LCurve L.A L.M L.P0 L.Q0 X) (hY : G.LCurve L.A L.M L.P0 L.Q0 Y) :
    ∃ τ : P → P, G.IsIso τ ∧ τ X = Y ∧ (∀ Z, G.FSurf L.A L.M Z → G.FSurf L.A L.M (τ Z)) ∧
      ∀ Z, G.Cong Z L.P0 Z L.Q0 → G.Cong (τ Z) L.P0 (τ Z) L.Q0 := by
  by_cases hXY : X = Y
  · exact ⟨id, ⟨fun _ _ => cong_refl ax.h1 ax.h2 _ _, fun _ _ _ _ c => c, fun _ _ _ _ o => o⟩,
      hXY, fun _ f => f, fun _ c => c⟩
  obtain ⟨K, hK, eK⟩ := L.turn_mid ax hup hn hX hY hXY
  refine ⟨L.turn ax K ∘ L.turn ax X, isIso_comp ax (L.turn_iso ax hX) (L.turn_iso ax hK), ?_,
    fun _ f => L.turn_F ax hup hn hK (L.turn_F ax hup hn hX f),
    fun _ c => L.turn_plane ax hK (L.turn_plane ax hX c)⟩
  show L.turn ax K (L.turn ax X X) = Y
  rw [L.turn_self ax]
  exact eK


/-! ### §25, stage B: rotations about a line -/

theorem isIso_id : G.IsIso (fun X : P => X) :=
  ⟨fun _ _ => cong_refl ax.h1 ax.h2 _ _, fun _ _ _ _ c => c, fun _ _ _ _ o => o⟩

/-- A half-turn undoes itself. -/
theorem refl_refl (U V X : P) : refl ax U V (refl ax U V X) = X :=
  reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (refl_spec ax U V (refl ax U V X))
    (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 (refl_spec ax U V X))

include hup hn in
/-- **A rotation about am takes any perpendicular ray at a to any other** (§20, Bolyai's turning
about the axis): for au₁, au₂ perpendicular to am at a there is an isometry carrying the parallel
structure that fixes a and m and takes the ray au₁ onto the ray au₂.  The identity, the half-turn
about am (opposite rays), or the half-turn about au₁ followed by the half-turn about the bisector
aw of u₁au₂ (it lies in the plane normal to am at a, `normal_all`): the first reverses am and the
second turns it back, and the second carries u₁ to a point on u₂'s side of aw at the angle of
u₂ (`conga_os_out3`).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem axis_rotation_bij {A M U1 U2 : P} (hAM : A ≠ M) (pU1 : G.Per M A U1) (pU2 : G.Per M A U2)
    (hU1 : U1 ≠ A) (hU2 : U2 ≠ A) :
    ∃ ρ : P → P, G.IsIso ρ ∧ ρ A = A ∧ ρ M = M ∧ G.Out A (ρ U1) U2 ∧
      ∃ g : P → P, (∀ X, g (ρ X) = X) ∧ ∀ X, ρ (g X) = X := by
  have fix : ∀ {U V X : P}, G.Col U V X → refl ax U V X = X := fun c =>
    reflectL_on_line ax (refl_spec ax _ _ _) c
  have cAMA : G.Col A M A := Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  by_cases hc : G.Col U1 A U2
  · rcases bet_or_out ax.h3 ax.h4 ax.h6 ax.h7 hU1 hU2 hc with b | o
    · obtain ⟨U1', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A U1
      have e : refl ax A M U1 = U1' := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (refl_spec ax A M U1)
        (reflectL_perp ax (Ne.symm hAM) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pU1) (Ne.symm hU1)
          (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) m)
      have hU1' : U1' ≠ A := fun e' => by
        have c := m.2
        rw [e'] at c
        exact hU1 (ax.h3 _ _ _ c)
      refine ⟨fun X => refl ax A M X, isIso_refl ax hAM, fix cAMA,
        fix (Or.inl (bet_trivial ax.h3 ax.h4 _ _)), ?_, fun X => refl ax A M X,
        fun X => refl_refl ax A M X, fun X => refl_refl ax A M X⟩
      show G.Out A (refl ax A M U1) U2
      rw [e]
      exact out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hU1' hU2 hU1 (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 m.1)
        (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b)
    · exact ⟨fun X => X, isIso_id ax, rfl, rfl, o, fun X => X, fun _ => rfl, fun _ => rfl⟩
  have nAU : ¬ G.Col A U1 U2 := fun k => hc (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  have sw : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have bs := bisPt_spec ax nAU
  set W := bisPt ax U1 A U2
  have hWA : W ≠ A := bs.1.2.2.1
  have hU12 : U1 ≠ U2 := fun e => hc (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  obtain ⟨R, S, hRS, hA', hU1', hU2'⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A U1 U2
  have hW' : G.Cong W R W S := by
    obtain ⟨-, -, -, X, bX, hX⟩ := bs.1
    have hX' := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
      (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bX))) hU12 hU1' hU2'
    rcases hX with e | o
    · rw [e] at bX
      exact absurd (Or.inl bX) hc
    · exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o) (Ne.symm o.1) hA' hX'
  have pW : G.Per M A W := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS hA' hU1' hU2' hc (Ne.symm hAM) pU1 pU2 W hW'
  -- the half-turn about au₁ reverses am, the half-turn about aw turns it back
  obtain ⟨M1, m1⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A M
  have eM1 : refl ax A U1 M = M1 := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (refl_spec ax A U1 M)
    (reflectL_perp ax hU1 pU1 hAM (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) m1)
  have eM : refl ax A W M1 = M := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (refl_spec ax A W M1)
    (reflectL_perp ax hWA pW hAM (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 m1.1)))
      (midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 m1))
  have eA1 : refl ax A U1 A = A := fix (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have eAW : refl ax A W A = A := fix (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have eU1 : refl ax A U1 U1 = U1 := fix (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  have eW : refl ax A W W = W := fix (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  -- the image of u₁ under the half-turn about the bisector
  set U1' := refl ax A W U1
  have nU1 : ¬ G.Col A W U1 := fun k => bs.2.2 (sw k)
  have r := refl_spec ax A W U1
  have nU1' : ¬ G.Col A W U1' := fun k =>
    nU1 (by rw [reflectL_on_line ax (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 r) k]; exact k)
  have t1 : G.TS A W U1 U1' := by
    obtain ⟨K, cK, mK, -⟩ := r
    exact ⟨nU1, nU1', K, cK, mK.1⟩
  have noOut : ¬ G.Out A W U2 := fun o =>
    bs.2.2 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (conga_out_zero ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 bs.2.1 o))
  have nU2 : ¬ G.Col A W U2 := fun k => inangle_ncol ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nAU bs.1 noOut (sw k)
  have t2 : G.TS A W U1 U2 := inangle_ts ax.h3 ax.h4 ax.h6 ax.h7 nU1 nU2 bs.1
  have os : G.OS A W U1' U2 := l9_8_1 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t1) (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t2)
  have iso := isIso_refl ax (Ne.symm hWA)
  have cAU : G.Cong A U1 A U1' := by
    have c : G.Cong A U1 (refl ax A W A) (refl ax A W U1) := iso.1 A U1
    rw [eAW] at c
    exact c
  have cWU : G.Cong W U1 W U1' := by
    have c : G.Cong W U1 (refl ax A W W) (refl ax A W U1) := iso.1 W U1
    rw [eW] at c
    exact c
  have hU1'A : U1' ≠ A := fun e => by
    rw [e] at cAU
    exact hU1 (ax.h3 _ _ _ cAU).symm
  have c1 : G.CongA W A U1' W A U1 :=
    l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_refl ax.h3 ax.h4 hWA) (out_refl ax.h3 ax.h4 hU1'A) (out_refl ax.h3 ax.h4 hWA)
      (out_refl ax.h3 ax.h4 hU1) (cong_refl ax.h1 ax.h2 _ _) (cong_symm ax.h1 ax.h2 cAU)
      (cong_symm ax.h1 ax.h2 cWU)
  have cg : G.CongA W A U1' W A U2 := conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c1 (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hWA hU1)) bs.2.1
  refine ⟨fun X => refl ax A W (refl ax A U1 X),
    isIso_comp ax (isIso_refl ax (Ne.symm hU1)) (isIso_refl ax (Ne.symm hWA)), ?_, ?_, ?_,
    fun X => refl ax A U1 (refl ax A W X), fun X => by simp only [refl_refl ax],
    fun X => by simp only [refl_refl ax]⟩
  · show refl ax A W (refl ax A U1 A) = A
    rw [eA1, eAW]
  · show refl ax A W (refl ax A U1 M) = M
    rw [eM1, eM]
  · show G.Out A (refl ax A W (refl ax A U1 U1)) U2
    rw [eU1]
    exact conga_os_out3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn cg os


include hup hn in
/-- `axis_rotation_bij` without the inverse.  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem axis_rotation {A M U1 U2 : P} (hAM : A ≠ M) (pU1 : G.Per M A U1) (pU2 : G.Per M A U2)
    (hU1 : U1 ≠ A) (hU2 : U2 ≠ A) :
    ∃ ρ : P → P, G.IsIso ρ ∧ ρ A = A ∧ ρ M = M ∧ G.Out A (ρ U1) U2 := by
  obtain ⟨ρ, i, a, m, o, -⟩ := axis_rotation_bij ax hup hn hAM pU1 pU2 hU1 hU2
  exact ⟨ρ, i, a, m, o⟩

/-! ### §25, stage B: moving one L-frame onto another -/

theorem iso_bet {φ : P → P} (h : G.IsIso φ) {X Y Z : P} (b : G.Bet X Y Z) :
    G.Bet (φ X) (φ Y) (φ Z) :=
  bet_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b ⟨h.1 X Y, h.1 X Z, h.1 Y Z⟩

theorem iso_bet_rev {φ : P → P} (h : G.IsIso φ) {X Y Z : P} (b : G.Bet (φ X) (φ Y) (φ Z)) :
    G.Bet X Y Z :=
  bet_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b ⟨cong_symm ax.h1 ax.h2 (h.1 X Y), cong_symm ax.h1 ax.h2 (h.1 X Z),
    cong_symm ax.h1 ax.h2 (h.1 Y Z)⟩

theorem iso_col_rev {φ : P → P} (h : G.IsIso φ) {X Y Z : P} (c : G.Col (φ X) (φ Y) (φ Z)) :
    G.Col X Y Z := by
  rcases c with b | b | b
  · exact Or.inl (iso_bet_rev ax h b)
  · exact Or.inr (Or.inl (iso_bet_rev ax h b))
  · exact Or.inr (Or.inr (iso_bet_rev ax h b))

theorem iso_out {φ : P → P} (h : G.IsIso φ) {O X Y : P} (o : G.Out O X Y) :
    G.Out (φ O) (φ X) (φ Y) :=
  ⟨iso_ne ax h o.1, iso_ne ax h o.2.1, o.2.2.imp (iso_bet ax h) (iso_bet ax h)⟩

/-- **Any point goes to any other** by a half-turn about a line through their midpoint,
perpendicular to the segment.  Footprint: A1–A8. -/
theorem point_move (A A' : P) : ∃ φ : P → P, G.IsIso φ ∧ φ A = A' := by
  by_cases e : A = A'
  · exact ⟨fun X => X, isIso_id ax, e⟩
  obtain ⟨K, mK⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A A'
  have hKA : K ≠ A := fun e' => by
    have c := mK.2
    rw [e'] at c
    exact e (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c))
  obtain ⟨Z, nZ⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hKA
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ
  have hQK : Q ≠ K := fun e' => by
    obtain ⟨_, -, t⟩ := oQ
    exact t.1 (by rw [e']; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  exact ⟨fun X => refl ax K Q X, isIso_refl ax (Ne.symm hQK), reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (refl_spec ax K Q A)
    (reflectL_perp ax hQK pQ hKA (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) mK)⟩

include hup hn in
/-- **Any ray from a point goes to any other ray from it**: the identity, a half-turn about a
perpendicular (opposite rays), or the half-turn about the bisector of the angle (`bisPt`,
`conga_os_out3`).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem ray_rotation {O U1 U2 : P} (hU1 : U1 ≠ O) (hU2 : U2 ≠ O) :
    ∃ ρ : P → P, G.IsIso ρ ∧ ρ O = O ∧ G.Out O (ρ U1) U2 := by
  have fix : ∀ {U V X : P}, G.Col U V X → refl ax U V X = X := fun c =>
    reflectL_on_line ax (refl_spec ax _ _ _) c
  by_cases hc : G.Col U1 O U2
  · rcases bet_or_out ax.h3 ax.h4 ax.h6 ax.h7 hU1 hU2 hc with b | o
    · obtain ⟨Z, nZ⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hU1)
      obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ
      have hQO : Q ≠ O := fun e' => by
        obtain ⟨_, -, t⟩ := oQ
        exact t.1 (by rw [e']; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
      obtain ⟨U1', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O U1
      have e : refl ax O Q U1 = U1' := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (refl_spec ax O Q U1)
        (reflectL_perp ax hQO pQ (Ne.symm hU1) (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) m)
      have hU1' : U1' ≠ O := fun e' => by
        have c := m.2
        rw [e'] at c
        exact hU1 (ax.h3 _ _ _ c)
      refine ⟨fun X => refl ax O Q X, isIso_refl ax (Ne.symm hQO), fix (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))), ?_⟩
      show G.Out O (refl ax O Q U1) U2
      rw [e]
      exact out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hU1' hU2 hU1 (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 m.1)
        (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b)
    · exact ⟨fun X => X, isIso_id ax, rfl, o⟩
  have nAU : ¬ G.Col O U1 U2 := fun k => hc (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  have sw : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have bs := bisPt_spec ax nAU
  set W := bisPt ax U1 O U2
  have hWA : W ≠ O := bs.1.2.2.1
  have eAW : refl ax O W O = O := fix (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have eW : refl ax O W W = W := fix (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  set U1' := refl ax O W U1
  have nU1 : ¬ G.Col O W U1 := fun k => bs.2.2 (sw k)
  have r := refl_spec ax O W U1
  have nU1' : ¬ G.Col O W U1' := fun k =>
    nU1 (by rw [reflectL_on_line ax (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 r) k]; exact k)
  have t1 : G.TS O W U1 U1' := by
    obtain ⟨K, cK, mK, -⟩ := r
    exact ⟨nU1, nU1', K, cK, mK.1⟩
  have noOut : ¬ G.Out O W U2 := fun o =>
    bs.2.2 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (conga_out_zero ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 bs.2.1 o))
  have nU2 : ¬ G.Col O W U2 := fun k => inangle_ncol ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nAU bs.1 noOut (sw k)
  have t2 : G.TS O W U1 U2 := inangle_ts ax.h3 ax.h4 ax.h6 ax.h7 nU1 nU2 bs.1
  have os : G.OS O W U1' U2 := l9_8_1 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t1) (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t2)
  have iso := isIso_refl ax (Ne.symm hWA)
  have cAU : G.Cong O U1 O U1' := by
    have c : G.Cong O U1 (refl ax O W O) (refl ax O W U1) := iso.1 O U1
    rw [eAW] at c
    exact c
  have cWU : G.Cong W U1 W U1' := by
    have c : G.Cong W U1 (refl ax O W W) (refl ax O W U1) := iso.1 W U1
    rw [eW] at c
    exact c
  have hU1'A : U1' ≠ O := fun e => by
    rw [e] at cAU
    exact hU1 (ax.h3 _ _ _ cAU).symm
  have c1 : G.CongA W O U1' W O U1 :=
    l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_refl ax.h3 ax.h4 hWA) (out_refl ax.h3 ax.h4 hU1'A) (out_refl ax.h3 ax.h4 hWA)
      (out_refl ax.h3 ax.h4 hU1) (cong_refl ax.h1 ax.h2 _ _) (cong_symm ax.h1 ax.h2 cAU)
      (cong_symm ax.h1 ax.h2 cWU)
  have cg : G.CongA W O U1' W O U2 := conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c1 (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hWA hU1)) bs.2.1
  exact ⟨fun X => refl ax O W X, iso, eAW, conga_os_out3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn cg os⟩

include hup hn in
/-- **Any L-frame goes onto any other with a congruent unit**: an isometry carrying the parallel
structure takes a to a′, the ray am into the ray a′m′, the plane of L into the plane of L′, and
e to e′ — a point move, a turn of the ray (`ray_rotation`), and a rotation about a′m′ that turns
the plane (`axis_rotation`); e then lands on L′ on e′'s side at e′'s distance (`os_cong_eq`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem frame_transport (L' : G.LFrame) (e : G.Cong L.A L.E L'.A L'.E) :
    ∃ φ : P → P, G.IsIso φ ∧ φ L.A = L'.A ∧ G.Out L'.A (φ L.M) L'.M ∧
      (∀ X, G.Cong X L.P0 X L.Q0 → G.Cong (φ X) L'.P0 (φ X) L'.Q0) ∧ φ L.E = L'.E := by
  obtain ⟨φ1, i1, e1⟩ := point_move ax L.A L'.A
  have hM1 : φ1 L.M ≠ L'.A := by
    rw [← e1]
    exact iso_ne ax i1 (Ne.symm L.hAM)
  obtain ⟨φ2, i2, e2, oψ⟩ := ray_rotation ax hup hn hM1 (Ne.symm L'.hAM)
  have iψ : G.IsIso (fun X => φ2 (φ1 X)) := isIso_comp ax i1 i2
  have eψA : φ2 (φ1 L.A) = L'.A := by rw [e1, e2]
  have sw : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have cA'A' : G.Col L'.A L'.M L'.A := Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  have cψM : G.Col L'.A L'.M (φ2 (φ1 L.M)) := sw (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oψ)
  -- e's image is off a′m′
  have nE1 : ¬ G.Col L'.A L'.M (φ2 (φ1 L.E)) := fun k => by
    have k' : G.Col (φ2 (φ1 L.A)) (φ2 (φ1 L.M)) (φ2 (φ1 L.E)) := by
      rw [eψA]
      exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L'.hAM cA'A' cψM k
    exact L.not_col_AM ax hup hn L.hE L.hEA (iso_col_rev ax iψ k')
  obtain ⟨U1, pU1, oU1⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nE1
  have nE2 := L'.not_col_AM ax hup hn L'.hE L'.hEA
  obtain ⟨U2, pU2, oU2⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nE2
  have hU1 : U1 ≠ L'.A := fun e' => by
    obtain ⟨_, -, t⟩ := oU1
    exact t.1 (by rw [e']; exact cA'A')
  have hU2 : U2 ≠ L'.A := fun e' => by
    obtain ⟨_, -, t⟩ := oU2
    exact t.1 (by rw [e']; exact cA'A')
  obtain ⟨ρ, iρ, ρA, ρM, oρ⟩ := axis_rotation ax hup hn L'.hAM pU1 pU2 hU1 hU2
  have iφ : G.IsIso (fun X => ρ (φ2 (φ1 X))) := isIso_comp ax iψ iρ
  have eφA : ρ (φ2 (φ1 L.A)) = L'.A := by rw [eψA, ρA]
  have ray : G.Out L'.A (ρ (φ2 (φ1 L.M))) L'.M := by
    have o := iso_out ax iρ oψ
    rw [ρA, ρM] at o
    exact o
  -- the plane π₁ = ψ(plane of L) holds a′, m′, ψe and u₁
  have πA : G.Cong L'.A (φ2 (φ1 L.P0)) L'.A (φ2 (φ1 L.Q0)) := by
    have c : G.Cong (φ2 (φ1 L.A)) (φ2 (φ1 L.P0)) (φ2 (φ1 L.A)) (φ2 (φ1 L.Q0)) := iso_cong ax iψ L.hA
    rw [eψA] at c
    exact c
  have πM0 : G.Cong (φ2 (φ1 L.M)) (φ2 (φ1 L.P0)) (φ2 (φ1 L.M)) (φ2 (φ1 L.Q0)) := iso_cong ax iψ L.hM
  have πE : G.Cong (φ2 (φ1 L.E)) (φ2 (φ1 L.P0)) (φ2 (φ1 L.E)) (φ2 (φ1 L.Q0)) := iso_cong ax iψ L.hE.2
  have πM : G.Cong L'.M (φ2 (φ1 L.P0)) L'.M (φ2 (φ1 L.Q0)) :=
    plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oψ) (Ne.symm oψ.1) πA πM0
  have πU1 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 L'.hAM πA πM πE (os_symm oU1)
  -- the plane π₂ = φ(plane of L) holds a′, m′ and ρu₁, as does the plane of L′
  have mA : G.Cong L'.A (ρ (φ2 (φ1 L.P0))) L'.A (ρ (φ2 (φ1 L.Q0))) := by
    have c : G.Cong (ρ L'.A) (ρ (φ2 (φ1 L.P0))) (ρ L'.A) (ρ (φ2 (φ1 L.Q0))) := iso_cong ax iρ πA
    rw [ρA] at c
    exact c
  have mM : G.Cong L'.M (ρ (φ2 (φ1 L.P0))) L'.M (ρ (φ2 (φ1 L.Q0))) := by
    have c : G.Cong (ρ L'.M) (ρ (φ2 (φ1 L.P0))) (ρ L'.M) (ρ (φ2 (φ1 L.Q0))) := iso_cong ax iρ πM
    rw [ρM] at c
    exact c
  have mU : G.Cong (ρ U1) (ρ (φ2 (φ1 L.P0))) (ρ U1) (ρ (φ2 (φ1 L.Q0))) := iso_cong ax iρ πU1
  have U2' := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 L'.hAM L'.hA L'.hM L'.hE.2 (os_symm oU2)
  have cU : G.Col L'.A U2 (ρ U1) := sw (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oρ)
  have U1'' := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cU (Ne.symm hU2) L'.hA U2'
  have nU : ¬ G.Col L'.A L'.M (ρ U1) := fun k => by
    obtain ⟨_, -, t⟩ := oU2
    exact t.1 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm oρ.1) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (sw k)
      (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oρ))
  have hPQ2 : ρ (φ2 (φ1 L.P0)) ≠ ρ (φ2 (φ1 L.Q0)) := iso_ne ax iφ L.hPQ
  have pl : ∀ X, G.Cong X L.P0 X L.Q0 → G.Cong (ρ (φ2 (φ1 X))) L'.P0 (ρ (φ2 (φ1 X))) L'.Q0 :=
    fun X hX => plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ2 mA mM mU L'.hA L'.hM U1'' nU (iso_cong ax iφ hX)
  refine ⟨fun X => ρ (φ2 (φ1 X)), iφ, eφA, ray, pl, ?_⟩
  show ρ (φ2 (φ1 L.E)) = L'.E
  -- e's image is on L′, on e′'s side, at e′'s distance
  have fE : G.FSurf L'.A L'.M (ρ (φ2 (φ1 L.E))) := by
    rcases L.hE.1 with e' | ⟨N, c⟩
    · exact absurd e' L.hEA
    · have c' := iφ.2.1 _ _ _ _ c
      have c'' : G.Corr (ρ (φ2 (φ1 L.E))) (ρ (φ2 (φ1 N))) L'.A (ρ (φ2 (φ1 L.M))) := by
        have c3 : G.Corr (ρ (φ2 (φ1 L.E))) (ρ (φ2 (φ1 N))) (ρ (φ2 (φ1 L.A)))
          (ρ (φ2 (φ1 L.M))) := c'
        rw [eφA] at c3
        exact c3
      exact Or.inr ⟨_, corr_out ax c'' ray⟩
  have hEφ : G.LCurve L'.A L'.M L'.P0 L'.Q0 (ρ (φ2 (φ1 L.E))) := ⟨fE, pl _ L.hE.2⟩
  have hEφA : ρ (φ2 (φ1 L.E)) ≠ L'.A := by
    rw [← eφA]
    exact iso_ne ax iφ L.hEA
  have os1 : G.OS L'.A L'.M (ρ (φ2 (φ1 L.E))) (ρ U1) := by
    have o : G.OS (ρ L'.A) (ρ L'.M) (ρ (φ2 (φ1 L.E))) (ρ U1) := iρ.2.2 _ _ _ _ oU1
    rw [ρA, ρM] at o
    exact o
  have os2 : G.OS L'.A L'.M (ρ (φ2 (φ1 L.E))) L'.E :=
    os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os1 cA'A' oρ) (os_symm oU2)
  have cE : G.Cong L'.A (ρ (φ2 (φ1 L.E))) L'.A L'.E := by
    have c : G.Cong L.A L.E (ρ (φ2 (φ1 L.A))) (ρ (φ2 (φ1 L.E))) := iφ.1 L.A L.E
    rw [eφA] at c
    exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 c) e
  exact L'.os_cong_eq ax hup hn hEφ L'.hE hEφA L'.hEA os2 cE


include hup hn in
/-- **Arc measure is the same on every L-line** (Bolyai: all L-lines are congruent): in two
L-frames with congruent units, points at congruent chords have equal arc measure
(`frame_transport`, `iso_transport`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem alen_transport (L' : G.LFrame) (e : G.Cong L.A L.E L'.A L'.E) {X X' : P} (sX : L.Side X)
    (sX' : L'.Side X') (c : G.Cong L.A X L'.A X') :
    L'.alen ax hup hn X' = L.alen ax hup hn X := by
  obtain ⟨φ, iso, hA, ray0, pl, hE⟩ := L.frame_transport ax hup hn L' e
  have isoA : ∀ Y, G.Cong L.A Y L'.A (φ Y) := fun Y => by
    have i := iso.1 L.A Y
    rw [hA] at i
    exact i
  have hφM : φ L.M ≠ L'.A := by
    rw [← hA]
    exact iso_ne ax iso (Ne.symm L.hAM)
  have side : L'.Side (φ X) := by
    obtain ⟨hX, sx⟩ := sX
    refine ⟨⟨?_, pl X hX.2⟩, ?_⟩
    · rcases hX.1 with e' | ⟨N, cN⟩
      · exact Or.inl (by rw [e', hA])
      · have c1 := iso.2.1 _ _ _ _ cN
        rw [hA] at c1
        exact Or.inr ⟨_, corr_out ax c1 ray0⟩
    · rcases sx with e' | o
      · exact Or.inl (by rw [e', hA])
      · have o1 := iso.2.2 _ _ _ _ o
        rw [hA, hE] at o1
        exact Or.inr (os_sameline ax (Ne.symm hφM) L'.hAM (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
          (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 ray0) o1)
  have eX : φ X = X' := L'.side_cong_eq ax hup hn side sX'
    (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 (isoA X)) c)
  have key := L.iso_transport ax hup hn L' φ iso.1 hA hE pl iso.2.1 iso.2.2 ray0 X sX
  rw [eX] at key
  exact key

include hup hn in
/-- **§24's ratio is the same in every plane through parallel axes**: for two L-frames with
congruent units, the ratios for congruent distances ac ≡ a′c′ are equal.  The isometry of
`frame_transport` takes c to c′, commutes with carrying (the parallel from φx is unique,
`omega_unique`) and takes the congruent unit at c to the one at c′ — the proof of
`ratio_shift_invariant`, for any two frames.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem ratio_transport (L' : G.LFrame) (e : G.Cong L.A L.E L'.A L'.E) {C C' : P}
    (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (bC' : G.Bet L'.A C' L'.M) (hC'A : C' ≠ L'.A) (hC'M : C' ≠ L'.M) (eC : G.Cong L.A C L'.A C') :
    L'.ratio ax hup hn C' bC' hC'M = L.ratio ax hup hn C bC hCM := by
  obtain ⟨φ, iso, hA, ray0, pl, hE⟩ := L.frame_transport ax hup hn L' e
  have corr := iso.2.1
  have os := iso.2.2
  have isoA : ∀ X, G.Cong L.A X L'.A (φ X) := fun X => by
    have i := iso.1 L.A X
    rw [hA] at i
    exact i
  have ray : ∀ X, G.Out L.A X L.M → G.Out L'.A (φ X) L'.M := fun X o => by
    have o1 := iso_out ax iso o
    rw [hA] at o1
    exact out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o1 ray0
  have oC' : G.Out L'.A C' L'.M := ⟨hC'A, Ne.symm L'.hAM, Or.inl bC'⟩
  have hφC : φ C = C' := out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ray C ⟨hCA, Ne.symm L.hAM, Or.inl bC⟩) (out_symm oC'))
    (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 (isoA C)) eC)
  have hφMC : φ L.M ≠ C' := by
    rw [← hφC]
    exact iso_ne ax iso (Ne.symm hCM)
  have bφM : G.Bet L'.A C' (φ L.M) := by
    have b := iso_bet ax iso bC
    rw [hA, hφC] at b
    exact b
  have rM2 : G.Out C' (φ L.M) L'.M := out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hφMC (Ne.symm hC'M) (Ne.symm hC'A)
    (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bφM) (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC')
  -- φ commutes with carrying
  have carry_comm : ∀ X, G.LCurve L.A L.M L.P0 L.Q0 X →
      φ (L.carry ax C X) = L'.carry ax C' (φ X) := by
    intro X hX
    by_cases hXA : X = L.A
    · rw [hXA, L.carry_A ax bC hCA, hφC, hA]
      exact (L'.carry_A ax bC' hC'A).symm
    · have cX := L.corr_of_ne ax hX hXA
      have s := L.carry_spec ax hX (Ne.symm hCA)
      have c1 := corr _ _ _ _ cX
      rw [hA] at c1
      have cφ := corr_out ax c1 (ray L.M (out_refl ax.h3 ax.h4 (Ne.symm L.hAM)))
      have hφX : G.LCurve L'.A L'.M L'.P0 L'.Q0 (φ X) := ⟨Or.inr ⟨_, cφ⟩, pl X hX.2⟩
      have hφXA : φ X ≠ L'.A := by
        rw [← hA]
        exact iso_ne ax iso hXA
      have s' := L'.carry_spec ax hφX (Ne.symm hC'A)
      have cU : G.Corr (φ X) (L'.axis ax (φ X)) L'.A L'.M := L'.corr_of_ne ax hφX hφXA
      have oN := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn cφ.1 cU.1
      have oK := iso_out ax iso s.1
      exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oK oN) (out_symm s'.1))
        (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 (iso.1 X (L.carry ax C X)))
          (cong_trans ax.h1 ax.h2 s.2 (cong_trans ax.h1 ax.h2 eC (cong_symm ax.h1 ax.h2 s'.2))))
  -- φ takes the congruent unit at c to the one at c′
  have u' := L.unitPt_spec ax hup hn bC hCM
  have w := L'.unitPt_spec ax hup hn bC' hC'M
  have hU : φ (L.unitPt ax hup hn C bC hCM) = L'.unitPt ax hup hn C' bC' hC'M := by
    obtain ⟨_, cu⟩ := u'.1.1.resolve_left u'.2.1
    have c1 := corr _ _ _ _ cu
    rw [hφC] at c1
    have cφ := corr_out ax c1 rM2
    have side : (L'.shiftU ax hup hn C' bC' hC'M).Side (φ (L.unitPt ax hup hn C bC hCM)) := by
      refine ⟨⟨Or.inr ⟨_, cφ⟩, pl _ u'.1.2⟩, Or.inr ?_⟩
      have o1 := os _ _ _ _ u'.2.2.2
      rw [hφC, hE] at o1
      have o2 := os_sameline ax (Ne.symm hφMC) hC'M (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
        (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 rM2) o1
      exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 w.2.2.2 (os_symm o2)
    have ch : G.Cong C' (φ (L.unitPt ax hup hn C bC hCM)) C' (L'.unitPt ax hup hn C' bC' hC'M) := by
      have i := iso.1 C (L.unitPt ax hup hn C bC hCM)
      rw [hφC] at i
      exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 i)
        (cong_trans ax.h1 ax.h2 u'.2.2.1 (cong_trans ax.h1 ax.h2 e (cong_symm ax.h1 ax.h2 w.2.2.1)))
    exact (L'.shiftU ax hup hn C' bC' hC'M).side_cong_eq ax hup hn side
      ((L'.shiftU ax hup hn C' bC' hC'M).E_side ax) ch
  have key := (L.shiftU ax hup hn C bC hCM).iso_transport ax hup hn
    (L'.shiftU ax hup hn C' bC' hC'M) φ iso.1 hφC hU pl corr os rM2 _
    (L.carry_E_in_unit ax hup hn bC hCA hCM).1
  rw [carry_comm _ L.hE, hE] at key
  exact key


/-! ### §25, stage B: arc measure as a function of the chord -/

/-- A point of L on e's side at a given chord from a (`side_at`). -/
noncomputable def chordPt (C D : P) : P := Classical.choose (L.side_at ax hup hn (C := C) (D := D))

theorem chordPt_spec (C D : P) :
    L.Side (L.chordPt ax hup hn C D) ∧ G.Cong L.A (L.chordPt ax hup hn C D) C D :=
  Classical.choose_spec (L.side_at ax hup hn (C := C) (D := D))

/-- **The arc of a chord**, in L's unit: the measure of the point of L on e's side at that chord. -/
noncomputable def chordAlen (C D : P) : ℝ := L.alen ax hup hn (L.chordPt ax hup hn C D)

include hup hn in
theorem chordAlen_congr {C D C' D' : P} (e : G.Cong C D C' D') :
    L.chordAlen ax hup hn C D = L.chordAlen ax hup hn C' D' := by
  unfold chordAlen
  rw [L.side_cong_eq ax hup hn (L.chordPt_spec ax hup hn C D).1 (L.chordPt_spec ax hup hn C' D').1
    (cong_trans ax.h1 ax.h2 (L.chordPt_spec ax hup hn C D).2
      (cong_trans ax.h1 ax.h2 e (cong_symm ax.h1 ax.h2 (L.chordPt_spec ax hup hn C' D').2)))]

include hup hn in
/-- **Every L-line measures its arcs by their chords**: in any L-frame with a unit congruent to
L's, the measure of a point is the arc of its chord in L's unit (`alen_transport`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem alen_chord (L' : G.LFrame) (e : G.Cong L.A L.E L'.A L'.E) {X : P} (sX : L'.Side X) :
    L'.alen ax hup hn X = L.chordAlen ax hup hn L'.A X :=
  L.alen_transport ax hup hn L' e (L.chordPt_spec ax hup hn L'.A X).1 sX
    (L.chordPt_spec ax hup hn L'.A X).2

include hup hn in
/-- **Carrying scales arcs by the ratio** (§23–§24): for c between a and m and y on e's side
within the unit, the carried point κy measures ratio(c) · alen y on the L-line through c, in the
congruent unit (`alen_change_unit` with the carried unit, `shift_alen`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem carry_scale {C Y : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M) (sY : L.Side Y)
    (hYE : G.Le L.A Y L.A L.E) :
    (L.shiftU ax hup hn C bC hCM).alen ax hup hn (L.carry ax C Y) =
      L.ratio ax hup hn C bC hCM * L.alen ax hup hn Y := by
  have sK := L.carry_E_in_unit ax hup hn bC hCA hCM
  have hE' := L.carry_L ax hup hn bC hCA hCM L.hE
  have hE'A := L.carry_ne ax hup hn bC hCA hCM L.hE L.hEA
  have lY := (L.carry_le_iff ax hup hn bC hCA hCM sY (L.E_side ax)).1 hYE
  have cu := (L.shiftU ax hup hn C bC hCM).alen_change_unit ax hup hn hE' hE'A sK.1 sK.2 lY
  have eV : (L.shiftU ax hup hn C bC hCM).withUnit (L.carry ax C L.E) hE' hE'A =
      L.shift ax hup hn C bC hCA hCM := ext_pts rfl rfl rfl rfl rfl
  rw [cu, eV, L.shift_alen ax hup hn bC hCA hCM sY]
  rfl


/-! ### §25, stage B: the leg of a right L-triangle -/

theorem iso_col {φ : P → P} (h : G.IsIso φ) {X Y Z : P} (c : G.Col X Y Z) :
    G.Col (φ X) (φ Y) (φ Z) := by
  rcases c with b | b | b
  · exact Or.inl (iso_bet ax h b)
  · exact Or.inr (Or.inl (iso_bet ax h b))
  · exact Or.inr (Or.inr (iso_bet ax h b))

omit ax in
/-- In a plane with three points off a line, any point b of the plane has two points of the plane
off a common line with it. -/
theorem pair_off {P1 V1 A M X0 B : P} (ax : G.Abs) (hA : G.Cong A P1 A V1) (hM : G.Cong M P1 M V1)
    (hX0 : G.Cong X0 P1 X0 V1) (nX0 : ¬ G.Col A M X0) :
    ∃ U V, G.Cong U P1 U V1 ∧ G.Cong V P1 V V1 ∧ ¬ G.Col U B V := by
  by_cases h1 : G.Col A B M
  · by_cases hBA : B = A
    · rw [hBA]
      exact ⟨M, X0, hM, hX0, fun k => nX0 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)⟩
    · exact ⟨A, X0, hA, hX0, fun k => nX0 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hBA) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) h1 k)⟩
  · exact ⟨A, M, hA, hM, h1⟩

include hup hn in
/-- **The leg point is unique**: the feet of c on α agree (`per_per_eq`), and two axes through
the foot are one line (`par_line_from`, `omega_unique`), which F meets once (§11).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem leg_unique {A M P1 V1 C D1 D2 : P} (hPQ1 : P1 ≠ V1) (hA1 : G.Cong A P1 A V1)
    (hM1 : G.Cong M P1 M V1) (l1 : G.IsLeg A M P1 V1 C D1) (l2 : G.IsLeg A M P1 V1 C D2) :
    D1 = D2 := by
  obtain ⟨f1, d1α, B1, N1, b1α, foot1, ax1, cB1⟩ := l1
  obtain ⟨f2, d2α, B2, N2, b2α, foot2, ax2, cB2⟩ := l2
  have hB : B1 = B2 := per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (foot1 B2 b2α) (foot2 B1 b1α)
  rw [← hB] at cB2
  rcases ax1 with ⟨e1, e1'⟩ | c1 <;> rcases ax2 with ⟨e2, e2'⟩ | c2
  · exact e1.trans e2.symm
  · rw [e1, e1'] at cB1
    exact (par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 hA1 hM1 d2α c2.1 cB2 cB1).elim
  · rw [e2, e2'] at cB2
    exact (par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 hA1 hM1 d1α c1.1 cB1 cB2).elim
  · obtain ⟨S1, q1, cS1⟩ := par_line_from ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c1.1 cB1
    obtain ⟨S2, q2, cS2⟩ := par_line_from ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c2.1 cB2
    have o := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn q1 q2
    have hDN1 : D1 ≠ N1 := c1.2.2.1.symm
    have hDN2 : D2 ≠ N2 := c2.2.2.1.symm
    have hBS1 : B1 ≠ S1 := q1.2.1.symm
    have hBS2 : B1 ≠ S2 := q2.2.1.symm
    have k1 : G.Col B1 S1 D1 := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hDN1 cB1 cS1 (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
    have k2 : G.Col B1 S1 N1 := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hDN1 cB1 cS1 (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
    have k3 : G.Col B1 S2 D2 := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hDN2 cB2 cS2 (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
    have k4 : G.Col B1 S1 D2 := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBS2 (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
      (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o)))) k3
    have k5 : G.Col D1 N1 D2 := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBS1 k1 k2 k4
    exact (bolyai_11 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c1.1).2 D1 D2 (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) k5 f1 f2

include hup in
/-- **An isometry carrying the parallel structure and keeping α carries legs to legs** (the
foot condition through two points of α off a line with the foot, `normal_all`).
Footprint: A1–A8 and `Upper3`. -/
theorem leg_iso {φ : P → P} (h : G.IsIso φ) {A M P1 V1 X0 C D : P} (hPQ1 : P1 ≠ V1)
    (hα : ∀ X, G.Cong X P1 X V1 → G.Cong (φ X) P1 (φ X) V1) (hA1 : G.Cong A P1 A V1)
    (hM1 : G.Cong M P1 M V1) (hX01 : G.Cong X0 P1 X0 V1) (nX0 : ¬ G.Col A M X0)
    (nC : ¬ G.Cong C P1 C V1) (l : G.IsLeg A M P1 V1 C D) :
    G.IsLeg (φ A) (φ M) P1 V1 (φ C) (φ D) := by
  obtain ⟨f, dα, B, N, bα, foot, axD, cB⟩ := l
  have hCB : C ≠ B := fun e => nC (by rw [e]; exact bα)
  obtain ⟨U, V, hU, hV, nUBV⟩ := pair_off ax (B := B) hA1 hM1 hX01 nX0
  have foot' : ∀ W, G.Cong W P1 W V1 → G.Per (φ C) (φ B) W :=
    normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 (hα B bα) (hα U hU) (hα V hV)
      (fun k => nUBV (iso_col_rev ax h k)) (iso_ne ax h hCB)
      (per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (foot U hU) ⟨h.1 C B, h.1 C U, h.1 B U⟩)
      (per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (foot V hV) ⟨h.1 C B, h.1 C V, h.1 B V⟩)
  refine ⟨iso_fsurf h f, hα D dα, φ B, φ N, hα B bα, foot', ?_, iso_col ax h cB⟩
  rcases axD with ⟨e1, e2⟩ | c
  · exact Or.inl ⟨congrArg φ e1, congrArg φ e2⟩
  · exact Or.inr (h.2.1 _ _ _ _ c)

/-- Legs along the ray am are legs along any ray am′ = am. -/
theorem leg_ray {A M M' P1 V1 C D : P} (hAM : A ≠ M) (o : G.Out A M M')
    (l : G.IsLeg A M P1 V1 C D) : G.IsLeg A M' P1 V1 C D := by
  obtain ⟨f, dα, B, N, bα, foot, axD, cB⟩ := l
  refine ⟨?_, dα, ?_⟩
  · rcases f with e | ⟨N', c⟩
    · exact Or.inl e
    · exact Or.inr ⟨N', corr_out ax c o⟩
  rcases axD with ⟨e1, e2⟩ | c
  · rw [e1, e2] at cB
    refine ⟨B, M', bα, foot, Or.inl ⟨e1, rfl⟩, ?_⟩
    rw [e1]
    exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o) cB
  · exact ⟨B, N, bα, foot, Or.inr (corr_out ax c o), cB⟩

include hup hn in
/-- **Carrying a right L-triangle along the axes keeps it a right L-triangle** (§25 with §22):
with α the plane of L, c off α, c* on the axis of c and d* the carried leg point, d* is the leg
point of c* on the F of cm.  The plane γ through the axes of c and d is perpendicular to α (it
holds the foot b), it holds c*, and the foot of c* on α lies on γ's line in α — the axis line
of d, which is d*'s axis line too (`plane_perp_foot`, `par_line_from`, `omega_unique`, `par_tgt3`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem leg_carry {Ct C Cs Nc D : P} (bCt : G.Bet L.A Ct L.M) (hCtA : Ct ≠ L.A) (hCtM : Ct ≠ L.M)
    (cor : G.Corr C Nc L.A L.M) (oc : G.Out C Cs Nc) (nC : ¬ G.Cong C L.P0 C L.Q0)
    (l : G.IsLeg L.A L.M L.P0 L.Q0 C D) :
    ¬ G.Cong Cs L.P0 Cs L.Q0 ∧ G.IsLeg Ct L.M L.P0 L.Q0 Cs (L.carry ax Ct D) := by
  obtain ⟨f, dα, B, N, bα, foot, axD, cB⟩ := l
  have hD : G.LCurve L.A L.M L.P0 L.Q0 D := ⟨f, dα⟩
  have cl := L.carry_L ax hup hn bCt hCtA hCtM hD
  have hCB : C ≠ B := fun e => nC (by rw [e]; exact bα)
  have hN : G.Cong N L.P0 N L.Q0 := by
    rcases axD with ⟨-, e2⟩ | c
    · rw [e2]; exact L.hM
    · exact par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.hA L.hM dα c.1
  have hDN : D ≠ N := by
    rcases axD with ⟨e1, e2⟩ | c
    · rw [e1, e2]; exact L.hAM
    · exact c.2.2.1.symm
  -- the axis of c is parallel to the line dn
  have fC : G.FSurf L.A L.M C := Or.inr ⟨Nc, cor⟩
  have pDN : G.BolyaiPar C Nc D N := by
    rcases axD with ⟨e1, e2⟩ | c
    · rw [e1, e2]; exact cor.1
    · have nCD : ¬ G.Col C Nc D := fun k => by
        have e := (bolyai_11 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cor.1).2 C D (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) k fC f
        exact nC (by rw [e]; exact dα)
      exact bolyai_7_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cor.1 c.1 nCD
  obtain ⟨R, S, hRS, hDγ, hNγ, hCγ⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn D N C
  have hBγ := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cB hDN hDγ hNγ
  have hNcγ := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hDγ hNγ hCγ pDN
  have hCNc : C ≠ Nc := pDN.2.1.symm
  have cCs : G.Col C Nc Cs := col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oc)))
  have hCsγ := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cCs hCNc hCγ hNcγ
  obtain ⟨U, V, hU, hV, nUBV⟩ := pair_off ax (B := B) L.hA L.hM L.hE.2 (L.not_col_AM ax hup hn L.hE L.hEA)
  have pp : G.PlanePerp R S L.P0 L.Q0 :=
    ⟨C, B, U, V, hCγ, hBγ, bα, hU, hV, hCB, nUBV, foot U hU, foot V hV⟩
  have nCs : ¬ G.Cong Cs L.P0 Cs L.Q0 := fun hα' => by
    have k := plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS dα hN hα' hDγ hNγ hCsγ hCγ nC
    exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS hDγ hNγ hCγ pDN cCs k
  obtain ⟨Bs, cBs, footS⟩ :=
    plane_perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn L.hPQ hRS pp dα hN hDγ hNγ hDN hCsγ nCs
  have bsα := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cBs hDN dα hN
  rcases axD with ⟨e1, e2⟩ | c
  · -- d = a: the carried leg point is c itself
    have eD : L.carry ax Ct D = Ct := by rw [e1]; exact L.carry_A ax bCt hCtA
    rw [e1, e2] at cBs
    refine ⟨nCs, cl.1, cl.2, Bs, L.M, bsα, footS, Or.inl ⟨eD, rfl⟩, ?_⟩
    rw [eD]
    exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.hAM
      (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bCt))) (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) cBs
  · have hDA : D ≠ L.A := fun e => by
      rw [e] at c
      exact c.2.1 rfl
    have hDs := L.carry_ne ax hup hn bCt hCtA hCtM hD hDA
    obtain ⟨Ns, cs⟩ := cl.1.resolve_left hDs
    have sp := L.carry_spec ax hD (Ne.symm hCtA)
    have cD := L.corr_of_ne ax hD hDA
    have oN := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn c.1 cD.1
    have cDs : G.Col D N (L.carry ax Ct D) :=
      col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 sp.1 (out_symm oN)))))
    have hCt0 : G.Cong Ct L.P0 Ct L.Q0 :=
      plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bCt))) L.hAM L.hA L.hM
    have pA : G.BolyaiPar (L.carry ax Ct D) Ns L.A L.M :=
      par_tgt3 ax hup L.hPQ L.hA hCt0 L.hM cl.2 cs.1 bCt (Ne.symm L.hAM) (Ne.symm hCtM)
    obtain ⟨S', q, cS'⟩ := par_line_from ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c.1 cDs
    have oo := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn q pA
    have hdS : L.carry ax Ct D ≠ S' := q.2.1.symm
    have j1 : G.Col (L.carry ax Ct D) S' D := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hDN cDs cS' (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
    have j2 : G.Col (L.carry ax Ct D) S' N := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hDN cDs cS' (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
    have j3 : G.Col D N Ns := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hdS j1 j2 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oo)
    exact ⟨nCs, cl.1, cl.2, Bs, Ns, bsα, footS, Or.inr cs, col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hDN cDs j3 cBs⟩


include hup hn in
/-- Carried points of e's side are on the unit side of the L-line through c (`carry_os`). -/
theorem shiftU_side {C X : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M) (sX : L.Side X) :
    (L.shiftU ax hup hn C bC hCM).Side (L.carry ax C X) := by
  refine ⟨L.carry_L ax hup hn bC hCA hCM sX.1, ?_⟩
  by_cases hXA : X = L.A
  · left
    rw [hXA]
    exact L.carry_A ax bC hCA
  right
  have u := L.unitPt_spec ax hup hn bC hCM
  have oE : G.OS C L.M L.E X := os_sameline ax L.hAM hCM
    (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) (sX.2.resolve_left hXA)
  exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u.2.2.2 (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oE (os_symm (L.carry_os ax hup hn bC hCA hCM sX.1 hXA)))

include hup hn in
/-- **The scaling step of §25**: a right L-triangle (e = a, c on L, its leg point d on the plane
α through am) has, for each c between a and m, a right L-triangle on the same F, with the same
planes, whose hypotenuse and leg are both the old ones times the ratio of ac.  Carry the
triangle to the L-line through c (`carry_scale`, and for the leg the same in a frame at c on the
L-line cd, `ratio_transport`; `leg_carry`), then translate it back along am (`axial_translation`,
its inverse, `leg_iso`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem scale_step {P1 V1 X0 C Cc D : P} (hPQ1 : P1 ≠ V1) (hA1 : G.Cong L.A P1 L.A V1)
    (hM1 : G.Cong L.M P1 L.M V1) (hX01 : G.Cong X0 P1 X0 V1) (nX0 : ¬ G.Col L.A L.M X0)
    (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (sc : L.Side Cc) (hcE : G.Le L.A Cc L.A L.E) (nc : ¬ G.Cong Cc P1 Cc V1)
    (l : G.IsLeg L.A L.M P1 V1 Cc D) (hdc : G.Le D Cc L.A L.E) :
    ∃ X D', L.Side X ∧ ¬ G.Cong X P1 X V1 ∧ G.Le L.A X L.A L.E ∧ G.IsLeg L.A L.M P1 V1 X D' ∧
      G.Le D' X L.A L.E ∧
      L.alen ax hup hn X = L.ratio ax hup hn C bC hCM * L.alen ax hup hn Cc ∧
      L.chordAlen ax hup hn D' X = L.ratio ax hup hn C bC hCM * L.chordAlen ax hup hn D Cc := by
  have hcA : Cc ≠ L.A := fun e => nc (by rw [e]; exact hA1)
  have hEA' : L.A ≠ L.E := Ne.symm L.hEA
  -- a frame on α
  obtain ⟨Ea, hEa1, -, ⟨Na, cNa⟩, eEa⟩ := chord_point ax hup hn hA1 hM1 hX01 nX0 hEA'
  have hEaA : Ea ≠ L.A := fun e => by
    rw [e] at eEa
    exact hEA' (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eEa))
  let La : G.LFrame := ⟨L.A, L.M, P1, V1, Ea, hPQ1, L.hAM, hA1, hM1, ⟨Or.inr ⟨Na, cNa⟩, hEa1⟩, hEaA⟩
  -- the carried triangle
  have spc := L.carry_spec ax sc.1 (Ne.symm hCA)
  have cor := L.corr_of_ne ax sc.1 hcA
  have lc := La.leg_carry ax hup hn bC hCA hCM cor spc.1 nc l
  have hs1 := L.carry_scale ax hup hn bC hCA hCM sc hcE
  have sU := L.shiftU_side ax hup hn bC hCA hCM sc
  have uS := L.unitPt_spec ax hup hn bC hCM
  have hs2 : (L.shiftU ax hup hn C bC hCM).alen ax hup hn (L.carry ax C Cc) =
      L.chordAlen ax hup hn C (L.carry ax C Cc) :=
    L.alen_chord ax hup hn (L.shiftU ax hup hn C bC hCM) (cong_symm ax.h1 ax.h2 uS.2.2.1) sU
  -- a frame at c on the L-line cd, its axis far enough
  have hNc : L.axis ax Cc ≠ Cc := cor.2.2.1
  obtain ⟨Mg, oMg, eMg⟩ := out_construct ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hNc L.hAM
  have oCs : G.Out Cc (L.carry ax C Cc) Mg := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 spc.1 (out_symm oMg)
  have hcsc : L.carry ax C Cc ≠ Cc := spc.1.1
  have lAC : G.Le L.A C L.A L.M := ⟨C, bC, cong_refl ax.h1 ax.h2 _ _⟩
  have bCs : G.Bet Cc (L.carry ax C Cc) Mg := bet_of_out_le ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oCs
    (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 lAC (cong_symm ax.h1 ax.h2 spc.2) (cong_symm ax.h1 ax.h2 eMg))
  have hcsM : L.carry ax C Cc ≠ Mg := fun e => hCM (out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (⟨hCA, Ne.symm L.hAM, Or.inl bC⟩ : G.Out L.A C L.M)
    (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 spc.2) (by rw [e]; exact eMg)))
  have hcMg : Cc ≠ Mg := Ne.symm oMg.1
  have hdc' : D ≠ Cc := fun e => nc (by rw [← e]; exact l.2.1)
  obtain ⟨R, S, hRS, hcγ, hMγ, hdγ⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn Cc Mg D
  have fdc : G.FSurf Cc Mg D := by
    rcases (bolyai_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cor D).mp l.1 with e | ⟨N, k⟩
    · exact absurd e hdc'
    · exact Or.inr ⟨N, corr_out ax k (out_symm oMg)⟩
  let L1 : G.LFrame := ⟨Cc, Mg, R, S, D, hRS, hcMg, hcγ, hMγ, ⟨fdc, hdγ⟩, hdc'⟩
  have sp1 := L1.chordPt_spec ax hup hn L.A L.E
  have hEgc : L1.chordPt ax hup hn L.A L.E ≠ Cc := fun e => by
    have c := sp1.2
    rw [e] at c
    exact hEA' (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c))
  let Lg := L1.withUnit (L1.chordPt ax hup hn L.A L.E) sp1.1.1 hEgc
  have sd : Lg.Side D := ⟨L1.hE, Or.inr (os_symm (sp1.1.2.resolve_left hEgc))⟩
  have eg : G.Cong L.A L.E Cc (L1.chordPt ax hup hn L.A L.E) := cong_symm ax.h1 ax.h2 sp1.2
  have hdLe : G.Le Cc D Cc (L1.chordPt ax hup hn L.A L.E) := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hdc (ax.h1 D Cc) eg
  have ha : Lg.alen ax hup hn D = L.chordAlen ax hup hn Cc D := L.alen_chord ax hup hn Lg eg sd
  have hr := L.ratio_transport ax hup hn Lg eg bC hCA hCM bCs hcsc hcsM (cong_symm ax.h1 ax.h2 spc.2)
  have hg := Lg.carry_scale ax hup hn bCs hcsc hcsM sd hdLe
  -- the carried leg point, seen from the frame at c, is the one carried along α
  have pcM : G.BolyaiPar Cc Mg L.A L.M := bolyai_par_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cor.1 (out_symm oMg)
  have hdα : G.LCurve La.A La.M La.P0 La.Q0 D := ⟨l.1, l.2.1⟩
  have eDs : Lg.carry ax (L.carry ax C Cc) D = La.carry ax C D := by
    have spg := Lg.carry_spec ax sd.1 (Ne.symm hcsc)
    have spa := La.carry_spec ax hdα (Ne.symm hCA)
    have pd1 := (Lg.corr_of_ne ax sd.1 hdc').1
    have pd2 : G.BolyaiPar D (La.axis ax D) Cc Mg := by
      by_cases hdA : D = L.A
      · rw [hdA, show La.axis ax L.A = L.M from La.axis_A ax]
        obtain ⟨P2, Q2, hPQ2, hA2, hM2, hc2⟩ :=
          plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn L.A L.M Cc
        exact par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ2 hA2 hM2 hc2 pcM
      · have pd := (La.corr_of_ne ax hdα hdA).1
        have nC' : ¬ G.Col D (La.axis ax D) Cc := fun k =>
          hdc' ((bolyai_11 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pd).2 D Cc (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) k l.1 sc.1.1)
        exact bolyai_7_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pd pcM nC'
    have o := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn pd1 pd2
    exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 spg.1 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o (out_symm spa.1)))
      (cong_trans ax.h1 ax.h2 spg.2 (cong_trans ax.h1 ax.h2 spc.2 (cong_symm ax.h1 ax.h2 spa.2)))
  have sG := Lg.shiftU_side ax hup hn bCs hcsc hcsM sd
  rw [eDs] at sG hg
  have uG := Lg.unitPt_spec ax hup hn bCs hcsM
  have hgs : (Lg.shiftU ax hup hn (L.carry ax C Cc) bCs hcsM).alen ax hup hn (La.carry ax C D) =
      L.chordAlen ax hup hn (L.carry ax C Cc) (La.carry ax C D) :=
    L.alen_chord ax hup hn (Lg.shiftU ax hup hn (L.carry ax C Cc) bCs hcsM)
    (cong_trans ax.h1 ax.h2 eg (cong_symm ax.h1 ax.h2 uG.2.2.1)) sG
  -- translate back along am
  obtain ⟨τ, iτ, eτA, rτ, -, βb, -, sB, ⟨τ', iτ', inv⟩, αf, αb⟩ := axial_translation ax hup hn L.hPQ
    hPQ1 L.hA L.hM L.hE.2 (L.not_col_AM ax hup hn L.hE L.hEA) hA1 hM1 hX01 nX0 bC hCA hCM
  have eτ'C : τ' C = L.A := by
    by_contra h
    have k := iso_ne ax iτ h
    rw [inv, eτA] at k
    exact k rfl
  have hYA : τ' L.M ≠ L.A := fun e => by
    have k := inv L.M
    rw [e, eτA] at k
    exact hCM k
  have rayτ' : G.Out L.A (τ' L.M) L.M := by
    have cY : G.Col L.M L.A (τ' L.M) := iso_col_rev ax iτ (by
      rw [eτA, inv]
      exact col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 rτ))
    rcases bet_or_out ax.h3 ax.h4 ax.h6 ax.h7 (Ne.symm L.hAM) hYA cY with b | o
    · exfalso
      have b' := iso_bet ax iτ b
      rw [eτA, inv] at b'
      rcases rτ.2.2 with b2 | b2
      · exact rτ.1 (bet_antisymm ax.h6 ax.h7 b' b2)
      · exact hCM (bet_antisymm ax.h6 ax.h7 (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b') b2).symm
    · exact out_symm o
  have hcsC := L.carry_ne ax hup hn bC hCA hCM sc.1 hcA
  have eX : τ (τ' (L.carry ax C Cc)) = L.carry ax C Cc := inv _
  have eD : τ (τ' (La.carry ax C D)) = La.carry ax C D := inv _
  have fX : G.FSurf L.A L.M (τ' (L.carry ax C Cc)) := by
    obtain ⟨Ns, ks⟩ := (L.carry_L ax hup hn bC hCA hCM sc.1).1.resolve_left hcsC
    have k' := iτ'.2.1 _ _ _ _ ks
    rw [eτ'C] at k'
    exact Or.inr ⟨_, corr_out ax k' rayτ'⟩
  have hXβ : G.Cong (τ' (L.carry ax C Cc)) L.P0 (τ' (L.carry ax C Cc)) L.Q0 :=
    βb _ (by rw [eX]; exact (L.carry_L ax hup hn bC hCA hCM sc.1).2)
  have osc : G.OS L.A L.M L.E (L.carry ax C Cc) := by
    have co := L.carry_os ax hup hn bC hCA hCM sc.1 hcA
    have co' := os_sameline ax hCM L.hAM (Or.inr (Or.inr bC)) (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) co
    exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (sc.2.resolve_left hcA) (os_symm co')
  have sX : L.Side (τ' (L.carry ax C Cc)) := ⟨⟨fX, hXβ⟩, Or.inr (sB _ (by rw [eX]; exact osc))⟩
  have hCα : G.Cong C P1 C V1 :=
    plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))) L.hAM hA1 hM1
  have nCM : ¬ G.Col C L.M X0 := fun k =>
    nX0 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM (Or.inr (Or.inr bC)) (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) k)
  have lX := leg_iso ax hup iτ' hPQ1 (fun Z hZ => αb (τ' Z) (by rw [inv]; exact hZ)) hCα hM1 hX01 nCM
    lc.1 lc.2
  rw [eτ'C] at lX
  have lX' := leg_ray ax (Ne.symm hYA) rayτ' lX
  have cXA : G.Cong L.A (τ' (L.carry ax C Cc)) C (L.carry ax C Cc) := by
    have k := iτ.1 L.A (τ' (L.carry ax C Cc))
    rw [eτA, eX] at k
    exact k
  have cDX : G.Cong (τ' (La.carry ax C D)) (τ' (L.carry ax C Cc)) (La.carry ax C D) (L.carry ax C Cc) := by
    have k := iτ.1 (τ' (La.carry ax C D)) (τ' (L.carry ax C Cc))
    rw [eD, eX] at k
    exact k
  have hXE : G.Le L.A (τ' (L.carry ax C Cc)) L.A L.E :=
    le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (L.carry_chord_le ax hup hn bC hCA hCM sc.1) hcE)
      (cong_symm ax.h1 ax.h2 cXA) (cong_refl ax.h1 ax.h2 _ _)
  have lD : G.Le (La.carry ax C D) (L.carry ax C Cc) Cc D := by
    have k := Lg.carry_chord_le ax hup hn bCs hcsc hcsM sd.1
    rw [eDs] at k
    exact le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k (ax.h1 _ _) (cong_refl ax.h1 ax.h2 _ _)
  have hDE : G.Le (τ' (La.carry ax C D)) (τ' (L.carry ax C Cc)) L.A L.E :=
    le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 lD (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hdc (ax.h1 D Cc) (cong_refl ax.h1 ax.h2 _ _)))
      (cong_symm ax.h1 ax.h2 cDX) (cong_refl ax.h1 ax.h2 _ _)
  refine ⟨τ' (L.carry ax C Cc), τ' (La.carry ax C D), sX,
    fun h => lc.1 (by rw [← eX]; exact αf _ h), hXE, lX', hDE, ?_, ?_⟩
  · rw [L.alen_chord ax hup hn L (cong_refl ax.h1 ax.h2 _ _) sX, L.chordAlen_congr ax hup hn cXA,
      ← hs2, hs1]
  · rw [L.chordAlen_congr ax hup hn cDX,
      L.chordAlen_congr ax hup hn (ax.h1 (La.carry ax C D) (L.carry ax C Cc)), ← hgs, hg, hr, ha,
      L.chordAlen_congr ax hup hn (ax.h1 Cc D)]


/-! ### §25, stage B: the leg ratio depends only on the angle -/

include hup hn in
/-- **Under arc continuity, arc measure tells points apart** within the unit (`alen_add`,
`alen_pos`). -/
theorem alen_inj (hc : L.ArcCont ax hup hn) {X Y : P} (sX : L.Side X) (sY : L.Side Y)
    (hXE : G.Le L.A X L.A L.E) (hYE : G.Le L.A Y L.A L.E)
    (e : L.alen ax hup hn X = L.alen ax hup hn Y) : X = Y := by
  by_cases cg : G.Cong L.A X L.A Y
  · exact L.side_cong_eq ax hup hn sX sY cg
  exfalso
  have grow : ∀ {U V : P}, L.Side U → L.Side V → G.Le L.A U L.A V → ¬ G.Cong L.A U L.A V →
      G.Le L.A V L.A L.E → L.alen ax hup hn U < L.alen ax hup hn V := fun {U V} sU sV l n hVE => by
    have sp := L.chordPt_spec ax hup hn U V
    have hR : L.chordPt ax hup hn U V ≠ L.A := fun e' => by
      have c := sp.2
      rw [e'] at c
      have eUV := ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c)
      exact n (by rw [eUV]; exact cong_refl ax.h1 ax.h2 _ _)
    rw [L.alen_add ax hup hn sU sV sp.1 l (cong_symm ax.h1 ax.h2 sp.2) hVE]
    linarith [L.alen_pos ax hup hn hc hR]
  rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A X L.A Y with l | l
  · exact absurd e (ne_of_lt (grow sX sY l cg hYE))
  · exact absurd e (ne_of_gt (grow sY sX l (fun k => cg (cong_symm ax.h1 ax.h2 k)) hXE))

include hup hn in
/-- The scaling step, repeated m times. -/
theorem scale_iter {P1 V1 X0 C Cc D : P} (hPQ1 : P1 ≠ V1) (hA1 : G.Cong L.A P1 L.A V1)
    (hM1 : G.Cong L.M P1 L.M V1) (hX01 : G.Cong X0 P1 X0 V1) (nX0 : ¬ G.Col L.A L.M X0)
    (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (sc : L.Side Cc) (hcE : G.Le L.A Cc L.A L.E) (nc : ¬ G.Cong Cc P1 Cc V1)
    (l : G.IsLeg L.A L.M P1 V1 Cc D) (hdc : G.Le D Cc L.A L.E) (m : ℕ) :
    ∃ X D', L.Side X ∧ ¬ G.Cong X P1 X V1 ∧ G.Le L.A X L.A L.E ∧ G.IsLeg L.A L.M P1 V1 X D' ∧
      G.Le D' X L.A L.E ∧
      L.alen ax hup hn X = L.ratio ax hup hn C bC hCM ^ m * L.alen ax hup hn Cc ∧
      L.chordAlen ax hup hn D' X = L.ratio ax hup hn C bC hCM ^ m * L.chordAlen ax hup hn D Cc := by
  induction m with
  | zero => exact ⟨Cc, D, sc, nc, hcE, l, hdc, by ring, by ring⟩
  | succ k ih =>
    obtain ⟨X, D', sX, nX, hXE, lX, hDX, e1, e2⟩ := ih
    obtain ⟨Y, D'', sY, nY, hYE, lY, hDY, f1, f2⟩ :=
      L.scale_step ax hup hn hPQ1 hA1 hM1 hX01 nX0 bC hCA hCM sX hXE nX lX hDX
    exact ⟨Y, D'', sY, nY, hYE, lY, hDY, by rw [f1, e1]; ring, by rw [f2, e2]; ring⟩

include hup hn in
/-- **§25 in S: leg : hypotenuse depends only on the angle** (on one F, along one angle at e).
For two right L-triangles e·c·d and e·c′·d′ with their hypotenuses on L and their legs on the
plane α through am, arc dc : arc ec = arc d′c′ : arc ec′.  The smaller hypotenuse is the larger
one times k < 1; k = κᴺ with κ above the square of the ratio of the midpoint of am, so κ is the
ratio of a point of am (`len_surj`, `bolyai_24_ratio`); N scaling steps (`scale_iter`) give a
right L-triangle with the smaller hypotenuse, which is the other one (`alen_inj`, `leg_unique`).
Footprint: A1–A8, A11, `Upper3`, `Normal3`, S and arc continuity on L and the L-lines along am. -/
theorem similar_legs (hS : G.SPar) (hc : L.ArcCont ax hup hn)
    (hs : ∀ C (bC : G.Bet L.A C L.M) (hCM : C ≠ L.M), (L.shiftU ax hup hn C bC hCM).ArcCont ax hup hn)
    {P1 V1 X0 Cc D Cc' D' : P} (hPQ1 : P1 ≠ V1) (hA1 : G.Cong L.A P1 L.A V1)
    (hM1 : G.Cong L.M P1 L.M V1) (hX01 : G.Cong X0 P1 X0 V1) (nX0 : ¬ G.Col L.A L.M X0)
    (sc : L.Side Cc) (hcE : G.Le L.A Cc L.A L.E) (nc : ¬ G.Cong Cc P1 Cc V1)
    (l : G.IsLeg L.A L.M P1 V1 Cc D) (hdc : G.Le D Cc L.A L.E)
    (sc' : L.Side Cc') (hcE' : G.Le L.A Cc' L.A L.E) (nc' : ¬ G.Cong Cc' P1 Cc' V1)
    (l' : G.IsLeg L.A L.M P1 V1 Cc' D') (hdc' : G.Le D' Cc' L.A L.E) :
    L.chordAlen ax hup hn D' Cc' * L.alen ax hup hn Cc =
      L.chordAlen ax hup hn D Cc * L.alen ax hup hn Cc' := by
  -- a point c₀ of am at half its length, and its ratio r₀ < 1
  have bQM := (L.amFrame ax).bQ
  have lM : (L.amFrame ax).len ax L.A L.M = 1 := (L.amFrame ax).len_unit ax
  obtain ⟨C0, bQC0, lC0⟩ := (L.amFrame ax).len_surj ax (x := 1 / 2) (by norm_num)
  have lC0' : (L.amFrame ax).len ax L.A C0 = 1 / 2 := lC0
  have bC0 : G.Bet L.A C0 L.M := (L.amFrame ax).ray_bet_of_len_lt ax bQC0 bQM (by
    rw [lC0]; show (1 : ℝ) / 2 < (L.amFrame ax).len ax L.A L.M; rw [lM]; norm_num)
  have hC0A : C0 ≠ L.A := fun e => by
    have k : (L.amFrame ax).len ax L.A C0 = 0 := by rw [e]; exact (L.amFrame ax).len_self ax _
    linarith [k, lC0']
  have hC0M : C0 ≠ L.M := fun e => by
    have k : (L.amFrame ax).len ax L.A C0 = 1 := by rw [e]; exact lM
    linarith [k, lC0']
  have r0pos := L.ratio_pos ax hup hn bC0 hC0A hC0M (hs C0 bC0 hC0M)
  have r0lt := L.ratio_lt_one ax hup hn bC0 hC0A hC0M hS (hs C0 bC0 hC0M)
  have hp : Real.log (L.ratio ax hup hn C0 bC0 hC0M) < 0 := Real.log_neg r0pos r0lt
  have key : ∀ {c d c' d' : P}, L.Side c → G.Le L.A c L.A L.E → ¬ G.Cong c P1 c V1 →
      G.IsLeg L.A L.M P1 V1 c d → G.Le d c L.A L.E → L.Side c' → G.Le L.A c' L.A L.E →
      ¬ G.Cong c' P1 c' V1 → G.IsLeg L.A L.M P1 V1 c' d' → G.Le d' c' L.A L.E →
      L.alen ax hup hn c' ≤ L.alen ax hup hn c →
      L.chordAlen ax hup hn d' c' * L.alen ax hup hn c = L.chordAlen ax hup hn d c * L.alen ax hup hn c' := by
    intro c d c' d' sc hcE nc l hdc sc' hcE' nc' l' hdc' hle
    by_cases heq : L.alen ax hup hn c' = L.alen ax hup hn c
    · have e := L.alen_inj ax hup hn hc sc' sc hcE' hcE heq
      subst e
      rw [leg_unique ax hup hn hPQ1 hA1 hM1 l' l]
    have hlt : L.alen ax hup hn c' < L.alen ax hup hn c := lt_of_le_of_ne hle heq
    have s0 := L.alen_pos ax hup hn hc (X := c) (fun e => nc (by rw [e]; exact hA1))
    have s0' := L.alen_pos ax hup hn hc (X := c') (fun e => nc' (by rw [e]; exact hA1))
    have kpos : 0 < L.alen ax hup hn c' / L.alen ax hup hn c := div_pos s0' s0
    have klt : L.alen ax hup hn c' / L.alen ax hup hn c < 1 := (div_lt_one s0).mpr hlt
    have hq := Real.log_neg kpos klt
    obtain ⟨n, hnq⟩ := exists_nat_gt (Real.log (L.alen ax hup hn c' / L.alen ax hup hn c) /
      (2 * Real.log (L.ratio ax hup hn C0 bC0 hC0M)))
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hqN : Real.log (L.alen ax hup hn c' / L.alen ax hup hn c) /
        (2 * Real.log (L.ratio ax hup hn C0 bC0 hC0M)) < ((n + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hnq (by push_cast; linarith)
    set k := L.alen ax hup hn c' / L.alen ax hup hn c with hk
    set p := Real.log (L.ratio ax hup hn C0 bC0 hC0M) with hpdef
    set N : ℝ := ((n + 1 : ℕ) : ℝ) with hNdef
    set κ := k ^ N⁻¹ with hκ
    have κpos : 0 < κ := Real.rpow_pos_of_pos kpos _
    have hlogκ : Real.log κ = N⁻¹ * Real.log k := Real.log_rpow kpos _
    have hκN : κ ^ (n + 1) = k := by
      rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul kpos.le, ← hNdef, inv_mul_cancel₀ hN.ne',
        Real.rpow_one]
    have h1 : N * (2 * p) < Real.log k := (div_lt_iff_of_neg (by linarith)).mp hqN
    have h2 : 2 * p < Real.log κ := by
      have e1 : Real.log κ - 2 * p = N⁻¹ * (Real.log k - N * (2 * p)) := by
        rw [hlogκ, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
      have e2 : 0 < N⁻¹ * (Real.log k - N * (2 * p)) := mul_pos (inv_pos.mpr hN) (by linarith [h1])
      linarith [e1, e2]
    have hlκ : Real.log κ < 0 := by rw [hlogκ]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hN) hq
    -- the point d₀ of am whose ratio is κ
    have ypos : 0 < Real.log κ / (2 * p) := div_pos_of_neg_of_neg hlκ (by linarith)
    have ylt : Real.log κ / (2 * p) < 1 := (div_lt_one_of_neg (by linarith)).mpr h2
    obtain ⟨Dd, bQD, lD⟩ := (L.amFrame ax).len_surj ax ypos.le
    have lD' : (L.amFrame ax).len ax L.A Dd = Real.log κ / (2 * p) := lD
    have bD : G.Bet L.A Dd L.M := (L.amFrame ax).ray_bet_of_len_lt ax bQD bQM (by
      rw [lD]; show _ < (L.amFrame ax).len ax L.A L.M; rw [lM]; exact ylt)
    have hDA : Dd ≠ L.A := fun e => by
      have k0 : (L.amFrame ax).len ax L.A Dd = 0 := by rw [e]; exact (L.amFrame ax).len_self ax _
      linarith [k0, lD', ypos]
    have hDM : Dd ≠ L.M := fun e => by
      have k1 : (L.amFrame ax).len ax L.A Dd = 1 := by rw [e]; exact lM
      linarith [k1, lD', ylt]
    have hr : L.ratio ax hup hn Dd bD hDM = κ := by
      rw [L.bolyai_24_ratio ax hup hn hs bC0 hC0A hC0M bD hDA hDM, lD', lC0', Real.rpow_def_of_pos r0pos,
        ← hpdef]
      have hp0 : p ≠ 0 := ne_of_lt hp
      have e3 : p * (Real.log κ / (2 * p) / (1 / 2)) = Real.log κ := by
        field_simp [hp0]
      rw [e3, Real.exp_log κpos]
    -- N scaling steps
    obtain ⟨X, D'', sX, -, hXE, lX, -, e1, e2⟩ :=
      L.scale_iter ax hup hn hPQ1 hA1 hM1 hX01 nX0 bD hDA hDM sc hcE nc l hdc (n + 1)
    rw [hr, hκN] at e1 e2
    have eX : X = c' := L.alen_inj ax hup hn hc sX sc' hXE hcE' (by
      rw [e1, hk]
      exact div_mul_cancel₀ _ s0.ne')
    subst eX
    rw [← leg_unique ax hup hn hPQ1 hA1 hM1 lX l', e2, hk]
    field_simp [s0.ne']
  rcases le_total (L.alen ax hup hn Cc') (L.alen ax hup hn Cc) with h | h
  · exact key sc hcE nc l hdc sc' hcE' nc' l' hdc' h
  · have k := key sc' hcE' nc' l' hdc' sc hcE nc l hdc h
    linarith [k]


/-! ### §25, stage B: the point reflection, a motion reversing orientation -/

section DistMaps
variable {f : P → P} (hf : ∀ X Y, G.Cong X Y (f X) (f Y))
include hf

theorem dm_bet {X Y Z : P} (b : G.Bet X Y Z) : G.Bet (f X) (f Y) (f Z) :=
  bet_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b ⟨hf X Y, hf X Z, hf Y Z⟩

theorem dm_bet_rev {X Y Z : P} (b : G.Bet (f X) (f Y) (f Z)) : G.Bet X Y Z :=
  bet_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b ⟨cong_symm ax.h1 ax.h2 (hf X Y), cong_symm ax.h1 ax.h2 (hf X Z),
    cong_symm ax.h1 ax.h2 (hf Y Z)⟩

theorem dm_ne {X Y : P} (h : X ≠ Y) : f X ≠ f Y := fun e => by
  have c := hf X Y
  rw [e] at c
  exact h (ax.h3 _ _ _ c)

theorem dm_col_rev {X Y Z : P} (c : G.Col (f X) (f Y) (f Z)) : G.Col X Y Z := by
  rcases c with b | b | b
  · exact Or.inl (dm_bet_rev ax hf b)
  · exact Or.inr (Or.inl (dm_bet_rev ax hf b))
  · exact Or.inr (Or.inr (dm_bet_rev ax hf b))

theorem dm_col {X Y Z : P} (c : G.Col X Y Z) : G.Col (f X) (f Y) (f Z) := by
  rcases c with b | b | b
  · exact Or.inl (dm_bet ax hf b)
  · exact Or.inr (Or.inl (dm_bet ax hf b))
  · exact Or.inr (Or.inr (dm_bet ax hf b))

theorem dm_out {O X Y : P} (o : G.Out O X Y) : G.Out (f O) (f X) (f Y) :=
  ⟨dm_ne ax hf o.1, dm_ne ax hf o.2.1, o.2.2.imp (dm_bet ax hf) (dm_bet ax hf)⟩

theorem dm_onray {O R Z : P} (k : G.OnRay O R Z) : G.OnRay (f O) (f R) (f Z) := by
  rcases k with e | o
  · exact Or.inl (congrArg f e)
  · exact Or.inr (dm_out ax hf o)

theorem dm_inangle {Pp A0 O C0 : P} (k : G.InAngle Pp A0 O C0) :
    G.InAngle (f Pp) (f A0) (f O) (f C0) := by
  obtain ⟨hA0, hC0, hP, X, bX, hX⟩ := k
  refine ⟨dm_ne ax hf hA0, dm_ne ax hf hC0, dm_ne ax hf hP, f X, dm_bet ax hf bX, ?_⟩
  rcases hX with e | o
  · exact Or.inl (congrArg f e)
  · exact Or.inr (dm_out ax hf o)

theorem dm_conga {A B C : P} (hA : A ≠ B) (hC : C ≠ B) : G.CongA A B C (f A) (f B) (f C) :=
  l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_refl ax.h3 ax.h4 hA) (out_refl ax.h3 ax.h4 hC)
    (out_refl ax.h3 ax.h4 (dm_ne ax hf hA)) (out_refl ax.h3 ax.h4 (dm_ne ax hf hC))
    (hf B A) (hf B C) (hf A C)

end DistMaps

/-- **A distance-keeping map with an inverse keeps parallels** (as `reflectL_bolyai_par`). -/
theorem bij_par {f g : P → P} (hf : ∀ X Y, G.Cong X Y (f X) (f Y)) (gf : ∀ X, g (f X) = X)
    (fg : ∀ X, f (g X) = X) {B N A M : P} (h : G.BolyaiPar B N A M) :
    G.BolyaiPar (f B) (f N) (f A) (f M) := by
  have hg : ∀ X Y, G.Cong X Y (g X) (g Y) := fun X Y => by
    have c := hf (g X) (g Y)
    rw [fg, fg] at c
    exact cong_symm ax.h1 ax.h2 c
  obtain ⟨nB, hNB, nomeet, rays⟩ := h
  refine ⟨fun k => nB (dm_col_rev ax hf k), dm_ne ax hf hNB, ?_, ?_⟩
  · rintro ⟨X, x1, x2⟩
    have y1 := dm_onray ax hg x1
    have y2 := dm_onray ax hg x2
    rw [gf, gf] at y1 y2
    exact nomeet ⟨g X, y1, y2⟩
  · intro Pp hin hno
    have hin' := dm_inangle ax hg hin
    rw [gf, gf, gf] at hin'
    have hno' : ¬ G.Out B (g Pp) N := fun o => hno (by
      have o' := dm_out ax hf o
      rw [fg] at o'
      exact o')
    obtain ⟨X, x1, x2⟩ := rays (g Pp) hin' hno'
    have y1 := dm_onray ax hf x1
    rw [fg] at y1
    exact ⟨f X, y1, dm_onray ax hf x2⟩

/-- **A distance-keeping map with an inverse carries the parallel structure.** -/
theorem bij_iso {f g : P → P} (hf : ∀ X Y, G.Cong X Y (f X) (f Y)) (gf : ∀ X, g (f X) = X)
    (fg : ∀ X, f (g X) = X) : G.IsIso f := by
  refine ⟨hf, fun B N A' M' c => ⟨bij_par ax hf gf fg c.1, ?_⟩, fun K L' X Y o => ?_⟩
  · obtain ⟨hA, hC, hD, hF, -⟩ := c.2
    exact conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 (dm_conga ax hf hA hC))
      (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c.2 (dm_conga ax hf hD hF))
  · obtain ⟨T, t1, t2⟩ := o
    obtain ⟨n1, n2, R, cR, bR⟩ := t1
    obtain ⟨m1, m2, R', cR', bR'⟩ := t2
    exact ⟨f T, ⟨fun k => n1 (dm_col_rev ax hf k), fun k => n2 (dm_col_rev ax hf k), f R,
        dm_col ax hf cR, dm_bet ax hf bR⟩,
      ⟨fun k => m1 (dm_col_rev ax hf k), fun k => m2 (dm_col_rev ax hf k), f R',
        dm_col ax hf cR', dm_bet ax hf bR'⟩⟩

/-- The point reflection in o. -/
noncomputable def psym (O : P) : P → P := fun X => Classical.choose (reflect_exists ax.h1 ax.h2 ax.h4 O X)

theorem psym_spec (O X : P) : G.Midpoint O X (psym ax O X) :=
  Classical.choose_spec (reflect_exists ax.h1 ax.h2 ax.h4 O X)

theorem psym_psym (O X : P) : psym ax O (psym ax O X) = X :=
  reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 (psym_spec ax O _)
    (midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 (psym_spec ax O X))

/-- **The point reflection is a motion carrying the parallel structure** (it reverses the
orientation of space, which half-turns cannot do).  Footprint: A1–A8. -/
theorem isIso_psym (O : P) : G.IsIso (psym ax O) :=
  bij_iso ax (fun X Y => l7_13 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (psym_spec ax O X) (psym_spec ax O Y)) (psym_psym ax O)
    (psym_psym ax O)


/-! ### §25: sin of an angle, as the leg ratio of a right L-triangle -/

include hup hn in
/-- **The reflection in the plane of am and ay** (y ⊥ am at a): the half-turn about the
perpendicular aw to ay in the plane normal to am, then the point reflection in a.  It fixes a, m
and y, keeps the plane normal to am, and moves every point z of that plane off the line ay (a
fixed z would be perpendicular to aw as well, so on ay).  Footprint: A1–A8 and `Upper3`. -/
theorem plane_reflect {A M Y Z2 : P} (hAM : A ≠ M) (pY : G.Per M A Y) (pZ2 : G.Per M A Z2)
    (nZ2 : ¬ G.Col A Y Z2) :
    ∃ ρ : P → P, G.IsIso ρ ∧ ρ A = A ∧ ρ M = M ∧ ρ Y = Y ∧ ρ Z2 ≠ Z2 ∧ G.Per M A (ρ Z2) := by
  have fix : ∀ {U V X : P}, G.Col U V X → refl ax U V X = X := fun c =>
    reflectL_on_line ax (refl_spec ax _ _ _) c
  have hYA : Y ≠ A := fun e => nZ2 (by rw [e]; exact Or.inr (Or.inr (bet_trivial ax.h3 ax.h4 _ _)))
  obtain ⟨W, pW, oW⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ2
  have hWA : W ≠ A := fun e => by
    obtain ⟨_, -, t⟩ := oW
    exact t.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  obtain ⟨R, S, hRS, hA', hY', hZ'⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A Y Z2
  have nYAZ : ¬ G.Col Y A Z2 := fun k => nZ2 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  have allN := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS hA' hY' hZ' nYAZ (Ne.symm hAM) pY pZ2
  have hW' := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Ne.symm hYA) hA' hY' hZ' (os_symm oW)
  have pMW := allN W hW'
  have psA : psym ax A A = A := reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 (psym_spec ax A A)
    ⟨bet_trivial ax.h3 ax.h4 _ _, cong_refl ax.h1 ax.h2 _ _⟩
  have back : ∀ {X X' : P}, G.Midpoint A X X' → psym ax A X' = X := fun m =>
    reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 (psym_spec ax A _) (midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 m)
  obtain ⟨M', mM⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A M
  obtain ⟨Y', mY⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A Y
  have eM : refl ax A W M = M' := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (refl_spec ax A W M)
    (reflectL_perp ax hWA pMW hAM (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) mM)
  have eY : refl ax A W Y = Y' := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (refl_spec ax A W Y)
    (reflectL_perp ax hWA pW (Ne.symm hYA) (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) mY)
  have iso : G.IsIso (fun X => psym ax A (refl ax A W X)) :=
    isIso_comp ax (isIso_refl ax (Ne.symm hWA)) (isIso_psym ax A)
  have eA : psym ax A (refl ax A W A) = A := by rw [fix (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))), psA]
  have eM' : psym ax A (refl ax A W M) = M := by rw [eM, back mM]
  have eY' : psym ax A (refl ax A W Y) = Y := by rw [eY, back mY]
  refine ⟨fun X => psym ax A (refl ax A W X), iso, eA, eM', eY', fun e => ?_, ?_⟩
  · -- a fixed z₂ would be perpendicular to aw, hence on ay
    have e0 : psym ax A (refl ax A W Z2) = Z2 := e
    have e' : refl ax A W Z2 = psym ax A Z2 := by
      have k := congrArg (psym ax A) e0
      rw [psym_psym] at k
      exact k
    obtain ⟨-, -, -, allK⟩ := refl_spec ax A W Z2
    have cW := allK W (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
    rw [e'] at cW
    have pWZ : G.Per W A Z2 := ⟨psym ax A Z2, psym_spec ax A Z2, cW⟩
    obtain ⟨W', mW⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A W
    have inW : ∀ {U : P}, G.Per W A U → G.Cong U W U W' := fun p => by
      obtain ⟨W2, mW2, c⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
      rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mW2 mW] at c
      exact c
    have inM : ∀ {U : P}, G.Per M A U → G.Cong U M U M' := fun p => by
      obtain ⟨M2, mM2, c⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
      rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mM2 mM] at c
      exact c
    have hWW : W ≠ W' := fun e2 => by
      have b := mW.1
      rw [← e2] at b
      exact hWA (ax.h6 _ _ b)
    have nMν : ¬ G.Cong M M M M' := fun c => by
      have e3 := ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c)
      have b := mM.1
      rw [← e3] at b
      exact hAM (ax.h6 _ _ b).symm
    have pA : G.Per M A A := ⟨A, ⟨bet_trivial ax.h3 ax.h4 _ _, cong_refl ax.h1 ax.h2 _ _⟩, cong_refl ax.h1 ax.h2 _ _⟩
    have pWA : G.Per W A A := ⟨A, ⟨bet_trivial ax.h3 ax.h4 _ _, cong_refl ax.h1 ax.h2 _ _⟩, cong_refl ax.h1 ax.h2 _ _⟩
    exact nZ2 (plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hWW (inM pA) (inM pY) (inM pZ2)
      (inW pWA) (inW (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pW)) (inW pWZ) (inW (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMW)) nMν)
  · have q := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 pZ2 ⟨iso.1 M A, iso.1 M Z2, iso.1 A Z2⟩
    have q' : G.Per (psym ax A (refl ax A W M)) (psym ax A (refl ax A W A))
        (psym ax A (refl ax A W Z2)) := q
    rw [eM', eA] at q'
    exact q'

include hup in
/-- `leg_iso` from one plane α′ to another α. -/
theorem leg_iso2 {φ : P → P} (h : G.IsIso φ) {A M P1 V1 P1' V1' X0 C D : P} (hPQ1 : P1 ≠ V1)
    (hα : ∀ X, G.Cong X P1' X V1' → G.Cong (φ X) P1 (φ X) V1) (hA1 : G.Cong A P1' A V1')
    (hM1 : G.Cong M P1' M V1') (hX01 : G.Cong X0 P1' X0 V1') (nX0 : ¬ G.Col A M X0)
    (nC : ¬ G.Cong C P1' C V1') (l : G.IsLeg A M P1' V1' C D) :
    G.IsLeg (φ A) (φ M) P1 V1 (φ C) (φ D) := by
  obtain ⟨f, dα, B, N, bα, foot, axD, cB⟩ := l
  have hCB : C ≠ B := fun e => nC (by rw [e]; exact bα)
  obtain ⟨U, V, hU, hV, nUBV⟩ := pair_off ax (B := B) hA1 hM1 hX01 nX0
  have foot' : ∀ W, G.Cong W P1 W V1 → G.Per (φ C) (φ B) W :=
    normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 (hα B bα) (hα U hU) (hα V hV)
      (fun k => nUBV (iso_col_rev ax h k)) (iso_ne ax h hCB)
      (per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (foot U hU) ⟨h.1 C B, h.1 C U, h.1 B U⟩)
      (per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (foot V hV) ⟨h.1 C B, h.1 C V, h.1 B V⟩)
  refine ⟨iso_fsurf h f, hα D dα, φ B, φ N, hα B bα, foot', ?_, iso_col ax h cB⟩
  rcases axD with ⟨e1, e2⟩ | c
  · exact Or.inl ⟨congrArg φ e1, congrArg φ e2⟩
  · exact Or.inr (h.2.1 _ _ _ _ c)

include hup hn in
/-- Arcs measured by chords in two frames with congruent units agree. -/
theorem chordAlen_frame (L0 : G.LFrame) (e : G.Cong L0.A L0.E L.A L.E) (X Y : P) :
    L.chordAlen ax hup hn X Y = L0.chordAlen ax hup hn X Y := by
  have sp := L.chordPt_spec ax hup hn X Y
  unfold chordAlen
  rw [L0.alen_chord ax hup hn L e sp.1]
  exact L0.chordAlen_congr ax hup hn sp.2

include hup hn in
/-- **§25: sin of an angle is well defined** (in S, under arc continuity): two right L-triangles
whose L-angles yaz, y′a′z′ are congruent have the same leg : hypotenuse, arc dc : arc ac =
arc d′c′ : arc a′c′ (arcs measured in one unit, longer than all four).  Move the second onto
the first — vertex, axis ray, hypotenuse plane (`point_move`, `ray_rotation`, `axis_rotation`),
and if the leg planes are mirror images, the reflection in the hypotenuse plane
(`plane_reflect`); vertex and axis ray then match, so both lie on one F — and compare
(`similar_legs`).  Footprint: A1–A8, A11, `Upper3`, `Normal3`, S and arc continuity. -/
theorem sin_welldef (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) (L0 : G.LFrame)
    {A M P0 Q0 P1 V1 C D Y Z A' M' P0' Q0' P1' V1' C' D' Y' Z' : P}
    (t : G.RightL A M P0 Q0 P1 V1 C D Y Z) (t' : G.RightL A' M' P0' Q0' P1' V1' C' D' Y' Z')
    (ang : G.CongA Y A Z Y' A' Z')
    (u1 : G.Le A C L0.A L0.E) (u2 : G.Le D C L0.A L0.E) (u1' : G.Le A' C' L0.A L0.E)
    (u2' : G.Le D' C' L0.A L0.E) :
    L0.chordAlen ax hup hn D' C' * L0.chordAlen ax hup hn A C =
      L0.chordAlen ax hup hn D C * L0.chordAlen ax hup hn A' C' := by
  obtain ⟨hAM, hPQ, hPQ1, hA0, hM0, hC0, hY0, hA1, hM1, hZ1, pY, pZ, hYA, hZA, oC, nC, fC, l⟩ := t
  obtain ⟨hAM', hPQ', hPQ1', hA0', hM0', hC0', hY0', hA1', hM1', hZ1', pY', pZ', hYA', hZA', oC', nC',
    fC', l'⟩ := t'
  have sw : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  -- a perpendicular to am at a is off am
  have offAM : ∀ {A M Z : P}, A ≠ M → G.Per M A Z → Z ≠ A → ¬ G.Col A M Z := fun hAM p hZA k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim (fun e => hAM e.symm) hZA
  -- step 1: the vertex goes to a, the axis ray onto am
  obtain ⟨φ1, i1, e1⟩ := point_move ax A' A
  have hM1A : φ1 M' ≠ A := by rw [← e1]; exact iso_ne ax i1 (Ne.symm hAM')
  obtain ⟨φ2, i2, e2, o2⟩ := ray_rotation ax hup hn hM1A (Ne.symm hAM)
  have iψ : G.IsIso (fun X => φ2 (φ1 X)) := isIso_comp ax i1 i2
  have eψ : φ2 (φ1 A') = A := by rw [e1, e2]
  have perψ : ∀ {U : P}, G.Per M' A' U → G.Per M A (φ2 (φ1 U)) := fun {U} p => by
    have q := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 p ⟨iψ.1 M' A', iψ.1 M' U, iψ.1 A' U⟩
    have q' : G.Per (φ2 (φ1 M')) (φ2 (φ1 A')) (φ2 (φ1 U)) := q
    rw [eψ] at q'
    exact per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q' o2.1 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o2)
  have hY1 : φ2 (φ1 Y') ≠ A := by rw [← eψ]; exact iso_ne ax iψ hYA'
  -- the hypotenuse plane onto β
  obtain ⟨φ3, i3, e3A, e3M, o3⟩ := axis_rotation ax hup hn hAM (perψ pY') pY hY1 hYA
  have iχ0 : G.IsIso (fun X => φ3 (φ2 (φ1 X))) := isIso_comp ax iψ i3
  have eχ0 : φ3 (φ2 (φ1 A')) = A := by rw [eψ, e3A]
  have oM0 : G.Out A (φ3 (φ2 (φ1 M'))) M := by
    have o := iso_out ax i3 o2
    rw [e3A, e3M] at o
    exact o
  have perχ0 : ∀ {U : P}, G.Per M' A' U → G.Per M A (φ3 (φ2 (φ1 U))) := fun {U} p => by
    have q := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (perψ p)
      ⟨i3.1 M A, i3.1 M (φ2 (φ1 U)), i3.1 A (φ2 (φ1 U))⟩
    rw [e3M, e3A] at q
    exact q
  -- the angles: yaz₂ ≡ yaz, with z₂ the image of z′
  have nYZ' : ¬ G.Col A' Y' Z' := fun k => by
    have hZ0 : G.Cong Z' P0' Z' Q0' := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k (Ne.symm hYA') hA0' hY0'
    exact offAM hAM' pZ' hZA' (plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ' hA1' hM1' hZ1' hA0' hM0' hZ0 hC0' nC')
  have c1 : G.CongA Y' A' Z' (φ3 (φ2 (φ1 Y'))) (φ3 (φ2 (φ1 A'))) (φ3 (φ2 (φ1 Z'))) :=
    dm_conga ax iχ0.1 hYA' hZA'
  rw [eχ0] at c1
  have hZ2A : φ3 (φ2 (φ1 Z')) ≠ A := by rw [← eχ0]; exact iso_ne ax iχ0 hZA'
  have cYZ2 : G.CongA Y A (φ3 (φ2 (φ1 Z'))) Y A Z := conga_symm ax.h1 ax.h2
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ang c1) (out_refl ax.h3 ax.h4 hYA) (out_refl ax.h3 ax.h4 hZA)
      (out_symm o3) (out_refl ax.h3 ax.h4 hZ2A))
  have pZ2 := perχ0 pZ'
  have nYZ2 : ¬ G.Col A Y (φ3 (φ2 (φ1 Z'))) := fun k => nYZ' (iso_col_rev ax iχ0 (by
    show G.Col (φ3 (φ2 (φ1 A'))) (φ3 (φ2 (φ1 Y'))) (φ3 (φ2 (φ1 Z')))
    rw [eχ0]
    exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hYA) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (sw (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o3)) k))
  have nYZ : ¬ G.Col A Y Z := fun k => by
    have hZ0 : G.Cong Z P0 Z Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k (Ne.symm hYA) hA0 hY0
    exact offAM hAM pZ hZA (plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hA1 hM1 hZ1 hA0 hM0 hZ0 hC0 nC)
  -- the plane normal to am at a
  obtain ⟨M2, mM2⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A M
  have inN : ∀ {U : P}, G.Per M A U → G.Cong U M U M2 := fun p => by
    obtain ⟨M3, mM3, c⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mM3 mM2] at c
    exact c
  have hMM : M ≠ M2 := fun e => by
    have bb := mM2.1
    rw [← e] at bb
    exact hAM (ax.h6 _ _ bb).symm
  have pAA : G.Per M A A := ⟨A, ⟨bet_trivial ax.h3 ax.h4 _ _, cong_refl ax.h1 ax.h2 _ _⟩, cong_refl ax.h1 ax.h2 _ _⟩
  -- the motion χ: vertex, axis ray, hypotenuse plane and leg plane onto the first triangle's
  have final : ∃ χ : P → P, G.IsIso χ ∧ χ A' = A ∧ G.Out A (χ M') M ∧ G.Out A (χ Y') Y ∧
      G.Out A (χ Z') Z := by
    rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hMM (inN pAA) (inN pY) (inN pZ2) (inN pZ) nYZ2 nYZ with ts | os
    · obtain ⟨ρ, iρ, ρA, ρM, ρY, ρZ, pρ⟩ := plane_reflect ax hup hn hAM pY pZ2 nYZ2
      have cρ : G.CongA Y A (φ3 (φ2 (φ1 Z'))) (ρ Y) (ρ A) (ρ (φ3 (φ2 (φ1 Z')))) :=
        dm_conga ax iρ.1 hYA hZ2A
      rw [ρY, ρA] at cρ
      have nYρ : ¬ G.Col A Y (ρ (φ3 (φ2 (φ1 Z')))) := fun k => nYZ2 (dm_col_rev ax iρ.1 (by
        rw [ρA, ρY]
        exact k))
      have cA : G.Cong A (φ3 (φ2 (φ1 Z'))) A (ρ (φ3 (φ2 (φ1 Z')))) := by
        have k := iρ.1 A (φ3 (φ2 (φ1 Z')))
        rw [ρA] at k
        exact k
      refine ⟨fun X => ρ (φ3 (φ2 (φ1 X))), isIso_comp ax iχ0 iρ, ?_, ?_, ?_, ?_⟩
      · show ρ (φ3 (φ2 (φ1 A'))) = A
        rw [eχ0, ρA]
      · have o := iso_out ax iρ oM0
        rw [ρA, ρM] at o
        exact o
      · have o := iso_out ax iρ o3
        rw [ρA, ρY] at o
        exact o
      · show G.Out A (ρ (φ3 (φ2 (φ1 Z')))) Z
        rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hMM (inN pAA) (inN pY) (inN pZ2) (inN pρ) nYZ2 nYρ with t2 | o2'
        · exact conga_os_out3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 cρ) cYZ2)
            (l9_8_1 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t2) (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 ts))
        · exact absurd (out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (conga_os_out3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn cρ o2') cA).symm ρZ
    · exact ⟨fun X => φ3 (φ2 (φ1 X)), iχ0, eχ0, oM0, o3, conga_os_out3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn cYZ2 os⟩
  obtain ⟨χ, iχ, eA, oM, oY, oZ⟩ := final
  -- the planes go onto β and α
  have hAχM : A ≠ χ M' := Ne.symm oM.1
  have cAMχ : G.Col A M (χ M') := sw (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oM)
  have planeMap : ∀ {R S R' S' U : P}, R ≠ S → R' ≠ S' → G.Cong A R A S → G.Cong M R M S →
      G.Cong U R U S → G.Per M A U → U ≠ A → G.Cong A' R' A' S' → G.Cong M' R' M' S' →
      ∀ {U' : P}, G.Cong U' R' U' S' → G.Per M' A' U' → U' ≠ A' → G.Out A (χ U') U →
      (∀ X, G.Cong X R' X S' → G.Cong (χ X) R (χ X) S) ∧
        (∀ X, G.Cong (χ X) R (χ X) S → G.Cong X R' X S') := by
    intro R S R' S' U hRS hRS' hAR hMR hUR pU hUA hAR' hMR' U' hUR' pU' hUA' oU
    have img : ∀ {X : P}, G.Cong X R' X S' → G.Cong (χ X) (χ R') (χ X) (χ S') := fun h =>
      iso_cong ax iχ h
    have hRS2 : χ R' ≠ χ S' := iso_ne ax iχ hRS'
    have iA := img hAR'
    rw [eA] at iA
    have nT : ¬ G.Col A (χ M') (χ U') := fun k => offAM hAM' pU' hUA'
      (iso_col_rev ax iχ (by rw [eA]; exact k))
    have hMχ : G.Cong (χ M') R (χ M') S := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cAMχ hAM hAR hMR
    have hUχ : G.Cong (χ U') R (χ U') S :=
      plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (sw (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oU)) (Ne.symm hUA) hAR hUR
    refine ⟨fun X hX => plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS2 iA (img hMR') (img hUR') hAR hMχ hUχ nT (img hX),
      fun X hX => ?_⟩
    have k := plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS hAR hMχ hUχ iA (img hMR') (img hUR') nT hX
    exact cong_trans ax.h1 ax.h2 (iχ.1 X R') (cong_trans ax.h1 ax.h2 k
      (cong_symm ax.h1 ax.h2 (iχ.1 X S')))
  obtain ⟨βf, -⟩ := planeMap hPQ hPQ' hA0 hM0 hY0 pY hYA hA0' hM0' hY0' pY' hYA' oY
  obtain ⟨αf, αb⟩ := planeMap hPQ1 hPQ1' hA1 hM1 hZ1 pZ hZA hA1' hM1' hZ1' pZ' hZA' oZ
  -- the moved triangle
  have fC2 : G.FSurf A M (χ C') := by
    have f := iso_fsurf iχ fC'
    rw [eA] at f
    rcases f with e | ⟨N, c⟩
    · exact Or.inl e
    · exact Or.inr ⟨N, corr_out ax c oM⟩
  have nC2 : ¬ G.Cong (χ C') P1 (χ C') V1 := fun h => nC' (αb C' h)
  have oC2 : G.OS A M (χ C') Y := by
    have o := iχ.2.2 _ _ _ _ oC'
    rw [eA] at o
    exact os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_sameline ax hAχM hAM
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oM) o)
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) oY
  have l2 := leg_iso2 ax hup iχ hPQ1 αf hA1' hM1' hZ1' (offAM hAM' pZ' hZA') nC' l'
  rw [eA] at l2
  have l2' := leg_ray ax hAχM oM l2
  -- a frame on β with L₀'s unit, and the comparison on one F
  obtain ⟨E, hE0, oE, ⟨NE, cE⟩, eE⟩ := chord_point ax hup hn hA0 hM0 hY0 (offAM hAM pY hYA)
    (Ne.symm L0.hEA)
  have hEA : E ≠ A := fun e => by
    rw [e] at eE
    exact L0.hEA (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eE)).symm
  let Lf : G.LFrame := ⟨A, M, P0, Q0, E, hPQ, hAM, hA0, hM0, ⟨Or.inr ⟨NE, cE⟩, hE0⟩, hEA⟩
  have eu : G.Cong L0.A L0.E A E := cong_symm ax.h1 ax.h2 eE
  have sC : Lf.Side C := ⟨⟨fC, hC0⟩, Or.inr (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oE) (os_symm oC))⟩
  have sC2 : Lf.Side (χ C') := ⟨⟨fC2, βf C' hC0'⟩, Or.inr (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oE) (os_symm oC2))⟩
  have cAC : G.Cong A' C' A (χ C') := by
    have k := iχ.1 A' C'
    rw [eA] at k
    exact k
  have v1 : G.Le A C A E := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1 (cong_refl ax.h1 ax.h2 _ _) eu
  have v2 : G.Le D C A E := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2 (cong_refl ax.h1 ax.h2 _ _) eu
  have v1' : G.Le A (χ C') A E := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u1' cAC eu
  have v2' : G.Le (χ D') (χ C') A E := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u2' (iχ.1 D' C') eu
  have sl := Lf.similar_legs ax hup hn hS (hArc Lf) (fun _ _ _ => hArc _) hPQ1 hA1 hM1 hZ1
    (offAM hAM pZ hZA) sC v1 nC l v2 sC2 v1' nC2 l2' v2'
  rw [L0.alen_chord ax hup hn Lf eu sC, L0.alen_chord ax hup hn Lf eu sC2,
    Lf.chordAlen_frame ax hup hn L0 eu, Lf.chordAlen_frame ax hup hn L0 eu,
    L0.chordAlen_congr ax hup hn (cong_symm ax.h1 ax.h2 (iχ.1 D' C')),
    L0.chordAlen_congr ax hup hn (cong_symm ax.h1 ax.h2 cAC)] at sl
  exact sl

include hup hn in
/-- **Bolyai, Appendix §25** ("In quovis rectilineo Δlo sunt peripheriae radiorum lateribus
aequalium, uti sinus ∠lorum oppositorum"), in the figure of `bolyai_25`: a triangle abc right at
b, am perpendicular to its plane, bn, cp ∥ am.  The F of cp meets bn in d and am in e, and the
circles ○ac, ○bc (about am and bn) lie on that F as the L-circles about e and d with L-radii ec
and dc (§21).  So ○bc : ○ac is the L-ratio dc : ec, and it equals leg : hypotenuse of every right
L-triangle whose angle is cab: ○ac : ○bc = 1 : sin cab, with sin read on F (`sin_welldef`).  The
L-triangle ced is a `RightL` with vertex e, axis ray along am, hypotenuse plane amc and leg plane
ambn; its angle at e is cab (`bolyai_25`, part 4), and its leg dc is the perpendicular from c to
the L-line of ambn, since cb is perpendicular to that plane (part 1).  ○ is read through the
L-radius (Bolyai's own step, §21) — circumference itself is not formalized.
The two circles are returned as `CircFig`s (for `bolyai_25_circ`).
Footprint: A1–A8, A11, `Upper3`, `Normal3`, S and arc continuity. -/
theorem bolyai_25_ratio (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (L0 : G.LFrame) {P0 Q0 A B C M N Pc : P} (hPQ : P0 ≠ Q0)
    (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0) (hB0 : G.Cong B P0 B Q0)
    (rB : G.Per A B C) (hAB : A ≠ B) (hCB : C ≠ B) (pMB : G.Per M A B) (pMC : G.Per M A C)
    (hMA : M ≠ A) (pB : G.BolyaiPar B N A M) (pCP : G.BolyaiPar C Pc A M) :
    ∃ D E, G.CircFig A M C E ∧ G.CircFig B N C D ∧
      (∃ W P3 Q3 Y Z, G.RightL E W P3 Q3 P0 Q0 C D Y Z ∧ G.CongA Y E Z C A B) ∧
      ∀ {A' M' P0' Q0' P1' V1' C' D' Y' Z' : P}, G.RightL A' M' P0' Q0' P1' V1' C' D' Y' Z' →
        G.CongA C A B Y' A' Z' → G.Le E C L0.A L0.E → G.Le D C L0.A L0.E →
        G.Le A' C' L0.A L0.E → G.Le D' C' L0.A L0.E →
        L0.chordAlen ax hup hn D' C' * L0.chordAlen ax hup hn E C =
          L0.chordAlen ax hup hn D C * L0.chordAlen ax hup hn A' C' := by
  have hAM : A ≠ M := Ne.symm hMA
  have hBN : B ≠ N := Ne.symm pB.2.1
  have cAA : G.Col A M A := Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 M A))
  have cMM : G.Col A M M := Or.inl (bet_trivial ax.h3 ax.h4 A M)
  have cBB : G.Col B N B := Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 N B))
  -- part 1 of the figure: cb is perpendicular to the plane ambn, so c is off it
  obtain ⟨P1, Q1, -, hB1, hC1, -⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn B C B
  obtain ⟨perp, -, -, angF⟩ := bolyai_25 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn hPQ hA0 hM0 hB0 hB1 hC1 rB hAB hCB pMB pMC hMA
    pB pCP
  have nC0 : ¬ G.Cong C P0 C Q0 := fun h => hCB (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (perp C h))
  have hN0 := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA0 hM0 hB0 pB
  have nBNC : ¬ G.Col B N C := fun k => nC0 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hBN hB0 hN0)
  -- d on bn and e on am, both on the F of cp
  have pBNC : G.BolyaiPar B N C Pc := bolyai_7_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pB pCP nBNC
  obtain ⟨D, W1, cD, hD⟩ := corr_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pBNC
  obtain ⟨P3, Q3, hPQ3, hA3, hM3, hC3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M C
  have pAMC : G.BolyaiPar A M C Pc := par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ3 hA3 hM3 hC3 pCP
  obtain ⟨E, W2, cE, hE⟩ := corr_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pAMC
  have hW2E : W2 ≠ E := hE.1.2.1
  have hEW : E ≠ W2 := Ne.symm hW2E
  have cW2 : G.Col A M W2 := omega_on_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pAMC cE hE.1
  have lineE : ∀ {U : P}, G.Col A M U → G.Col E W2 U := fun k =>
    col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM cE cW2 k
  have hE0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cE hAM hA0 hM0
  have hW20 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cW2 hAM hA0 hM0
  have hE3 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cE hAM hA3 hM3
  have hW23 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cW2 hAM hA3 hM3
  have nCEW : ¬ G.Col E W2 C := fun k => nC0 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hEW hE0 hW20)
  have nBEW : ¬ G.Col E W2 B := fun k =>
    pB.1 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hEW (lineE cAA) (lineE cMM) k)
  -- the perpendiculars to the axis at e: y in amc on c's side, z in ambn on b's side
  obtain ⟨Y, pY, oY⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nCEW
  obtain ⟨Z, pZ, oZ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nBEW
  have hY3 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hEW hE3 hW23 hC3 (os_symm oY)
  have hZ0 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hEW hE0 hW20 hB0 (os_symm oZ)
  have hYE : Y ≠ E := fun e => by
    obtain ⟨_, -, t⟩ := oY
    exact t.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have hZE : Z ≠ E := fun e => by
    obtain ⟨_, -, t⟩ := oZ
    exact t.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  -- c is on the F of e
  have fC : G.FSurf E W2 C := Or.inr ⟨Pc, corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn hE⟩
  have fD : G.FSurf E W2 D := (bolyai_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn hE D).1 (Or.inr ⟨W1, hD⟩)
  have hD0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cD hBN hB0 hN0
  -- bn is parallel to the ray ew₂
  obtain ⟨M', pM', cM'⟩ := par_start3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pB cE
  have hEM' : E ≠ M' := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 pM'.1
  have hM'0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cM' hAM hA0 hM0
  have pEMB : G.BolyaiPar E M' B N := par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ hE0 hM'0 hB0 pM'
  obtain ⟨P4, Q4, hPQ4, hC4, hPc4, hB4⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn C Pc B
  have pCPB : G.BolyaiPar C Pc B N := par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ4 hC4 hPc4 hB4 pBNC
  have nEMC : ¬ G.Col E M' C := fun k =>
    nCEW (lineE (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hEM' (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM cE cM' cAA) (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM cE cM' cMM) k))
  have pEMC : G.BolyaiPar E M' C Pc := bolyai_7_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pEMB pCPB nEMC
  have oW : G.Out E W2 M' := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hE.1 pEMC
  have pBNE : G.BolyaiPar B N E W2 := bolyai_par_ray ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pM' oW
  -- the leg: d is the foot of c on the L-line of ambn
  have leg : G.IsLeg E W2 P0 Q0 C D := by
    refine ⟨fD, hD0, ?_⟩
    rcases fD with eDE | ⟨N', cN'⟩
    · exfalso
      rw [eDE] at cD hD
      have o1 : G.Out E W1 W2 := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hD.1 hE.1
      have cW1 : G.Col B N W1 := omega_on_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pBNC cD hD.1
      have hEW1 : E ≠ W1 := Ne.symm hD.1.2.1
      have k1 : G.Col E W1 B := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBN cD cW1 cBB
      have k2 : G.Col E W1 W2 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o1
      have k0 : G.Col E W1 E := Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 W1 E))
      exact nBEW (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hEW1 k0 k2 k1)
    · have cN : G.Col B N N' := omega_on_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pBNE cD cN'.1
      exact ⟨B, N', hB0, perp, Or.inr cN', col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBN cD cN cBB⟩
  have t : G.RightL E W2 P3 Q3 P0 Q0 C D Y Z :=
    ⟨hEW, hPQ3, hPQ, hE3, hW23, hC3, hY3, hE0, hW20, hZ0, pY, pZ, hYE, hZE, oY, nC0, fC, leg⟩
  -- the angle of t at e is cab (part 4 of the figure)
  have a4 : G.CongA B A C Z E Y := angF E Z Y cE
    (fun _ k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pZ hW2E (lineE k)) (fun _ k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pY hW2E (lineE k))
    hZE hYE (os_sameline ax hEW hAM (lineE cAA) (lineE cMM) oZ)
    (os_sameline ax hEW hAM (lineE cAA) (lineE cMM) oY)
  refine ⟨D, E, ⟨pMC, pCP.1, cE, Pc, pCP, Or.inr ⟨W2, hE⟩⟩,
    ⟨per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (perp N hN0), nBNC, cD, Pc, pCPB, Or.inr ⟨W1, hD⟩⟩,
    ⟨W2, P3, Q3, Y, Z, t, conga_comm ax.h1 ax.h2 (conga_symm ax.h1 ax.h2 a4)⟩, ?_⟩
  intro A' M' P0' Q0' P1' V1' C' D' Y' Z' t' ang uE uD u1' u2'
  exact sin_welldef ax hup hn hS hArc L0 t t'
    (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_comm ax.h1 ax.h2 (conga_symm ax.h1 ax.h2 a4)) ang) uE uD u1' u2'


include hup hn in
/-- A chord of positive length has a positive arc (`alen_pos`). -/
theorem chordAlen_pos (hc : L.ArcCont ax hup hn) {X Y : P} (h : X ≠ Y) :
    0 < L.chordAlen ax hup hn X Y :=
  L.alen_pos ax hup hn hc (fun e => by
    have c := (L.chordPt_spec ax hup hn X Y).2
    rw [e] at c
    exact h (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c)))

include hup hn in
/-- **Arcs in a longer unit** (`alen_change_unit`, `alen_chord`): if the unit of L₀ is at most
the unit of L, every chord within L₀'s unit measures in L the arc of L₀'s unit times its measure
in L₀.  So the ratio of two arcs does not depend on the frame.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem chordAlen_scale (L0 : G.LFrame) (hle : G.Le L0.A L0.E L.A L.E) {X Y : P}
    (hXY : G.Le X Y L0.A L0.E) :
    L.chordAlen ax hup hn X Y = L.chordAlen ax hup hn L0.A L0.E * L0.chordAlen ax hup hn X Y := by
  obtain ⟨sE, cE⟩ := L.chordPt_spec ax hup hn L0.A L0.E
  obtain ⟨sY, cY⟩ := L.chordPt_spec ax hup hn X Y
  have hEA : L.chordPt ax hup hn L0.A L0.E ≠ L.A := fun e => by
    rw [e] at cE
    exact L0.hEA (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 cE)).symm
  have hle' : G.Le L.A (L.chordPt ax hup hn L0.A L0.E) L.A L.E :=
    le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hle (cong_symm ax.h1 ax.h2 cE) (cong_refl ax.h1 ax.h2 _ _)
  have hY : G.Le L.A (L.chordPt ax hup hn X Y) L.A (L.chordPt ax hup hn L0.A L0.E) :=
    le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXY (cong_symm ax.h1 ax.h2 cY) (cong_symm ax.h1 ax.h2 cE)
  unfold chordAlen
  rw [L.alen_change_unit ax hup hn sE.1 hEA sE hle' hY,
    L0.alen_chord ax hup hn (L.withUnit _ sE.1 hEA) (cong_symm ax.h1 ax.h2 cE)
      ((L.side_withUnit ax sE.1 hEA sE).mpr sY)]
  congr 1
  exact L0.chordAlen_congr ax hup hn cY

include hup hn in
/-- **A frame whose unit is at least L's and three given segments**: the longest of them
(`le_cases`) laid off on L from a (`side_at`) as a new unit end. -/
theorem big_frame (X1 Y1 X2 Y2 X3 Y3 : P) :
    ∃ L1 : G.LFrame, G.Le L.A L.E L1.A L1.E ∧ G.Le X1 Y1 L1.A L1.E ∧ G.Le X2 Y2 L1.A L1.E ∧
      G.Le X3 Y3 L1.A L1.E := by
  have mx : ∀ U V U' V' : P, ∃ S T, G.Le U V S T ∧ G.Le U' V' S T := fun U V U' V' => by
    rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 U V U' V' with l | l
    · exact ⟨U', V', l, le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _⟩
    · exact ⟨U, V, le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _, l⟩
  obtain ⟨S1, T1, a1, b1⟩ := mx L.A L.E X1 Y1
  obtain ⟨S2, T2, a2, b2⟩ := mx S1 T1 X2 Y2
  obtain ⟨S3, T3, a3, b3⟩ := mx S2 T2 X3 Y3
  have lA : G.Le L.A L.E S3 T3 := le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 a1 (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 a2 a3)
  have l1 : G.Le X1 Y1 S3 T3 := le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b1 (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 a2 a3)
  have l2 : G.Le X2 Y2 S3 T3 := le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b2 a3
  have hST : S3 ≠ T3 := fun e => by
    rw [e] at lA
    obtain ⟨y, by', cy⟩ := lA
    have ey := ax.h6 _ _ by'
    rw [← ey] at cy
    exact L.hEA (ax.h3 _ _ _ cy).symm
  obtain ⟨sX, cX⟩ := L.chordPt_spec ax hup hn S3 T3
  have hXA : L.chordPt ax hup hn S3 T3 ≠ L.A := fun e => by
    rw [e] at cX
    exact hST (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 cX))
  have c' := cong_symm ax.h1 ax.h2 cX
  exact ⟨L.withUnit _ sX.1 hXA, le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 lA (cong_refl ax.h1 ax.h2 _ _) c',
    le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l1 (cong_refl ax.h1 ax.h2 _ _) c', le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l2 (cong_refl ax.h1 ax.h2 _ _) c',
    le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b3 (cong_refl ax.h1 ax.h2 _ _) c'⟩

include hup hn in
/-- **Every segment ac is the radius of a circle on F** (§21): a perpendicular am to ac at a
(`l10_15`), the parallel cp to am (`par_exists3`) and the point e of F on the line am
(`corr_exists`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem circ_exists {A C : P} (hAC : A ≠ C) : ∃ M E, G.CircFig A M C E := by
  obtain ⟨Z, nZ⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAC
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ
  have hQA : Q ≠ A := fun e => by
    obtain ⟨_, -, t⟩ := oQ
    exact t.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have pM : G.Per Q A C := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ
  have nC : ¬ G.Col A Q C := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pM (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hQA (fun e => hAC e.symm)
  obtain ⟨Pc, pC⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nC
  obtain ⟨R, S, hRS, hAr, hQr, hCr⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A Q C
  obtain ⟨E, W, cE, hE⟩ := corr_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hRS hAr hQr hCr pC)
  exact ⟨Q, E, pM, nC, cE, Pc, pC, Or.inr ⟨W, hE⟩⟩

include hup hn in
/-- **○ depends only on the radius** (Bolyai's tacit step in §25–§26), for one centre and one
point: two circles about a through c, with axes am₁, am₂ perpendicular to ac, have congruent
L-radii.  The rotation about ac taking the ray am₁ onto am₂ (`axis_rotation_bij`, a bijection,
so it keeps parallels: `bij_par`) takes the first figure onto one about am₂; its parallel at c is
cp₂ (`omega_unique`), and F of cp₂ meets the line am₂ only once (§11, `bolyai_11`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem circ_rot {A M1 M2 C E1 E2 : P} (f1 : G.CircFig A M1 C E1) (f2 : G.CircFig A M2 C E2) :
    G.Cong E1 C E2 C := by
  obtain ⟨p1, n1, c1, Pc1, q1, s1⟩ := f1
  obtain ⟨p2, -, c2, Pc2, q2, s2⟩ := f2
  have hCA : C ≠ A := fun e => n1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have hM1A : M1 ≠ A := fun e => n1 (by rw [e]; exact Or.inr (Or.inr (bet_trivial ax.h3 ax.h4 _ _)))
  have hM2A : M2 ≠ A := fun e => q2.1 (by rw [e]; exact Or.inr (Or.inr (bet_trivial ax.h3 ax.h4 _ _)))
  obtain ⟨ρ, iρ, ρA, ρC, oρ, g, gρ, ρg⟩ := axis_rotation_bij ax hup hn (Ne.symm hCA)
    (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2) hM1A hM2A
  have par : G.BolyaiPar C (ρ Pc1) A M2 := by
    have b := bij_par ax iρ.1 gρ ρg q1
    rw [ρC, ρA] at b
    exact bolyai_par_tgt_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b oρ
  have oP : G.Out C Pc2 (ρ Pc1) := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn q2 par
  have f1' : G.FSurf C Pc2 (ρ E1) := by
    have f := iso_fsurf iρ s1
    rw [ρC] at f
    rcases f with e | ⟨N, c⟩
    · exact Or.inl e
    · exact Or.inr ⟨N, corr_out ax c (out_symm oP)⟩
  have col1 : G.Col A M2 (ρ E1) := by
    have k := iso_col ax iρ c1
    rw [ρA] at k
    exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm oρ.1) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
      (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oρ) k
  obtain ⟨Q, R, hQR, hAq, hMq, hCq⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M2 C
  have e := (bolyai_11 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hQR hAq hMq hCq q2)).2 _ _ c2 col1 s2 f1'
  have k := iρ.1 E1 C
  rw [ρC, ← e] at k
  exact k

include hup hn in
/-- **§25 for any right triangle and any circles** ("In quovis rectilineo Δlo …", the right
angle at b): for abc right at b and circles about a and b through c, with any axes
perpendicular to ac and bc (`CircFig`), ○bc : ○ac — the L-radii dc : ec — is leg : hypotenuse of
every right L-triangle with angle cab: ○ac : ○bc = 1 : sin cab.  The normal am to the plane abc
(`Normal3`) and the parallels bn, cp give Bolyai's figure (`bolyai_25_ratio`); its circles have
the same L-radii (`circ_rot`).  Footprint: A1–A8, A11, `Upper3`, `Normal3`, S and arc continuity. -/
theorem bolyai_25_circ (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (L0 : G.LFrame) {A B C M1 N1 E D A' M' P0' Q0' P1' V1' C' D' Y' Z' : P}
    (rB : G.Per A B C) (hAB : A ≠ B) (hCB : C ≠ B) (fA : G.CircFig A M1 C E)
    (fB : G.CircFig B N1 C D) (t' : G.RightL A' M' P0' Q0' P1' V1' C' D' Y' Z')
    (ang : G.CongA C A B Y' A' Z') (uE : G.Le E C L0.A L0.E) (uD : G.Le D C L0.A L0.E)
    (u1' : G.Le A' C' L0.A L0.E) (u2' : G.Le D' C' L0.A L0.E) :
    L0.chordAlen ax hup hn D' C' * L0.chordAlen ax hup hn E C =
      L0.chordAlen ax hup hn D C * L0.chordAlen ax hup hn A' C' := by
  have hCA : C ≠ A := fun e => by
    rw [e] at rB
    exact hAB (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 rB)
  obtain ⟨M, hMA, pBM, pCM⟩ := hn A B C
  have pMB := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pBM
  have pMC := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pCM
  have nB : ¬ G.Col A M B := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMB (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hMA (fun e => hAB e.symm)
  have nC : ¬ G.Col A M C := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMC (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hMA hCA
  obtain ⟨N, pB⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nB
  obtain ⟨Pc, pC⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nC
  obtain ⟨P0, Q0, hPQ, hA0, hM0, hB0⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M B
  obtain ⟨D0, E0, fA0, fB0, -, rat⟩ := bolyai_25_ratio ax hup hn hS hArc L0 hPQ hA0 hM0 hB0 rB hAB
    hCB pMB pMC hMA pB pC
  have eE := circ_rot ax hup hn fA fA0
  have eD := circ_rot ax hup hn fB fB0
  rw [L0.chordAlen_congr ax hup hn eE, L0.chordAlen_congr ax hup hn eD]
  exact rat t' ang (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 uE eE (cong_refl ax.h1 ax.h2 _ _))
    (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 uD eD (cong_refl ax.h1 ax.h2 _ _)) u1' u2'

include hup hn in
/-- **Bolyai, Appendix §26** ("In quovis sphaerico Δlo sunt sinus laterum, uti sinus ∠lorum
oppositorum"; Fig. 11), the right spherical triangle: on the sphere about o, let abc be right at
b, e the foot of c on the radius oa and d its foot on ob, so ce ⊥ oa, cd ⊥ ob and the angle
cde is right (cde = R = cba); the angle ced is the spherical angle at a.  Then
sin bc = sin ac · sin a: with sin read as leg : hypotenuse of right L-triangles t₁, t₂, t₃ with
the angles coa (the side ac), cob (the side bc) and ced, `d₂/h₂ = (d₁/h₁)(d₃/h₃)`.  Bolyai's
proof: §25 in the triangles ceo, cdo, ced gives ○ec : ○oc = sin coe, ○dc : ○oc = sin cod and
○dc : ○ec = sin ced (`bolyai_25_circ`), each ○ one fixed circle (`circ_exists`) measured in one
frame long enough for all (`big_frame`, `chordAlen_scale`).  The spherical trigonometry so
obtained is independent of Axiom XI.  Footprint: A1–A8, A11, `Upper3`, `Normal3`, S and arc
continuity. -/
theorem bolyai_26 (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (L0 : G.LFrame) {O A B C E D : P} (oE : G.Out O E A) (oD : G.Out O D B) (pE : G.Per O E C)
    (pD : G.Per O D C) (pR : G.Per E D C) (hCE : C ≠ E) (hCD : C ≠ D) (hED : E ≠ D)
    {A₁ M₁ R₁ S₁ U₁ W₁ C₁ D₁ Y₁ Z₁ A₂ M₂ R₂ S₂ U₂ W₂ C₂ D₂ Y₂ Z₂
      A₃ M₃ R₃ S₃ U₃ W₃ C₃ D₃ Y₃ Z₃ : P}
    (t₁ : G.RightL A₁ M₁ R₁ S₁ U₁ W₁ C₁ D₁ Y₁ Z₁) (t₂ : G.RightL A₂ M₂ R₂ S₂ U₂ W₂ C₂ D₂ Y₂ Z₂)
    (t₃ : G.RightL A₃ M₃ R₃ S₃ U₃ W₃ C₃ D₃ Y₃ Z₃)
    (g₁ : G.CongA C O A Y₁ A₁ Z₁) (g₂ : G.CongA C O B Y₂ A₂ Z₂) (g₃ : G.CongA C E D Y₃ A₃ Z₃)
    (u₁ : G.Le A₁ C₁ L0.A L0.E) (v₁ : G.Le D₁ C₁ L0.A L0.E)
    (u₂ : G.Le A₂ C₂ L0.A L0.E) (v₂ : G.Le D₂ C₂ L0.A L0.E)
    (u₃ : G.Le A₃ C₃ L0.A L0.E) (v₃ : G.Le D₃ C₃ L0.A L0.E) :
    L0.chordAlen ax hup hn D₂ C₂ * L0.chordAlen ax hup hn A₁ C₁ * L0.chordAlen ax hup hn A₃ C₃ =
      L0.chordAlen ax hup hn D₁ C₁ * L0.chordAlen ax hup hn D₃ C₃ *
        L0.chordAlen ax hup hn A₂ C₂ := by
  have hCO : C ≠ O := fun e => by
    rw [e] at pE
    exact oE.1 (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pE).symm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY₁, hZ₁, -⟩ := id t₁
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY₂, hZ₂, -⟩ := id t₂
  have a₁ : G.CongA C O E Y₁ A₁ Z₁ := conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g₁ (out_refl ax.h3 ax.h4 hCO) oE
    (out_refl ax.h3 ax.h4 hY₁) (out_refl ax.h3 ax.h4 hZ₁)
  have a₂ : G.CongA C O D Y₂ A₂ Z₂ := conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g₂ (out_refl ax.h3 ax.h4 hCO) oD
    (out_refl ax.h3 ax.h4 hY₂) (out_refl ax.h3 ax.h4 hZ₂)
  -- the three circles ○oc, ○ec, ○dc
  obtain ⟨Mo, Eo, fo⟩ := circ_exists ax hup hn (Ne.symm hCO)
  obtain ⟨Me, Ee, fe⟩ := circ_exists ax hup hn (Ne.symm hCE)
  obtain ⟨Md, Dd, fd⟩ := circ_exists ax hup hn (Ne.symm hCD)
  have pos : ∀ {A M X : P} (L1 : G.LFrame), G.CircFig A M C X → 0 < L1.chordAlen ax hup hn X C :=
    fun L1 f => L1.chordAlen_pos ax hup hn (hArc L1) (fun e => by
      have k := f.2.2.1
      rw [e] at k
      exact f.2.1 k)
  -- one frame long enough for everything
  obtain ⟨L1, l0, lo, le, ld⟩ := L0.big_frame ax hup hn Eo C Ee C Dd C
  have up : ∀ {X Y : P}, G.Le X Y L0.A L0.E → G.Le X Y L1.A L1.E := fun h => le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h l0
  have r₁ := bolyai_25_circ ax hup hn hS hArc L1 pE (Ne.symm oE.1) hCE fo fe t₁ a₁ lo le
    (up u₁) (up v₁)
  have r₂ := bolyai_25_circ ax hup hn hS hArc L1 pD (Ne.symm oD.1) hCD fo fd t₂ a₂ lo ld
    (up u₂) (up v₂)
  have r₃ := bolyai_25_circ ax hup hn hS hArc L1 pR hED hCD fe fd t₃ g₃ le ld (up u₃) (up v₃)
  rw [L1.chordAlen_scale ax hup hn L0 l0 v₁, L1.chordAlen_scale ax hup hn L0 l0 u₁] at r₁
  rw [L1.chordAlen_scale ax hup hn L0 l0 v₂, L1.chordAlen_scale ax hup hn L0 l0 u₂] at r₂
  rw [L1.chordAlen_scale ax hup hn L0 l0 v₃, L1.chordAlen_scale ax hup hn L0 l0 u₃] at r₃
  have hk := L1.chordAlen_pos ax hup hn (hArc L1) (Ne.symm L0.hEA)
  have hx := pos L1 fo
  have hy := pos L1 fe
  set k := L1.chordAlen ax hup hn L0.A L0.E
  set x := L1.chordAlen ax hup hn Eo C
  set y := L1.chordAlen ax hup hn Ee C
  set z := L1.chordAlen ax hup hn Dd C
  set d₁ := L0.chordAlen ax hup hn D₁ C₁
  set d₂ := L0.chordAlen ax hup hn D₂ C₂
  set d₃ := L0.chordAlen ax hup hn D₃ C₃
  set h₁ := L0.chordAlen ax hup hn A₁ C₁
  set h₂ := L0.chordAlen ax hup hn A₂ C₂
  set h₃ := L0.chordAlen ax hup hn A₃ C₃
  have e₁ : d₁ * x = y * h₁ := mul_left_cancel₀ hk.ne' (by linear_combination r₁)
  have e₂ : d₂ * x = z * h₂ := mul_left_cancel₀ hk.ne' (by linear_combination r₂)
  have e₃ : d₃ * y = z * h₃ := mul_left_cancel₀ hk.ne' (by linear_combination r₃)
  exact mul_right_cancel₀ (mul_pos hx hy).ne'
    (by linear_combination (h₁ * h₃ * y) * e₂ - (d₃ * y * h₂) * e₁ - (y * h₁ * h₂) * e₃)


/-! ### Rectification, stage 1: Saccheri quadrilaterals in space and the summit function

Bolyai's §27 compares the path of c (the curve equidistant from ab) with ab itself; §27–§32
need lengths of curves.  A curve is measured by inscribed chains; for the equidistant curve
the chords are summits of Saccheri quadrilaterals on the line ab, so the summit, as a function
of the base, is the first thing to measure. -/

/-- A point on a ray at a given distance (segment construction from the reflection of q). -/
theorem ray_pt {O Q U V : P} (hQO : Q ≠ O) (hUV : U ≠ V) :
    ∃ X, G.Out O X Q ∧ G.Cong O X U V := by
  obtain ⟨Q2, m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O Q
  obtain ⟨X, bX, eX⟩ := ax.h4 Q2 O U V
  have hX : X ≠ O := fun e => by
    rw [e] at eX
    exact hUV (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eX))
  have hQ2 : Q2 ≠ O := fun e => by
    have c := m.2
    rw [e] at c
    exact hQO (ax.h3 _ _ _ c)
  exact ⟨X, out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hX hQO hQ2 (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bX) m.1, eX⟩

include hup hn in
/-- **The triangle inequality in space**, for lengths: len ac ≤ len ab + len bc (`tri_ineq` in
a plane through a, b, c, `plane_axioms`).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem len_tri (F : G.Frame) (A B C : P) :
    F.len ax A C ≤ F.len ax A B + F.len ax B C := by
  obtain ⟨D, bD, eD⟩ := ax.h4 A B B C
  have le : G.Le A C A D := by
    by_cases hAB : A = B
    · rw [← hAB] at eD
      exact le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (le_refl ax.h1 ax.h2 ax.h3 ax.h4 A C) (cong_refl ax.h1 ax.h2 _ _)
        (cong_symm ax.h1 ax.h2 eD)
    · obtain ⟨W, nW, hW⟩ : ∃ W, ¬ G.Col A B W ∧ (G.Col A B C ∨ W = C) := by
        by_cases k : G.Col A B C
        · obtain ⟨Z, nZ⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAB
          exact ⟨Z, nZ, Or.inl k⟩
        · exact ⟨C, k, Or.inr rfl⟩
      obtain ⟨P0, Q0, hPQ, hA, hB, hW0⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B W
      have hC : G.Cong C P0 C Q0 := by
        rcases hW with k | e
        · exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hAB hA hB
        · rw [← e]
          exact hW0
      have hD : G.Cong D P0 D Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bD) hAB hA hB
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hA hB hW0 nW
      exact le_of_T (tri_ineq a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨A, hA⟩) (B := ⟨B, hB⟩)
        (C := ⟨C, hC⟩) (D := ⟨D, hD⟩) bD eD)
  calc F.len ax A C ≤ F.len ax A D := F.len_le_of_le ax le
    _ = F.len ax A B + F.len ax B D := F.len_add ax bD
    _ = F.len ax A B + F.len ax B C := by rw [F.len_cong ax eD]

include hup hn in
/-- **One perpendicular on a side at a given length**: two points x, x′ with bx, bx′ ⊥ ab, on
one side of ab and equally far from b, coincide — both lie in the plane of a, b, x and in the
plane normal to ab at b, so on one line through b (`plane_meet_col`), on one ray.
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem perp_side_unique {A B X X' : P} (hAB : A ≠ B) (pX : G.Per A B X) (pX' : G.Per A B X')
    (e : G.Cong B X B X') (os : G.OS A B X X') : X = X' := by
  obtain ⟨_, t1, t2⟩ := id os
  have hXB : X ≠ B := fun k => t1.1 (by rw [k]; exact Or.inl (bet_trivial ax.h3 ax.h4 A B))
  have hX'B : X' ≠ B := fun k => t2.1 (by rw [k]; exact Or.inl (bet_trivial ax.h3 ax.h4 A B))
  obtain ⟨P0, Q0, hPQ, hA, hB, hX0⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B X
  have hX'0 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAB hA hB hX0 (os_symm os)
  obtain ⟨A2, mA2⟩ := reflect_exists ax.h1 ax.h2 ax.h4 B A
  have inN : ∀ {U : P}, G.Per A B U → G.Cong U A U A2 := fun p => by
    obtain ⟨A3, mA3, c⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mA3 mA2] at c
    exact c
  have hAA2 : A ≠ A2 := fun k => by
    have b := mA2.1
    rw [← k] at b
    exact hAB (ax.h6 _ _ b)
  have pB : G.Per A B B := ⟨B, ⟨bet_trivial ax.h3 ax.h4 B B, cong_refl ax.h1 ax.h2 B B⟩,
    cong_refl ax.h1 ax.h2 A B⟩
  have nA : ¬ G.Cong A A A A2 := fun c => hAA2 (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c))
  have k : G.Col B X X' := plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ (inN pB) (inN pX) (inN pX')
    hB hX0 hX'0 hA nA
  rcases bet_or_out ax.h3 ax.h4 ax.h6 ax.h7 hXB hX'B (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k) with b | o
  · exact absurd os (l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨t1.1, t2.1, B, Or.inl (bet_trivial ax.h3 ax.h4 A B), b⟩)
  · exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o e

include hup hn in
/-- **The summit of a Saccheri quadrilateral is fixed by its base and legs** (in space): a motion
takes a to a′, the ray ab onto a′b′ (`point_move`, `ray_rotation`) and, turning about a′b′, the
ray ad onto a′d′ (`axis_rotation`); then b, d go to b′, d′, and c to c′ (`perp_side_unique`).
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem sacc_summit_cong {A B C D A' B' C' D' : P} (s : G.Saccheri A B C D)
    (s' : G.Saccheri A' B' C' D') (eb : G.Cong A B A' B') (el : G.Cong A D A' D') :
    G.Cong D C D' C' := by
  obtain ⟨pD, pC, eL, os⟩ := s
  obtain ⟨pD', pC', eL', os'⟩ := s'
  obtain ⟨_, t1, t2⟩ := id os
  obtain ⟨_, t1', t2'⟩ := id os'
  have hAB : A ≠ B := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 t1.1
  have hAB' : A' ≠ B' := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 t1'.1
  have hDA' : D' ≠ A' := fun k => t2'.1 (by rw [k]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have hDA : D ≠ A := fun k => t2.1 (by rw [k]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  -- a to a′, the ray ab onto a′b′
  obtain ⟨φ1, i1, e1⟩ := point_move ax A A'
  have hB1 : φ1 B ≠ A' := by rw [← e1]; exact iso_ne ax i1 (Ne.symm hAB)
  obtain ⟨φ2, i2, e2, o2⟩ := ray_rotation ax hup hn hB1 (Ne.symm hAB')
  have iψ : G.IsIso (fun X => φ2 (φ1 X)) := isIso_comp ax i1 i2
  have eψ : φ2 (φ1 A) = A' := by rw [e1, e2]
  have eB : φ2 (φ1 B) = B' := by
    have c := iψ.1 A B
    have c' : G.Cong A B A' (φ2 (φ1 B)) := by rw [← eψ]; exact c
    exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o2 (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 c') eb)
  -- turning about a′b′, the ray of d onto a′d′
  have pψ : G.Per B' A' (φ2 (φ1 D)) := by
    have q := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 pD ⟨iψ.1 D A, iψ.1 D B, iψ.1 A B⟩
    have q' : G.Per (φ2 (φ1 D)) (φ2 (φ1 A)) (φ2 (φ1 B)) := q
    rw [eψ, eB] at q'
    exact per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q'
  have hD1 : φ2 (φ1 D) ≠ A' := by rw [← eψ]; exact iso_ne ax iψ hDA
  obtain ⟨φ3, i3, e3A, e3B, o3⟩ := axis_rotation ax hup hn hAB' pψ (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pD') hD1 hDA'
  have iχ : G.IsIso (fun X => φ3 (φ2 (φ1 X))) := isIso_comp ax iψ i3
  have eA : φ3 (φ2 (φ1 A)) = A' := by rw [eψ, e3A]
  have eB' : φ3 (φ2 (φ1 B)) = B' := by rw [eB, e3B]
  have eD : φ3 (φ2 (φ1 D)) = D' := by
    have c := iχ.1 A D
    have c' : G.Cong A D A' (φ3 (φ2 (φ1 D))) := by rw [← eA]; exact c
    exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o3 (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 c') el)
  -- and c onto c′
  have eC : φ3 (φ2 (φ1 C)) = C' := by
    have pχ : G.Per A' B' (φ3 (φ2 (φ1 C))) := by
      have q := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 pC ⟨iχ.1 A B, iχ.1 A C, iχ.1 B C⟩
      have q' : G.Per (φ3 (φ2 (φ1 A))) (φ3 (φ2 (φ1 B))) (φ3 (φ2 (φ1 C))) := q
      rw [eA, eB'] at q'
      exact q'
    have cχ : G.Cong B' (φ3 (φ2 (φ1 C))) B' C' := by
      have c := iχ.1 B C
      have c' : G.Cong B C B' (φ3 (φ2 (φ1 C))) := by rw [← eB']; exact c
      exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 c')
        (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 eL) (cong_trans ax.h1 ax.h2 el eL'))
    have oχ : G.OS A' B' (φ3 (φ2 (φ1 C))) C' := by
      have o := iχ.2.2 A B C D os
      have o' : G.OS (φ3 (φ2 (φ1 A))) (φ3 (φ2 (φ1 B))) (φ3 (φ2 (φ1 C))) (φ3 (φ2 (φ1 D))) := o
      rw [eA, eB', eD] at o'
      exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o' (os_symm os')
    exact perp_side_unique ax hup hn hAB' pχ pC' cχ oχ
  have c := iχ.1 D C
  have c' : G.Cong D C (φ3 (φ2 (φ1 D))) (φ3 (φ2 (φ1 C))) := c
  rw [eD, eC] at c'
  exact c'

/-- **Saccheri quadrilaterals exist** on any base ab, with legs of any length, on the side of
any point z off ab: the perpendiculars at a and b toward z (`l10_15`), cut at the leg length.
Footprint: A1–A8. -/
theorem sacc_exists {A B Z U V : P} (nZ : ¬ G.Col A B Z) (hUV : U ≠ V) :
    ∃ C D, G.Saccheri A B C D ∧ G.Cong A D U V ∧ G.OS A B Z D := by
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ
  have hQA : Q ≠ A := fun e => by
    obtain ⟨_, -, t⟩ := oQ
    exact t.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have nZ' : ¬ G.Col B A Z := fun k => nZ (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  obtain ⟨Q', pQ', oQ'⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ'
  have hQ'B : Q' ≠ B := fun e => by
    obtain ⟨_, -, t⟩ := oQ'
    exact t.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  obtain ⟨D, oD, eD⟩ := ray_pt ax hQA hUV
  obtain ⟨C, oC, eC⟩ := ray_pt ax hQ'B hUV
  have pD : G.Per D A B := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ) hQA
    (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oD))))
  have pC : G.Per A B C := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ') hQ'B
    (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oC)))))
  have osD : G.OS A B Z D := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
    (out_symm oD)
  have osC : G.OS A B Z C := os_swapline ax (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ'
    (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (out_symm oC))
  exact ⟨C, D, ⟨pD, pC, cong_trans ax.h1 ax.h2 eD (cong_symm ax.h1 ax.h2 eC),
    os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm osC) osD⟩, eD, osD⟩

include hup hn in
/-- **The summit is never shorter than the base**, in space (`sacc_summit_ge` in the plane of
the quadrilateral, `plane_absolute`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem sacc_summit_ge3 {A B C D : P} (s : G.Saccheri A B C D) : G.Le A B D C := by
  obtain ⟨pD, pC, eL, os⟩ := s
  obtain ⟨_, t1, t2⟩ := id os
  have hAB : A ≠ B := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 t1.1
  obtain ⟨P0, Q0, hPQ, hA, hB, hD⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B D
  have hC := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAB hA hB hD os
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ hA hB hD t2.1
  have sT : (G.planeG P0 Q0).Saccheri ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩ :=
    ⟨per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨D, hD⟩) (b := ⟨A, hA⟩) (c := ⟨B, hB⟩) pD,
      per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) (c := ⟨C, hC⟩) pC, eL,
      os_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (u := ⟨A, hA⟩) (v := ⟨B, hB⟩) (x := ⟨C, hC⟩) (y := ⟨D, hD⟩) hAB os⟩
  exact le_of_T (sacc_summit_ge a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 sT)

open Classical in
/-- **The summit as a function of the base** (legs ≡ uv), in the unit of the frame F: the summit
of any Saccheri quadrilateral with base of length t and legs ≡ uv (`summitLen_spec`), 0 if there
is none. -/
noncomputable def summitLen (F : G.Frame) (U V : P) (t : ℝ) : ℝ :=
  if h : ∃ s : ℝ, ∃ A B C D, G.Saccheri A B C D ∧ G.Cong A D U V ∧ F.len ax A B = t ∧
      F.len ax D C = s then Classical.choose h else 0

include hup hn in
/-- The summit of every Saccheri quadrilateral is `summitLen` of its base (`sacc_summit_cong`).
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem summitLen_spec (F : G.Frame) {U V A B C D : P} (sq : G.Saccheri A B C D)
    (e : G.Cong A D U V) : F.len ax D C = summitLen ax F U V (F.len ax A B) := by
  have h : ∃ s : ℝ, ∃ A' B' C' D', G.Saccheri A' B' C' D' ∧ G.Cong A' D' U V ∧
      F.len ax A' B' = F.len ax A B ∧ F.len ax D' C' = s := ⟨_, A, B, C, D, sq, e, rfl, rfl⟩
  unfold summitLen
  split
  · rename_i h'
    obtain ⟨A', B', C', D', sq', e', hb, hs⟩ := Classical.choose_spec h'
    rw [← hs]
    exact F.len_cong ax (sacc_summit_cong ax hup hn sq sq' ((F.cong_iff_len_eq ax).mpr hb.symm)
      (cong_trans ax.h1 ax.h2 e (cong_symm ax.h1 ax.h2 e')))
  · exact absurd h ‹_›


/-! ### Rectification, stage 2: the equidistant curve and its path

A canonical equidistant curve for a frame F: feet x(t) on the ray oe at length t, and over each
the point y(t) on the perpendicular toward a fixed point z off oe, at the height uv.  Any two
feet and their points make a Saccheri quadrilateral, so the chord y(s)y(t) is the summit
`summitLen (t − s)`.  The path over a base of length T is measured by the inscribed dyadic chains:
2ⁿ chords over the 2ⁿ equal parts, a nondecreasing sequence (subadditivity of the summit); the
path is its supremum, in [0, ∞] until it is shown finite. -/

open Classical in
/-- The point of the ray oe at length t from o (o itself for t < 0). -/
noncomputable def eqFoot (F : G.Frame) (t : ℝ) : P :=
  if h : 0 ≤ t then Classical.choose (F.len_surj ax h) else F.O

theorem eqFoot_spec (F : G.Frame) {t : ℝ} (ht : 0 ≤ t) :
    G.Bet F.Q F.O (eqFoot ax F t) ∧ F.len ax F.O (eqFoot ax F t) = t := by
  unfold eqFoot
  split
  · rename_i h
    exact Classical.choose_spec (F.len_surj ax h)
  · exact absurd ht ‹_›

theorem eqFoot_col (F : G.Frame) (t : ℝ) : G.Col F.O F.E (eqFoot ax F t) := by
  unfold eqFoot
  split
  · rename_i h
    have b := (Classical.choose_spec (F.len_surj ax h)).1
    exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 F.hQO (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) (Or.inl F.bQ) (Or.inl b)
  · exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))

/-- Lengths along the ray: the feet at s ≤ t are t − s apart. -/
theorem eqFoot_len (F : G.Frame) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    F.len ax (eqFoot ax F s) (eqFoot ax F t) = t - s := by
  obtain ⟨bs, ls⟩ := eqFoot_spec ax F hs
  obtain ⟨bt, lt⟩ := eqFoot_spec ax F (_root_.le_trans hs hst)
  rcases eq_or_lt_of_le hst with e | l
  · rw [e, F.len_self ax]
    ring
  · have b := F.ray_bet_of_len_lt ax bs bt (by rw [ls, lt]; exact l)
    have a := F.len_add ax b
    rw [ls, lt] at a
    linarith

/-- A point off the line oe. -/
noncomputable def eqZ (F : G.Frame) : P := Classical.choose (not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 F.hOE)

theorem eqZ_spec (F : G.Frame) : ¬ G.Col F.O F.E (eqZ ax F) :=
  Classical.choose_spec (not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 F.hOE)

/-- Over every point x of the line oe, a point y with xy ⊥ oe, xy ≡ uv, on z's side. -/
theorem eqHeight_exists (F : G.Frame) {U V X : P} (hUV : U ≠ V) (cX : G.Col F.O F.E X) :
    ∃ Y, (∀ W, G.Col F.O F.E W → G.Per W X Y) ∧ G.Cong X Y U V ∧ G.OS F.O F.E (eqZ ax F) Y := by
  have nZ := eqZ_spec ax F
  obtain ⟨W, hXW, cW⟩ : ∃ W, X ≠ W ∧ G.Col F.O F.E W := by
    by_cases e : X = F.O
    · exact ⟨F.E, by rw [e]; exact F.hOE, Or.inl (bet_trivial ax.h3 ax.h4 _ _)⟩
    · exact ⟨F.O, e, Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))⟩
  have cO : G.Col F.O F.E F.O := Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  have cE : G.Col F.O F.E F.E := Or.inl (bet_trivial ax.h3 ax.h4 _ _)
  have line : ∀ {U' : P}, G.Col F.O F.E U' → G.Col X W U' := fun k => col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 F.hOE cX cW k
  have nXW : ¬ G.Col X W (eqZ ax F) := fun k =>
    nZ (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXW (line cO) (line cE) k)
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nXW
  have hQX : Q ≠ X := fun e => by
    obtain ⟨_, -, t⟩ := oQ
    exact t.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  obtain ⟨Y, oY, eY⟩ := ray_pt ax hQX hUV
  have pY : G.Per W X Y := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ) hQX
    (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY)))))
  refine ⟨Y, fun U' k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pY (Ne.symm hXW) (line k), eY, ?_⟩
  exact os_sameline ax hXW F.hOE (line cO) (line cE)
    (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (out_symm oY))

/-- The point of the equidistant curve (height uv) over the foot at t. -/
noncomputable def eqPt (F : G.Frame) {U V : P} (hUV : U ≠ V) (t : ℝ) : P :=
  Classical.choose (eqHeight_exists ax F hUV (eqFoot_col ax F t))

theorem eqPt_spec (F : G.Frame) {U V : P} (hUV : U ≠ V) (t : ℝ) :
    (∀ W, G.Col F.O F.E W → G.Per W (eqFoot ax F t) (eqPt ax F hUV t)) ∧
      G.Cong (eqFoot ax F t) (eqPt ax F hUV t) U V ∧ G.OS F.O F.E (eqZ ax F) (eqPt ax F hUV t) :=
  Classical.choose_spec (eqHeight_exists ax F hUV (eqFoot_col ax F t))

/-- Two feet and their points make a Saccheri quadrilateral. -/
theorem eq_sacc (F : G.Frame) {U V : P} (hUV : U ≠ V) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s ≠ t) :
    G.Saccheri (eqFoot ax F s) (eqFoot ax F t) (eqPt ax F hUV t) (eqPt ax F hUV s) := by
  obtain ⟨ps, cs, os⟩ := eqPt_spec ax F hUV s
  obtain ⟨pt, ct, ot⟩ := eqPt_spec ax F hUV t
  have hne : eqFoot ax F s ≠ eqFoot ax F t := fun e => by
    have l1 := (eqFoot_spec ax F hs).2
    have l2 := (eqFoot_spec ax F ht).2
    rw [e] at l1
    exact hst (l1.symm.trans l2)
  refine ⟨per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (ps _ (eqFoot_col ax F t)), pt _ (eqFoot_col ax F s),
    cong_trans ax.h1 ax.h2 cs (cong_symm ax.h1 ax.h2 ct), ?_⟩
  exact os_sameline ax F.hOE hne (eqFoot_col ax F s) (eqFoot_col ax F t)
    (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm ot) os)

/-- No Saccheri quadrilateral has a null base, so the summit of a null base is 0. -/
theorem summitLen_zero (F : G.Frame) (U V : P) : summitLen ax F U V 0 = 0 := by
  unfold summitLen
  split
  · rename_i h
    exfalso
    obtain ⟨A, B, C, D, sq, -, hb, -⟩ := Classical.choose_spec h
    obtain ⟨_, t1, -⟩ := sq.2.2.2
    exact ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 t1.1 ((F.len_eq_zero_iff ax).mp hb)
  · rfl

include hup hn in
/-- **The summit is subadditive** in the base: the chords y(0)y(a+b) ≤ y(0)y(a) + y(a)y(a+b)
(`len_tri`).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem summitLen_add (F : G.Frame) {U V : P} (hUV : U ≠ V) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    summitLen ax F U V (a + b) ≤ summitLen ax F U V a + summitLen ax F U V b := by
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have s02 := eq_sacc ax F hUV h0 (by linarith [hb]) (ne_of_lt (by linarith [hb] : (0 : ℝ) < a + b))
  have s01 := eq_sacc ax F hUV h0 ha.le ha.ne
  have s12 := eq_sacc ax F hUV ha.le (by linarith [hb]) (ne_of_lt (by linarith [hb] : a < a + b))
  have c0 := (eqPt_spec ax F hUV 0).2.1
  have ca := (eqPt_spec ax F hUV a).2.1
  have e02 := summitLen_spec ax hup hn F s02 c0
  have e01 := summitLen_spec ax hup hn F s01 c0
  have e12 := summitLen_spec ax hup hn F s12 ca
  rw [eqFoot_len ax F h0 (show (0 : ℝ) ≤ a + b by linarith [hb])] at e02
  rw [eqFoot_len ax F h0 ha.le] at e01
  rw [eqFoot_len ax F ha.le (show a ≤ a + b by linarith [hb])] at e12
  have tri := len_tri ax hup hn F (eqPt ax F hUV 0) (eqPt ax F hUV a) (eqPt ax F hUV (a + b))
  rw [e02, e01, e12] at tri
  have r1 : a + b - 0 = a + b := by ring
  have r2 : a - 0 = a := by ring
  have r3 : a + b - a = b := by ring
  rw [r1, r2, r3] at tri
  exact tri

include hup hn in
/-- **The summit is at least the base** (`sacc_summit_ge3`). -/
theorem summitLen_ge (F : G.Frame) {U V : P} (hUV : U ≠ V) {t : ℝ} (ht : 0 < t) :
    t ≤ summitLen ax F U V t := by
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have sq := eq_sacc ax F hUV h0 ht.le ht.ne
  have e := summitLen_spec ax hup hn F sq (eqPt_spec ax F hUV 0).2.1
  have l := F.len_le_of_le ax (sacc_summit_ge3 ax hup hn sq)
  rw [e, eqFoot_len ax F h0 ht.le] at l
  have r : t - 0 = t := by ring
  rw [r] at l
  exact l

/-- **The inscribed dyadic chain** over a base of length T: 2ⁿ summits over T/2ⁿ. -/
noncomputable def pathSum (F : G.Frame) (U V : P) (T : ℝ) (n : ℕ) : ℝ :=
  2 ^ n * summitLen ax F U V (T / 2 ^ n)

include hup hn in
/-- Halving the steps never shortens the chain (subadditivity). -/
theorem pathSum_mono (F : G.Frame) {U V : P} (hUV : U ≠ V) {T : ℝ} (hT : 0 < T) :
    Monotone (pathSum ax F U V T) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  unfold pathSum
  have ht : 0 < T / 2 ^ (n + 1) := div_pos hT (by positivity)
  have e : T / 2 ^ n = T / 2 ^ (n + 1) + T / 2 ^ (n + 1) := by rw [pow_succ]; ring
  rw [e]
  have h := summitLen_add ax hup hn F hUV ht ht
  have p : (0 : ℝ) ≤ 2 ^ n := by positivity
  calc (2 : ℝ) ^ n * summitLen ax F U V (T / 2 ^ (n + 1) + T / 2 ^ (n + 1))
      ≤ 2 ^ n * (summitLen ax F U V (T / 2 ^ (n + 1)) + summitLen ax F U V (T / 2 ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left h p
    _ = 2 ^ (n + 1) * summitLen ax F U V (T / 2 ^ (n + 1)) := by rw [pow_succ]; ring

include hup hn in
/-- Every inscribed chain is at least the base. -/
theorem pathSum_ge (F : G.Frame) {U V : P} (hUV : U ≠ V) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    T ≤ pathSum ax F U V T n := by
  unfold pathSum
  have ht : 0 < T / 2 ^ n := div_pos hT (by positivity)
  have h := summitLen_ge ax hup hn F hUV ht
  have p : (0 : ℝ) < 2 ^ n := by positivity
  calc T = 2 ^ n * (T / 2 ^ n) := by field_simp
    _ ≤ 2 ^ n * summitLen ax F U V (T / 2 ^ n) := mul_le_mul_of_nonneg_left h p.le

/-- **The path of the equidistant curve** over a base of length T (Bolyai's "via puncti c"),
the supremum of the inscribed dyadic chains — in [0, ∞] until it is shown finite. -/
noncomputable def equiPath (F : G.Frame) (U V : P) (T : ℝ) : ENNReal :=
  ⨆ n, ENNReal.ofReal (pathSum ax F U V T n)

include hup hn in
/-- The path is at least its base. -/
theorem equiPath_ge (F : G.Frame) {U V : P} (hUV : U ≠ V) {T : ℝ} (hT : 0 < T) :
    ENNReal.ofReal T ≤ equiPath ax F U V T := by
  unfold equiPath
  exact le_iSup_of_le 0 (ENNReal.ofReal_le_ofReal (pathSum_ge ax hup hn F hUV hT 0))


/-! ### Rectification, stage 3: circles as limits of regular polygons

A circle of radius uv is measured by inscribed regular polygons with 4·2ⁿ sides.  Their central
angles come from one fixed sequence: a right angle e o w₀ and its successive halvings e o wₙ
(`angW`, by the midpoint of e wₙ).  A side is the base of an isosceles triangle with legs ≡ uv
and that apex angle (`isoBase`: by SAS it depends only on the legs and the angle).  Halving
never shortens the perimeter (the triangle inequality), and ○ is the supremum of the perimeters,
in [0, ∞] until it is shown finite. -/

open Classical in
/-- The point of the bisector of the angle x o y (through the midpoint of xy) at distance ox. -/
noncomputable def halfPt (O X Y : P) : P :=
  if h : ∃ W, (∃ M, G.Midpoint M X Y ∧ G.Out O W M) ∧ G.Cong O W O X then Classical.choose h
  else O

theorem halfPt_spec {O X Y M : P} (m : G.Midpoint M X Y) (hM : M ≠ O) (hOX : O ≠ X) :
    G.Out O (halfPt (G := G) O X Y) M ∧ G.Cong O (halfPt (G := G) O X Y) O X := by
  have h : ∃ W, (∃ M', G.Midpoint M' X Y ∧ G.Out O W M') ∧ G.Cong O W O X := by
    obtain ⟨W, o, c⟩ := ray_pt ax hM hOX
    exact ⟨W, ⟨M, m, o⟩, c⟩
  unfold halfPt
  split
  · rename_i h'
    obtain ⟨⟨M', m', o⟩, c⟩ := Classical.choose_spec h'
    rw [l7_17 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 m' m] at o
    exact ⟨o, c⟩
  · exact absurd h ‹_›

theorem eqFoot_zero (F : G.Frame) : eqFoot ax F 0 = F.O :=
  ((F.len_eq_zero_iff ax).mp (eqFoot_spec ax F le_rfl).2).symm

/-- **The halvings of a right angle**: w₀ ⊥ oe at o, and wₙ₊₁ on the bisector of e o wₙ, all at
distance oe from o. -/
noncomputable def angW (F : G.Frame) : ℕ → P
  | 0 => eqPt ax F F.hOE 0
  | n + 1 => halfPt (G := G) F.O F.E (angW F n)

/-- The step of the halving: the midpoint of e wₙ is off o, and wₙ₊₁ is on z's side. -/
theorem angW_mid_aux (F : G.Frame) (n : ℕ)
    (ih : G.Cong F.O (angW ax F n) F.O F.E ∧ G.OS F.O F.E (eqZ ax F) (angW ax F n)) :
    ∃ M, G.Midpoint M F.E (angW ax F n) ∧ M ≠ F.O ∧ G.OS F.O F.E (eqZ ax F) (angW ax F (n + 1)) := by
  obtain ⟨-, os⟩ := ih
  obtain ⟨_, -, t2⟩ := id os
  have hWE : angW ax F n ≠ F.E := fun e => t2.1 (by rw [e]; exact Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  obtain ⟨M, m⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 F.E (angW ax F n)
  have hME : M ≠ F.E := fun e => by
    rw [e] at m
    exact hWE (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 m.2)).symm
  have hMO : M ≠ F.O := fun e => by
    rw [e] at m
    exact t2.1 (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 m.1)))
  have oM : G.OS F.O F.E (eqZ ax F) M :=
    os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os (Or.inl (bet_trivial ax.h3 ax.h4 _ _)) ⟨hWE, hME, Or.inr m.1⟩
  obtain ⟨o, -⟩ := halfPt_spec ax m hMO F.hOE
  refine ⟨M, m, hMO, ?_⟩
  show G.OS F.O F.E (eqZ ax F) (halfPt (G := G) F.O F.E (angW ax F n))
  exact os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oM (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) (out_symm o)

/-- Every wₙ is at distance oe from o, on the side of z. -/
theorem angW_inv (F : G.Frame) (n : ℕ) :
    G.Cong F.O (angW ax F n) F.O F.E ∧ G.OS F.O F.E (eqZ ax F) (angW ax F n) := by
  induction n with
  | zero =>
    obtain ⟨-, c, os⟩ := eqPt_spec ax F F.hOE 0
    rw [eqFoot_zero] at c
    exact ⟨c, os⟩
  | succ n ih =>
    obtain ⟨M, m, hMO, o⟩ := angW_mid_aux ax F n ih
    exact ⟨(halfPt_spec ax m hMO F.hOE).2, o⟩

/-- The midpoint of e wₙ is off o, on z's side, and wₙ₊₁ is on the ray toward it. -/
theorem angW_mid (F : G.Frame) (n : ℕ) :
    ∃ M, G.Midpoint M F.E (angW ax F n) ∧ M ≠ F.O ∧ G.Out F.O (angW ax F (n + 1)) M := by
  obtain ⟨M, m, hMO, -⟩ := angW_mid_aux ax F n (angW_inv ax F n)
  exact ⟨M, m, hMO, (halfPt_spec ax m hMO F.hOE).1⟩

theorem angW_ne (F : G.Frame) (n : ℕ) : angW ax F n ≠ F.O := fun e => by
  have c := (angW_inv ax F n).1
  rw [e] at c
  exact F.hOE (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c))

/-- The two halves: e wₙ₊₁ ≡ wₙ wₙ₊₁ (wₙ₊₁ is on the perpendicular bisector of e wₙ). -/
theorem angW_half (F : G.Frame) (n : ℕ) :
    G.Cong F.E (angW ax F (n + 1)) (angW ax F n) (angW ax F (n + 1)) := by
  obtain ⟨M, m, hMO, o⟩ := angW_mid ax F n
  have pM : G.Per F.O M F.E := ⟨angW ax F n, m, cong_symm ax.h1 ax.h2 (angW_inv ax F n).1⟩
  obtain ⟨E', m', c⟩ := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pM (Ne.symm hMO) (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o)))
  rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m' m] at c
  exact cong_comm ax.h1 ax.h2 c

/-- The halves are equal angles: e o wₙ₊₁ ≡ wₙ₊₁ o wₙ. -/
theorem angW_conga (F : G.Frame) (n : ℕ) :
    G.CongA (angW ax F (n + 1)) F.O (angW ax F n) F.E F.O (angW ax F (n + 1)) := by
  have hE : F.E ≠ F.O := Ne.symm F.hOE
  have h1 := angW_ne ax F (n + 1)
  have h0 := angW_ne ax F n
  have s : G.CongA F.E F.O (angW ax F (n + 1)) (angW ax F n) F.O (angW ax F (n + 1)) :=
    l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_refl ax.h3 ax.h4 hE) (out_refl ax.h3 ax.h4 h1) (out_refl ax.h3 ax.h4 h0)
      (out_refl ax.h3 ax.h4 h1)
      (cong_symm ax.h1 ax.h2 (angW_inv ax F n).1)
      (cong_refl ax.h1 ax.h2 _ _) (angW_half ax F n)
  exact conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 (conga_comm ax.h1 ax.h2 s))
    (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h1 hE)

open Classical in
/-- **The base of an isosceles triangle** with legs ≡ uv and apex angle ≡ x y z, in the unit of
F (`isoBase_spec`), 0 if there is none. -/
noncomputable def isoBase (F : G.Frame) (U V X Y Z : P) : ℝ :=
  if h : ∃ s : ℝ, ∃ A B C, G.CongA B A C X Y Z ∧ G.Cong A B U V ∧ G.Cong A C U V ∧
      F.len ax B C = s then Classical.choose h else 0

/-- By SAS (the definition of `CongA`), the base is fixed by the legs and the apex angle. -/
theorem isoBase_spec (F : G.Frame) {U V X Y Z A B C : P} (g : G.CongA B A C X Y Z)
    (eB : G.Cong A B U V) (eC : G.Cong A C U V) : F.len ax B C = isoBase ax F U V X Y Z := by
  have h : ∃ s : ℝ, ∃ A' B' C', G.CongA B' A' C' X Y Z ∧ G.Cong A' B' U V ∧ G.Cong A' C' U V ∧
      F.len ax B' C' = s := ⟨_, A, B, C, g, eB, eC, rfl⟩
  unfold isoBase
  split
  · rename_i h'
    obtain ⟨A', B', C', g', eB', eC', hs⟩ := Classical.choose_spec h'
    rw [← hs]
    obtain ⟨hB, hC, hB', hC', k⟩ := conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g (conga_symm ax.h1 ax.h2 g')
    exact F.len_cong ax (k B C B' C' (out_refl ax.h3 ax.h4 hB) (out_refl ax.h3 ax.h4 hC)
      (out_refl ax.h3 ax.h4 hB') (out_refl ax.h3 ax.h4 hC')
      (cong_trans ax.h1 ax.h2 eB (cong_symm ax.h1 ax.h2 eB'))
      (cong_trans ax.h1 ax.h2 eC (cong_symm ax.h1 ax.h2 eC')))
  · exact absurd h ‹_›

/-- The side of the regular 4·2ⁿ-gon inscribed in the circle of radius uv. -/
noncomputable def circChord (F : G.Frame) (U V : P) (n : ℕ) : ℝ :=
  isoBase ax F U V F.E F.O (angW ax F n)

/-- The perimeter of the regular 4·2ⁿ-gon inscribed in the circle of radius uv. -/
noncomputable def circPer (F : G.Frame) (U V : P) (n : ℕ) : ℝ :=
  4 * 2 ^ n * circChord ax F U V n

include hup hn in
/-- **Halving the angle never shortens the polygon**: a side is at most two sides of the next
polygon (`len_tri`, `angW_conga`).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem circChord_le (F : G.Frame) {U V : P} (hUV : U ≠ V) (n : ℕ) :
    circChord ax F U V n ≤ 2 * circChord ax F U V (n + 1) := by
  have hE : F.E ≠ F.O := Ne.symm F.hOE
  have h1 := angW_ne ax F (n + 1)
  have h0 := angW_ne ax F n
  obtain ⟨P0, o0, c0⟩ := ray_pt ax hE hUV
  obtain ⟨Pn, on, cn⟩ := ray_pt ax h0 hUV
  obtain ⟨P1, o1, c1⟩ := ray_pt ax h1 hUV
  have g0n : G.CongA P0 F.O Pn F.E F.O (angW ax F n) :=
    conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hE h0) o0 on (out_refl ax.h3 ax.h4 hE) (out_refl ax.h3 ax.h4 h0)
  have g01 : G.CongA P0 F.O P1 F.E F.O (angW ax F (n + 1)) :=
    conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hE h1) o0 o1 (out_refl ax.h3 ax.h4 hE) (out_refl ax.h3 ax.h4 h1)
  have g1n : G.CongA P1 F.O Pn F.E F.O (angW ax F (n + 1)) :=
    conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (angW_conga ax F n) o1 on (out_refl ax.h3 ax.h4 hE) (out_refl ax.h3 ax.h4 h1)
  have e0n := isoBase_spec ax F g0n c0 cn
  have e01 := isoBase_spec ax F g01 c0 c1
  have e1n := isoBase_spec ax F g1n c1 cn
  have tri := len_tri ax hup hn F P0 P1 Pn
  rw [e0n, e01, e1n] at tri
  unfold circChord
  linarith [tri]

include hup hn in
/-- The inscribed perimeters increase. -/
theorem circPer_mono (F : G.Frame) {U V : P} (hUV : U ≠ V) : Monotone (circPer ax F U V) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  unfold circPer
  have h := circChord_le ax hup hn F hUV n
  have p : (0 : ℝ) ≤ 4 * 2 ^ n := by positivity
  calc 4 * (2 : ℝ) ^ n * circChord ax F U V n ≤ 4 * 2 ^ n * (2 * circChord ax F U V (n + 1)) :=
        mul_le_mul_of_nonneg_left h p
    _ = 4 * 2 ^ (n + 1) * circChord ax F U V (n + 1) := by rw [pow_succ]; ring

/-- **The circumference ○ of the circle of radius uv**: the supremum of the inscribed regular
polygons — in [0, ∞] until it is shown finite. -/
noncomputable def circ (F : G.Frame) (U V : P) : ENNReal :=
  ⨆ n, ENNReal.ofReal (circPer ax F U V n)


/-! ### Rectification, stage 3b: Bolyai's revolution (§27, "revoluto bacd circa ac")

Turning the figure about the axis am, a point b with ab ⊥ am describes the circle about a in the
plane π normal to am at a, and a point d with bd ⊥ ab (in the plane of am and b, on m's side)
describes the circle about the foot e of d on am.  For two positions b₁, b₂ (b₂ the turn of b₁)
the four points b₁ b₂ d₂ d₁ form a Saccheri quadrilateral (both bᵢdᵢ are normal to π), and
the angle d₁ e d₂ is the angle b₁ a b₂ (`dihedral_move`). -/

include hup hn in
/-- One side of a line in a plane π, off π, is one side of π. -/
theorem os_osp {P0 Q0 U V X Y : P} (hUV : U ≠ V) (hU : G.Cong U P0 U Q0)
    (hV : G.Cong V P0 V Q0) (nX : ¬ G.Cong X P0 X Q0) (os : G.OS U V X Y) : G.OSP P0 Q0 X Y := by
  obtain ⟨T, t1, t2⟩ := os
  obtain ⟨R, S, hRS, hUs, hVs, hXs⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn U V X
  have hTs : G.Cong T R T S := by
    obtain ⟨nX', -, T', cT', bT'⟩ := id t1
    have hT's : G.Cong T' R T' S := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT' hUV hUs hVs
    have hXT' : X ≠ T' := fun e => nX' (by rw [e]; exact cT')
    exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bT') hXT' hXs hT's
  have hYs : G.Cong Y R Y S := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hUV hUs hVs hXs ⟨T, t2, t1⟩
  have off : ∀ {W : P}, G.Cong W R W S → ¬ G.Col U V W → ¬ G.Cong W P0 W Q0 := fun hW n k =>
    n (plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS hU hV k hUs hVs hW hXs nX)
  have tsp : ∀ {W : P}, G.Cong W R W S → G.TS U V W T → G.TSP P0 Q0 W T := fun hW t => by
    obtain ⟨nW, nT, T', cT', bT'⟩ := t
    exact ⟨off hW nW, off hTs nT, T', plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT' hUV hU hV, bT'⟩
  exact ⟨T, tsp hXs t1, tsp hYs t2⟩

include hup hn in
/-- **A perpendicular to ab in the plane of am, b is normal to π** (the plane normal to am at
a; a line in one of two perpendicular planes, perpendicular to their common line, is
perpendicular to the other: `plane_perp_foot`).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem perp_lift {A M M2 B V0 D : P} (hAM : A ≠ M) (mM : G.Midpoint A M M2)
    (pB : G.Per M A B) (hBA : B ≠ A) (pV : G.Per M A V0) (nV : ¬ G.Col B A V0)
    (pD : G.Per A B D) (oD : G.OS A B M D) : ∀ W, G.Cong W M W M2 → G.Per D B W := by
  have inN : ∀ {U : P}, G.Per M A U → G.Cong U M U M2 := fun p => by
    obtain ⟨M3, mM3, c⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mM3 mM] at c
    exact c
  have hMM2 : M ≠ M2 := fun e => by
    have b := mM.1
    rw [← e] at b
    exact hAM (ax.h6 _ _ b).symm
  have pAA : G.Per M A A := ⟨A, ⟨bet_trivial ax.h3 ax.h4 A A, cong_refl ax.h1 ax.h2 A A⟩,
    cong_refl ax.h1 ax.h2 M A⟩
  have nM : ¬ G.Cong M M M M2 := fun c => hMM2 (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c))
  have hAB : A ≠ B := Ne.symm hBA
  obtain ⟨R, S, hRS, hAs, hBs, hMs⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B M
  have hDs := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAB hAs hBs hMs (os_symm oD)
  obtain ⟨_, -, tD⟩ := id oD
  have nD : ¬ G.Cong D M D M2 := fun k =>
    tD.1 (plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS (inN pAA) (inN pB) k hAs hBs hDs hMs nM)
  have pp : G.PlanePerp R S M M2 :=
    ⟨M, A, B, V0, hMs, hAs, inN pAA, inN pB, inN pV, Ne.symm hAM, nV, pB, pV⟩
  obtain ⟨A', cA', fA'⟩ := plane_perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hMM2 hRS pp (inN pAA) (inN pB) hAs hBs
    hAB hDs nD
  have q1 : G.Per D A' B := fA' B (inN pB)
  have q2 : G.Per D B A' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pD hAB (col_swap ax.h3 ax.h4 ax.h6 ax.h7 cA'))
  have e := per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q1 q2
  intro W hW
  rw [← e]
  exact fA' W hW

include hup hn in
/-- **The revolution step** (§27): turning b₁ to b₂ about am, the perpendicular b₁d₁ goes to
b₂d₂, b₁ b₂ d₂ d₁ is a Saccheri quadrilateral, ed₁ ≡ ed₂ for the foot e of d₁ on am, and the
angle d₁ e d₂ is b₁ a b₂.  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem revol_pair {A M B1 B2 D1 E : P} (hAM : A ≠ M) (pB1 : G.Per M A B1) (pB2 : G.Per M A B2)
    (hB1 : B1 ≠ A) (hB2 : B2 ≠ A) (eB : G.Cong A B1 A B2) (nB : ¬ G.Col B1 A B2)
    (pD1 : G.Per A B1 D1) (oD1 : G.OS A B1 M D1) (cE : G.Col A M E)
    (fE : ∀ U, G.Col A M U → G.Per U E D1) :
    ∃ D2, G.Saccheri B1 B2 D2 D1 ∧ G.Cong E D1 E D2 ∧ G.CongA B1 A B2 D1 E D2 ∧
      G.Per A B2 D2 ∧ G.OS A B2 M D2 ∧ (∀ U, G.Col A M U → G.Per U E D2) ∧ G.OS A M B1 D1 ∧
      G.OS A M B2 D2 := by
  obtain ⟨M2, mM2⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A M
  have inN : ∀ {U : P}, G.Per M A U → G.Cong U M U M2 := fun p => by
    obtain ⟨M3, mM3, c⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mM3 mM2] at c
    exact c
  have hMM2 : M ≠ M2 := fun e => by
    have b := mM2.1
    rw [← e] at b
    exact hAM (ax.h6 _ _ b).symm
  have pAA : G.Per M A A := ⟨A, ⟨bet_trivial ax.h3 ax.h4 A A, cong_refl ax.h1 ax.h2 A A⟩,
    cong_refl ax.h1 ax.h2 M A⟩
  have nM : ¬ G.Cong M M M M2 := fun c => hMM2 (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c))
  have cAA : G.Col A M A := Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  -- the turn about am taking b₁ to b₂
  obtain ⟨ρ, iρ, ρA, ρM, oρ, -⟩ := axis_rotation_bij ax hup hn hAM pB1 pB2 hB1 hB2
  have eρB : ρ B1 = B2 := by
    have c := iρ.1 A B1
    rw [ρA] at c
    exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oρ (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 c) eB)
  have fix : ∀ {U : P}, G.Col A M U → ρ U = U := fun {U} k => by
    have c1 := iρ.1 A U
    have c2 := iρ.1 M U
    rw [ρA] at c1
    rw [ρM] at c2
    exact (l4_18 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAM k c1 c2).symm
  have pD2 : G.Per A B2 (ρ D1) := by
    have q := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 pD1 ⟨iρ.1 A B1, iρ.1 A D1, iρ.1 B1 D1⟩
    rw [ρA, eρB] at q
    exact q
  have oD2 : G.OS A B2 M (ρ D1) := by
    have o := iρ.2.2 A B1 M D1 oD1
    rw [ρA, eρB, ρM] at o
    exact o
  have eL : G.Cong B1 D1 B2 (ρ D1) := by
    have c := iρ.1 B1 D1
    rw [eρB] at c
    exact c
  have eE : G.Cong E D1 E (ρ D1) := by
    have c := iρ.1 E D1
    rw [fix cE] at c
    exact c
  have fE2 : ∀ U, G.Col A M U → G.Per U E (ρ D1) := fun U k => by
    have q := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (fE U k) ⟨iρ.1 U E, iρ.1 U D1, iρ.1 E D1⟩
    rw [fix k, fix cE] at q
    exact q
  -- d₁ is off the axis and on b₁'s side of it
  obtain ⟨_, -, tD⟩ := id oD1
  have hD1B1 : D1 ≠ B1 := fun e => tD.1 (by rw [e]; exact Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  have offAxis : ¬ G.Col A M D1 := fun k =>
    hB1 (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB1 (Ne.symm hAM) k) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pD1)).symm
  have hD1E : D1 ≠ E := fun e => offAxis (by rw [e]; exact cE)
  have hD2E : ρ D1 ≠ E := fun e => by
    rw [e] at eE
    exact hD1E (ax.h3 _ _ _ eE).symm
  have nB1 : ¬ G.Col A M B1 := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB1 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim (fun e => hAM e.symm) hB1
  obtain ⟨R, S, hRS, hAs, hMs, hB1s⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M B1
  have hD1s := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Ne.symm hB1) hAs hB1s hMs (os_symm oD1)
  have sY : G.OS A M B1 D1 := by
    rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS hAs hMs hB1s hD1s nB1 offAxis with t | o
    · exfalso
      obtain ⟨-, -, T, cT, bT⟩ := t
      have q1 : G.Per T A B1 := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB1 (Ne.symm hAM) cT
      have q2 : G.Per T B1 A := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pD1) hD1B1
        (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bT)))
      exact hB1 (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q1 q2).symm
    · exact o
  have sZ : G.OS A M B2 (ρ D1) := by
    have o := iρ.2.2 A M B1 D1 sY
    rw [ρA, ρM, eρB] at o
    exact o
  have ang : G.CongA B1 A B2 D1 E (ρ D1) :=
    dihedral_move ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hAM cAA cE (fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB1 (Ne.symm hAM) k)
      (fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB2 (Ne.symm hAM) k) fE fE2 hB1 hB2 hD1E hD2E sY sZ
  -- the Saccheri quadrilateral b₁ b₂ d₂ d₁
  have nB' : ¬ G.Col B2 A B1 := fun k => nB (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot k))
  have n1 := perp_lift ax hup hn hAM mM2 pB1 hB1 pB2 nB pD1 oD1
  have n2 := perp_lift ax hup hn hAM mM2 pB2 hB2 pB1 nB' pD2 oD2
  have hB12 : B1 ≠ B2 := fun e => nB (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have nAB12 : ¬ G.Col A B1 B2 := fun k => nB (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  have nD1π : ¬ G.Cong D1 M D1 M2 := fun k =>
    tD.1 (plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS (inN pAA) (inN pB1) k hAs hB1s hD1s hMs nM)
  have hD2B2 : ρ D1 ≠ B2 := fun e => by
    rw [e] at eL
    exact hD1B1 (ax.h3 _ _ _ eL).symm
  have nB12D1 : ¬ G.Col B2 B1 D1 := fun k =>
    nD1π (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k (Ne.symm hB12) (inN pB2) (inN pB1))
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nB12D1
  obtain ⟨R2, S2, hRS2, hB1σ, hB2σ, hD1σ⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn B1 B2 D1
  have hQσ := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Ne.symm hB12) hB2σ hB1σ hD1σ (os_symm oQ)
  obtain ⟨_, -, tQ⟩ := id oQ
  have hQB2 : Q ≠ B2 := fun e => tQ.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have nQπ : ¬ G.Cong Q M Q M2 := fun k =>
    tQ.1 (plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS2 (inN pB2) (inN pB1) k hB2σ hB1σ hQσ hD1σ nD1π)
  have pp : G.PlanePerp R2 S2 M M2 :=
    ⟨D1, B1, A, B2, hD1σ, hB1σ, inN pB1, inN pAA, inN pB2, hD1B1, nAB12,
      per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pD1, n1 B2 (inN pB2)⟩
  obtain ⟨A'', cA'', fA''⟩ := plane_perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hMM2 hRS2 pp (inN pB1) (inN pB2) hB1σ hB2σ
    hB12 hQσ nQπ
  have eA'' : A'' = B2 := per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (fA'' B2 (inN pB2))
    (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ hB12 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 cA'')))
  have nQ : ∀ W, G.Cong W M W M2 → G.Per Q B2 W := fun W hW => by
    rw [← eA'']
    exact fA'' W hW
  have cQ := normal_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup (inN pAA) (inN pB2) (inN pB1) nAB12 nQ n2 hQB2 hD2B2
  have os : G.OS B1 B2 (ρ D1) D1 := by
    rcases bet_or_out ax.h3 ax.h4 ax.h6 ax.h7 hQB2 hD2B2 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 cQ) with b | o
    · exfalso
      have s1 := os_osp ax hup hn (Ne.symm hB12) (inN pB2) (inN pB1) nQπ (os_symm oQ)
      have s2 := os_osp ax hup hn (Ne.symm hB1) (inN pAA) (inN pB1) nD1π (os_symm oD1)
      have s3 := os_osp ax hup hn (Ne.symm hB2) (inN pAA) (inN pB2) nM oD2
      have s := osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hMM2 (inN pAA) (inN pB1) (inN pB2) nAB12
        (osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hMM2 (inN pAA) (inN pB1) (inN pB2) nAB12 s1 s2) s3
      obtain ⟨_, -, tz⟩ := id s3
      exact osp_not_tsp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hMM2 (inN pAA) (inN pB1) (inN pB2) nAB12 s
        ⟨nQπ, tz.1, B2, inN pB2, b⟩
    · exact os_symm (os_swapline ax (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ
        (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) o))
  exact ⟨ρ D1, ⟨n1 B2 (inN pB2), per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (n2 B1 (inN pB1)), eL, os⟩, eE, ang,
    pD2, oD2, fE2, sY, sZ⟩


include hup hn in
/-- **Laying an angle into the plane normal to am at a**, at the ray ab₁: for any proper angle
x y z there is b₂ in that plane with ab₂ ≡ ab₁ and b₁ a b₂ ≡ x y z (`point_move`,
`ray_rotation`, then a turn about ab₁ into the plane, `axis_rotation`).
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem angle_in_plane {A M M2 B1 X Y Z : P} (mM : G.Midpoint A M M2)
    (pB1 : G.Per M A B1) (hB1 : B1 ≠ A) (nXYZ : ¬ G.Col X Y Z) :
    ∃ B2, G.Per M A B2 ∧ G.Cong A B2 A B1 ∧ G.CongA B1 A B2 X Y Z ∧ ¬ G.Col B1 A B2 := by
  have inN : ∀ {U : P}, G.Per M A U → G.Cong U M U M2 := fun p => by
    obtain ⟨M3, mM3, c⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mM3 mM] at c
    exact c
  have pAA : G.Per M A A := ⟨A, ⟨bet_trivial ax.h3 ax.h4 A A, cong_refl ax.h1 ax.h2 A A⟩,
    cong_refl ax.h1 ax.h2 M A⟩
  have hXY : X ≠ Y := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nXYZ
  have hZY : Z ≠ Y := fun e => nXYZ (by rw [e]; exact Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  have hAB : A ≠ B1 := Ne.symm hB1
  have cAA : G.Col A B1 A := Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  -- y to a, the ray yx onto ab₁
  obtain ⟨φ1, i1, e1⟩ := point_move ax Y A
  have hX1 : φ1 X ≠ A := by rw [← e1]; exact iso_ne ax i1 hXY
  obtain ⟨φ2, i2, e2, o2⟩ := ray_rotation ax hup hn hX1 hB1
  have iψ : G.IsIso (fun U => φ2 (φ1 U)) := isIso_comp ax i1 i2
  have eψ : φ2 (φ1 Y) = A := by rw [e1, e2]
  have cX : G.Col A B1 (φ2 (φ1 X)) := col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o2)))
  have nW : ¬ G.Col A B1 (φ2 (φ1 Z)) := fun k => by
    have k' : G.Col (φ2 (φ1 Y)) (φ2 (φ1 X)) (φ2 (φ1 Z)) := by
      rw [eψ]
      exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAB cAA cX k
    exact nXYZ (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (iso_col_rev ax iψ k'))
  -- turning about ab₁ into the plane
  obtain ⟨V0, hV0, pB1V, pMV⟩ := hn A B1 M
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nW
  obtain ⟨_, -, tQ⟩ := id oQ
  have hQA : Q ≠ A := fun e => tQ.1 (by rw [e]; exact cAA)
  obtain ⟨ρ, iρ, ρA, ρB, oρ⟩ := axis_rotation ax hup hn hAB pQ pB1V hQA hV0
  have oW : G.OS A B1 (ρ (φ2 (φ1 Z))) V0 := by
    have o := iρ.2.2 A B1 (φ2 (φ1 Z)) Q oQ
    rw [ρA, ρB] at o
    exact os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o cAA oρ
  have hWπ := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAB (inN pAA) (inN pB1) (inN pMV) oW
  obtain ⟨_, tW, -⟩ := id oW
  have hWA : ρ (φ2 (φ1 Z)) ≠ A := fun e => tW.1 (by rw [e]; exact cAA)
  obtain ⟨B2, oB2, eB2⟩ := ray_pt ax hWA hAB
  have hB2π := in_of_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oB2 (inN pAA) hWπ
  have pB2 : G.Per M A B2 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ⟨M2, mM, hB2π⟩
  -- the angle
  have fixX : ρ (φ2 (φ1 X)) = φ2 (φ1 X) := by
    have c1 := iρ.1 A (φ2 (φ1 X))
    have c2 := iρ.1 B1 (φ2 (φ1 X))
    rw [ρA] at c1
    rw [ρB] at c2
    exact (l4_18 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAB cX c1 c2).symm
  have iχ : G.IsIso (fun U => ρ (φ2 (φ1 U))) := isIso_comp ax iψ iρ
  have g : G.CongA X Y Z (ρ (φ2 (φ1 X))) (ρ (φ2 (φ1 Y))) (ρ (φ2 (φ1 Z))) :=
    dm_conga ax iχ.1 hXY hZY
  rw [fixX, eψ, ρA] at g
  have g' := conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 g) (out_symm o2) oB2 (out_refl ax.h3 ax.h4 hXY)
    (out_refl ax.h3 ax.h4 hZY)
  have nB : ¬ G.Col B1 A B2 := fun k => by
    have o := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oW) cAA (out_symm oB2)
    obtain ⟨_, -, t⟩ := o
    exact t.1 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  exact ⟨B2, pB2, eB2, g', nB⟩

include hup hn in
/-- **Bolyai's revolution, measured** (§27): with b₁, d₁, e as in `revol_pair`, every side of
the regular 4·2ⁿ-gon on the circle about e of radius ed₁ is the Saccheri summit (legs ≡ b₁d₁)
over the corresponding side on the circle about a of radius ab₁.
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem circ_revol (F : G.Frame) {A M B1 D1 E : P} (hAM : A ≠ M) (pB1 : G.Per M A B1)
    (hB1 : B1 ≠ A) (pD1 : G.Per A B1 D1) (oD1 : G.OS A B1 M D1) (cE : G.Col A M E)
    (fE : ∀ U, G.Col A M U → G.Per U E D1) (n : ℕ) :
    circChord ax F E D1 n = summitLen ax F B1 D1 (circChord ax F A B1 n) := by
  obtain ⟨M2, mM2⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A M
  have nC : ¬ G.Col F.E F.O (angW ax F n) := fun k => by
    obtain ⟨_, -, t⟩ := (angW_inv ax F n).2
    exact t.1 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  obtain ⟨B2, pB2, eB2, gB, nB⟩ := angle_in_plane ax hup hn mM2 pB1 hB1 nC
  have hB2 : B2 ≠ A := gB.2.1
  obtain ⟨D2, sq, eD, gD, -⟩ := revol_pair ax hup hn hAM pB1 pB2 hB1 hB2 (cong_symm ax.h1 ax.h2 eB2)
    nB pD1 oD1 cE fE
  have e1 := isoBase_spec ax F gB (cong_refl ax.h1 ax.h2 A B1) eB2
  have e2 := isoBase_spec ax F (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 gD) gB)
    (cong_refl ax.h1 ax.h2 E D1) (cong_symm ax.h1 ax.h2 eD)
  have e3 := summitLen_spec ax hup hn F sq (cong_refl ax.h1 ax.h2 B1 D1)
  unfold circChord
  rw [← e2, e3, e1]


/-! ### Rectification, stage 4: the limit of the summit ratio, and the path

With the summit bound S(t) ≤ K·t near 0 as an explicit hypothesis (`SummitBound`, the analogue
of `ArcCont`), subadditivity gives the limit κ = lim S(t)/t (= sup S(t)/t), and the path of the
equidistant curve over a base T is κ·T. -/

omit ax in
/-- A subadditive function: f(m u) ≤ m f(u). -/
theorem subadd_mul {f : ℝ → ℝ} (hadd : ∀ a b, 0 < a → 0 < b → f (a + b) ≤ f a + f b)
    {u : ℝ} (hu : 0 < u) (m : ℕ) (hm : 1 ≤ m) : f (m * u) ≤ m * f u := by
  induction m with
  | zero => exact absurd hm (by norm_num)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp
    · have h1 := ih hk
      have hk' : (0 : ℝ) < k * u := mul_pos (Nat.cast_pos.mpr hk) hu
      have e : ((k + 1 : ℕ) : ℝ) * u = k * u + u := by push_cast; ring
      rw [e]
      have h2 := hadd _ _ hk' hu
      have e2 : ((k + 1 : ℕ) : ℝ) * f u = k * f u + f u := by push_cast; ring
      rw [e2]
      linarith [h1, h2]

omit ax in
/-- **The limit of a subadditive ratio** (real analysis): if f > 0 is subadditive, satisfies
f(t) ≤ f(a) + f(a − t) for t < a, and f(t) ≤ K t near 0, then κ = sup f(t)/t is finite and
f(s)/s → κ as s → 0. -/
theorem kappa_limit {f : ℝ → ℝ} (hpos : ∀ t, 0 < t → 0 < f t)
    (hadd : ∀ a b, 0 < a → 0 < b → f (a + b) ≤ f a + f b)
    (hsub : ∀ t a, 0 < t → t < a → f t ≤ f a + f (a - t))
    (hb : ∃ K δ, 0 < δ ∧ ∀ t, 0 < t → t ≤ δ → f t ≤ K * t) :
    BddAbove {r : ℝ | ∃ t, 0 < t ∧ r = f t / t} ∧
      ∀ ε, 0 < ε → ∃ η, 0 < η ∧ ∀ s, 0 < s → s < η →
        sSup {r : ℝ | ∃ t, 0 < t ∧ r = f t / t} - ε < f s / s := by
  obtain ⟨K, δ, hδ, hK⟩ := hb
  have hKpos : 0 < K := by
    by_contra h
    have h1 := mul_le_mul_of_nonneg_right (not_lt.mp h) hδ.le
    linarith [hK δ hδ le_rfl, hpos δ hδ]
  have glob : ∀ t, 0 < t → f t ≤ K * t := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg ht.le hδ.le) hn
    have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by rw [h] at hn0; simp at hn0)
    have h3 : t < n * δ := (div_lt_iff₀ hδ).mp hn
    have hu0 : 0 < t / n := div_pos ht hn0
    have hud : t / n ≤ δ := by
      rw [div_le_iff₀ hn0]
      linarith
    have e : (n : ℝ) * (t / n) = t := by field_simp
    have h1 := subadd_mul hadd hu0 n hn1
    rw [e] at h1
    have h2 := hK _ hu0 hud
    calc f t ≤ n * f (t / n) := h1
      _ ≤ n * (K * (t / n)) := mul_le_mul_of_nonneg_left h2 hn0.le
      _ = K * (n * (t / n)) := by ring
      _ = K * t := by rw [e]
  have bdd : BddAbove {r : ℝ | ∃ t, 0 < t ∧ r = f t / t} := by
    refine ⟨K, ?_⟩
    rintro r ⟨t, ht, rfl⟩
    rw [div_le_iff₀ ht]
    exact glob t ht
  have ne : ({r : ℝ | ∃ t, 0 < t ∧ r = f t / t}).Nonempty := ⟨f 1 / 1, 1, one_pos, rfl⟩
  refine ⟨bdd, fun ε hε => ?_⟩
  obtain ⟨r, ⟨t0, ht0, rfl⟩, hr⟩ := exists_lt_of_lt_csSup ne
    (by linarith : sSup {r : ℝ | ∃ t, 0 < t ∧ r = f t / t} - ε / 2 <
      sSup {r : ℝ | ∃ t, 0 < t ∧ r = f t / t})
  have hη3 : 0 < ε * t0 / (4 * K) := div_pos (mul_pos hε ht0) (by linarith)
  refine ⟨min δ (min t0 (ε * t0 / (4 * K))), lt_min hδ (lt_min ht0 hη3), fun s hs hsη => ?_⟩
  have hsδ : s < δ := lt_of_lt_of_le hsη (min_le_left _ _)
  have hsε : s < ε * t0 / (4 * K) :=
    lt_of_lt_of_le hsη (_root_.le_trans (min_le_right _ _) (min_le_right _ _))
  have hfs := hpos s hs
  have hKs := hK s hs hsδ.le
  -- k s just covers t0
  have hk1 : t0 / s ≤ (⌈t0 / s⌉₊ : ℝ) := Nat.le_ceil _
  have hk2 : (⌈t0 / s⌉₊ : ℝ) < t0 / s + 1 := Nat.ceil_lt_add_one (div_nonneg ht0.le hs.le)
  have hk0 : 1 ≤ ⌈t0 / s⌉₊ := Nat.one_le_iff_ne_zero.mpr (fun h => by
    rw [h, Nat.cast_zero] at hk1
    linarith [div_pos ht0 hs])
  have hks : t0 ≤ ⌈t0 / s⌉₊ * s := (div_le_iff₀ hs).mp hk1
  have hks2 : (⌈t0 / s⌉₊ : ℝ) * s - s < t0 := by
    have := (lt_div_iff₀ hs).mp (show (⌈t0 / s⌉₊ : ℝ) - 1 < t0 / s by linarith)
    nlinarith
  have hmul := subadd_mul hadd hs _ hk0
  have A1 : f t0 ≤ ⌈t0 / s⌉₊ * f s + K * s := by
    rcases eq_or_lt_of_le hks with e | l
    · have e' : f t0 = f (⌈t0 / s⌉₊ * s) := by rw [← e]
      linarith [hmul, mul_pos hKpos hs]
    · have h1 := hsub t0 _ ht0 l
      have h2 := hK (⌈t0 / s⌉₊ * s - t0) (by linarith [l]) (by linarith [hks2, hsδ])
      have h3 : K * (⌈t0 / s⌉₊ * s - t0) ≤ K * s := mul_le_mul_of_nonneg_left (by linarith)
        hKpos.le
      linarith [h1, h2, h3, hmul]
  have A2 : (⌈t0 / s⌉₊ : ℝ) * f s ≤ (t0 / s + 1) * f s :=
    mul_le_mul_of_nonneg_right hk2.le hfs.le
  have A3 : (t0 / s + 1) * f s = t0 * (f s / s) + f s := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
  have A5 : f t0 ≤ t0 * (f s / s) + 2 * K * s := by linarith [A1, A2, A3, hKs]
  have A6 : f t0 / t0 ≤ f s / s + 2 * K * s / t0 := by
    rw [div_le_iff₀ ht0]
    have : (f s / s + 2 * K * s / t0) * t0 = t0 * (f s / s) + 2 * K * s := by
      rw [add_mul, div_mul_cancel₀ (2 * K * s) ht0.ne']
      ring
    linarith [this, A5]
  have A7 : 2 * K * s / t0 < ε / 2 := by
    rw [div_lt_iff₀ ht0]
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 4 * K)).mp hsε
    linarith [this]
  linarith [hr, A6, A7]

/-- **The summit bound**, an explicit hypothesis (like `ArcCont`): near 0 the summit of a
Saccheri quadrilateral with legs ≡ uv grows at most linearly with the base. -/
def SummitBound (F : G.Frame) (U V : P) : Prop :=
  ∃ K δ, 0 < δ ∧ ∀ t, 0 < t → t ≤ δ → summitLen ax F U V t ≤ K * t

/-- **κ**, the ratio of the equidistant curve (height uv) to its base: sup S(t)/t. -/
noncomputable def kappa (F : G.Frame) (U V : P) : ℝ :=
  sSup {r : ℝ | ∃ t, 0 < t ∧ r = summitLen ax F U V t / t}

include hup hn in
/-- f(t) ≤ f(a) + f(a − t) for t < a (the chord of the curve over t, through the point over a). -/
theorem summitLen_sub (F : G.Frame) {U V : P} (hUV : U ≠ V) {t a : ℝ} (ht : 0 < t) (hta : t < a) :
    summitLen ax F U V t ≤ summitLen ax F U V a + summitLen ax F U V (a - t) := by
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have s0t := eq_sacc ax F hUV h0 ht.le ht.ne
  have s0a := eq_sacc ax F hUV h0 (by linarith) (ne_of_lt (by linarith : (0 : ℝ) < a))
  have sta := eq_sacc ax F hUV ht.le (by linarith) hta.ne
  have c0 := (eqPt_spec ax F hUV 0).2.1
  have ct := (eqPt_spec ax F hUV t).2.1
  have e0t := summitLen_spec ax hup hn F s0t c0
  have e0a := summitLen_spec ax hup hn F s0a c0
  have eta := summitLen_spec ax hup hn F sta ct
  rw [eqFoot_len ax F h0 ht.le] at e0t
  rw [eqFoot_len ax F h0 (show (0 : ℝ) ≤ a by linarith)] at e0a
  rw [eqFoot_len ax F ht.le hta.le] at eta
  have tri := len_tri ax hup hn F (eqPt ax F hUV 0) (eqPt ax F hUV a) (eqPt ax F hUV t)
  rw [e0t, e0a, F.len_comm ax, eta] at tri
  have r1 : t - 0 = t := by ring
  have r2 : a - 0 = a := by ring
  rw [r1, r2] at tri
  exact tri

include hup hn in
/-- **S(t)/t → κ** as t → 0, under the summit bound. -/
theorem kappa_spec (F : G.Frame) {U V : P} (hUV : U ≠ V) (hb : SummitBound ax F U V) :
    (∀ t, 0 < t → summitLen ax F U V t / t ≤ kappa ax F U V) ∧
      ∀ ε, 0 < ε → ∃ η, 0 < η ∧ ∀ s, 0 < s → s < η → kappa ax F U V - ε < summitLen ax F U V s / s := by
  have hpos : ∀ t, 0 < t → 0 < summitLen ax F U V t := fun t ht =>
    lt_of_lt_of_le ht (summitLen_ge ax hup hn F hUV ht)
  obtain ⟨bdd, lim⟩ := kappa_limit hpos (fun a b ha hb' => summitLen_add ax hup hn F hUV ha hb')
    (fun t a ht hta => summitLen_sub ax hup hn F hUV ht hta) hb
  exact ⟨fun t ht => le_csSup bdd ⟨t, ht, rfl⟩, lim⟩

include hup hn in
/-- **The path of the equidistant curve is κ times its base** (under the summit bound). -/
theorem equiPath_eq (F : G.Frame) {U V : P} (hUV : U ≠ V) (hb : SummitBound ax F U V) {T : ℝ}
    (hT : 0 < T) : equiPath ax F U V T = ENNReal.ofReal (kappa ax F U V * T) := by
  obtain ⟨up, lim⟩ := kappa_spec ax hup hn F hUV hb
  have form : ∀ n : ℕ, pathSum ax F U V T n =
      T * (summitLen ax F U V (T / 2 ^ n) / (T / 2 ^ n)) := fun n => by
    unfold pathSum
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hT' : T ≠ 0 := hT.ne'
    field_simp [h2, hT']
  unfold equiPath
  refine _root_.le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [form n]
    have hs : 0 < T / 2 ^ n := div_pos hT (by positivity)
    have := up _ hs
    nlinarith [this, hT]
  · refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨η, hη, hlim⟩ := lim (ε / T) (div_pos hε' hT)
    obtain ⟨n, hn2⟩ := pow_unbounded_of_one_lt (T / η) (by norm_num : (1 : ℝ) < 2)
    have hs : 0 < T / 2 ^ n := div_pos hT (by positivity)
    have hsη : T / 2 ^ n < η := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hη).mp hn2
      linarith
    have h := hlim _ hs hsη
    have hp : kappa ax F U V * T - ε < pathSum ax F U V T n := by
      rw [form n]
      have e : (kappa ax F U V - ε / T) * T = kappa ax F U V * T - ε := by
        rw [sub_mul, div_mul_cancel₀ (ε : ℝ) hT.ne']
      nlinarith [h, hT, e]
    have hp0 : 0 ≤ pathSum ax F U V T n := by
      rw [form n]
      have := (lt_of_lt_of_le hs (summitLen_ge ax hup hn F hUV hs))
      exact mul_nonneg hT.le (div_nonneg this.le hs.le)
    calc ENNReal.ofReal (kappa ax F U V * T) ≤ ENNReal.ofReal (pathSum ax F U V T n + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith [hp])
      _ = ENNReal.ofReal (pathSum ax F U V T n) + ε := by
          rw [ENNReal.ofReal_add hp0 hε'.le, ENNReal.ofReal_coe_nnreal]
      _ ≤ (⨆ n, ENNReal.ofReal (pathSum ax F U V T n)) + ε :=
          add_le_add (le_iSup (fun n => ENNReal.ofReal (pathSum ax F U V T n)) n) le_rfl


/-! ### Rectification, stage 5: ○ed = κ·○ab, and Bolyai §27

The sides of the polygons on ○ab shrink to 0 when ○ab is finite, so the polygons on ○ed —
whose sides are the summits over them (`circ_revol`) — have perimeters 4·2ⁿ·cₙ·(S(cₙ)/cₙ)
→ ○ab·κ.  When ○ab is infinite, so is ○ed (S(t) ≥ t).  With the path cd = κ·ab
(`equiPath_eq`) this is §27: cd : ab = ○ed : ○ab. -/

/-- The sides of the inscribed polygons are not null. -/
theorem circChord_pos (F : G.Frame) {U V : P} (hUV : U ≠ V) (n : ℕ) :
    0 < circChord ax F U V n := by
  have hE : F.E ≠ F.O := Ne.symm F.hOE
  have h0 := angW_ne ax F n
  obtain ⟨P0, o0, c0⟩ := ray_pt ax hE hUV
  obtain ⟨Pn, on, cn⟩ := ray_pt ax h0 hUV
  have g0n : G.CongA P0 F.O Pn F.E F.O (angW ax F n) :=
    conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hE h0) o0 on (out_refl ax.h3 ax.h4 hE) (out_refl ax.h3 ax.h4 h0)
  have e := isoBase_spec ax F g0n c0 cn
  have hne : P0 ≠ Pn := fun k => by
    obtain ⟨_, -, t⟩ := (angW_inv ax F n).2
    rw [← k] at on
    exact t.1 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm o0.1) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
      (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o0) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 on))
  unfold circChord
  rw [← e]
  exact F.len_pos ax hne

include hup hn in
/-- κ ≥ 1 (the summit is at least the base). -/
theorem one_le_kappa (F : G.Frame) {U V : P} (hUV : U ≠ V) (hb : SummitBound ax F U V) :
    1 ≤ kappa ax F U V := by
  have h := (kappa_spec ax hup hn F hUV hb).1 1 one_pos
  have g := summitLen_ge ax hup hn F hUV one_pos
  rw [div_one] at h
  linarith [h, g]

include hup hn in
/-- **○ed = κ·○ab** (Bolyai's revolution with the limit, §27), with κ that of the summit with
legs ≡ bd.  Footprint: A1–A8, A11, `Upper3`, `Normal3` and the summit bound. -/
theorem circ_kappa (F : G.Frame) {A M B1 D1 E : P} (hAM : A ≠ M) (pB1 : G.Per M A B1)
    (hB1 : B1 ≠ A) (pD1 : G.Per A B1 D1) (oD1 : G.OS A B1 M D1) (cE : G.Col A M E)
    (fE : ∀ U, G.Col A M U → G.Per U E D1) (hb : SummitBound ax F B1 D1) :
    circ ax F E D1 = ENNReal.ofReal (kappa ax F B1 D1) * circ ax F A B1 := by
  obtain ⟨_, -, tD⟩ := id oD1
  have hBD : B1 ≠ D1 := fun e => tD.1 (by rw [← e]; exact Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  have hAB : A ≠ B1 := Ne.symm hB1
  have rev := circ_revol ax hup hn F hAM pB1 hB1 pD1 oD1 cE fE
  obtain ⟨up, lim⟩ := kappa_spec ax hup hn F hBD hb
  have k1 := one_le_kappa ax hup hn F hBD hb
  have cpos := circChord_pos ax F hAB
  set c := circChord ax F A B1
  set S := summitLen ax F B1 D1
  set κ := kappa ax F B1 D1
  have hS : ∀ t, 0 < t → t ≤ S t := fun t ht => summitLen_ge ax hup hn F hBD ht
  have perEd : ∀ n, circPer ax F E D1 n = 4 * 2 ^ n * S (c n) := fun n => by
    unfold circPer
    rw [rev n]
  have perAb : ∀ n, circPer ax F A B1 n = 4 * 2 ^ n * c n := fun n => rfl
  have ge : ∀ n, circPer ax F A B1 n ≤ circPer ax F E D1 n := fun n => by
    rw [perEd, perAb]
    have p : (0 : ℝ) ≤ 4 * 2 ^ n := by positivity
    exact mul_le_mul_of_nonneg_left (hS _ (cpos n)) p
  unfold circ
  by_cases hfin : (⨆ n, ENNReal.ofReal (circPer ax F A B1 n)) = ⊤
  · -- both infinite
    rw [hfin, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith [k1])))]
    exact top_le_iff.mp (hfin.symm.trans_le (iSup_mono (fun n => ENNReal.ofReal_le_ofReal (ge n))))
  · -- ○ab finite: the perimeters converge to C and the sides to 0
    have bdd : BddAbove (Set.range (circPer ax F A B1)) := by
      refine ⟨(⨆ n, ENNReal.ofReal (circPer ax F A B1 n)).toReal, ?_⟩
      rintro x ⟨n, rfl⟩
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp
        (le_iSup (fun n => ENNReal.ofReal (circPer ax F A B1 n)) n)
    have mono := circPer_mono ax hup hn F hAB
    set C := ⨆ n, circPer ax F A B1 n
    have tp : Filter.Tendsto (circPer ax F A B1) Filter.atTop (nhds C) :=
      tendsto_atTop_ciSup mono bdd
    have leC : ∀ n, circPer ax F A B1 n ≤ C := fun n => le_ciSup bdd n
    have abEq : (⨆ n, ENNReal.ofReal (circPer ax F A B1 n)) = ENNReal.ofReal C := by
      refine _root_.le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (leC n)) ?_
      exact le_of_tendsto (ENNReal.tendsto_ofReal tp)
        (Filter.Eventually.of_forall fun n =>
          le_iSup (fun n => ENNReal.ofReal (circPer ax F A B1 n)) n)
    -- the sides tend to 0
    have cle : ∀ n, c n ≤ C / 4 * (1 / 2) ^ n := fun n => by
      have h := leC n
      rw [perAb] at h
      have p : (0 : ℝ) < 4 * 2 ^ n := by positivity
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_div]
      rw [le_div_iff₀ p]
      linarith [h]
    have tc : Filter.Tendsto c Filter.atTop (nhds 0) := by
      have t2 : Filter.Tendsto (fun n : ℕ => C / 4 * (1 / 2 : ℝ) ^ n) Filter.atTop
          (nhds (C / 4 * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
      rw [mul_zero] at t2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t2
        (fun n => (cpos n).le) cle
    -- the ratios tend to κ
    have tr : Filter.Tendsto (fun n => S (c n) / c n) Filter.atTop (nhds κ) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨η, hη, hl⟩ := lim ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 tc).2 η hη)
      refine ⟨N, fun n hn => ?_⟩
      have a1 := up _ (cpos n)
      have a2 := hl _ (cpos n) (hN n hn)
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [a1, a2, hε]
    have tq : Filter.Tendsto (fun n => circPer ax F A B1 n * (S (c n) / c n)) Filter.atTop
        (nhds (C * κ)) := tp.mul tr
    have qEq : ∀ n, circPer ax F E D1 n = circPer ax F A B1 n * (S (c n) / c n) := fun n => by
      rw [perEd, perAb]
      have := (cpos n).ne'
      field_simp
    rw [abEq, ← ENNReal.ofReal_mul (by linarith [k1]), mul_comm κ C]
    refine _root_.le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [qEq n]
      have r1 := up _ (cpos n)
      have r0 : 0 ≤ S (c n) / c n := div_nonneg (by linarith [hS _ (cpos n), cpos n]) (cpos n).le
      have p0 : 0 ≤ circPer ax F A B1 n := by
        rw [perAb]
        exact mul_nonneg (by positivity) (cpos n).le
      calc circPer ax F A B1 n * (S (c n) / c n) ≤ C * (S (c n) / c n) :=
            mul_le_mul_of_nonneg_right (leC n) r0
        _ ≤ C * κ := mul_le_mul_of_nonneg_left r1 (_root_.le_trans p0 (leC n))
    · have tq' : Filter.Tendsto (circPer ax F E D1) Filter.atTop (nhds (C * κ)) := by
        have e : circPer ax F E D1 = fun n => circPer ax F A B1 n * (S (c n) / c n) :=
          funext qEq
        rw [e]
        exact tq
      exact le_of_tendsto (ENNReal.tendsto_ofReal tq')
        (Filter.Eventually.of_forall fun n =>
          le_iSup (fun n => ENNReal.ofReal (circPer ax F E D1 n)) n)

include hup hn in
/-- **Bolyai, Appendix §27** ("Si ac, bd sint ⊥ ab, et feratur cab juxta ab; erit (via puncti c
dicta heic cd) : ab = sin u : sin v"), its measured core: with ac, bd ⊥ ab (d on the side of
the axis point m of ac), de ⊥ ac, the path cd of c along ab — the equidistant curve of height
bd over ab — compares with ab as ○ed with ○ab:  cd · ○ab = ab · ○ed.  (Rotating bacd about ac,
b describes ○ab and d describes ○ed; `circ_kappa`, `equiPath_eq`.)  The step to sin u : sin v
is §25 in the triangles ade, adb, once ○ is linked to the L-radius.
Footprint: A1–A8, A11, `Upper3`, `Normal3` and the summit bound. -/
theorem bolyai_27 (F : G.Frame) {A M B1 D1 E : P} (hAM : A ≠ M) (pB1 : G.Per M A B1)
    (hB1 : B1 ≠ A) (pD1 : G.Per A B1 D1) (oD1 : G.OS A B1 M D1) (cE : G.Col A M E)
    (fE : ∀ U, G.Col A M U → G.Per U E D1) (hb : SummitBound ax F B1 D1) :
    equiPath ax F B1 D1 (F.len ax A B1) * circ ax F A B1 =
      ENNReal.ofReal (F.len ax A B1) * circ ax F E D1 := by
  obtain ⟨_, -, tD⟩ := id oD1
  have hBD : B1 ≠ D1 := fun e => tD.1 (by rw [← e]; exact Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  have hT := F.len_pos ax (Ne.symm hB1)
  rw [equiPath_eq ax hup hn F hBD hb hT, circ_kappa ax hup hn F hAM pB1 hB1 pD1 oD1 cE fE hb,
    ENNReal.ofReal_mul (_root_.le_trans zero_le_one (one_le_kappa ax hup hn F hBD hb)),
    ← mul_assoc, mul_comm (ENNReal.ofReal (F.len ax A B1))]


/-! ### Rectification, stage 6a: every arc measure is taken

To link the true circumference ○ with the L-radius (§21), arcs of L must be measured by real
parameters: every value in [0, 1] is the measure of an arc ax (`alen_surj`), by Dedekind's
cut on the chords of the dyadic arcs below it. -/

/-- The graduation points of the unit arc lie within it. -/
theorem grad_le_unit (n k : ℕ) (hk : k ≤ 2 ^ n) :
    G.Le L.A (L.g ax hup hn n k) L.A L.E := by
  have e : L.g ax hup hn n (2 ^ n) = L.E := by
    have h := L.grad_scale ax hup hn 0 n 1
    rw [zero_add, mul_one] at h
    exact h
  rw [← e]
  exact (L.grad_le_iff ax hup hn n k (2 ^ n)).mpr hk

/-- Within the unit arc, the order of arc measures is the order of chords. -/
theorem chord_le_of_alen (hc : L.ArcCont ax hup hn) (Fr : G.Frame) {Y Z : P} (sY : L.Side Y)
    (sZ : L.Side Z) (hY : G.Le L.A Y L.A L.E) (hZ : G.Le L.A Z L.A L.E)
    (h : L.alen ax hup hn Y ≤ L.alen ax hup hn Z) : Fr.len ax L.A Y ≤ Fr.len ax L.A Z := by
  rcases le_or_gt (Fr.len ax L.A Y) (Fr.len ax L.A Z) with l | l
  · exact l
  · exfalso
    have le : G.Le L.A Z L.A Y := (Fr.le_iff_len_le ax).mpr l.le
    have h2 := L.alen_mono ax hup hn le
    have e := L.alen_inj ax hup hn hc sY sZ hY hZ (_root_.le_antisymm h h2)
    rw [e] at l
    exact lt_irrefl _ l

/-- A larger arc measure has a longer chord. -/
theorem chord_lt_of_alen (Fr : G.Frame) {Y Z : P}
    (h : L.alen ax hup hn Y < L.alen ax hup hn Z) : Fr.len ax L.A Y < Fr.len ax L.A Z := by
  rcases lt_or_ge (Fr.len ax L.A Y) (Fr.len ax L.A Z) with l | l
  · exact l
  · exfalso
    have h2 := L.alen_mono ax hup hn ((Fr.le_iff_len_le ax).mpr l)
    linarith [h, h2]

/-- **Every arc measure in [0, 1] is taken** (Dedekind's cut on the chords of the dyadic arcs
below x; `chordPt`).  Footprint: A1–A8, A11, `Upper3`, `Normal3` and arc continuity. -/
theorem alen_surj (hc : L.ArcCont ax hup hn) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ X, L.Side X ∧ G.Le L.A X L.A L.E ∧ L.alen ax hup hn X = x := by
  let Fr := L.amFrame ax
  let S : Set ℝ := {c | ∃ n k : ℕ, k ≤ 2 ^ n ∧ (k : ℝ) / 2 ^ n ≤ x ∧
    c = Fr.len ax L.A (L.g ax hup hn n k)}
  have hne : S.Nonempty := ⟨_, 0, 0, Nat.zero_le _, by simpa using h0, rfl⟩
  have bnd : ∀ c ∈ S, c ≤ Fr.len ax L.A L.E := by
    rintro c ⟨n, k, hk, -, rfl⟩
    exact (Fr.le_iff_len_le ax).mp (L.grad_le_unit ax hup hn n k hk)
  have bdd : BddAbove S := ⟨_, bnd⟩
  set c := sSup S
  have hc0 : 0 ≤ c := by
    obtain ⟨c0, hc0⟩ := id hne
    have h1' := le_csSup bdd hc0
    obtain ⟨n, k, -, -, e⟩ := hc0
    rw [e] at h1'
    exact _root_.le_trans (Fr.len_nonneg ax _ _) h1'
  obtain ⟨Q, -, hQ⟩ := Fr.len_surj ax hc0
  obtain ⟨sX, cX⟩ := L.chordPt_spec ax hup hn Fr.O Q
  set X := L.chordPt ax hup hn Fr.O Q
  have hX : Fr.len ax L.A X = c := (Fr.len_cong ax cX).trans hQ
  have hXE : G.Le L.A X L.A L.E := by
    rw [Fr.le_iff_len_le ax, hX]
    exact csSup_le hne bnd
  refine ⟨X, sX, hXE, _root_.le_antisymm ?_ ?_⟩
  · -- alen x ≤ x
    by_contra hlt
    have hlt' : x < L.alen ax hup hn X := not_le.mp hlt
    have hd : 0 < L.alen ax hup hn X - x := by linarith
    obtain ⟨n, hn2⟩ := pow_unbounded_of_one_lt (1 / (L.alen ax hup hn X - x))
      (by norm_num : (1 : ℝ) < 2)
    have p : (0 : ℝ) < 2 ^ n := by positivity
    have hstep : 1 / 2 ^ n < L.alen ax hup hn X - x := by
      rw [div_lt_iff₀ p]
      have := (div_lt_iff₀ hd).mp hn2
      linarith [this]
    have f1 := Nat.floor_le (mul_nonneg h0 p.le)
    have f2 := Nat.lt_floor_add_one (x * 2 ^ n)
    generalize ⌊x * 2 ^ n⌋₊ = m at f1 f2
    have k1 : x * 2 ^ n < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith [f2]
    have k2 : ((m + 1 : ℕ) : ℝ) ≤ x * 2 ^ n + 1 := by push_cast; linarith [f1]
    set k := m + 1
    have dlt : (k : ℝ) / 2 ^ n < L.alen ax hup hn X := by
      rw [div_lt_iff₀ p]
      have : 1 / 2 ^ n * 2 ^ n = (1 : ℝ) := by field_simp
      linarith [mul_lt_mul_of_pos_right hstep p, k2, this]
    have hk : k ≤ 2 ^ n := by
      have : (k : ℝ) / 2 ^ n < 1 := lt_of_lt_of_le dlt (L.alen_le_one ax hup hn X)
      rw [div_lt_iff₀ p, one_mul] at this
      exact_mod_cast this.le
    have ag := L.alen_grad ax hup hn hk
    have up : c ≤ Fr.len ax L.A (L.g ax hup hn n k) := by
      refine csSup_le hne ?_
      rintro c' ⟨n', k', hk', hd', rfl⟩
      refine L.chord_le_of_alen ax hup hn hc Fr (L.grad_side ax hup hn n' k')
        (L.grad_side ax hup hn n k) (L.grad_le_unit ax hup hn n' k' hk')
        (L.grad_le_unit ax hup hn n k hk) ?_
      rw [L.alen_grad ax hup hn hk', ag]
      have : x < (k : ℝ) / 2 ^ n := by rw [lt_div_iff₀ p]; linarith [k1]
      linarith [hd', this]
    have lt := L.chord_lt_of_alen ax hup hn Fr (show L.alen ax hup hn (L.g ax hup hn n k) <
      L.alen ax hup hn X by rw [ag]; exact dlt)
    rw [hX] at lt
    linarith [lt, up]
  · -- x ≤ alen x
    by_contra hlt
    have hlt' : L.alen ax hup hn X < x := not_le.mp hlt
    have hd : 0 < x - L.alen ax hup hn X := by linarith
    obtain ⟨n, hn2⟩ := pow_unbounded_of_one_lt (1 / (x - L.alen ax hup hn X))
      (by norm_num : (1 : ℝ) < 2)
    have p : (0 : ℝ) < 2 ^ n := by positivity
    have hstep : 1 / 2 ^ n < x - L.alen ax hup hn X := by
      rw [div_lt_iff₀ p]
      have := (div_lt_iff₀ hd).mp hn2
      linarith [this]
    have k1 := Nat.floor_le (mul_nonneg h0 p.le)
    have k2 := Nat.lt_floor_add_one (x * 2 ^ n)
    generalize ⌊x * 2 ^ n⌋₊ = k at k1 k2
    have dle : (k : ℝ) / 2 ^ n ≤ x := by rw [div_le_iff₀ p]; exact k1
    have hk : k ≤ 2 ^ n := by
      have : (k : ℝ) ≤ 2 ^ n := by nlinarith [k1, h1, p]
      exact_mod_cast this
    have dgt : L.alen ax hup hn X < (k : ℝ) / 2 ^ n := by
      rw [lt_div_iff₀ p]
      have : 1 / 2 ^ n * 2 ^ n = (1 : ℝ) := by field_simp
      linarith [mul_lt_mul_of_pos_right hstep p, k2, this]
    have mem : Fr.len ax L.A (L.g ax hup hn n k) ∈ S := ⟨n, k, hk, dle, rfl⟩
    have le1 : Fr.len ax L.A (L.g ax hup hn n k) ≤ Fr.len ax L.A X := by
      rw [hX]
      exact le_csSup bdd mem
    have h2 := L.alen_mono ax hup hn ((Fr.le_iff_len_le ax).mpr le1)
    rw [L.alen_grad ax hup hn hk] at h2
    linarith [h2, dgt]


/-! ### Rectification, stage 6b: the chord of an arc, and the length of L (Bolyai §30's r/y)

The chord of the arc of measure λ (`arcChord`, in the unit of am) is subadditive (arcs add,
`alen_add`; chords obey the triangle inequality) and increasing.  With the explicit hypothesis
that it grows at most linearly near 0 (`ChordBound`, like `SummitBound`), the ratio
chord/arc has a limit Γ as the arc shrinks (`kappa_limit`): Γ is the length of the unit arc of L. -/

open Classical in
/-- **The chord of the arc of measure x** (0 ≤ x ≤ 1), in the unit of am. -/
noncomputable def arcChord (x : ℝ) : ℝ :=
  if h : ∃ X, L.Side X ∧ G.Le L.A X L.A L.E ∧ L.alen ax hup hn X = x then
    (L.amFrame ax).len ax L.A (Classical.choose h) else 0

theorem arcChord_spec (hc : L.ArcCont ax hup hn) {X : P} (sX : L.Side X)
    (hX : G.Le L.A X L.A L.E) :
    L.arcChord ax hup hn (L.alen ax hup hn X) = (L.amFrame ax).len ax L.A X := by
  unfold arcChord
  split
  · rename_i h
    obtain ⟨sY, hY, eY⟩ := Classical.choose_spec h
    rw [L.alen_inj ax hup hn hc sY sX hY hX eY]
  · rename_i h
    exact absurd (⟨X, sX, hX, rfl⟩ : ∃ Y, L.Side Y ∧ G.Le L.A Y L.A L.E ∧
      L.alen ax hup hn Y = L.alen ax hup hn X) h

theorem arcChord_nonneg (x : ℝ) : 0 ≤ L.arcChord ax hup hn x := by
  unfold arcChord
  split
  · exact (L.amFrame ax).len_nonneg ax _ _
  · exact le_rfl

theorem arcChord_pos (hc : L.ArcCont ax hup hn) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    0 < L.arcChord ax hup hn x := by
  obtain ⟨X, sX, hX, e⟩ := L.alen_surj ax hup hn hc h0.le h1
  rw [← e, L.arcChord_spec ax hup hn hc sX hX]
  refine (L.amFrame ax).len_pos ax (fun k => ?_)
  rw [← k, L.alen_A ax hup hn] at e
  linarith [e, h0]

theorem arcChord_mono (hc : L.ArcCont ax hup hn) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) : L.arcChord ax hup hn s ≤ L.arcChord ax hup hn t := by
  obtain ⟨X, sX, hX, e⟩ := L.alen_surj ax hup hn hc hs (_root_.le_trans hst ht)
  obtain ⟨Y, sY, hY, e'⟩ := L.alen_surj ax hup hn hc (_root_.le_trans hs hst) ht
  rw [← e, ← e', L.arcChord_spec ax hup hn hc sX hX, L.arcChord_spec ax hup hn hc sY hY]
  exact L.chord_le_of_alen ax hup hn hc _ sX sY hX hY (by rw [e, e']; exact hst)

include hup hn in
/-- Two points of the unit arc, at measures x ≤ y: their chord is the chord of the arc y − x
(`alen_add`).  Footprint: A1–A8, A11, `Upper3`, `Normal3` and arc continuity. -/
theorem arcChord_diff (hc : L.ArcCont ax hup hn) {X Y : P} (sX : L.Side X) (sY : L.Side Y)
    (hX : G.Le L.A X L.A L.E) (hY : G.Le L.A Y L.A L.E)
    (hxy : L.alen ax hup hn X ≤ L.alen ax hup hn Y) (hX0 : 0 < L.alen ax hup hn X) :
    (L.amFrame ax).len ax X Y =
      L.arcChord ax hup hn (L.alen ax hup hn Y - L.alen ax hup hn X) := by
  have hXY : G.Le L.A X L.A Y :=
    ((L.amFrame ax).le_iff_len_le ax).mpr (L.chord_le_of_alen ax hup hn hc _ sX sY hX hY hxy)
  obtain ⟨sR, cR⟩ := L.chordPt_spec ax hup hn X Y
  have add := L.alen_add ax hup hn sX sY sR hXY (cong_symm ax.h1 ax.h2 cR) hY
  have hR : L.alen ax hup hn (L.chordPt ax hup hn X Y) =
      L.alen ax hup hn Y - L.alen ax hup hn X := by linarith [add]
  have hRE : G.Le L.A (L.chordPt ax hup hn X Y) L.A L.E := by
    rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A (L.chordPt ax hup hn X Y) L.A L.E with l | l
    · exact l
    · exfalso
      have m := L.alen_mono ax hup hn l
      rw [L.alen_unit ax hup hn, hR] at m
      linarith [m, L.alen_le_one ax hup hn Y, hX0]
  rw [← hR, L.arcChord_spec ax hup hn hc sR hRE]
  exact (L.amFrame ax).len_cong ax (cong_symm ax.h1 ax.h2 cR)

include hup hn in
/-- **The chord is subadditive in the arc.** -/
theorem arcChord_add (hc : L.ArcCont ax hup hn) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) :
    L.arcChord ax hup hn (a + b) ≤ L.arcChord ax hup hn a + L.arcChord ax hup hn b := by
  obtain ⟨X, sX, hX, e⟩ := L.alen_surj ax hup hn hc ha.le (by linarith [hb, hab])
  obtain ⟨Y, sY, hY, e'⟩ := L.alen_surj ax hup hn hc (by linarith [hb, ha]) hab
  have d := L.arcChord_diff ax hup hn hc sX sY hX hY (by rw [e, e']; linarith [hb])
    (by rw [e]; exact ha)
  rw [e, e', show a + b - a = b by ring] at d
  have tri := len_tri ax hup hn (L.amFrame ax) L.A X Y
  rw [← e', ← e, L.arcChord_spec ax hup hn hc sX hX, L.arcChord_spec ax hup hn hc sY hY]
  rw [d] at tri
  exact tri

include hup hn in
/-- The three-point inequality: chord(t) ≤ chord(a) + chord(a − t) for t < a ≤ 1. -/
theorem arcChord_sub (hc : L.ArcCont ax hup hn) {t a : ℝ} (ht : 0 < t) (hta : t < a)
    (ha1 : a ≤ 1) :
    L.arcChord ax hup hn t ≤ L.arcChord ax hup hn a + L.arcChord ax hup hn (a - t) := by
  obtain ⟨X, sX, hX, e⟩ := L.alen_surj ax hup hn hc ht.le (by linarith [hta, ha1])
  obtain ⟨Y, sY, hY, e'⟩ := L.alen_surj ax hup hn hc (by linarith [hta, ht]) ha1
  have d := L.arcChord_diff ax hup hn hc sX sY hX hY (by rw [e, e']; exact hta.le)
    (by rw [e]; exact ht)
  have tri := len_tri ax hup hn (L.amFrame ax) L.A Y X
  rw [(L.amFrame ax).len_comm ax Y X, d] at tri
  rw [← e, ← e', L.arcChord_spec ax hup hn hc sX hX, L.arcChord_spec ax hup hn hc sY hY]
  exact tri

/-- **The chord bound**, an explicit hypothesis (like `SummitBound`): near 0 the chord of an arc
of L grows at most linearly with its measure. -/
def ChordBound : Prop :=
  ∃ K δ, 0 < δ ∧ ∀ x, 0 < x → x ≤ δ → L.arcChord ax hup hn x ≤ K * x

/-- **Γ, the length of the unit arc of L** (in the unit of am): sup chord(x)/x. -/
noncomputable def arcGamma : ℝ :=
  sSup {r : ℝ | ∃ t, 0 < t ∧ r = L.arcChord ax hup hn (min t 1) / t}

include hup hn in
/-- **chord(x)/x → Γ** as the arc shrinks (Bolyai §30: the chord and the arc become equal in
the limit, in the right unit), under the chord bound.
Footprint: A1–A8, A11, `Upper3`, `Normal3`, arc continuity and the chord bound. -/
theorem arcGamma_spec (hc : L.ArcCont ax hup hn) (hb : L.ChordBound ax hup hn) :
    (∀ x, 0 < x → x ≤ 1 → L.arcChord ax hup hn x / x ≤ L.arcGamma ax hup hn) ∧
      ∀ ε, 0 < ε → ∃ η, 0 < η ∧ ∀ x, 0 < x → x < η →
        L.arcGamma ax hup hn - ε < L.arcChord ax hup hn x / x := by
  set f : ℝ → ℝ := fun x => L.arcChord ax hup hn (min x 1)
  have fpos : ∀ t, 0 < t → 0 < f t := fun t ht =>
    L.arcChord_pos ax hup hn hc (lt_min ht one_pos) (min_le_right _ _)
  have fmono : ∀ s t, 0 ≤ s → s ≤ t → f s ≤ f t := fun s t hs hst =>
    L.arcChord_mono ax hup hn hc (le_min hs zero_le_one) (min_le_min_right 1 hst) (min_le_right _ _)
  have fadd : ∀ a b, 0 < a → 0 < b → f (a + b) ≤ f a + f b := by
    intro a b ha hb
    show L.arcChord ax hup hn (min (a + b) 1) ≤ L.arcChord ax hup hn (min a 1) +
      L.arcChord ax hup hn (min b 1)
    by_cases hab : a + b ≤ 1
    · rw [min_eq_left hab, min_eq_left (by linarith [hb] : a ≤ 1),
        min_eq_left (by linarith [ha] : b ≤ 1)]
      exact L.arcChord_add ax hup hn hc ha hb.le hab
    · rw [min_eq_right (by linarith [hab] : (1 : ℝ) ≤ a + b)]
      by_cases ha1 : a ≤ 1
      · rw [min_eq_left ha1]
        have h1 := L.arcChord_add ax hup hn hc ha (by linarith [ha1] : 0 ≤ 1 - a)
          (by linarith : a + (1 - a) ≤ 1)
        rw [show a + (1 - a) = 1 by ring] at h1
        have h2 := fmono (1 - a) b (by linarith [ha1]) (by linarith [hab])
        have h3 : f (1 - a) = L.arcChord ax hup hn (1 - a) := by
          show L.arcChord ax hup hn (min (1 - a) 1) = _
          rw [min_eq_left (by linarith [ha] : 1 - a ≤ 1)]
        rw [h3] at h2
        have h2' : L.arcChord ax hup hn (1 - a) ≤ L.arcChord ax hup hn (min b 1) := h2
        linarith [h1, h2']
      · rw [min_eq_right (by linarith [ha1] : (1 : ℝ) ≤ a)]
        linarith [L.arcChord_nonneg ax hup hn (min b 1)]
  have fsub : ∀ t a, 0 < t → t < a → f t ≤ f a + f (a - t) := by
    intro t a ht hta
    by_cases ha1 : a ≤ 1
    · show L.arcChord ax hup hn (min t 1) ≤ L.arcChord ax hup hn (min a 1) +
        L.arcChord ax hup hn (min (a - t) 1)
      rw [min_eq_left (by linarith [hta, ha1] : t ≤ 1), min_eq_left ha1,
        min_eq_left (by linarith [ht, ha1] : a - t ≤ 1)]
      exact L.arcChord_sub ax hup hn hc ht hta ha1
    · have h1 := fmono t a ht.le hta.le
      have h0 : 0 ≤ f (a - t) := L.arcChord_nonneg ax hup hn _
      linarith [h1, h0]
  have fb : ∃ K δ, 0 < δ ∧ ∀ t, 0 < t → t ≤ δ → f t ≤ K * t := by
    obtain ⟨K, δ, hδ, hK⟩ := hb
    refine ⟨K, min δ 1, lt_min hδ one_pos, fun t ht htd => ?_⟩
    show L.arcChord ax hup hn (min t 1) ≤ K * t
    rw [min_eq_left (_root_.le_trans htd (min_le_right _ _))]
    exact hK t ht (_root_.le_trans htd (min_le_left _ _))
  obtain ⟨bdd, lim⟩ := kappa_limit fpos fadd fsub fb
  refine ⟨fun x hx hx1 => ?_, fun ε hε => ?_⟩
  · have := le_csSup bdd ⟨x, hx, rfl⟩
    rw [show f x = L.arcChord ax hup hn x by
      show L.arcChord ax hup hn (min x 1) = _
      rw [min_eq_left hx1]] at this
    exact this
  · obtain ⟨η, hη, h⟩ := lim ε hε
    refine ⟨min η 1, lt_min hη one_pos, fun x hx hxη => ?_⟩
    have := h x hx (lt_of_lt_of_le hxη (min_le_left _ _))
    have hx1 : x ≤ 1 := (lt_of_lt_of_le hxη (min_le_right _ _)).le
    rw [show f x = L.arcChord ax hup hn x by
      show L.arcChord ax hup hn (min x 1) = _
      rw [min_eq_left hx1]] at this
    exact this

/-! ### Rectification, stage 6c: straight chords from arcs, and frames on any L-line -/

/-- **A straight chord is the chord of its own arc**: laid on L (`chordPt`), a chord xy within
the unit has the arc `chordAlen x y`, and xy = arcChord(chordAlen x y). -/
theorem chord_arc (hc : L.ArcCont ax hup hn) {X Y : P} (h : G.Le X Y L.A L.E) :
    (L.amFrame ax).len ax X Y = L.arcChord ax hup hn (L.chordAlen ax hup hn X Y) := by
  obtain ⟨sZ, cZ⟩ := L.chordPt_spec ax hup hn X Y
  have hZE : G.Le L.A (L.chordPt ax hup hn X Y) L.A L.E :=
    le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h (cong_symm ax.h1 ax.h2 cZ) (cong_refl ax.h1 ax.h2 _ _)
  show _ = L.arcChord ax hup hn (L.alen ax hup hn (L.chordPt ax hup hn X Y))
  rw [L.arcChord_spec ax hup hn hc sZ hZE]
  exact (L.amFrame ax).len_cong ax (cong_symm ax.h1 ax.h2 cZ)

include hup hn in
/-- **A frame on any L-line**: for a point y of F(a, m) off am, in a plane through am, an L-frame
with origin a, axis am, that plane, y on its side, and unit ≡ the unit of L₀ (`chord_point`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem frame_on (L0 : G.LFrame) {A M P0 Q0 Y : P} (hPQ : P0 ≠ Q0) (hA0 : G.Cong A P0 A Q0)
    (hM0 : G.Cong M P0 M Q0) (hY0 : G.Cong Y P0 Y Q0) (fY : G.FSurf A M Y)
    (nY : ¬ G.Col A M Y) :
    ∃ Lf : G.LFrame, Lf.A = A ∧ Lf.M = M ∧ Lf.P0 = P0 ∧ Lf.Q0 = Q0 ∧ Lf.Side Y ∧
      G.Cong L0.A L0.E Lf.A Lf.E := by
  obtain ⟨E, hE0, oE, ⟨NE, cE⟩, eE⟩ := chord_point ax hup hn hA0 hM0 hY0 nY (Ne.symm L0.hEA)
  have hAM : A ≠ M := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nY
  obtain ⟨_, -, tE⟩ := id oE
  have hEA : E ≠ A := fun e => tE.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  let Lf : G.LFrame := ⟨A, M, P0, Q0, E, hPQ, hAM, hA0, hM0, ⟨Or.inr ⟨NE, cE⟩, hE0⟩, hEA⟩
  have sY : Lf.Side Y := ⟨⟨fY, hY0⟩, Or.inr (os_symm oE)⟩
  exact ⟨Lf, rfl, rfl, rfl, rfl, sY, cong_symm ax.h1 ax.h2 eE⟩


/-- **Arcs add along any L-line**, measured in L₀ (`alen_add` in a frame on that line whose unit
is congruent to L₀'s, `alen_chord`): for d before y on the frame's side,
arc(a y) = arc(a d) + arc(d y). -/
theorem chordAlen_split (L0 Lf : G.LFrame) (e : G.Cong L0.A L0.E Lf.A Lf.E) {D Y : P}
    (sD : Lf.Side D) (sY : Lf.Side Y) (hDY : G.Le Lf.A D Lf.A Y) (hYE : G.Le Lf.A Y Lf.A Lf.E) :
    L0.chordAlen ax hup hn Lf.A Y = L0.chordAlen ax hup hn Lf.A D + L0.chordAlen ax hup hn D Y := by
  obtain ⟨sR, cR⟩ := Lf.chordPt_spec ax hup hn D Y
  have add := Lf.alen_add ax hup hn sD sY sR hDY (cong_symm ax.h1 ax.h2 cR) hYE
  rw [L0.alen_chord ax hup hn Lf e sY, L0.alen_chord ax hup hn Lf e sD,
    L0.alen_chord ax hup hn Lf e sR, L0.chordAlen_congr ax hup hn cR] at add
  exact add


/-! ### Rectification, stage 6d: points of a circle at small chords, and small chords have small arcs -/

include hup hn in
/-- **A second point of the circle as near as we like**: for b₁ ⊥ am at a and ε > 0, a point b₂
of the circle about am through b₁ (in the plane normal to am at a) with b₁b₂ ≤ ε, off the line
ab₁ — over the perpendicular b₁x of length ε/2 (len_tri twice).
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem circle_pt_near (Fr : G.Frame) {A M M2 B1 : P} (mM : G.Midpoint A M M2)
    (pB1 : G.Per M A B1) (hB1 : B1 ≠ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ B2, G.Per M A B2 ∧ G.Cong A B2 A B1 ∧ ¬ G.Col B1 A B2 ∧ Fr.len ax B1 B2 ≤ ε := by
  have inN : ∀ {U : P}, G.Per M A U → G.Cong U M U M2 := fun p => by
    obtain ⟨M3, mM3, c⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mM3 mM] at c
    exact c
  have pAA : G.Per M A A := ⟨A, ⟨bet_trivial ax.h3 ax.h4 A A, cong_refl ax.h1 ax.h2 A A⟩,
    cong_refl ax.h1 ax.h2 M A⟩
  have hAB : A ≠ B1 := Ne.symm hB1
  obtain ⟨V0, hV0, pB1V, pMV⟩ := hn A B1 M
  have nV : ¬ G.Col B1 A V0 := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB1V k).elim hB1 hV0
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nV
  obtain ⟨_, -, tQ⟩ := id oQ
  have hQB : Q ≠ B1 := fun e => tQ.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have hQπ := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Ne.symm hAB) (inN pB1) (inN pAA) (inN pMV) (os_symm oQ)
  obtain ⟨R, -, hR⟩ := Fr.len_surj ax (by linarith : (0 : ℝ) ≤ ε / 2)
  have hOR : Fr.O ≠ R := fun e => by
    rw [← e, Fr.len_self ax] at hR
    linarith [hR, hε]
  obtain ⟨X, oX, eX⟩ := ray_pt ax hQB hOR
  have lX : Fr.len ax B1 X = ε / 2 := (Fr.len_cong ax eX).trans hR
  have hXπ := in_of_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oX (inN pB1) hQπ
  have nX : ¬ G.Col B1 A X := fun k => tQ.1
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm oX.1) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
      (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX))
  have hXA : X ≠ A := fun e => nX (by rw [e]; exact Or.inl (bet_trivial ax.h3 ax.h4 _ _))
  obtain ⟨B2, oB2, eB2⟩ := ray_pt ax hXA hAB
  have hB2π := in_of_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oB2 (inN pAA) hXπ
  have pB2 : G.Per M A B2 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ⟨M2, mM, hB2π⟩
  have nB2 : ¬ G.Col B1 A B2 := fun k => nX (col_swap ax.h3 ax.h4 ax.h6 ax.h7
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm oB2.1) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
      (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)))) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oB2)))
  refine ⟨B2, pB2, eB2, nB2, ?_⟩
  -- |xb₂| ≤ ε/2: b₂ is on the ray ax at distance ab₁
  have lB2 : Fr.len ax A B2 = Fr.len ax A B1 := Fr.len_cong ax eB2
  have t1 := len_tri ax hup hn Fr A B1 X
  have t2 := len_tri ax hup hn Fr A X B1
  have xb : Fr.len ax X B2 ≤ ε / 2 := by
    rcases oB2.2.2 with b | b
    · -- a b₂ x
      have a := Fr.len_add ax b
      rw [Fr.len_comm ax X B2]
      linarith [a, t1, lX, lB2]
    · -- a x b₂
      have a := Fr.len_add ax b
      rw [Fr.len_comm ax X B1] at t2
      linarith [a, t2, lX, lB2]
  have t3 := len_tri ax hup hn Fr B1 X B2
  linarith [t3, lX, xb]

/-- **Small chords have small arcs** (within the unit arc): for η > 0 there is δ > 0 such that a
point of L whose chord from a is shorter than δ has arc measure below η. -/
theorem arc_small (hc : L.ArcCont ax hup hn) (Fr : G.Frame) {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ X, L.Side X → G.Le L.A X L.A L.E → Fr.len ax L.A X < δ →
      L.alen ax hup hn X < η := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / η) (by norm_num : (1 : ℝ) < 2)
  have p : (0 : ℝ) < 2 ^ m := by positivity
  have h1 : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_two_pow
  have ag := L.alen_grad ax hup hn h1
  have hg : L.g ax hup hn m 1 ≠ L.A := fun e => by
    rw [e, L.alen_A ax hup hn] at ag
    have : (0 : ℝ) < (1 : ℕ) / 2 ^ m := by push_cast; positivity
    linarith [ag, this]
  refine ⟨Fr.len ax L.A (L.g ax hup hn m 1), Fr.len_pos ax (Ne.symm hg), fun X sX hX lt => ?_⟩
  by_contra hge
  have hge' : 1 / 2 ^ m ≤ L.alen ax hup hn X := by
    have : 1 / 2 ^ m < η := by
      rw [div_lt_iff₀ p]
      have := (div_lt_iff₀ hη).mp hm
      linarith [this]
    linarith [not_lt.mp hge, this]
  have le := L.chord_le_of_alen ax hup hn hc Fr (L.grad_side ax hup hn m 1) sX
    (L.grad_le_unit ax hup hn m 1 h1) hX (by rw [ag]; push_cast; exact hge')
  linarith [le, lt]


/-! ### Rectification, stage 6e: §25 compares any two right triangles with one angle -/

/-- **The foot of the apex on the base of an isosceles triangle**: for ab₁ ≅ ab₂ off a line and k
the midpoint of b₁b₂, the angle akb₁ is right, and k is neither a nor b₁.  Footprint: A1–A7. -/
theorem iso_mid {A B1 B2 K : P} (mK : G.Midpoint K B1 B2) (eB : G.Cong A B1 A B2)
    (nB : ¬ G.Col B1 A B2) : G.Per A K B1 ∧ A ≠ K ∧ B1 ≠ K := by
  refine ⟨⟨B2, mK, eB⟩, fun e => nB (by rw [e]; exact Or.inl mK.1), fun e => nB ?_⟩
  have c := mK.2
  rw [← e] at c
  have e2 : B1 = B2 := ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c)
  rw [← e2]
  exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))

include hup hn in
/-- **§25: equal angles have equal sines**, for any two right triangles abc (right at b) and
a₂b₂c₂ (right at b₂) with cab = c₂a₂b₂ and any circles about their vertices (`CircFig`):
○bc : ○ac = ○b₂c₂ : ○a₂c₂, the L-radii in one frame.  Bolyai's figure for abc (`bolyai_25_ratio`)
gives a right L-triangle with the angle cab; §25 for a₂b₂c₂ (`bolyai_25_circ`) measured against
it, and `circ_rot` carries the figure's L-radii to the given circles.
Footprint: A1–A8, A11, `Upper3`, `Normal3`, S and arc continuity. -/
theorem bolyai_25_eq (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (L0 : G.LFrame) {A B C M1 N1 E D A2 B2 C2 M2 N2 E2 D2 : P}
    (rB : G.Per A B C) (hAB : A ≠ B) (hCB : C ≠ B) (fA : G.CircFig A M1 C E)
    (fB : G.CircFig B N1 C D) (rB2 : G.Per A2 B2 C2) (hAB2 : A2 ≠ B2) (hCB2 : C2 ≠ B2)
    (fA2 : G.CircFig A2 M2 C2 E2) (fB2 : G.CircFig B2 N2 C2 D2) (ang : G.CongA C A B C2 A2 B2)
    (uE : G.Le E C L0.A L0.E) (uD : G.Le D C L0.A L0.E) (uE2 : G.Le E2 C2 L0.A L0.E)
    (uD2 : G.Le D2 C2 L0.A L0.E) :
    L0.chordAlen ax hup hn D2 C2 * L0.chordAlen ax hup hn E C =
      L0.chordAlen ax hup hn D C * L0.chordAlen ax hup hn E2 C2 := by
  have hCA : C ≠ A := fun e => by
    rw [e] at rB
    exact hAB (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 rB)
  obtain ⟨M, hMA, pBM, pCM⟩ := hn A B C
  have pMB := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pBM
  have pMC := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pCM
  have nB : ¬ G.Col A M B := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMB (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hMA (fun e => hAB e.symm)
  have nC : ¬ G.Col A M C := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMC (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hMA hCA
  obtain ⟨N, pB⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nB
  obtain ⟨Pc, pC⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nC
  obtain ⟨P0, Q0, hPQ, hA0, hM0, hB0⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M B
  obtain ⟨D0, E0, fA0, fB0, ⟨W, P3, Q3, Y, Z, t, a0⟩, -⟩ := bolyai_25_ratio ax hup hn hS hArc L0
    hPQ hA0 hM0 hB0 rB hAB hCB pMB pMC hMA pB pC
  have eE := circ_rot ax hup hn fA fA0
  have eD := circ_rot ax hup hn fB fB0
  have r := bolyai_25_circ ax hup hn hS hArc L0 rB2 hAB2 hCB2 fA2 fB2 t
    (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 ang) (conga_symm ax.h1 ax.h2 a0)) uE2 uD2
    (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 uE eE (cong_refl ax.h1 ax.h2 _ _)) (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 uD eD (cong_refl ax.h1 ax.h2 _ _))
  rw [L0.chordAlen_congr ax hup hn eE, L0.chordAlen_congr ax hup hn eD]
  exact r.symm

include hup hn in
/-- **Half-sides of polygons with one angle** (the step to §27): for isosceles triangles ab₁b₂
and a₂c₁c₂ with midpoints k, k₂ of the bases and equal half-angles b₁ak = c₁a₂k₂, and circles about
a, k, a₂, k₂ (`CircFig`; on Bolyai's F these are the L-radius eb₁ and the half L-side db₁):
db₁ : eb₁ = d₂c₁ : e₂c₁.  The triangles akb₁, a₂k₂c₁ are right at k, k₂ (`iso_mid`), so §25
applies (`bolyai_25_eq`).  Footprint: A1–A8, A11, `Upper3`, `Normal3`, S and arc continuity. -/
theorem half_side_ratio (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (L0 : G.LFrame) {A M N B1 B2 K E D A2 M2 N2 C1 C2 K2 E2 D2 : P}
    (mK : G.Midpoint K B1 B2) (eB : G.Cong A B1 A B2) (nB : ¬ G.Col B1 A B2)
    (mK2 : G.Midpoint K2 C1 C2) (eC : G.Cong A2 C1 A2 C2) (nC : ¬ G.Col C1 A2 C2)
    (fA : G.CircFig A M B1 E) (fK : G.CircFig K N B1 D) (fA2 : G.CircFig A2 M2 C1 E2)
    (fK2 : G.CircFig K2 N2 C1 D2) (ang : G.CongA B1 A K C1 A2 K2)
    (uE : G.Le E B1 L0.A L0.E) (uD : G.Le D B1 L0.A L0.E) (uE2 : G.Le E2 C1 L0.A L0.E)
    (uD2 : G.Le D2 C1 L0.A L0.E) :
    L0.chordAlen ax hup hn D2 C1 * L0.chordAlen ax hup hn E B1 =
      L0.chordAlen ax hup hn D B1 * L0.chordAlen ax hup hn E2 C1 := by
  obtain ⟨r1, a1, b1⟩ := iso_mid ax mK eB nB
  obtain ⟨r2, a2, b2⟩ := iso_mid ax mK2 eC nC
  exact bolyai_25_eq ax hup hn hS hArc L0 r1 a1 b1 fA fK r2 a2 b2 fA2 fK2 ang uE uD uE2 uD2


/-! ### Rectification, stage 6f: a polygon side is twice its half on F -/

include hup hn in
/-- **The arc midpoint comes first**: for x ≠ a on e's side and h on e's side with ha ≡ hx,
ah ≤ ax.  Were ax < ah, the chord from the far end h would shrink: hx < ha (`far_chord_lt`). -/
theorem amid_le {X H : P} (sX : L.Side X) (sH : L.Side H) (hXA : X ≠ L.A)
    (e : G.Cong H L.A H X) : G.Le L.A H L.A X := by
  have sA : L.Side L.A := ⟨L.A_L, Or.inl rfl⟩
  rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A H L.A X with h | h
  · exact h
  · by_cases c : G.Cong L.A X L.A H
    · have xe := L.side_cong_eq ax hup hn sX sH c
      rw [xe] at h ⊢
      exact h
    · have l0 : G.Lt L.A L.A L.A X := ⟨le_zero ax.h3 ax.h4 ax.h6 ax.h7 _ _ _,
        fun k => hXA (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 k)).symm⟩
      have f := L.far_chord_lt ax hup hn sA sX sH l0 ⟨h, c⟩
      exact absurd (cong_symm ax.h1 ax.h2 e) f.2

/-- **An arc is twice its half**: for x ≠ a on e's side, within the unit, and its arc midpoint h
(ha ≡ hx), alen x = 2 · alen h (`amid_le`, `alen_add` with hx ≡ ah). -/
theorem alen_double {X H : P} (sX : L.Side X) (sH : L.Side H) (hXA : X ≠ L.A)
    (e : G.Cong H L.A H X) (hXE : G.Le L.A X L.A L.E) :
    L.alen ax hup hn X = 2 * L.alen ax hup hn H := by
  have a := L.alen_add ax hup hn sH sX sH (L.amid_le ax hup hn sX sH hXA e)
    (cong_right_comm ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 e)) hXE
  linarith [a]

/-- `alen_double` measured in L₀, on a frame whose unit is congruent to L₀'s (`alen_chord`). -/
theorem chordAlen_double (L0 Lf : G.LFrame) (e : G.Cong L0.A L0.E Lf.A Lf.E) {X H : P}
    (sX : Lf.Side X) (sH : Lf.Side H) (hXA : X ≠ Lf.A) (c : G.Cong H Lf.A H X)
    (hXE : G.Le Lf.A X Lf.A Lf.E) :
    L0.chordAlen ax hup hn Lf.A X = 2 * L0.chordAlen ax hup hn Lf.A H := by
  have d := Lf.alen_double ax hup hn sX sH hXA c hXE
  rw [L0.alen_chord ax hup hn Lf e sX, L0.alen_chord ax hup hn Lf e sH] at d
  exact d

include hup hn in
/-- **A side of a polygon on F, and its half**: for a circle about am through b₁ (`CircFig`,
F through b₁ with axis b₁p ∥ am), b₂ on it with ab₁ ≡ ab₂ off the line ab₁, and k the midpoint
of b₁b₂: with kn ∥ am, the point d of F on the line kn makes a circle about kn through b₁
(`CircFig`), and an L-frame on the L-line through b₁ and b₂ (origin b₁, unit ≡ L₀'s) has b₂ and
d on its side, with db₁ ≡ db₂.
- kn lies in the plane bisecting b₁b₂ (`par_in_plane`), and so does d; kn ⊥ kb₁ there.
- kn ∥ b₁p (`bolyai_7_space`), so kn lies in the plane π of b₁, p, b₂ (`par_in_plane`), d with
  it, and d is on k's side of b₁p — b₂'s side (`par_line_os`).
- b₂ is in F: turning F about its axis (`corr_copy3`) at e, the point of F on am, carries b₁ to
  the ray ab₂ (§17, Bolyai's "revolvatur").
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem poly_frame (L0 : G.LFrame) {A M B1 B2 K E : P} (fA : G.CircFig A M B1 E) (hAM : A ≠ M)
    (pB2 : G.Per M A B2) (eB : G.Cong A B1 A B2) (nB : ¬ G.Col B1 A B2)
    (mK : G.Midpoint K B1 B2) :
    ∃ N D, ∃ Lf : G.LFrame, G.CircFig K N B1 D ∧ Lf.A = B1 ∧ Lf.Side B2 ∧ Lf.Side D ∧
      G.Cong D B1 D B2 ∧ G.Cong L0.A L0.E Lf.A Lf.E := by
  obtain ⟨pB1, nB1, cE, Pc, pP, fE⟩ := fA
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have hB1B2 : B1 ≠ B2 := fun e => nB (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  obtain ⟨-, hAK, hB1K⟩ := iso_mid ax mK eB nB
  -- the plane β bisecting b₁b₂ holds a, m, k
  have hMβ : G.Cong M B1 M B2 := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pB1 pB2 (cong_refl ax.h1 ax.h2 M A) eB
  have hKβ : G.Cong K B1 K B2 := cong_left_comm ax.h1 ax.h2 mK.2
  -- k is in the plane normal to am at a
  obtain ⟨M2, mM⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A M
  have inN : ∀ {U : P}, G.Per M A U → G.Cong U M U M2 := fun p => by
    obtain ⟨M3, mM3, c⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mM3 mM] at c
    exact c
  have cB : G.Col B1 B2 K := Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mK.1))
  have pMK : G.Per M A K := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    ⟨M2, mM, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cB hB1B2 (inN pB1) (inN pB2)⟩
  have nK : ¬ G.Col A M K := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMK (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim (fun e => hAM e.symm) (fun e => hAK e.symm)
  obtain ⟨N, pN⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nK
  have hKN : K ≠ N := Ne.symm pN.2.1
  have hNβ : G.Cong N B1 N B2 := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 eB hMβ hKβ pN
  have nKNB1 : ¬ G.Col K N B1 := fun k => hB1B2
    (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hKN hKβ hNβ)))
  -- the plane π of b₁, p, b₂
  obtain ⟨P1, Q1, hPQ1, hB1π, hPcπ, hB2π⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn B1 Pc B2
  have hKπ : G.Cong K P1 K Q1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cB hB1B2 hB1π hB2π
  have pKB : G.BolyaiPar K N B1 Pc := bolyai_7_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pN pP nKNB1
  have hNπ : G.Cong N P1 N Q1 := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hB1π hPcπ hKπ pKB
  have pBK : G.BolyaiPar B1 Pc K N := par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ1 hB1π hPcπ hKπ pKB
  -- d: the point of F on the line kn
  obtain ⟨⟨D, cD, fD⟩, -⟩ := bolyai_11 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pKB
  have hDπ : G.Cong D P1 D Q1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cD hKN hKπ hNπ
  have hDβ : G.Cong D B1 D B2 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cD hKN hKβ hNβ
  have fK : G.CircFig K N B1 D := ⟨⟨B2, mK, hNβ⟩, nKNB1, cD, Pc, pBK, fD⟩
  -- b₂ is in F
  have fB2 : G.FSurf B1 Pc B2 := by
    rcases fE with eE | ⟨Nx, cEN⟩
    · rw [eE] at cE
      exact absurd cE nB1
    obtain ⟨P2, Q2, hPQ2, hA2, hM2, hB12⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M B1
    have pAM : G.BolyaiPar A M B1 Pc := par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ2 hA2 hM2 hB12 pP
    obtain ⟨S, cS, pES⟩ := par_on_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pAM cE
    have oNS := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn cEN.1 pES
    have cB1 : G.Corr B1 Pc E S := corr_out ax (corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cEN) oNS
    have hES : E ≠ S := Ne.symm pES.2.1
    have cAMA : G.Col A M A := Or.inr (Or.inl (bt _ _))
    have cAMM : G.Col A M M := Or.inl (bt _ _)
    have cESA : G.Col E S A := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM cE cS cAMA
    have cESM : G.Col E S M := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM cE cS cAMM
    have onAM : ∀ U, G.Col E S U → G.Col A M U := fun U c => col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hES cESA cESM c
    have hB2A : B2 ≠ A := fun e => nB (by rw [e]; exact Or.inl (bt _ _))
    obtain ⟨Y', N', oY, eY, cY⟩ := corr_copy3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn cB1 cESA
      (fun U c => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB1 (Ne.symm hAM) (onAM U c))
      (fun U c => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB2 (Ne.symm hAM) (onAM U c)) hB2A
    have eqY : Y' = B2 := out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oY (cong_trans ax.h1 ax.h2 eY eB)
    rw [eqY] at cY
    exact (bolyai_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cB1 B2).1 (Or.inr ⟨N', cY⟩)
  have nY : ¬ G.Col B1 Pc B2 := fun k => by
    have c1 : G.Col B1 B2 Pc := col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
    have c2 : G.Col B1 Pc K := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hB1B2 (Or.inr (Or.inl (bt _ _))) c1 cB
    exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 hKπ hNπ hB1π pBK c2 (Or.inr (Or.inl (bt _ _)))
  obtain ⟨Lf, eA, eM, eP, eQ, sB2, eU⟩ := frame_on ax hup hn L0 hPQ1 hB1π hPcπ hB2π fB2 nY
  have oKD : G.OS B1 Pc K D := par_line_os ax hup hPQ1 hB1π hPcπ hKπ pKB cD
  have oDB2 : G.OS B1 Pc D B2 := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oKD) (Or.inr (Or.inl (bt _ _)))
    ⟨Ne.symm hB1K, Ne.symm hB1B2, Or.inl mK.1⟩
  have sD : Lf.Side D := by
    have s2 := sB2.2
    rw [eA, eM] at s2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [eA, eM]; exact fD
    · rw [eP, eQ]; exact hDπ
    · rw [eA, eM]
      rcases s2 with e | o
      · exact absurd e.symm hB1B2
      · exact Or.inr (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o (os_symm oDB2))
  exact ⟨N, D, Lf, fK, eA, sB2, sD, hDβ, eU⟩

include hup hn in
/-- **A polygon side on F is twice the L-radius of its half**: in the figure of `poly_frame`,
with b₁b₂ within L₀'s unit, the L-arc b₁b₂ is twice the L-radius db₁ of the circle about kn
through b₁ (`chordAlen_double`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem poly_half (L0 : G.LFrame) {A M B1 B2 K E : P} (fA : G.CircFig A M B1 E) (hAM : A ≠ M)
    (pB2 : G.Per M A B2) (eB : G.Cong A B1 A B2) (nB : ¬ G.Col B1 A B2)
    (mK : G.Midpoint K B1 B2) (uB : G.Le B1 B2 L0.A L0.E) :
    ∃ N D, G.CircFig K N B1 D ∧ G.Le D B1 L0.A L0.E ∧
      L0.chordAlen ax hup hn B1 B2 = 2 * L0.chordAlen ax hup hn D B1 := by
  obtain ⟨N, D, Lf, fK, eA, sB2, sD, cD, eU⟩ := poly_frame ax hup hn L0 fA hAM pB2 eB nB mK
  have hB1B2 : B1 ≠ B2 := fun e => nB (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have uB' : G.Le B1 B2 Lf.A Lf.E := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 uB (cong_refl ax.h1 ax.h2 _ _) eU
  rw [← eA] at hB1B2 cD uB'
  have d := chordAlen_double ax hup hn L0 Lf eU sB2 sD (Ne.symm hB1B2) cD uB'
  have le := Lf.amid_le ax hup hn sB2 sD (Ne.symm hB1B2) cD
  have uD : G.Le Lf.A D L0.A L0.E := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 le uB') (cong_refl ax.h1 ax.h2 _ _)
    (cong_symm ax.h1 ax.h2 eU)
  rw [eA] at d uD
  refine ⟨N, D, fK, le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 uD
    (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 B1 D)) (cong_refl ax.h1 ax.h2 _ _), ?_⟩
  rw [d, L0.chordAlen_congr ax hup hn (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 B1 D))]


/-! ### Rectification, stage 6g: the half-angle at e, and one polygon side of each circle -/

include hup hn in
/-- **The half-angle carries over to e** (§27): in the figure of `revol_pair` — b₁b₂ on the
circle about am at a, the Saccheri quadrilateral b₁b₂d₂d₁, e the common foot of d₁, d₂ on am —
with k, k′ the midpoints of b₁b₂ and d₁d₂: b₁ak ≡ d₁ek′, and ek′ ⊥ am.
- k′ lies in the plane β bisecting b₁b₂: the diagonals b₁d₂, b₂d₁ are equal (`l10_12`), so the
  five-segment theorem (`ifsc`) gives k′b₁ ≡ k′b₂.
- k and k′ lie on one side of the plane π₂ of a, m, b₂ — k beyond b₂ from b₁, b₁ and d₁ on one
  side (`os_osp`), k′ beyond d₂ from d₁ — so on one side of am in β (`osp_not_tsp`).
- ek′ ⊥ am, as ed₁ and ed₂ are (`plane_col` in the plane normal at e); then `dihedral_move`.
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem revol_half {A M B1 B2 D1 D2 E K K' : P} (hAM : A ≠ M) (pB1 : G.Per M A B1)
    (pB2 : G.Per M A B2) (eB : G.Cong A B1 A B2) (nB : ¬ G.Col B1 A B2)
    (mK : G.Midpoint K B1 B2) (sq : G.Saccheri B1 B2 D2 D1) (oD1 : G.OS A M B1 D1)
    (oD2 : G.OS A M B2 D2) (cE : G.Col A M E) (fE : ∀ U, G.Col A M U → G.Per U E D1)
    (fE2 : ∀ U, G.Col A M U → G.Per U E D2) (mK' : G.Midpoint K' D1 D2) :
    G.CongA B1 A K D1 E K' ∧ ¬ G.Col A M K' ∧ (∀ U, G.Col A M U → G.Per U E K') ∧ D1 ≠ D2 := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have hB1B2 : B1 ≠ B2 := fun e => nB (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  have hB1A : B1 ≠ A := fun e => nB (by rw [e]; exact Or.inr (Or.inr (bt _ _)))
  have hB2A : B2 ≠ A := fun e => nB (by rw [e]; exact Or.inl (bt _ _))
  obtain ⟨-, hAK, -⟩ := iso_mid ax mK eB nB
  -- the plane β bisecting b₁b₂ holds a, m, k and k′
  have hMβ : G.Cong M B1 M B2 := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pB1 pB2 (cong_refl ax.h1 ax.h2 M A) eB
  have hKβ : G.Cong K B1 K B2 := cong_left_comm ax.h1 ax.h2 mK.2
  obtain ⟨pD1B, pD2B, eL, -⟩ := sq
  have diag : G.Cong B1 D2 B2 D1 := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pD2B (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pD1B)
    (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 B1 B2)) (cong_symm ax.h1 ax.h2 eL)
  have hK'β : G.Cong K' B1 K' B2 := ifsc ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 mK'.1 (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mK'.1)
    (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 D1 D2))
    (cong_right_comm ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 mK'.2)) (cong_comm ax.h1 ax.h2 eL)
    (cong_comm ax.h1 ax.h2 diag)
  -- the plane normal to am at a
  obtain ⟨M2, mM⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A M
  have inN : ∀ {U : P}, G.Per M A U → G.Cong U M U M2 := fun p => by
    obtain ⟨M3, mM3, c⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mM3 mM] at c
    exact c
  have pAA : G.Per M A A := ⟨A, ⟨bt A A, cong_refl ax.h1 ax.h2 A A⟩, cong_refl ax.h1 ax.h2 M A⟩
  have hMM2 : M ≠ M2 := fun e => by
    have b := mM.1
    rw [← e] at b
    exact hAM (ax.h6 _ _ b).symm
  have nM : ¬ G.Cong M M M M2 := fun c => hMM2 (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c))
  have cB : G.Col B1 B2 K := Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mK.1))
  have pMK : G.Per M A K := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    ⟨M2, mM, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cB hB1B2 (inN pB1) (inN pB2)⟩
  -- the plane π₂ of a, m, b₂
  obtain ⟨R2, S2, hRS2, hA2, hM2, hB22⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M B2
  have nB1 : ¬ G.Cong B1 R2 B1 S2 := fun k => nB (col_rot (col_rot
    (plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS2 (inN pAA) (inN pB2) (inN pB1) hA2 hB22 k hM2 nM)))
  have offP : ∀ {X Y : P}, G.OS A M X Y → G.Cong Y R2 Y S2 → G.Cong X R2 X S2 := fun {X Y} o hY => by
    obtain ⟨R, tX, tY⟩ := o
    obtain ⟨nY0, nR, T, cT, bT⟩ := tY
    have hT := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT hAM hA2 hM2
    have hYT : Y ≠ T := fun e => nY0 (by rw [e]; exact cT)
    have hR := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bT : G.Col Y T R) hYT hY hT
    obtain ⟨-, -, T1, cT1, bT1⟩ := tX
    have hT1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT1 hAM hA2 hM2
    have hRT1 : R ≠ T1 := fun e => nR (by rw [e]; exact cT1)
    exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bT1) : G.Col R T1 X) hRT1 hR hT1
  have hD2p : G.Cong D2 R2 D2 S2 := offP (os_symm oD2) hB22
  have nD1 : ¬ G.Cong D1 R2 D1 S2 := fun k => nB1 (offP oD1 k)
  have hD12 : D1 ≠ D2 := fun e => nD1 (by rw [e]; exact hD2p)
  -- sides of π₂
  have ospOut : ∀ {X Y R : P}, ¬ G.Cong X R2 X S2 → G.Cong R R2 R S2 → G.Out R Y X →
      G.OSP R2 S2 Y X := fun {X Y R} nX hR o => by
    obtain ⟨Z, mZ⟩ := reflect_exists ax.h1 ax.h2 ax.h4 R X
    have hZR : Z ≠ R := fun e => by
      rw [e] at mZ
      exact o.2.1 (ax.h3 _ _ _ mZ.2)
    have nZ : ¬ G.Cong Z R2 Z S2 := fun k =>
      nX (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mZ.1) : G.Col Z R X) hZR k hR)
    have t : G.TSP R2 S2 X Z := ⟨nX, nZ, R, hR, mZ.1⟩
    exact ⟨Z, tsp_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t hR o, t⟩
  have hK'D2 : K' ≠ D2 := fun e => hD12 (by rw [e] at mK'; exact ax.h3 _ _ _ mK'.2)
  have oK' : G.OSP R2 S2 K' D1 := ospOut nD1 hD2p ⟨hK'D2, hD12, Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mK'.1)⟩
  have hKB2 : K ≠ B2 := fun e => hB1B2 (by rw [e] at mK; exact ax.h3 _ _ _ mK.2)
  have oK : G.OSP R2 S2 K B1 := ospOut nB1 hB22 ⟨hKB2, hB1B2, Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mK.1)⟩
  have nAMB2 : ¬ G.Col A M B2 := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB2 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim (fun e => hAM e.symm) hB2A
  have oB1D1 : G.OSP R2 S2 B1 D1 := os_osp ax hup hn hAM hA2 hM2 nB1 oD1
  obtain ⟨Z', t1, t2⟩ := oK'
  have oKK' : G.OSP R2 S2 K K' := osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hRS2 hA2 hM2 hB22 nAMB2
    (osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hRS2 hA2 hM2 hB22 nAMB2 oK oB1D1) ⟨Z', t2, t1⟩
  obtain ⟨_, ⟨nKp, -⟩, -⟩ := id oK
  have nK'p : ¬ G.Cong K' R2 K' S2 := t1.1
  have nK : ¬ G.Col A M K := fun k => nKp (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hAM hA2 hM2)
  have nK' : ¬ G.Col A M K' := fun k => nK'p (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hAM hA2 hM2)
  have sZ : G.OS A M K K' := by
    rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hB1B2 eB hMβ hKβ hK'β nK nK' with t | o
    · obtain ⟨-, -, T, cT, bT⟩ := t
      exact absurd (⟨nKp, nK'p, T, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT hAM hA2 hM2, bT⟩ : G.TSP R2 S2 K K')
        (osp_not_tsp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hRS2 hA2 hM2 hB22 nAMB2 oKK')
    · exact o
  -- ek′ ⊥ am
  have pK' : ∀ U, G.Col A M U → G.Per U E K' := fun U k => by
    obtain ⟨U2, mU⟩ := reflect_exists ax.h1 ax.h2 ax.h4 E U
    have toU : ∀ {X : P}, G.Per U E X → G.Cong X U X U2 := fun p => by
      obtain ⟨U3, mU3, c⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
      rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mU3 mU] at c
      exact c
    exact per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ⟨U2, mU, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
      (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mK'.1)) : G.Col D1 D2 K') hD12 (toU (fE U k)) (toU (fE2 U k))⟩
  obtain ⟨_, -, nD1c, -⟩ := id oD1
  have hD1E : D1 ≠ E := fun e => nD1c (by rw [e]; exact cE)
  have hK'E : K' ≠ E := fun e => nK' (by rw [e]; exact cE)
  have cAMA : G.Col A M A := Or.inr (Or.inl (bt _ _))
  refine ⟨dihedral_move ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hAM cAMA cE (fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB1 (Ne.symm hAM) k)
    (fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMK (Ne.symm hAM) k) fE pK' hB1A (Ne.symm hAK) hD1E hK'E oD1 sZ,
    nK', pK', hD12⟩

include hup hn in
/-- A circle about am through c (`CircFig`) for any c ⊥ am at a off am (`circ_exists`, with the
axis given).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem circfig_exists {A M C : P} (pC : G.Per M A C) (nC : ¬ G.Col A M C) :
    ∃ E, G.CircFig A M C E := by
  obtain ⟨Pc, pP⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nC
  obtain ⟨R, S, hRS, hAr, hMr, hCr⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M C
  obtain ⟨E, W, cE, hE⟩ := corr_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hRS hAr hMr hCr pP)
  exact ⟨E, pC, nC, cE, Pc, pP, Or.inr ⟨W, hE⟩⟩

include hup hn in
/-- **One side of each circle** (§27): for b₁, b₂ on the circle about am at a and the Saccheri
quadrilateral b₁b₂d₂d₁ over them (feet of d₁, d₂ at e), the L-sides on the two F's are in the
ratio of the L-radii: λ(d₁d₂) · ρ(eb₁) = λ(b₁b₂) · ρ(ed₁), for circles about am (`CircFig`) at a
through b₁ and at e through d₁.  Halve both sides (`poly_half`), carry the half-angle to e
(`revol_half`), and apply §25 (`half_side_ratio`).
Footprint: A1–A8, A11, `Upper3`, `Normal3`, S and arc continuity. -/
theorem poly_ratio (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (L0 : G.LFrame) {A M B1 B2 Eb D1 D2 E M' Ed : P} (fA : G.CircFig A M B1 Eb) (hAM : A ≠ M)
    (pB2 : G.Per M A B2) (eB : G.Cong A B1 A B2) (nB : ¬ G.Col B1 A B2)
    (fD : G.CircFig E M' D1 Ed) (hEM' : E ≠ M') (cM' : G.Col A M M')
    (sq : G.Saccheri B1 B2 D2 D1) (eD : G.Cong E D1 E D2) (oD1 : G.OS A M B1 D1)
    (oD2 : G.OS A M B2 D2) (cE : G.Col A M E) (fE : ∀ U, G.Col A M U → G.Per U E D1)
    (fE2 : ∀ U, G.Col A M U → G.Per U E D2)
    (uB : G.Le B1 B2 L0.A L0.E) (uD : G.Le D1 D2 L0.A L0.E) (uEb : G.Le Eb B1 L0.A L0.E)
    (uEd : G.Le Ed D1 L0.A L0.E) :
    L0.chordAlen ax hup hn D1 D2 * L0.chordAlen ax hup hn Eb B1 =
      L0.chordAlen ax hup hn B1 B2 * L0.chordAlen ax hup hn Ed D1 := by
  obtain ⟨K, mK⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 B1 B2
  obtain ⟨K', mK'⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 D1 D2
  obtain ⟨ang, nK', -, hD12⟩ := revol_half ax hup hn hAM fA.1 pB2 eB nB mK sq oD1 oD2 cE fE fE2 mK'
  have nD : ¬ G.Col D1 E D2 := fun k => by
    rcases l7_20 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k eD with e | m
    · exact hD12 e
    · exact nK' (by rw [← l7_17 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 m mK']; exact cE)
  obtain ⟨N1, Db, fKb, uDb, hb⟩ := poly_half ax hup hn L0 fA hAM pB2 eB nB mK uB
  obtain ⟨N2, Dd, fKd, uDd, hd⟩ := poly_half ax hup hn L0 fD hEM' (fE2 M' cM') eD nD mK' uD
  have r := half_side_ratio ax hup hn hS hArc L0 mK eB nB mK' eD nD fA fKb fD fKd ang uEb uDb uEd uDd
  rw [hb, hd]
  linear_combination 2 * r


/-! ### Rectification, stage 6h: κ is the ratio of the L-radii -/

omit ax in
/-- **Two chords near Γ times their arcs**: if cb, cd lie within (1 − t)Γ and Γ times their
arcs lb > 0 and ld = r·lb, then cd / cb is within 2rt of r (for 0 < t ≤ ½). -/
theorem quot_near {Γ r t lb ld cb cd : ℝ} (hΓ : 0 < Γ) (hr : 0 < r) (ht : 0 < t) (ht2 : t ≤ 1 / 2)
    (hlb : 0 < lb) (hld : ld = r * lb) (qb1 : (Γ - t * Γ) * lb < cb) (qb2 : cb ≤ Γ * lb)
    (qd1 : (Γ - t * Γ) * ld < cd) (qd2 : cd ≤ Γ * ld) : |cd / cb - r| ≤ 2 * r * t := by
  have pΓl : 0 < Γ * lb := mul_pos hΓ hlb
  have h3 : Γ * lb ≤ 2 * cb := by
    have := mul_le_mul_of_nonneg_right ht2 pΓl.le
    nlinarith [this]
  have hcb : 0 < cb := by linarith [h3, pΓl]
  have a1 := mul_lt_mul_of_pos_left qb1 hr
  have a2 := mul_le_mul_of_nonneg_left qb2 hr.le
  rw [hld] at qd1 qd2
  have h1 : cd - r * cb ≤ r * t * (Γ * lb) := by nlinarith [a1, qd2]
  have h2 : -(r * t * (Γ * lb)) ≤ cd - r * cb := by nlinarith [a2, qd1]
  have h4 : r * t * (Γ * lb) ≤ r * t * (2 * cb) :=
    mul_le_mul_of_nonneg_left h3 (mul_pos hr ht).le
  have e : cd / cb - r = (cd - r * cb) / cb := by
    rw [sub_div, mul_div_assoc, div_self hcb.ne', mul_one]
  rw [e, abs_div, abs_of_pos hcb, div_le_iff₀ hcb, abs_le]
  constructor <;> nlinarith [h1, h2, h4]

include hup hn in
/-- **κ = ρ(ed₁) : ρ(eb₁)** (§27, the limit): the ratio κ of the equidistant curve over b₁d₁
to its base is the ratio of the L-radii of the circles at e through d₁ and at a through b₁.
Lengths are in the unit of L₀'s axis; for a small chord c = b₁b₂ (`circle_pt_near`), the arcs
λ_b, λ_d = (ρ_d / ρ_b) λ_b are small (`arc_small`, `poly_ratio`), c = chord(λ_b) and
S(c) = chord(λ_d) (`chord_arc`, `summitLen_spec`), and chord(x)/x → Γ > 0 (`arcGamma_spec`), so
S(c)/c → ρ_d/ρ_b (`quot_near`); and S(c)/c → κ (`kappa_spec`).
Footprint: A1–A8, A11, `Upper3`, `Normal3`, S, arc continuity, the chord bound and the summit
bound. -/
theorem kappa_ratio (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (L0 : G.LFrame) (hcb : L0.ChordBound ax hup hn) {A M B1 D1 E Eb M' Ed : P} (hAM : A ≠ M)
    (fA : G.CircFig A M B1 Eb) (hB1 : B1 ≠ A) (pD1 : G.Per A B1 D1) (oD1 : G.OS A B1 M D1)
    (cE : G.Col A M E) (fE : ∀ U, G.Col A M U → G.Per U E D1) (fD : G.CircFig E M' D1 Ed)
    (hEM' : E ≠ M') (cM' : G.Col A M M') (hsb : SummitBound ax (L0.amFrame ax) B1 D1)
    (uEb : G.Le Eb B1 L0.A L0.E) (uEd : G.Le Ed D1 L0.A L0.E) :
    kappa ax (L0.amFrame ax) B1 D1 * L0.chordAlen ax hup hn Eb B1 =
      L0.chordAlen ax hup hn Ed D1 := by
  have hc := hArc L0
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  obtain ⟨_, -, nD1c, -⟩ := id oD1
  have hB1D1 : B1 ≠ D1 := fun e => nD1c (by rw [← e]; exact Or.inl (bt _ _))
  obtain ⟨ks1, ks2⟩ := kappa_spec ax hup hn (L0.amFrame ax) hB1D1 hsb
  have hk1 := one_le_kappa ax hup hn (L0.amFrame ax) hB1D1 hsb
  set κ := kappa ax (L0.amFrame ax) B1 D1
  have hρb : 0 < L0.chordAlen ax hup hn Eb B1 :=
    L0.chordAlen_pos ax hup hn hc (fun e => fA.2.1 (by rw [← e]; exact fA.2.2.1))
  have hρd : 0 < L0.chordAlen ax hup hn Ed D1 :=
    L0.chordAlen_pos ax hup hn hc (fun e => fD.2.1 (by rw [← e]; exact fD.2.2.1))
  set ρb := L0.chordAlen ax hup hn Eb B1 with hρb'
  set ρd := L0.chordAlen ax hup hn Ed D1 with hρd'
  set r := ρd / ρb with hr'
  have hr : 0 < r := div_pos hρd hρb
  obtain ⟨gs1, gs2⟩ := L0.arcGamma_spec ax hup hn hc hcb
  set Γ := L0.arcGamma ax hup hn
  have hΓ : 0 < Γ := by
    have a := gs1 1 one_pos le_rfl
    have p := L0.arcChord_pos ax hup hn hc one_pos le_rfl
    rw [div_one] at a
    linarith [a, p]
  have hu : 0 < (L0.amFrame ax).len ax L0.A L0.E := (L0.amFrame ax).len_pos ax (Ne.symm L0.hEA)
  obtain ⟨M2, mM⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A M
  -- polygons with S(c)/c near r, with c as small as we like
  have approx : ∀ ε, 0 < ε → ∀ η, 0 < η → ∃ c, 0 < c ∧ c < η ∧
      |summitLen ax (L0.amFrame ax) B1 D1 c / c - r| ≤ ε := by
    intro ε hε η hη
    set t := min (1 / 2) (ε / (2 * r)) with ht'
    have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
    have ht2 : t ≤ 1 / 2 := min_le_left _ _
    have htr : 2 * r * t ≤ ε := by
      have := min_le_right (1 / 2 : ℝ) (ε / (2 * r))
      rw [← ht'] at this
      have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * r)).mp this
      linarith [h2]
    obtain ⟨η1, hη1, g2⟩ := gs2 (t * Γ) (mul_pos ht hΓ)
    set m := min η1 1 with hm'
    have hm : 0 < m := lt_min hη1 one_pos
    set θ := min m (m / r) with hθ'
    have hθ : 0 < θ := lt_min hm (div_pos hm hr)
    obtain ⟨δ, hδ, sml⟩ := L0.arc_small ax hup hn hc (L0.amFrame ax) hθ
    set ε0 := min (min δ η) ((L0.amFrame ax).len ax L0.A L0.E / (κ + 1)) / 2 with hε0'
    have hε0 : 0 < ε0 := by
      have : 0 < min (min δ η) ((L0.amFrame ax).len ax L0.A L0.E / (κ + 1)) :=
        lt_min (lt_min hδ hη) (div_pos hu (by linarith))
      linarith
    obtain ⟨B2, pB2, eB2, nB, lB⟩ := circle_pt_near ax hup hn (L0.amFrame ax) mM fA.1 hB1 hε0
    have hB12 : B1 ≠ B2 := fun e => nB (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
    have hB2 : B2 ≠ A := fun e => nB (by rw [e]; exact Or.inl (bt _ _))
    obtain ⟨c, hc'⟩ : ∃ c, (L0.amFrame ax).len ax B1 B2 = c := ⟨_, rfl⟩
    rw [hc'] at lB
    have hc0 : 0 < c := by rw [← hc']; exact (L0.amFrame ax).len_pos ax hB12
    have m1 := min_le_left (min δ η) ((L0.amFrame ax).len ax L0.A L0.E / (κ + 1))
    have m2 := min_le_right (min δ η) ((L0.amFrame ax).len ax L0.A L0.E / (κ + 1))
    have m3 := min_le_left δ η
    have m4 := min_le_right δ η
    have pos0 : 0 < min (min δ η) ((L0.amFrame ax).len ax L0.A L0.E / (κ + 1)) := by
      linarith [hε0, hε0']
    have cδ : c < δ := by linarith [lB, hε0', m1, m3, pos0]
    have cη : c < η := by linarith [lB, hε0', m1, m4, pos0]
    have cu : c < (L0.amFrame ax).len ax L0.A L0.E / (κ + 1) := by linarith [lB, hε0', m2, pos0]
    have ek : c * (κ + 1) = κ * c + c := by ring
    have kc : 0 ≤ κ * c := mul_nonneg (by linarith [hk1]) hc0.le
    have hκ1 : 0 < κ + 1 := by linarith [hk1]
    have cu' : c * (κ + 1) < (L0.amFrame ax).len ax L0.A L0.E := (lt_div_iff₀ hκ1).mp cu
    have uB : G.Le B1 B2 L0.A L0.E := (L0.amFrame ax).le_of_len_le ax (by rw [hc']; linarith [cu', ek, kc])
    -- the Saccheri quadrilateral over b₁b₂
    obtain ⟨D2, sq, eD, -, -, -, fE2, sY, sZ⟩ := revol_pair ax hup hn hAM fA.1 pB2 hB1 hB2
      (cong_symm ax.h1 ax.h2 eB2) nB pD1 oD1 cE fE
    have eS := summitLen_spec ax hup hn (L0.amFrame ax) sq (cong_refl ax.h1 ax.h2 B1 D1)
    rw [hc'] at eS
    have Sle : summitLen ax (L0.amFrame ax) B1 D1 c ≤ κ * c := by
      have := ks1 c hc0
      rwa [div_le_iff₀ hc0] at this
    have uD : G.Le D1 D2 L0.A L0.E := (L0.amFrame ax).le_of_len_le ax (by
      rw [eS]
      linarith [Sle, cu', ek])
    -- the arcs
    have ratio := poly_ratio ax hup hn hS hArc L0 fA hAM pB2 (cong_symm ax.h1 ax.h2 eB2) nB fD hEM'
      cM' sq eD sY sZ cE fE fE2 uB uD uEb uEd
    set lb := L0.chordAlen ax hup hn B1 B2 with hlb'
    set ld := L0.chordAlen ax hup hn D1 D2 with hld'
    have hlb : 0 < lb := L0.chordAlen_pos ax hup hn hc hB12
    rw [← hρb', ← hρd'] at ratio
    have hld : ld = r * lb := by
      rw [hr', div_mul_eq_mul_div, eq_div_iff hρb.ne']
      linarith [ratio]
    have hD12 : D1 ≠ D2 := fun e => by
      have h0 := summitLen_ge ax hup hn (L0.amFrame ax) hB1D1 hc0
      rw [← eS, e, (L0.amFrame ax).len_self ax] at h0
      linarith [h0, hc0]
    have hldp : 0 < ld := L0.chordAlen_pos ax hup hn hc hD12
    -- λ_b < θ
    obtain ⟨sR, cR⟩ := L0.chordPt_spec ax hup hn B1 B2
    have lbθ : lb < θ := sml _ sR
      (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 uB (cong_symm ax.h1 ax.h2 cR) (cong_refl ax.h1 ax.h2 _ _))
      (by rw [(L0.amFrame ax).len_cong ax cR, hc']; exact cδ)
    have θ1 := min_le_left m (m / r)
    have θ2 := min_le_right m (m / r)
    have mm1 := min_le_left η1 1
    have mm2 := min_le_right η1 1
    rw [← hθ'] at θ1 θ2
    rw [← hm'] at mm1 mm2
    have lbm : lb < m := by linarith [lbθ, θ1]
    have ldm : ld < m := by
      rw [hld]
      have l1 : lb < m / r := by linarith [lbθ, θ2]
      have l2 := (lt_div_iff₀ hr).mp l1
      linarith [l2]
    -- chords of the arcs
    have cb := L0.chord_arc ax hup hn hc uB
    have cd := L0.chord_arc ax hup hn hc uD
    rw [← hlb', hc'] at cb
    rw [← hld'] at cd
    have b1 := g2 lb hlb (by linarith [lbm, mm1])
    have b2 := gs1 lb hlb (by linarith [lbm, mm2])
    have d1 := g2 ld hldp (by linarith [ldm, mm1])
    have d2 := gs1 ld hldp (by linarith [ldm, mm2])
    rw [lt_div_iff₀ hlb] at b1
    rw [div_le_iff₀ hlb] at b2
    rw [lt_div_iff₀ hldp] at d1
    rw [div_le_iff₀ hldp] at d2
    have qb1 : (Γ - t * Γ) * lb < c := by rw [cb]; linarith [b1]
    have qb2 : c ≤ Γ * lb := by rw [cb]; linarith [b2]
    have qd1 : (Γ - t * Γ) * ld < summitLen ax (L0.amFrame ax) B1 D1 c := by
      rw [← eS, cd]; linarith [d1]
    have qd2 : summitLen ax (L0.amFrame ax) B1 D1 c ≤ Γ * ld := by rw [← eS, cd]; linarith [d2]
    exact ⟨c, hc0, cη, (quot_near hΓ hr ht ht2 hlb hld qb1 qb2 qd1 qd2).trans htr⟩
  -- κ = r
  have hκr : κ = r := by
    apply _root_.le_antisymm
    · by_contra h
      have h' : r < κ := not_le.mp h
      obtain ⟨η, hη, lim⟩ := ks2 ((κ - r) / 3) (by linarith)
      obtain ⟨c, hc0, cη, ap⟩ := approx ((κ - r) / 3) (by linarith) η hη
      have l := lim c hc0 cη
      have a2 := (abs_le.mp ap).2
      linarith [l, a2, h']
    · by_contra h
      have h' : κ < r := not_le.mp h
      obtain ⟨c, hc0, -, ap⟩ := approx ((r - κ) / 2) (by linarith) 1 one_pos
      have u := ks1 c hc0
      have a1 := (abs_le.mp ap).1
      linarith [u, a1, h']
  rw [hκr, hr', div_mul_cancel₀ ρd hρb.ne']


/-! ### Bolyai §27, the sine form -/

/-- A motion with an inverse (keeping parallels: `bij_par`) carries a circle figure to one. -/
theorem circfig_iso {φ g : P → P} (iso : G.IsIso φ) (gφ : ∀ X, g (φ X) = X)
    (φg : ∀ X, φ (g X) = X) {A M C E : P} (f : G.CircFig A M C E) :
    G.CircFig (φ A) (φ M) (φ C) (φ E) := by
  obtain ⟨p, nc, ce, Pc, q, s⟩ := f
  exact ⟨per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 p ⟨iso.1 M A, iso.1 M C, iso.1 A C⟩,
    fun k => nc (iso_col_rev ax iso k), iso_col ax iso ce, φ Pc, bij_par ax iso.1 gφ φg q,
    iso_fsurf iso s⟩

include hup hn in
/-- **○ ac = ○ ca**: the circle about a through c and the circle about c through a have
congruent L-radii — the point reflection in the midpoint of ac swaps the figures (`circfig_iso`),
and `circ_rot`.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem circ_swap {A M C E N E' : P} (f1 : G.CircFig A M C E) (f2 : G.CircFig C N A E') :
    G.Cong E C E' A := by
  obtain ⟨O, mO⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A C
  have iφ := isIso_psym ax O
  have φA : psym ax O A = C := reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 (psym_spec ax O A) mO
  have φC : psym ax O C = A := reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 (psym_spec ax O C)
    (midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 mO)
  have f1' := circfig_iso ax iφ (psym_psym ax O) (psym_psym ax O) f1
  rw [φA, φC] at f1'
  have e := circ_rot ax hup hn f1' f2
  have c := iφ.1 E C
  rw [φC] at c
  exact cong_trans ax.h1 ax.h2 c e

include hup hn in
/-- **Bolyai, Appendix §27** ("… erit (via puncti c dicta heic cd) : ab = sin u : sin v"):
with ac, bd ⊥ ab (d on the side of the axis point m of ac) and de ⊥ ac, the path cd of c along
ab — the equidistant curve of height bd over ab — is to ab as sin u : sin v, u = dae and v = adb,
sin read as leg : hypotenuse of right L-triangles t_u, t_v with those angles:
cd · (h_u d_v) = ab · (d_u h_v).
- cd = κ · ab (`equiPath_eq`) and κ = ○ed : ○ab, the L-radii (`kappa_ratio`);
- §25 in ade (right at e): ○ed : ○ad = sin u; in adb (right at b): ○ab : ○ad = sin v
  (`bolyai_25_circ`, with ○ad = ○da and ○ab = ○ba by `circ_swap`).
Lengths are in the unit of L₀'s axis, all L-radii within L₀'s unit.
Footprint: A1–A8, A11, `Upper3`, `Normal3`, S, arc continuity, the chord bound and the summit
bound. -/
theorem bolyai_27_sin (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (L0 : G.LFrame) (hcb : L0.ChordBound ax hup hn) {A M B1 D1 E Eb M' Ed M1 Ead : P}
    (hAM : A ≠ M) (fA : G.CircFig A M B1 Eb) (hB1 : B1 ≠ A) (pD1 : G.Per A B1 D1)
    (oD1 : G.OS A B1 M D1) (cE : G.Col A M E) (fE : ∀ U, G.Col A M U → G.Per U E D1)
    (fD : G.CircFig E M' D1 Ed) (hEM' : E ≠ M') (cM' : G.Col A M M') (fAD : G.CircFig A M1 D1 Ead)
    (hsb : SummitBound ax (L0.amFrame ax) B1 D1)
    {Au Mu Ru Su Uu Wu Cu Du Yu Zu Av Mv Rv Sv Uv Wv Cv Dv Yv Zv : P}
    (tu : G.RightL Au Mu Ru Su Uu Wu Cu Du Yu Zu) (tv : G.RightL Av Mv Rv Sv Uv Wv Cv Dv Yv Zv)
    (gu : G.CongA D1 A E Yu Au Zu) (gv : G.CongA A D1 B1 Yv Av Zv)
    (uEb : G.Le Eb B1 L0.A L0.E) (uEd : G.Le Ed D1 L0.A L0.E) (uEad : G.Le Ead D1 L0.A L0.E)
    (uu1 : G.Le Au Cu L0.A L0.E) (uu2 : G.Le Du Cu L0.A L0.E)
    (uv1 : G.Le Av Cv L0.A L0.E) (uv2 : G.Le Dv Cv L0.A L0.E) :
    equiPath ax (L0.amFrame ax) B1 D1 ((L0.amFrame ax).len ax A B1) *
        ENNReal.ofReal (L0.chordAlen ax hup hn Au Cu * L0.chordAlen ax hup hn Dv Cv) =
      ENNReal.ofReal ((L0.amFrame ax).len ax A B1 *
        (L0.chordAlen ax hup hn Du Cu * L0.chordAlen ax hup hn Av Cv)) := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have hc := hArc L0
  obtain ⟨_, -, tD⟩ := id oD1
  have hD1B1 : D1 ≠ B1 := fun e => tD.1 (by rw [e]; exact Or.inl (bt _ _))
  have hB1D1 : B1 ≠ D1 := Ne.symm hD1B1
  have offAxis : ¬ G.Col A M D1 := fun k =>
    hB1 (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 fA.1 (Ne.symm hAM) k) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pD1)).symm
  have hD1E : D1 ≠ E := fun e => offAxis (by rw [e]; exact cE)
  -- e ≠ a: else ad₁ ⊥ am in the plane of a, m, b₁, so d₁ on the line ab₁
  have hAE : A ≠ E := fun e => by
    have pMD : G.Per M A D1 := by
      have q := fE M (Or.inl (bt _ _))
      rw [← e] at q
      exact q
    obtain ⟨M2, mM⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A M
    have inN : ∀ {U : P}, G.Per M A U → G.Cong U M U M2 := fun p => by
      obtain ⟨M3, mM3, c⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
      rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mM3 mM] at c
      exact c
    have pAA : G.Per M A A := ⟨A, ⟨bt A A, cong_refl ax.h1 ax.h2 A A⟩, cong_refl ax.h1 ax.h2 M A⟩
    have hMM2 : M ≠ M2 := fun e2 => by
      have b := mM.1
      rw [← e2] at b
      exact hAM (ax.h6 _ _ b).symm
    have nM : ¬ G.Cong M M M M2 := fun c => hMM2 (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c))
    obtain ⟨R, S, hRS, hAs, hMs, hB1s⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M B1
    have hD1s := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Ne.symm hB1) hAs hB1s hMs (os_symm oD1)
    have c := plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS (inN pAA) (inN fA.1) (inN pMD) hAs hB1s hD1s hMs nM
    exact (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pD1 c).elim (fun e2 => hB1 e2.symm) hD1B1
  -- §25 in ade
  have r1 := bolyai_25_circ ax hup hn hS hArc L0 (fE A (Or.inr (Or.inl (bt _ _)))) hAE hD1E fAD fD
    tu gu uEad uEd uu1 uu2
  -- §25 in adb, with the circles about d and b swapped to a
  have hD1A : D1 ≠ A := fun e => offAxis (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  obtain ⟨Mx, Eda, fDA⟩ := circ_exists ax hup hn hD1A
  obtain ⟨Nx, Eba, fBA⟩ := circ_exists ax hup hn hB1
  have s1 := circ_swap ax hup hn fAD fDA
  have s2 := circ_swap ax hup hn fA fBA
  have r2 := bolyai_25_circ ax hup hn hS hArc L0 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pD1) hD1B1 (Ne.symm hB1) fDA fBA
    tv gv (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 uEad s1 (cong_refl ax.h1 ax.h2 _ _)) (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 uEb s2 (cong_refl ax.h1 ax.h2 _ _))
    uv1 uv2
  rw [← L0.chordAlen_congr ax hup hn s1, ← L0.chordAlen_congr ax hup hn s2] at r2
  -- κ
  have kr := kappa_ratio ax hup hn hS hArc L0 hcb hAM fA hB1 pD1 oD1 cE fE fD hEM' cM' hsb uEb uEd
  have hρa : 0 < L0.chordAlen ax hup hn Ead D1 :=
    L0.chordAlen_pos ax hup hn hc (fun e => fAD.2.1 (by rw [← e]; exact fAD.2.2.1))
  have hk1 := one_le_kappa ax hup hn (L0.amFrame ax) hB1D1 hsb
  have hT := (L0.amFrame ax).len_pos ax (Ne.symm hB1)
  have key : kappa ax (L0.amFrame ax) B1 D1 * (L0.chordAlen ax hup hn Au Cu * L0.chordAlen ax hup hn Dv Cv) =
      L0.chordAlen ax hup hn Du Cu * L0.chordAlen ax hup hn Av Cv := by
    have z : (kappa ax (L0.amFrame ax) B1 D1 * (L0.chordAlen ax hup hn Au Cu * L0.chordAlen ax hup hn Dv Cv) -
        L0.chordAlen ax hup hn Du Cu * L0.chordAlen ax hup hn Av Cv) *
          L0.chordAlen ax hup hn Ead D1 = 0 := by
      linear_combination (kappa ax (L0.amFrame ax) B1 D1 * L0.chordAlen ax hup hn Au Cu) * r2 -
        L0.chordAlen ax hup hn Av Cv * r1 +
          (L0.chordAlen ax hup hn Au Cu * L0.chordAlen ax hup hn Av Cv) * kr
    rcases mul_eq_zero.mp z with h | h
    · linarith [h]
    · exact absurd h hρa.ne'
  rw [equiPath_eq ax hup hn (L0.amFrame ax) hB1D1 hsb hT,
    ← ENNReal.ofReal_mul (mul_nonneg (by linarith [hk1]) hT.le)]
  congr 1
  rw [← key]
  ring


/-! ### Bolyai §28: X = sin u : sin v -/

include hup hn in
/-- **Bolyai, Appendix §28** ("Si bn ≏ am, et c in am, atque ac = x sit: erit X = sin u : sin v";
Fig. 13): for b on L (bn its axis, bn ≏ am) and c between a and m, with the feet f of b on am
(on the ray ca) and d of c on bn (on the ray bn), u = bca and v = cbn:
X · (d_v h_u) = d_u h_v, sines as leg : hypotenuse of right L-triangles t_u, t_v.
- §25 in cfb (right at f): ○fb : ○cb = sin u; in bdc (right at d): ○dc : ○bc = sin v
  (`bolyai_25_circ`; ○cb = ○bc by `circ_swap`);
- the circle about am through b lies in the F of b, which meets am at a: its L-radius is the arc
  ab; the circle about bn through c lies in the F of c, which meets bn at g, the carried point of
  b (§22, `carry_axis`): its L-radius is the arc cg;
- cg = ab : X (§23, `carry_scale`).
Bolyai takes ○ea through the corresponding point; on F the step is the same.
Footprint: A1–A8, A11, `Upper3`, `Normal3`, S and arc continuity. -/
theorem bolyai_28 (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {B C F D M1 E1 : P}
    (sB : L.Side B) (hBA : B ≠ L.A) (uB : G.Le L.A B L.A L.E) (bC : G.Bet L.A C L.M)
    (hCA : C ≠ L.A) (hCM : C ≠ L.M) (cF : G.Col L.A L.M F)
    (fF : ∀ U, G.Col L.A L.M U → G.Per U F B) (oF : G.Out C F L.A)
    (fD : ∀ U, G.Col B (L.axis ax B) U → G.Per U D C) (oD : G.Out B D (L.axis ax B))
    (fCB : G.CircFig C M1 B E1) (uE1 : G.Le E1 B L.A L.E)
    {Au Mu Ru Su Uu Wu Cu Du Yu Zu Av Mv Rv Sv Uv Wv Cv Dv Yv Zv : P}
    (tu : G.RightL Au Mu Ru Su Uu Wu Cu Du Yu Zu) (tv : G.RightL Av Mv Rv Sv Uv Wv Cv Dv Yv Zv)
    (gu : G.CongA B C L.A Yu Au Zu) (gv : G.CongA C B (L.axis ax B) Yv Av Zv)
    (uu1 : G.Le Au Cu L.A L.E) (uu2 : G.Le Du Cu L.A L.E)
    (uv1 : G.Le Av Cv L.A L.E) (uv2 : G.Le Dv Cv L.A L.E) :
    L.bigX ax hup hn C bC hCM * (L.chordAlen ax hup hn Dv Cv * L.chordAlen ax hup hn Au Cu) =
      L.chordAlen ax hup hn Du Cu * L.chordAlen ax hup hn Av Cv := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have hc := hArc L
  set n := L.axis ax B with hn'
  have sp := L.axis_spec ax sB.1
  rw [← hn'] at sp
  have cBN : G.Corr B n L.A L.M := sp.1.resolve_left (fun h => hBA h.1)
  have hBn : B ≠ n := sp.2.1
  have nB : ¬ G.Col L.A L.M B := cBN.1.1
  have cAMC : G.Col L.A L.M C := Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))
  have hBC : B ≠ C := fun e => nB (by rw [e]; exact cAMC)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hYu, hZu, -⟩ := id tu
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hYv, hZv, -⟩ := id tv
  -- §25 in c f b
  have hCF : C ≠ F := Ne.symm oF.1
  have hBF : B ≠ F := fun e => nB (by rw [e]; exact cF)
  obtain ⟨M2, pM, cM⟩ := par_start3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cBN.1 cF
  have cAMA : G.Col L.A L.M L.A := Or.inr (Or.inl (bt _ _))
  have fFB : G.CircFig F M2 B L.A :=
    ⟨fF M2 cM, pM.1, col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.hAM cF cM cAMA, n, pM,
      Or.inr ⟨L.M, corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cBN⟩⟩
  have r1 := bolyai_25_circ ax hup hn hS hArc L (fF C cAMC) hCF hBF fCB fFB tu
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 gu (out_refl ax.h3 ax.h4 hBC) oF (out_refl ax.h3 ax.h4 hYu)
      (out_refl ax.h3 ax.h4 hZu)) uE1 uB uu1 uu2
  -- the carried point g of b, on bn, in the F of c
  obtain ⟨N', cG, cbg, cbN', hgN'⟩ := L.carry_axis ax hup hn bC hCA hCM sB.1 hBA
  set g := L.carry ax C B with hg'
  have cBnB : G.Col B n B := Or.inr (Or.inl (bt _ _))
  have cBnn : G.Col B n n := Or.inl (bt _ _)
  have cbD : G.Col B n D := col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oD)))
  have cgN'B : G.Col g N' B := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBn cbg cbN' cBnB
  have cgN'n : G.Col g N' n := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBn cbg cbN' cBnn
  have cgN'D : G.Col g N' D := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBn cbg cbN' cbD
  have cgN'g : G.Col g N' g := Or.inr (Or.inl (bt _ _))
  obtain ⟨N2, pD, cN2⟩ := par_start3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cG).1 cgN'D
  have cBnN2 : G.Col B n N2 := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hgN' cgN'B cgN'n cN2
  have fDC : G.CircFig D N2 C g :=
    ⟨fD N2 cBnN2, pD.1, col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hgN' cgN'D cN2 cgN'g, L.M, pD,
      (L.carry_L ax hup hn bC hCA hCM sB.1).1⟩
  -- §25 in b d c
  have hBD : B ≠ D := Ne.symm oD.1
  have hCD : C ≠ D := fun e => by
    obtain ⟨P0, Q0, hPQ, hA0, hM0, hB0⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn L.A L.M B
    rw [← e] at cbD
    exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hA0 hM0 hB0 cBN.1 cbD cAMC
  obtain ⟨Mx, Ebc, fBC⟩ := circ_exists ax hup hn hBC
  have sw := circ_swap ax hup hn fCB fBC
  have uG : G.Le g C L.A L.E := le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (L.carry_chord_le ax hup hn bC hCA hCM sB.1)
      (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 C g)) (cong_refl ax.h1 ax.h2 _ _)) uB
  have r2 := bolyai_25_circ ax hup hn hS hArc L (fD B cBnB) hBD hCD fBC fDC tv
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 gv (out_refl ax.h3 ax.h4 (Ne.symm hBC)) oD (out_refl ax.h3 ax.h4 hYv)
      (out_refl ax.h3 ax.h4 hZv))
    (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 uE1 sw (cong_refl ax.h1 ax.h2 _ _)) uG uv1 uv2
  rw [← L.chordAlen_congr ax hup hn sw] at r2
  -- X: the arc cg is the arc ab scaled by the ratio
  have cs := L.carry_scale ax hup hn bC hCA hCM sB uB
  rw [← hg'] at cs
  have osEB : G.OS C L.M L.E B := os_sameline ax L.hAM hCM cAMC (Or.inl (bt _ _))
    (sB.2.resolve_left hBA)
  have sG : (L.shiftU ax hup hn C bC hCM).Side g :=
    ⟨(L.carry_L ax hup hn bC hCA hCM sB.1), Or.inr (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (L.unitPt_spec ax hup hn bC hCM).2.2.2
      (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 osEB (os_symm (L.carry_os ax hup hn bC hCA hCM sB.1 hBA))))⟩
  rw [L.alen_chord ax hup hn (L.shiftU ax hup hn C bC hCM)
      (cong_symm ax.h1 ax.h2 (L.unitPt_spec ax hup hn bC hCM).2.2.1) sG,
    L.alen_chord ax hup hn L (cong_refl ax.h1 ax.h2 _ _) sB] at cs
  have cs' : L.chordAlen ax hup hn g C = L.ratio ax hup hn C bC hCM * L.chordAlen ax hup hn L.A B := by
    rw [L.chordAlen_congr ax hup hn (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 g C))]
    exact cs
  have hρ : 0 < L.chordAlen ax hup hn E1 B :=
    L.chordAlen_pos ax hup hn hc (fun e => fCB.2.1 (by rw [← e]; exact fCB.2.2.1))
  have hr := L.ratio_pos ax hup hn bC hCA hCM (hArc _)
  have z : (L.ratio ax hup hn C bC hCM * (L.chordAlen ax hup hn Du Cu * L.chordAlen ax hup hn Av Cv) -
      L.chordAlen ax hup hn Dv Cv * L.chordAlen ax hup hn Au Cu) * L.chordAlen ax hup hn E1 B = 0 := by
    linear_combination (L.ratio ax hup hn C bC hCM * L.chordAlen ax hup hn Av Cv) * r1 -
      L.chordAlen ax hup hn Au Cu * r2 -
        (L.chordAlen ax hup hn Au Cu * L.chordAlen ax hup hn Av Cv) * cs'
  have k : L.ratio ax hup hn C bC hCM * (L.chordAlen ax hup hn Du Cu * L.chordAlen ax hup hn Av Cv) =
      L.chordAlen ax hup hn Dv Cv * L.chordAlen ax hup hn Au Cu := by
    rcases mul_eq_zero.mp z with h | h
    · linarith [h]
    · exact absurd h hρ.ne'
  unfold bigX
  rw [← k, ← mul_assoc, one_div_mul_cancel hr.ne', one_mul]

include hup hn in
/-- **§28 with a right angle at c** (u = R, the form §29 uses: X = 1 : sin v): for b on L (bn its
axis) and c between a and m the foot of b on am, d the foot of c on bn (on the ray bn) and
v = cbn: X · d_v = h_v.  The circle about am through b has L-radius ab (it lies in the F of b,
which meets am at a), so §25 in bdc (`bolyai_25_circ`, `circ_swap`) and §23 (`carry_scale`).
Footprint: A1–A8, A11, `Upper3`, `Normal3`, S and arc continuity. -/
theorem bolyai_28_right (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {B C D : P}
    (sB : L.Side B) (hBA : B ≠ L.A) (uB : G.Le L.A B L.A L.E) (bC : G.Bet L.A C L.M)
    (hCA : C ≠ L.A) (hCM : C ≠ L.M) (fC : ∀ U, G.Col L.A L.M U → G.Per U C B)
    (fD : ∀ U, G.Col B (L.axis ax B) U → G.Per U D C) (oD : G.Out B D (L.axis ax B))
    {Av Mv Rv Sv Uv Wv Cv Dv Yv Zv : P} (tv : G.RightL Av Mv Rv Sv Uv Wv Cv Dv Yv Zv)
    (gv : G.CongA C B (L.axis ax B) Yv Av Zv)
    (uv1 : G.Le Av Cv L.A L.E) (uv2 : G.Le Dv Cv L.A L.E) :
    L.bigX ax hup hn C bC hCM * L.chordAlen ax hup hn Dv Cv = L.chordAlen ax hup hn Av Cv := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have hc := hArc L
  set n := L.axis ax B with hn'
  have sp := L.axis_spec ax sB.1
  rw [← hn'] at sp
  have cBN : G.Corr B n L.A L.M := sp.1.resolve_left (fun h => hBA h.1)
  have hBn : B ≠ n := sp.2.1
  have nB : ¬ G.Col L.A L.M B := cBN.1.1
  have cAMC : G.Col L.A L.M C := Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC))
  have hBC : B ≠ C := fun e => nB (by rw [e]; exact cAMC)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hYv, hZv, -⟩ := id tv
  -- the circle about am through b: L-radius ab
  obtain ⟨M2, pM, cM⟩ := par_start3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cBN.1 cAMC
  have cAMA : G.Col L.A L.M L.A := Or.inr (Or.inl (bt _ _))
  have fCB : G.CircFig C M2 B L.A :=
    ⟨fC M2 cM, pM.1, col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.hAM cAMC cM cAMA, n, pM,
      Or.inr ⟨L.M, corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cBN⟩⟩
  -- the carried point g of b, on bn, in the F of c
  obtain ⟨N', cG, cbg, cbN', hgN'⟩ := L.carry_axis ax hup hn bC hCA hCM sB.1 hBA
  set g := L.carry ax C B with hg'
  have cBnB : G.Col B n B := Or.inr (Or.inl (bt _ _))
  have cBnn : G.Col B n n := Or.inl (bt _ _)
  have cbD : G.Col B n D := col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oD)))
  have cgN'B : G.Col g N' B := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBn cbg cbN' cBnB
  have cgN'n : G.Col g N' n := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBn cbg cbN' cBnn
  have cgN'D : G.Col g N' D := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBn cbg cbN' cbD
  have cgN'g : G.Col g N' g := Or.inr (Or.inl (bt _ _))
  obtain ⟨N2, pD, cN2⟩ := par_start3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cG).1 cgN'D
  have cBnN2 : G.Col B n N2 := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hgN' cgN'B cgN'n cN2
  have fDC : G.CircFig D N2 C g :=
    ⟨fD N2 cBnN2, pD.1, col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hgN' cgN'D cN2 cgN'g, L.M, pD,
      (L.carry_L ax hup hn bC hCA hCM sB.1).1⟩
  -- §25 in b d c
  have hBD : B ≠ D := Ne.symm oD.1
  have hCD : C ≠ D := fun e => by
    obtain ⟨P0, Q0, hPQ, hA0, hM0, hB0⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn L.A L.M B
    rw [← e] at cbD
    exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hA0 hM0 hB0 cBN.1 cbD cAMC
  obtain ⟨Mx, Ebc, fBC⟩ := circ_exists ax hup hn hBC
  have sw := circ_swap ax hup hn fCB fBC
  have uG : G.Le g C L.A L.E := le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (L.carry_chord_le ax hup hn bC hCA hCM sB.1)
      (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 C g)) (cong_refl ax.h1 ax.h2 _ _)) uB
  have r2 := bolyai_25_circ ax hup hn hS hArc L (fD B cBnB) hBD hCD fBC fDC tv
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 gv (out_refl ax.h3 ax.h4 (Ne.symm hBC)) oD (out_refl ax.h3 ax.h4 hYv)
      (out_refl ax.h3 ax.h4 hZv))
    (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 uB sw (cong_refl ax.h1 ax.h2 _ _)) uG uv1 uv2
  rw [← L.chordAlen_congr ax hup hn sw] at r2
  -- X: the arc cg is the arc ab scaled by the ratio
  have cs := L.carry_scale ax hup hn bC hCA hCM sB uB
  rw [← hg'] at cs
  have osEB : G.OS C L.M L.E B := os_sameline ax L.hAM hCM cAMC (Or.inl (bt _ _))
    (sB.2.resolve_left hBA)
  have sG : (L.shiftU ax hup hn C bC hCM).Side g :=
    ⟨(L.carry_L ax hup hn bC hCA hCM sB.1), Or.inr (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (L.unitPt_spec ax hup hn bC hCM).2.2.2
      (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 osEB (os_symm (L.carry_os ax hup hn bC hCA hCM sB.1 hBA))))⟩
  rw [L.alen_chord ax hup hn (L.shiftU ax hup hn C bC hCM)
      (cong_symm ax.h1 ax.h2 (L.unitPt_spec ax hup hn bC hCM).2.2.1) sG,
    L.alen_chord ax hup hn L (cong_refl ax.h1 ax.h2 _ _) sB] at cs
  have cs' : L.chordAlen ax hup hn g C = L.ratio ax hup hn C bC hCM * L.chordAlen ax hup hn L.A B := by
    rw [L.chordAlen_congr ax hup hn (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 g C))]
    exact cs
  have hρ : 0 < L.chordAlen ax hup hn L.A B := L.chordAlen_pos ax hup hn hc (Ne.symm hBA)
  have hr := L.ratio_pos ax hup hn bC hCA hCM (hArc _)
  have z : (L.chordAlen ax hup hn Dv Cv - L.ratio ax hup hn C bC hCM * L.chordAlen ax hup hn Av Cv) *
      L.chordAlen ax hup hn L.A B = 0 := by
    linear_combination r2 + L.chordAlen ax hup hn Av Cv * cs'
  have k : L.chordAlen ax hup hn Dv Cv = L.ratio ax hup hn C bC hCM * L.chordAlen ax hup hn Av Cv := by
    rcases mul_eq_zero.mp z with h | h
    · linarith [h]
    · exact absurd h hρ.ne'
  unfold bigX
  rw [k, ← mul_assoc, one_div_mul_cancel hr.ne', one_mul]


/-! ### §29, stage a: the limiting perpendicular in space (Bolyai's "datur (§19.) ds ⊥ cd") -/

include hup hn in
/-- **In S, on an acute angle a perpendicular parallel to its other side** (§19 in S, in a plane
of space): in a plane holding a pair of parallels bn ∥ am, for an acute angle pcw of the plane
there are d on the ray cw and s with ds ⊥ cd, s on p's side, and ds ∥ cp.  The plane is an
absolute plane with S (`plane_absolute`, `bolyai_14_space`), where a perpendicular to cw misses
cp (`perp_misses_S`) and the limiting perpendicular is parallel (`limit_perp`).
Footprint: A1–A8, A11, `Upper3`, `Normal3` and S. -/
theorem limit_perp3 (hS : G.SPar) {P0 Q0 A M B N C Pp W : P} (hPQ : P0 ≠ Q0)
    (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0)
    (pBN : G.BolyaiPar B N A M) (hC : G.Cong C P0 C Q0) (hPp : G.Cong Pp P0 Pp Q0)
    (hW : G.Cong W P0 W Q0) (nW : ¬ G.Col C W Pp) (ac : G.Acute Pp C W) :
    ∃ D Sx, G.Out C D W ∧ G.Per C D Sx ∧ G.OS C W Sx Pp ∧ G.BolyaiPar D Sx C Pp ∧
      G.Cong D P0 D Q0 ∧ G.Cong Sx P0 Sx Q0 := by
  have nAMB := pBN.1
  have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 M B)))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ hA hM hB nAMB
  have hN := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA hM hB pBN
  -- S in the plane
  have sA : G.BolyaiPar A M B N := par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ hA hM hB pBN
  obtain ⟨A0, B0, M0, N0, p0, l0⟩ := hS
  obtain ⟨X, bX, hXA, lX⟩ := bolyai_14_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn p0 l0 sA
  have hX : G.Cong X P0 X Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bX) (Ne.symm hAB) hB hA
  have nAXM : ¬ G.Col A X M := fun k' =>
    nAMB (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hXA) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 X A))) k' (Or.inr (Or.inr bX)))
  have hST : (G.planeG P0 Q0).SPar :=
    ⟨⟨A, hA⟩, ⟨B, hB⟩, ⟨M, hM⟩, ⟨N, hN⟩,
      par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (b := ⟨B, hB⟩) (n := ⟨N, hN⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) pBN,
      ⟨⟨X, hX⟩, bX, fun e => hXA (congrArg Subtype.val e),
        lta_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) (c := ⟨N, hN⟩) (d := ⟨X, hX⟩) (e := ⟨A, hA⟩)
          (f := ⟨M, hM⟩) nAXM lX⟩⟩
  -- the acute angle in the plane
  have hPC : Pp ≠ C := fun e => nW (by rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  have nCPW : ¬ G.Col C Pp W := fun k => nW (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
  obtain ⟨F0, cF0, pF0⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nCPW
  have hF0 : G.Cong F0 P0 F0 Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cF0 (Ne.symm hPC) hC hPp
  have hWF0 : W ≠ F0 := by intro e; rw [e] at nCPW; exact nCPW cF0
  obtain ⟨U, hU, cU, hUF0⟩ : ∃ U, G.Cong U P0 U Q0 ∧ G.Col C Pp U ∧ U ≠ F0 := by
    by_cases hC0 : C = F0
    · exact ⟨Pp, hPp, Or.inl (bet_trivial ax.h3 ax.h4 C Pp), by rw [← hC0]; exact hPC⟩
    · exact ⟨C, hC, Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 Pp C)), hC0⟩
  have pU : G.Per U F0 W := pF0 U cU
  have nF0UW : ¬ G.Col F0 U W := fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pU (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k) with e | e
    · exact hUF0 e
    · exact hWF0 e
  obtain ⟨X1, Y1, Z1, pXYZ, hXY, hZY, lt⟩ := ac
  have nYXZ : ¬ G.Col Y1 X1 Z1 := fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pXYZ (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k) with e | e
    · exact hXY e
    · exact hZY e
  have lt' : G.LtA Pp C W U F0 W := lta_conga_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nYXZ lt
    (l11_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXY hZY hUF0 hWF0 pXYZ pU)
  have acT : (G.planeG P0 Q0).Acute ⟨Pp, hPp⟩ ⟨C, hC⟩ ⟨W, hW⟩ :=
    ⟨⟨U, hU⟩, ⟨F0, hF0⟩, ⟨W, hW⟩,
      per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨U, hU⟩) (b := ⟨F0, hF0⟩) (c := ⟨W, hW⟩) pU,
      fun e => hUF0 (congrArg Subtype.val e), fun e => hWF0 (congrArg Subtype.val e),
      lta_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨Pp, hPp⟩) (b := ⟨C, hC⟩) (c := ⟨W, hW⟩)
        (d := ⟨U, hU⟩) (e := ⟨F0, hF0⟩) (f := ⟨W, hW⟩) nF0UW lt'⟩
  -- the planar theorems
  obtain ⟨Y, oY, miss⟩ := perp_misses_S a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 hST
    (B := ⟨C, hC⟩) (Q := ⟨W, hW⟩) (N := ⟨Pp, hPp⟩) nW acT
  obtain ⟨D, Sx, oD, pD, oS, par⟩ := limit_perp a1 a2 a3 a4 a5 a6 a7 a8 a9 a11
    (B := ⟨C, hC⟩) (Q := ⟨W, hW⟩) (N := ⟨Pp, hPp⟩) nW acT oY miss
  obtain ⟨Z, ⟨n1, n2, T, cT, bT⟩, ⟨n3, n4, T', cT', bT'⟩⟩ := oS
  exact ⟨D.1, Sx.1, out_T.1 oD, per_of_T pD,
    ⟨Z.1, ⟨n1, n2, T.1, cT, bT⟩, ⟨n3, n4, T'.1, cT', bT'⟩⟩,
    par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ par, D.2, Sx.2⟩


/-! ### §29, stage b: angles in S, and parallels read from other points of their lines -/

include hup hn in
/-- Parallelism is symmetric, with no plane to name (`par_symm3` in the plane of the two rays). -/
theorem par_swap {A M C Q : P} (h : G.BolyaiPar C Q A M) : G.BolyaiPar A M C Q := by
  obtain ⟨P0, Q0, hPQ, hA, hM, hC⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M C
  exact par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ hA hM hC h

include hup hn in
/-- An angle less than its supplement is acute: if xab is straight and bam < xam, then bam is
acute (`acute_or_supp3`).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem acute_of_lt_supp {A B M X : P} (nM : ¬ G.Col A B M) (b : G.Bet B A X) (hXA : X ≠ A)
    (l : G.LtA B A M X A M) : G.Acute B A M := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have hBA : B ≠ A := fun e => nM (by rw [e]; exact Or.inr (Or.inr (bt _ _)))
  have hMA : M ≠ A := fun e => nM (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  have cAXB : G.Col A X B := Or.inr (Or.inr b)
  have nX : ¬ G.Col A X M := fun k => nM
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hXA) (Or.inr (Or.inl (bt _ _))) cAXB k)
  -- a right angle on one side would be right on the other
  have np : ¬ G.Per M A B := fun p => by
    have pB : G.Per B A M := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
    have pX : G.Per X A M := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB hBA (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b)))
    exact per_not_lta3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn pB pX hBA hMA hXA hMA l
  obtain ⟨B', mB⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A B
  have nMAB : ¬ G.Col A M B := fun k => nM (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
  rcases acute_or_supp3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn nMAB mB np with a | a
  · obtain ⟨U, V, W, p, hU, hW, lt⟩ := a
    exact ⟨U, V, W, p, hU, hW, lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBA hMA) lt⟩
  · obtain ⟨U, V, W, p, hU, hW, lt⟩ := a
    have hB'A : B' ≠ A := fun e => hBA (by rw [e] at mB; exact ax.h3 _ _ _ mB.2)
    have oX : G.Out A X B' := by
      refine ⟨hXA, hB'A, ?_⟩
      exact l5_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hBA b mB.1
    have cg : G.CongA X A M M A B' := conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXA hMA) (out_refl ax.h3 ax.h4 hXA) (out_refl ax.h3 ax.h4 hMA)
        (out_symm oX) (out_refl ax.h3 ax.h4 hMA)) (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hB'A hMA)
    have nU : ¬ G.Col V U W := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hU hW
    exact ⟨U, V, W, p, hU, hW, lta_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nX nU l (lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cg lt)⟩

include hup hn in
/-- **In S the equal angles of corresponding points are acute** (their sum is less than 2R,
`bolyai_14_space`).  Footprint: A1–A8, A11, `Upper3`, `Normal3` and S. -/
theorem corr_acute (hS : G.SPar) {A M B N : P} (h : G.Corr B N A M) : G.Acute B A M := by
  obtain ⟨A0, B0, M0, N0, p0, l0⟩ := hS
  obtain ⟨X, bX, hXA, l⟩ := bolyai_14_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn p0 l0 (par_swap ax hup hn h.1)
  exact acute_of_lt_supp ax hup hn (fun k => h.1.1 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))) bX hXA
    (lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 h.2) l)

include hup hn in
/-- **The angle of parallelism is acute in S**: for es ⊥ eb and bn ∥ es, the angle ebn is acute.
Footprint: A1–A8, A11, `Upper3`, `Normal3` and S. -/
theorem par_acute (hS : G.SPar) {B N E Sx : P} (p : G.Per B E Sx) (h : G.BolyaiPar B N E Sx) :
    G.Acute E B N := by
  obtain ⟨A0, B0, M0, N0, p0, l0⟩ := hS
  obtain ⟨X, bX, hXB, l⟩ := bolyai_14_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn p0 l0 h
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have hES : Sx ≠ E := fun e => h.1 (by rw [e]; exact Or.inr (Or.inr (bt _ _)))
  have hBE : B ≠ E := fun e => h.1 (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  obtain ⟨B', mB⟩ := reflect_exists ax.h1 ax.h2 ax.h4 E B
  have hB'E : B' ≠ E := fun e => hBE (by rw [e] at mB; exact ax.h3 _ _ _ mB.2)
  have nE : ¬ G.Col E B Sx := fun k => h.1 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
  have l' := lta_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nE l mB.1 hB'E (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bX) (Ne.symm hBE)
  exact ⟨B', E, Sx, per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p hBE (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mB.1))), hB'E, hES, l'⟩

include hup hn in
/-- **The foot on an acute side**: for bae acute, the foot of b on the line am is on the ray am. -/
theorem foot_ray3 {A B M : P} (nM : ¬ G.Col A M B) (a : G.Acute B A M) :
    ∃ F, G.Out A F M ∧ ∀ U, G.Col A M U → G.Per U F B := by
  obtain ⟨F, oF, pF⟩ := acute_foot3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn (fun k => nM (col_rot k)) a
  have hAF : A ≠ F := Ne.symm oF.1
  refine ⟨F, oF, fun U cU => ?_⟩
  have cF : G.Col A M F := col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oF)))
  have cFAU : G.Col F A U := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oF.2.1.symm cF (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _))) cU
  exact per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pF) hAF cFAU

include hup hn in
/-- **The target of a parallel read from another point of its line** (`bolyai_par_tgt` in the plane
of the two rays).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem par_tgt_any {A B M N E W : P} (h : G.BolyaiPar B N A M) (oW : G.Out A W M)
    (hE : G.Bet A E W ∨ G.Bet E A W) (hWE : W ≠ E) : G.BolyaiPar B N E W := by
  obtain ⟨P0, Q0, hPQ, hA, hM, hB⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M B
  have hN := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA hM hB h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hA hM hB h.1
  have hW : G.Cong W P0 W Q0 := in_of_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oW hA hM
  have hEp : G.Cong E P0 E Q0 := by
    refine plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (?_ : G.Col A W E) (Ne.symm oW.1) hA hW
    rcases hE with b | b
    · exact Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b))
    · exact Or.inr (Or.inr b)
  exact par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ (bolyai_par_tgt a1 a2 a3 a4 a5 a6 a7 a8 a9
    (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) (M := ⟨M, hM⟩) (N := ⟨N, hN⟩) (E := ⟨E, hEp⟩) (W := ⟨W, hW⟩)
    (par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h) (out_T.2 oW) hE (fun e => hWE (congrArg Subtype.val e)))

/-- An acute angle read from the other side is acute. -/
theorem acute_swap {A B C : P} (a : G.Acute A B C) (hA : A ≠ B) (hC : C ≠ B) : G.Acute C B A := by
  obtain ⟨U, V, W, p, hU, hW, l⟩ := a
  exact ⟨U, V, W, p, hU, hW, lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hC hA) l⟩

include hup hn in
/-- An acute angle and its supplement are not both acute.
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem acute_supp_false {A B M X : P} (nM : ¬ G.Col A B M) (b : G.Bet B A X) (hXA : X ≠ A)
    (a : G.Acute B A M) (a' : G.Acute X A M) : False := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have hBA : B ≠ A := fun e => nM (by rw [e]; exact Or.inr (Or.inr (bt _ _)))
  have nX : ¬ G.Col A X M := fun k => nM
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hXA) (Or.inr (Or.inl (bt _ _))) (Or.inr (Or.inr b)) k)
  obtain ⟨U, V, W, p, hU, hW, l⟩ := a
  obtain ⟨U', V', W', p', hU', hW', l'⟩ := a'
  obtain ⟨T, mT⟩ := reflect_exists ax.h1 ax.h2 ax.h4 V' U'
  have hT : T ≠ V' := fun e => hU' (by rw [e] at mT; exact ax.h3 _ _ _ mT.2)
  have pT : G.Per T V' W' := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p' hU' (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mT.1)))
  have l2 := lta_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nX l' (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b) hBA mT.1 hT
  have nU : ¬ G.Col V U W := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hU hW
  exact per_not_lta3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn pT p hT hW' hU hW (lta_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nM nU l2 l)

/-- Reflection in a line, named by two other points of it. -/
theorem reflectL_sameline {U V U' V' X Y : P} (hUV : U ≠ V) (hUV' : U' ≠ V') (cU : G.Col U V U')
    (cV : G.Col U V V') (r : G.ReflectL U V X Y) : G.ReflectL U' V' X Y := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  obtain ⟨Z, cZ, m, a⟩ := r
  refine ⟨Z, col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV cU cV cZ, m, fun W cW => a W ?_⟩
  exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV' (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV cU cV (Or.inr (Or.inl (bt _ _))))
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV cU cV (Or.inl (bt _ _))) cW

include hup in
/-- **Halves of equal angles are equal**, in a plane of space (`half_conga`). -/
theorem half_conga3 {P0 Q0 A B C M A' B' C' M' : P} (hPQ : P0 ≠ Q0)
    (hA : G.Cong A P0 A Q0) (hB : G.Cong B P0 B Q0) (hC : G.Cong C P0 C Q0) (hM : G.Cong M P0 M Q0)
    (hA' : G.Cong A' P0 A' Q0) (hB' : G.Cong B' P0 B' Q0) (hC' : G.Cong C' P0 C' Q0)
    (hM' : G.Cong M' P0 M' Q0)
    (nC : ¬ G.Col B A C) (nC' : ¬ G.Col B' A' C') (nM : ¬ G.Col B A M) (nM' : ¬ G.Col B' A' M')
    (inM : G.InAngle M A B C) (cM : G.CongA A B M M B C)
    (inM' : G.InAngle M' A' B' C') (cM' : G.CongA A' B' M' M' B' C')
    (c : G.CongA A B C A' B' C') : G.CongA A B M A' B' M' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hB hA hC nC
  obtain ⟨-, -, -, -, -, -, -, -, -, a11⟩ := plane_absolute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ hB hA hC nC
  have axP : (G.planeG P0 Q0).Abs := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a11⟩
  exact (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (P0 := P0) (Q0 := Q0)).1 (half_conga axP a9
    (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) (C := ⟨C, hC⟩) (M := ⟨M, hM⟩)
    (A' := ⟨A', hA'⟩) (B' := ⟨B', hB'⟩) (C' := ⟨C', hC'⟩) (M' := ⟨M', hM'⟩)
    nC nC' nM nM' ((inangle_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 inM) ((conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 cM)
    ((inangle_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 inM') ((conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 cM') ((conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 c))

include hup hn in
/-- **X does not depend on the unit**: with a longer unit arc ae′ on the same L the ratio cd : ab
for the distance ac is the same (`carry_scale` in the new unit, `chordAlen_scale`).
Footprint: A1–A8, A11, `Upper3`, `Normal3` and arc continuity of L in the new unit. -/
theorem ratio_withUnit {E' C : P} (hE' : G.LCurve L.A L.M L.P0 L.Q0 E') (hE'A : E' ≠ L.A)
    (sE' : L.Side E') (hle : G.Le L.A L.E L.A E')
    (hc : (L.withUnit E' hE' hE'A).ArcCont ax hup hn) (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A)
    (hCM : C ≠ L.M) :
    (L.withUnit E' hE' hE'A).ratio ax hup hn C bC hCM = L.ratio ax hup hn C bC hCM := by
  have key : ∀ L1 : G.LFrame, L1 = L.withUnit E' hE' hE'A →
      ∀ (bC1 : G.Bet L1.A C L1.M) (hCM1 : C ≠ L1.M),
        L1.ratio ax hup hn C bC1 hCM1 = L.ratio ax hup hn C bC hCM := by
    intro L1 e1 bC1 hCM1
    have hc1 : L1.ArcCont ax hup hn := by rw [e1]; exact hc
    have eA : L1.A = L.A := by rw [e1]; rfl
    have eE : L1.E = E' := by rw [e1]; rfl
    have eK : L1.carry ax C L.E = L.carry ax C L.E := by rw [e1]; rfl
    have sE : L1.Side L.E := by
      rw [e1]
      exact (L.side_withUnit ax hE' hE'A sE').2 (L.E_side ax)
    have hle1 : G.Le L.A L.E L1.A L1.E := by rw [eA, eE]; exact hle
    have hCA1 : C ≠ L1.A := by rw [eA]; exact hCA
    have s := L1.carry_scale ax hup hn bC1 hCA1 hCM1 sE (by rw [eA] at hle1 ⊢; exact hle1)
    have side1 := L1.shiftU_side ax hup hn bC1 hCA1 hCM1 sE
    have side0 := L.shiftU_side ax hup hn bC hCA hCM (L.E_side ax)
    rw [L1.alen_chord ax hup hn (L1.shiftU ax hup hn C bC1 hCM1)
        (cong_symm ax.h1 ax.h2 (L1.unitPt_spec ax hup hn bC1 hCM1).2.2.1) side1,
      L1.alen_chord ax hup hn L1 (cong_refl ax.h1 ax.h2 _ _) sE, eK, eA] at s
    have k := L1.chordAlen_scale ax hup hn L hle1 (L.carry_chord_le ax hup hn bC hCA hCM L.hE)
    have r0 : L.ratio ax hup hn C bC hCM = L.chordAlen ax hup hn C (L.carry ax C L.E) :=
      L.alen_chord ax hup hn (L.shiftU ax hup hn C bC hCM)
        (cong_symm ax.h1 ax.h2 (L.unitPt_spec ax hup hn bC hCM).2.2.1) side0
    have pos := L1.chordAlen_pos ax hup hn hc1 (Ne.symm L.hEA)
    rw [r0]
    have s' : L1.chordAlen ax hup hn C (L.carry ax C L.E) =
        L1.ratio ax hup hn C bC1 hCM1 * L1.chordAlen ax hup hn L.A L.E := s
    rw [k, mul_comm] at s'
    exact (mul_right_cancel₀ pos.ne' s').symm
  exact key _ rfl bC hCM


/-! ### §29, stage c: Bolyai's Fig. 14 -/

include hup hn in
/-- **The figure of §29** (Fig. 14): in S let ab ⊥ am, bn ∥ am, c the mirror image of b in am and
cp ∥ am.  There is a line fm₀ parallel to bn and cp toward m₀ — Bolyai's line st, the common
parallel of bn and of the ray bcq — with b ≏ f ≏ c, the feet d of c and e of b on it in the order
f, d, e, m₀, and **de ≡ ab** (Bolyai's y = z − v); eb bisects the angle nbc and dc the angle pcq.
- cp is the image of bn in am, and b ≏ c (§7).  The bisector cd of pcq has a perpendicular
  ds ∥ cp (`limit_perp3`, §19 in S); f is the point of the line ds with f ≏ c, so f ≏ b (§10).
- The reflection in cd turns cp to cq and f to k, fd ≡ dk, k ≏ c along cq; the reflection in be
  turns f to f*, fe ≡ ef*, and bn to the ray bq (the parallel from b to the line ts is unique), so
  f* ≏ b along bq.
- Along bcq the L-lines cut equal pieces (§22, `corr_shift`): f*k ≡ bc.  So 2fe = 2fd + 2ab.
Footprint: A1–A8, A11, `Upper3`, `Normal3` and S. -/
theorem fig14 (hS : G.SPar) {P0 Q0 A M B N C Pp : P} (hPQ : P0 ≠ Q0) (hA : G.Cong A P0 A Q0)
    (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0) (pA : G.Per M A B)
    (pBN : G.BolyaiPar B N A M) (mC : G.Midpoint A B C) (rP : G.ReflectL A M N Pp) :
    ∃ F D E M0 Q1 K0 N1 X0, G.Corr B N F M0 ∧ G.Corr C Pp F M0 ∧ G.OS F M0 B C ∧
      G.Bet F D E ∧ G.Bet F E M0 ∧ D ≠ F ∧ D ≠ E ∧ E ≠ M0 ∧ G.Cong A B D E ∧
      (∀ U, G.Col F M0 U → G.Per U E B) ∧ (∀ U, G.Col F M0 U → G.Per U D C) ∧
      (¬ G.Col C Pp Q1 ∧ G.Bet B C Q1 ∧ Q1 ≠ C ∧ G.Midpoint K0 Pp Q1 ∧ G.Out C K0 D ∧ G.Per C K0 Pp) ∧
      (G.Out B N1 C ∧ G.Midpoint X0 N N1 ∧ G.Out B X0 E ∧ G.Per B X0 N) ∧
      (G.Cong Pp P0 Pp Q0 ∧ G.Cong D P0 D Q0 ∧ G.Cong E P0 E Q0) := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm ax.h3 ax.h4 ax.h6 ax.h7 h
  have c0 : ∀ X Y : P, G.Col X Y X := fun X Y => Or.inr (Or.inl (bt _ _))
  have c1 : ∀ X Y : P, G.Col X Y Y := fun X Y => Or.inl (bt _ _)
  have c132 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have crev : ∀ {X Y Z : P}, G.Col X Y Z → G.Col Z Y X := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot k)
  have rl : ∀ {U V X : P}, G.Col U V X → G.ReflectL U V X X := fun {U V X} k => by
    have r := refl_spec ax U V X
    rwa [reflectL_on_line ax r k] at r
  have nAMB := pBN.1
  have hAM : A ≠ M := fun e => nAMB (by rw [e]; exact Or.inl (bet_trivial_left ax.h3 ax.h4 ax.h6 ax.h7 _ _))
  have hBA : B ≠ A := fun e => nAMB (by rw [e]; exact c0 _ _)
  have hCA : C ≠ A := fun e => hBA (by rw [e] at mC; exact ax.h3 _ _ _ mC.2)
  have hNB : N ≠ B := pBN.2.1
  have hBC : B ≠ C := fun e => hBA (by
    have b := mC.1
    rw [← e] at b
    exact ax.h6 _ _ b)
  -- the mirror image in am
  have rB : G.ReflectL A M B C := reflectL_perp ax (Ne.symm hAM) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA) (Ne.symm hBA)
    (c1 _ _) mC
  have pCP : G.BolyaiPar C Pp A M :=
    reflectL_bolyai_par ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM rB rP (rl (c0 _ _)) (rl (c1 _ _)) pBN
  have hPC : Pp ≠ C := pCP.2.1
  have cgBC : G.CongA A B N A C Pp := reflectL_conga_img ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM (rl (c0 _ _)) rB rP (Ne.symm hBA) hNB
  have hCp : G.Cong C P0 C Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl mC.1 : G.Col B A C) hBA hB hA
  have hPp := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA hM hCp pCP
  have nABN := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pBN).1
  have cBCA : G.Col B C A := Or.inr (Or.inl (bs mC.1))
  have nBNC : ¬ G.Col B N C := fun k => nABN (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBC cBCA (c0 _ _) (c132 k))
  have oBAC : G.Out B A C := ⟨Ne.symm hBA, Ne.symm hBC, Or.inl mC.1⟩
  have oCAB : G.Out C A B := ⟨Ne.symm hCA, hBC, Or.inl (bs mC.1)⟩
  have cBCorr : G.Corr B N C Pp := ⟨bolyai_7_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pBN pCP nBNC,
    conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cgBC (out_symm oBAC) (out_refl ax.h3 ax.h4 hNB) (out_symm oCAB)
      (out_refl ax.h3 ax.h4 hPC)⟩
  -- q beyond c on the line bc, the bisector ck₀ of pcq
  obtain ⟨Q, bQ, hQC⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 B C
  have nCPB : ¬ G.Col C Pp B := cBCorr.1.1
  have nCPQ : ¬ G.Col C Pp Q := fun k => nCPB
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hQC (c0 _ _) (c132 k) (Or.inr (Or.inr bQ)))
  obtain ⟨K0, Q1, oQ1, mK0, hK0C, rK0, pK0⟩ := bisect_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nCPQ (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k))
  have bQ1 : G.Bet B C Q1 := bs (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm oQ1) (bs bQ))
  have hQ1C : Q1 ≠ C := oQ1.1
  have hPQ1 : Pp ≠ Q1 := fun e => nCPB (by rw [e]; exact Or.inr (Or.inr bQ1))
  have hK0P : K0 ≠ Pp := fun e => hPQ1 (by
    have m := mK0.2
    rw [e] at m
    exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 m))
  have hQ1p : G.Cong Q1 P0 Q1 Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bQ1 : G.Col B C Q1) hBC hB hCp
  have hK0p : G.Cong K0 P0 K0 Q0 :=
    plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inr (Or.inl (bs mK0.1)) : G.Col Pp Q1 K0) hPQ1 hPp hQ1p
  have nCKP : ¬ G.Col C K0 Pp := fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pK0 k with e | e
    · exact hK0C e.symm
    · exact hK0P e.symm
  have acP : G.Acute Pp C K0 := ⟨Pp, K0, C, per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pK0, Ne.symm hK0P, Ne.symm hK0C,
    per_acute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pK0) (Ne.symm hK0P) (Ne.symm hK0C)⟩
  obtain ⟨D, Sx, oD, pD, osS, pDS, hDp, hSp⟩ := limit_perp3 ax hup hn hS hPQ hA hM hB pBN hCp hPp hK0p nCKP acP
  have hDC : D ≠ C := oD.1
  have hCD : C ≠ D := Ne.symm hDC
  have hDS : D ≠ Sx := Ne.symm pDS.2.1
  have cCKD : G.Col C K0 D := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm oD)
  -- f on the line ds, f ≏ c; d is the foot of c on it
  obtain ⟨F, W, cF, kFC⟩ := corr_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pDS
  have hFW : F ≠ W := Ne.symm kFC.1.2.1
  have cW : G.Col D Sx W := omega_on_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pDS cF kFC.1
  have cFWD : G.Col F W D := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hDS cF cW (c0 _ _)
  have cFWS : G.Col F W Sx := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hDS cF cW (c1 _ _)
  have onDS : ∀ {U : P}, G.Col F W U → G.Col D Sx U := fun k =>
    col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hFW cFWD cFWS k
  have kCF : G.Corr C Pp F W := corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn kFC
  have fDC : ∀ U, G.Col F W U → G.Per U D C := fun U k =>
    per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pD) (Ne.symm hDS) (onDS k)
  obtain ⟨D1, oD1, fD1⟩ := foot_ray3 ax hup hn kCF.1.1 (corr_acute ax hup hn hS kCF)
  have eD1 : D1 = D := foot_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oD1)) fD1 cFWD fDC
  rw [eD1] at oD1
  have hDF : D ≠ F := oD1.1
  have hFp : G.Cong F P0 F Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cF hDS hDp hSp
  have hWp : G.Cong W P0 W Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cW hDS hDp hSp
  -- b ≏ f
  have pK0Q : G.Per Q1 K0 C := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ⟨Pp, midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 mK0, by
    obtain ⟨Q', mQ', e⟩ := pK0
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mQ' mK0] at e
    exact cong_symm ax.h1 ax.h2 e⟩
  have hK0Q : K0 ≠ Q1 := fun e => hK0P (by
    have m := mK0.2
    rw [e] at m ⊢
    exact (ax.h3 _ _ _ m).symm)
  have acQ1 : G.Acute Q1 C K0 := ⟨Q1, K0, C, pK0Q, Ne.symm hK0Q, Ne.symm hK0C,
    per_acute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pK0Q (Ne.symm hK0Q) (Ne.symm hK0C)⟩
  have acQ : G.Acute Q1 C D := acute_swap ax
    (acute_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (acute_swap ax acQ1 hQ1C hK0C) oD hQ1C) hDC hQ1C
  have nCKQ : ¬ G.Col C K0 Q1 := fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pK0Q (crev k) with e | e
    · exact hK0Q e.symm
    · exact hK0C e.symm
  have hBF : B ≠ F := fun e => by
    have pBDC : G.Per B D C := fDC B (by rw [e]; exact c0 _ _)
    have hBD : B ≠ D := fun e2 => hDF (by rw [← e2, e])
    have a : G.Acute B C D := ⟨B, D, C, pBDC, hBD, hCD, per_acute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pBDC hBD hCD⟩
    exact acute_supp_false ax hup hn (fun k => nCKQ (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCD (c0 _ _) (c132 cCKD)
      (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hBC) (c0 _ _) k (Or.inr (Or.inr (bs bQ1)))))) bQ1 hQ1C a acQ
  have kFB : G.Corr B N F W := bolyai_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cBCorr kFC
    (fun k => hBF (corr_unique3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cBCorr kFC k))
  obtain ⟨E, oE, fE⟩ := foot_ray3 ax hup hn kFB.1.1 (corr_acute ax hup hn hS kFB)
  have hEF : E ≠ F := oE.1
  have cFWE : G.Col F W E := c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oE)
  have hEp : G.Cong E P0 E Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cFWE hFW hFp hWp
  have nFWB := kFB.1.1
  have hBE : B ≠ E := fun e => nFWB (by rw [e]; exact cFWE)
  -- the reflection in cd: k and the ray cq
  have rDC : ∀ {X Y : P}, G.ReflectL C K0 X Y → G.ReflectL D C X Y := fun r =>
    reflectL_sameline ax (Ne.symm hK0C) hDC cCKD (c0 _ _) r
  obtain ⟨K, mK⟩ := reflect_exists ax.h1 ax.h2 ax.h4 D F
  obtain ⟨W1, mW1⟩ := reflect_exists ax.h1 ax.h2 ax.h4 D W
  have rF : G.ReflectL D C F K := reflectL_perp ax hCD (fDC F (c0 _ _)) hDF (c1 _ _) mK
  have rW : G.ReflectL D C W W1 := reflectL_perp ax hCD (fDC F (c0 _ _)) hDF
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hFW cFWD (c0 _ _) (c1 _ _)) mW1
  have kK : G.Corr K W1 C Q1 :=
    reflectL_corr ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hDC rF rW (rl (c1 _ _)) (rDC rK0) kFC
  -- the reflection in be: f* and the ray bn*
  obtain ⟨Fs, mFs⟩ := reflect_exists ax.h1 ax.h2 ax.h4 E F
  obtain ⟨W2, mW2⟩ := reflect_exists ax.h1 ax.h2 ax.h4 E W
  have rFs : G.ReflectL E B F Fs := reflectL_perp ax hBE (fE F (c0 _ _)) hEF (c1 _ _) mFs
  have rW2 : G.ReflectL E B W W2 := reflectL_perp ax hBE (fE F (c0 _ _)) hEF
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hFW cFWE (c0 _ _) (c1 _ _)) mW2
  have rN := refl_spec ax E B N
  have kFs : G.Corr Fs W2 B (refl ax E B N) :=
    reflectL_corr ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hBE) rFs rW2 (rl (c1 _ _)) rN (corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn kFB)
  set N1 := refl ax E B N with hN1
  have hKF : K ≠ F := fun e => hDF (by
    have b := mK.1
    rw [e] at b
    exact (ax.h6 _ _ b).symm)
  have hFsF : Fs ≠ F := fun e => hEF (by
    have b := mFs.1
    rw [e] at b
    exact (ax.h6 _ _ b).symm)
  have hKD : K ≠ D := fun e => hDF (by rw [e] at mK; exact (ax.h3 _ _ _ mK.2).symm)
  have hFsE : Fs ≠ E := fun e => hEF (by rw [e] at mFs; exact (ax.h3 _ _ _ mFs.2).symm)
  have oKDW : G.Out K D W1 :=
    out_reflect ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oD1 mK ⟨bt _ _, cong_refl ax.h1 ax.h2 _ _⟩ mW1
  have oFsEW : G.Out Fs E W2 :=
    out_reflect ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oE mFs ⟨bt _ _, cong_refl ax.h1 ax.h2 _ _⟩ mW2
  have oKFD : G.Out K F D := ⟨Ne.symm hKF, Ne.symm hKD, Or.inr (bs mK.1)⟩
  have oFsFE : G.Out Fs F E := ⟨Ne.symm hFsF, Ne.symm hFsE, Or.inr (bs mFs.1)⟩
  have oFKFs : G.Out F K Fs := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hKF, hDF, Or.inr mK.1⟩ oD1)
    (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm oE) ⟨hEF, hFsF, Or.inl mFs.1⟩)
  obtain ⟨Y, bY, hFY⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 K F
  have bFsY : G.Bet Fs F Y := bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oFKFs bY
  have hYFs : Y ≠ Fs := fun e => hFsF (by rw [e] at bFsY; exact ax.h6 _ _ bFsY)
  have hYK : Y ≠ K := fun e => hKF (by rw [e] at bY; exact ax.h6 _ _ bY)
  -- the ray bn* is bq
  have onL : ∀ {X Z U : P}, G.Col F W X → G.Col F W Z → X ≠ Z → G.Col X Z U → G.Col F W U :=
    fun {X Z U} cX cZ hXZ cU => col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXZ (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hFW cX cZ (c0 _ _))
      (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hFW cX cZ (c1 _ _)) cU
  have cFWK : G.Col F W K := onL (c0 _ _) cFWD (Ne.symm hDF) (Or.inl mK.1)
  have cFWFs : G.Col F W Fs := onL (c0 _ _) cFWE (Ne.symm hEF) (Or.inl mFs.1)
  have hKp : G.Cong K P0 K Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cFWK hFW hFp hWp
  have hFsp : G.Cong Fs P0 Fs Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cFWFs hFW hFp hWp
  have hQ1B : Q1 ≠ B := fun e => hBC (by rw [e] at bQ1; exact ax.h6 _ _ bQ1)
  have pBK : G.BolyaiPar B Q1 K W1 := par_swap ax hup hn
    (par_tgt3 ax hup hPQ hB hCp hQ1p hKp kK.1 bQ1 hQ1B hQ1C)
  have pBY : G.BolyaiPar B Q1 Fs Y := by
    refine par_tgt_any ax hup hn pBK (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hYK, Ne.symm hKF, Or.inr bY⟩
      (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oKFD oKDW)) ?_ hYFs
    rcases oFKFs.2.2 with b | b
    · exact Or.inr (bs (bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (bs bY) b (Ne.symm hKF)))
    · exact Or.inl (bs (bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (bs bFsY) b (Ne.symm hFsF)))
  have oFsY : G.Out Fs W2 Y := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oFsFE oFsEW))
    ⟨Ne.symm hFsF, hYFs, Or.inl bFsY⟩
  have oN1Q : G.Out B N1 Q1 := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn
    (bolyai_par_tgt_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (par_swap ax hup hn kFs.1) oFsY) pBY
  -- §22 along bq: f*k ≡ bc
  have kFs' : G.Corr Fs W2 B Q1 := corr_out ax kFs oN1Q
  obtain ⟨Dx, oDx, eDx⟩ := out_construct ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oFsEW.2.1 hBC
  obtain ⟨N', kDx, -, -⟩ := corr_shift ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn kFs' bQ1 (Ne.symm hBC) (Ne.symm hQ1C) oDx
    (cong_symm ax.h1 ax.h2 eDx)
  have cFWY : G.Col F W Y := onL cFWK (c0 _ _) hKF (Or.inl bY)
  have cFsYW2 : G.Col Fs Y W2 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm oFsY)
  have cFWW2 : G.Col F W W2 := onL cFWFs cFWY (Ne.symm hYFs) cFsYW2
  have cFWDx : G.Col F W Dx := onL cFWFs cFWW2 (Ne.symm oFsEW.2.1) (c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oDx))
  have cFWW1 : G.Col F W W1 := onL cFWK cFWD hKD (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oKDW)
  have eK : K = Dx := corr_unique3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn kK kDx (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hFW cFWK cFWW1 cFWDx)
  rw [← eK] at oDx eDx
  have bFKFs : G.Bet F K Fs := by
    have o : G.Out Fs K F := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oDx (out_symm (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oFsFE oFsEW))
    rcases oFKFs.2.2 with b | b
    · exact b
    · rcases o.2.2 with b' | b'
      · exact absurd (bet_antisymm ax.h6 ax.h7 b' (bs b)).symm o.1
      · exact absurd (bet_antisymm ax.h6 ax.h7 b' b) hFsF
  -- lengths: fe = fd + ab
  obtain ⟨Z0, bZ, hZ⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 M A
  let Fr : G.Frame := ⟨Z0, A, M, bs bZ, Ne.symm hZ, hAM⟩
  have l1 := Fr.len_add ax bFKFs
  have l2 := Fr.len_add ax mFs.1
  have l3 := Fr.len_add ax mK.1
  have l4 := Fr.len_add ax mC.1
  have e2 := Fr.len_cong ax mFs.2
  have e3 := Fr.len_cong ax mK.2
  have e4 := Fr.len_cong ax mC.2
  have e5 := Fr.len_cong ax eDx
  rw [Fr.len_comm ax Fs K] at e5
  have pos := Fr.len_pos ax hBA
  have key : Fr.len ax F E = Fr.len ax F D + Fr.len ax B A := by
    linarith [l1, l2, l3, l4, e2, e3, e4, e5]
  have oDE : G.Out F D E := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oD1 (out_symm oE)
  have bDE : G.Bet F D E := by
    rcases oDE.2.2 with b | b
    · exact b
    · have l := Fr.len_add ax b
      linarith [l, key, pos, Fr.len_nonneg ax E D]
  have l5 := Fr.len_add ax bDE
  have eDE : G.Cong A B D E := (Fr.cong_iff_len_eq ax).2 (by
    rw [Fr.len_comm ax A B]
    linarith [l5, key])
  have hDE : D ≠ E := fun e => by
    rw [← e, Fr.len_self ax] at l5
    linarith [l5, key, pos, e ▸ key]
  -- the axis end m₀
  obtain ⟨M0, bM0, hEM0⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 F E
  have hM0F : M0 ≠ F := fun e => hEF (by rw [e] at bM0; exact (ax.h6 _ _ bM0).symm)
  have oWM0 : G.Out F W M0 := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm oE) ⟨hEF, hM0F, Or.inl bM0⟩
  have cM0 : G.Col F W M0 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oWM0
  have toL : ∀ {U : P}, G.Col F M0 U → G.Col F W U := fun k => onL (c0 _ _) cM0 (Ne.symm hM0F) k
  have kB0 := corr_out ax kFB oWM0
  have kC0 := corr_out ax kCF oWM0
  have osBC : G.OS F M0 B C := by
    have o := par_line_os ax hup hPQ hFsp (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cFWY hFW hFp hWp) hB pBY
      (c132 (Or.inl bQ1) : G.Col B Q1 C)
    exact os_sameline ax (Ne.symm hYFs) (Ne.symm hM0F) (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hFW cFWFs cFWY (c0 _ _))
      (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hFW cFWFs cFWY cM0) o
  -- x₀, the midpoint of nn*, on the ray be
  obtain ⟨X0, cX0, mX0, aX0⟩ := rN
  have pX0 : G.Per B X0 N := ⟨N1, mX0, aX0 B (c1 _ _)⟩
  have pEN : G.BolyaiPar B N E M0 :=
    par_tgt_any ax hup hn kB0.1 (out_refl ax.h3 ax.h4 hM0F) (Or.inl bM0) (Ne.symm hEM0)
  have nEBN := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pEN).1
  have hX0B : X0 ≠ B := fun e => nBNC (by
    have b := mX0.1
    rw [e] at b
    have o : G.Out B N1 C := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oN1Q ⟨hQ1B, Ne.symm hBC, Or.inr bQ1⟩
    exact Or.inr (Or.inr (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o (bs b))))
  have hNX0 : N ≠ X0 := fun e => nEBN (by rw [e]; exact cX0)
  have oX0 : G.Out B X0 E := by
    rcases bet_or_out ax.h3 ax.h4 ax.h6 ax.h7 hX0B (Ne.symm hBE) (col_rot (col_rot (col_swap ax.h3 ax.h4 ax.h6 ax.h7 cX0)) ) with b | o
    · exfalso
      have a1 : G.Acute E B N := par_acute ax hup hn hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (fE M0 cM0)) pEN
      have a2 : G.Acute N B X0 := ⟨N, X0, B, per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX0, hNX0, Ne.symm hX0B,
        per_acute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX0) hNX0 (Ne.symm hX0B)⟩
      exact acute_supp_false ax hup hn (fun k => by
        rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX0 k with e | e
        · exact hX0B e.symm
        · exact hNX0 e) b (Ne.symm hBE) (acute_swap ax a2 hNB hX0B) a1
    · exact o
  exact ⟨F, D, E, M0, Q1, K0, N1, X0, kB0, kC0, osBC, bDE, bM0, hDF, hDE, hEM0, eDE,
    fun U k => fE U (toL k), fun U k => fDC U (toL k), ⟨fun k => nCPB (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hQ1C) (c0 _ _) (c132 k) (Or.inr (Or.inr bQ1))),
      bQ1, hQ1C, mK0, out_symm oD, pK0⟩,
    ⟨out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oN1Q ⟨hQ1B, Ne.symm hBC, Or.inr bQ1⟩, mX0, oX0, pX0⟩, hPp, hDp, hEp⟩


/-! ### Bolyai §29: Y = cot ½u -/

include hup hn in
/-- **§28 with a right angle at c, without naming the foot of c on bn**: it exists on the ray bn,
as the angle cbn is acute in S (`par_acute`, `foot_ray3`). -/
theorem bolyai_28_acute (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {B C : P}
    (sB : L.Side B) (hBA : B ≠ L.A) (uB : G.Le L.A B L.A L.E) (bC : G.Bet L.A C L.M)
    (hCA : C ≠ L.A) (hCM : C ≠ L.M) (fC : ∀ U, G.Col L.A L.M U → G.Per U C B)
    {Av Mv Rv Sv Uv Wv Cv Dv Yv Zv : P} (tv : G.RightL Av Mv Rv Sv Uv Wv Cv Dv Yv Zv)
    (gv : G.CongA C B (L.axis ax B) Yv Av Zv)
    (uv1 : G.Le Av Cv L.A L.E) (uv2 : G.Le Dv Cv L.A L.E) :
    L.bigX ax hup hn C bC hCM * L.chordAlen ax hup hn Dv Cv = L.chordAlen ax hup hn Av Cv := by
  have cBN : G.Corr B (L.axis ax B) L.A L.M := (L.axis_spec ax sB.1).1.resolve_left (fun h => hBA h.1)
  have p : G.BolyaiPar B (L.axis ax B) C L.M :=
    par_tgt_any ax hup hn cBN.1 (out_refl ax.h3 ax.h4 (Ne.symm L.hAM)) (Or.inl bC) (Ne.symm hCM)
  have a := par_acute ax hup hn hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (fC L.M (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))) p
  have nC := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p).1
  obtain ⟨D, oD, fD⟩ := foot_ray3 ax hup hn (fun k => nC (col_rot (col_rot k))) a
  exact L.bolyai_28_right ax hup hn hS hArc sB hBA uB bC hCA hCM fC fD oD tv gv uv1 uv2

/-- A bisector of a proper angle abn is not on the side ab. -/
theorem bisector_off {A B N W : P} (nN : ¬ G.Col B A N) (i : G.InAngle W A B N)
    (c : G.CongA A B W W B N) : ¬ G.Col B A W := by
  intro k
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have c132 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  obtain ⟨hAB, hNB, hWB, X, bX, h⟩ := i
  have cX : G.Col B A X := by
    rcases h with e | o
    · rw [e]; exact Or.inr (Or.inl (bt _ _))
    · exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hWB) (Or.inr (Or.inl (bt _ _))) (c132 k) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm o))
  have eX : X = A := by
    by_contra hXA
    exact nN (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hXA) (col_rot cX) (Or.inr (Or.inl (bt _ _))) (Or.inl bX))
  rcases h with e | o
  · exact hAB (eX.symm.trans e)
  · rw [eX] at o
    have o2 : G.Out B W N := conga_out_zero ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 c) o
    exact nN (c132 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hWB) (Or.inr (Or.inl (bt _ _))) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o2) (c132 k)))

/-- A point inside a proper angle of a plane is in the plane. -/
theorem inangle_plane {P0 Q0 A B N W : P} (nN : ¬ G.Col B A N) (hA : G.Cong A P0 A Q0)
    (hB : G.Cong B P0 B Q0) (hN : G.Cong N P0 N Q0) (i : G.InAngle W A B N) :
    G.Cong W P0 W Q0 := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  obtain ⟨-, -, -, X, bX, h⟩ := i
  have hAN : A ≠ N := fun e => nN (by rw [e]; exact Or.inl (bt _ _))
  have hX : G.Cong X P0 X Q0 :=
    plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bX)) : G.Col A N X) hAN hA hN
  rcases h with e | o
  · rw [e] at bX
    exact absurd (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bX))) nN
  · exact in_of_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm o) hB hX

include hup hn in
/-- **Bolyai, Appendix §29** ("Si bam = R, ab = y, et bn ∥ am sit; erit in S, Y = cot ½u";
Fig. 14): for ab ⊥ am, bn ∥ am and u = abn, Bolyai's Y for the distance y = ab — the ratio
of corresponding arcs of L at that distance (§23), here at c′ with ac′ ≡ ab on the axis of any
L-frame — is cot ½u = sin (R − ½u) : sin ½u.  The ray bw halves u and bw₂ halves the
supplementary angle nbv, so nbw₂ = R − ½u; sines as leg : hypotenuse of right L-triangles t₁
(angle ½u) and t₂ (angle R − ½u):  Y · (d₁ h₂) = h₁ d₂.
Proof (`fig14`): on the line fm₀ parallel to bn and cp, with b ≏ f ≏ c, feet e of b and d of c
and de ≡ ab: Z = X(fe) = 1 : sin ½u and V = X(fd) = 1 : sin (R − ½u) by §28
(`bolyai_28_acute`), and Z = V · Y by §24 (`ratio_mul`, `ratio_transport`).
Footprint: A1–A8, A11, `Upper3`, `Normal3`, S and arc continuity. -/
theorem bolyai_29 (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    {A M B N V W W₂ C' : P} (pA : G.Per M A B) (pBN : G.BolyaiPar B N A M)
    (iW : G.InAngle W A B N) (cW : G.CongA A B W W B N) (bV : G.Bet A B V) (hVB : V ≠ B)
    (iW₂ : G.InAngle W₂ N B V) (cW₂ : G.CongA N B W₂ W₂ B V)
    (bC' : G.Bet L.A C' L.M) (hC'M : C' ≠ L.M) (eC' : G.Cong L.A C' A B)
    {A₁ M₁ R₁ S₁ U₁ V₁ C₁ D₁ Y₁ Z₁ A₂ M₂ R₂ S₂ U₂ V₂ C₂ D₂ Y₂ Z₂ : P}
    (t₁ : G.RightL A₁ M₁ R₁ S₁ U₁ V₁ C₁ D₁ Y₁ Z₁) (t₂ : G.RightL A₂ M₂ R₂ S₂ U₂ V₂ C₂ D₂ Y₂ Z₂)
    (g₁ : G.CongA A B W Y₁ A₁ Z₁) (g₂ : G.CongA N B W₂ Y₂ A₂ Z₂)
    (u₁ : G.Le A₁ C₁ L.A L.E) (v₁ : G.Le D₁ C₁ L.A L.E)
    (u₂ : G.Le A₂ C₂ L.A L.E) (v₂ : G.Le D₂ C₂ L.A L.E) :
    L.bigX ax hup hn C' bC' hC'M * (L.chordAlen ax hup hn D₁ C₁ * L.chordAlen ax hup hn A₂ C₂) =
      L.chordAlen ax hup hn A₁ C₁ * L.chordAlen ax hup hn D₂ C₂ := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm ax.h3 ax.h4 ax.h6 ax.h7 h
  have c0 : ∀ X Y : P, G.Col X Y X := fun X Y => Or.inr (Or.inl (bt _ _))
  have c1 : ∀ X Y : P, G.Col X Y Y := fun X Y => Or.inl (bt _ _)
  have c132 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have nAMB := pBN.1
  have hAM : A ≠ M := fun e => nAMB (by rw [e]; exact Or.inl (bet_trivial_left ax.h3 ax.h4 ax.h6 ax.h7 _ _))
  have hBA : B ≠ A := fun e => nAMB (by rw [e]; exact c0 _ _)
  have hNB : N ≠ B := pBN.2.1
  have nABN := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pBN).1
  have nBAN : ¬ G.Col B A N := fun k => nABN (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  have cVBA : G.Col B V A := Or.inr (Or.inr bV)
  have nBNV : ¬ G.Col B N V := fun k => nBAN (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hVB) (c0 _ _) cVBA (c132 k))
  obtain ⟨P0, Q0, hPQ, hA, hM, hB⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M B
  have hN := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA hM hB pBN
  have hV : G.Cong V P0 V Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bV : G.Col A B V) (Ne.symm hBA) hA hB
  have hW := inangle_plane ax nBAN hA hB hN iW
  have hW₂ := inangle_plane ax nBNV hN hB hV iW₂
  obtain ⟨C, mC⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A B
  have rP := refl_spec ax A M N
  obtain ⟨F, D, E, M0, Q1, K0, N1, X0, kB, kC, osBC, bDE, bEM, hDF, hDE, hEM, eDE, fE, fD,
    ⟨nCPQ, bQ1, hQ1C, mK0, oK0, pK0⟩, ⟨oN1, mX0, oX0, pX0⟩, hPp, hDp, hEp⟩ :=
    fig14 ax hup hn hS hPQ hA hM hB pA pBN mC rP
  set Pp := refl ax A M N with hPpd
  have hBC : B ≠ C := fun e => hBA (by
    have b := mC.1
    rw [← e] at b
    exact ax.h6 _ _ b)
  have hPC : Pp ≠ C := kC.1.2.1
  have hCp : G.Cong C P0 C Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl mC.1 : G.Col B A C) hBA hB hA
  have hQ1p : G.Cong Q1 P0 Q1 Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bQ1 : G.Col B C Q1) hBC hB hCp
  have hEF : E ≠ F := fun e => hDF (by rw [e] at bDE; exact (ax.h6 _ _ bDE).symm)
  have hEB : E ≠ B := oX0.2.1
  have hDC : D ≠ C := oK0.2.1
  -- ½u at b: ebn ≡ abw
  have oN1A : G.Out B N1 A := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oN1 ⟨Ne.symm hBC, Ne.symm hBA, Or.inr mC.1⟩
  have hN1p : G.Cong N1 P0 N1 Q0 := in_of_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oN1A hB hA
  have eN1 : G.Cong B N1 B N := by
    obtain ⟨T, mT, e⟩ := pX0
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mT mX0] at e
    exact cong_symm ax.h1 ax.h2 e
  have cE : G.CongA N1 B E E B N := conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_refl ax.h3 ax.h4 oN1.1) (out_refl ax.h3 ax.h4 oX0.1)
      (out_refl ax.h3 ax.h4 hNB) (out_refl ax.h3 ax.h4 oX0.1) eN1 (cong_refl ax.h1 ax.h2 B X0)
      (cong_symm ax.h1 ax.h2 (cong_right_comm ax.h1 ax.h2 mX0.2)))
      (out_refl ax.h3 ax.h4 oN1.1) (out_symm oX0) (out_refl ax.h3 ax.h4 hNB) (out_symm oX0))
    (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hNB hEB)
  have nN1 : ¬ G.Col B N1 N := fun k => nBAN
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm oN1.1) (c0 _ _) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oN1A) k)
  have iE : G.InAngle E N1 B N := ⟨oN1.1, hNB, hEB, X0, bs mX0.1, Or.inr oX0⟩
  have a₁ : G.CongA N1 B E A B W := half_conga3 ax hup hPQ hN1p hB hN hEp hA hB hN hW nN1 nBAN
    (bisector_off ax nN1 iE cE) (bisector_off ax nBAN iW cW) iE cE iW cW
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hBA) hNB) oN1A (out_refl ax.h3 ax.h4 hNB)
      (out_refl ax.h3 ax.h4 (Ne.symm hBA)) (out_refl ax.h3 ax.h4 hNB))
  have b₁ : G.CongA E B N Y₁ A₁ Z₁ :=
    conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 cE) (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 a₁ g₁)
  -- R − ½u at c: dcp ≡ nbw₂
  have rB : G.ReflectL A M B C := reflectL_perp ax (Ne.symm hAM) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA) (Ne.symm hBA)
    (c1 _ _) mC
  have rA : G.ReflectL A M A A := by
    have r := refl_spec ax A M A
    rwa [reflectL_on_line ax r (c0 _ _)] at r
  have cgBC : G.CongA A B N A C Pp := reflectL_conga_img ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM rA rB rP (Ne.symm hBA) hNB
  have bAQ : G.Bet A C Q1 := bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 mC.1 bQ1
  have cS : G.CongA Pp C Q1 N B V :=
    conga_symm ax.h1 ax.h2 (conga_comm ax.h1 ax.h2 (conga_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cgBC bV hVB bAQ hQ1C))
  have cD : G.CongA Pp C D D C Q1 := conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_refl ax.h3 ax.h4 hPC) (out_refl ax.h3 ax.h4 oK0.1)
      (out_refl ax.h3 ax.h4 hQ1C) (out_refl ax.h3 ax.h4 oK0.1) (by
        obtain ⟨T, mT, e⟩ := pK0
        rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mT mK0] at e
        exact e) (cong_refl ax.h1 ax.h2 C K0) (cong_right_comm ax.h1 ax.h2 mK0.2 ))
      (out_refl ax.h3 ax.h4 hPC) (out_symm oK0) (out_refl ax.h3 ax.h4 hQ1C) (out_symm oK0))
    (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hQ1C hDC)
  have iD : G.InAngle D Pp C Q1 := ⟨hPC, hQ1C, hDC, K0, mK0.1, Or.inr oK0⟩
  have a₂ : G.CongA Pp C D N B W₂ := half_conga3 ax hup hPQ hPp hCp hQ1p hDp hN hB hV hW₂ nCPQ nBNV
    (bisector_off ax nCPQ iD cD) (bisector_off ax nBNV iW₂ cW₂) iD cD iW₂ cW₂ cS
  have b₂ : G.CongA D C Pp Y₂ A₂ Z₂ :=
    conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hDC hPC) (conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 a₂ g₂)
  -- a unit at least L's, fb and fc
  have hBF : B ≠ F := fun e => kB.1.1 (by rw [e]; exact c0 _ _)
  have hCF : C ≠ F := fun e => kC.1.1 (by rw [e]; exact c0 _ _)
  obtain ⟨E', sE', l0, l1, l2⟩ : ∃ E', L.Side E' ∧ G.Le L.A L.E L.A E' ∧ G.Le F B L.A E' ∧
      G.Le F C L.A E' := by
    obtain ⟨S1, s1, e1⟩ := L.side_at ax hup hn (C := F) (D := B)
    obtain ⟨S2, s2, e2⟩ := L.side_at ax hup hn (C := F) (D := C)
    have r : ∀ X Y : P, G.Le X Y X Y := fun X Y => le_refl ax.h1 ax.h2 ax.h3 ax.h4 X Y
    have t1 : G.Le F B L.A S1 := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (r F B) (cong_refl ax.h1 ax.h2 _ _) (cong_symm ax.h1 ax.h2 e1)
    have t2 : G.Le F C L.A S2 := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (r F C) (cong_refl ax.h1 ax.h2 _ _) (cong_symm ax.h1 ax.h2 e2)
    rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A L.E L.A S1 with h | h <;> rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A S1 L.A S2 with h' | h'
    · exact ⟨S2, s2, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h h', le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t1 h', t2⟩
    · exact ⟨S1, s1, h, t1, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t2 h'⟩
    · rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A L.E L.A S2 with h2 | h2
      · exact ⟨S2, s2, h2, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t1 h', t2⟩
      · exact ⟨L.E, L.E_side ax, r _ _, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t1 h, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t2 h2⟩
    · exact ⟨L.E, L.E_side ax, r _ _, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t1 h, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t2 (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h' h)⟩
  have hE'A : E' ≠ L.A := fun e => L.hEA (by
    rw [e] at l0
    obtain ⟨Y, bY, cY⟩ := l0
    rw [← ax.h6 _ _ bY] at cY
    exact (ax.h3 _ _ _ cY).symm)
  have rU := L.ratio_withUnit ax hup hn sE'.1 hE'A sE' l0 (hArc _) bC'
    (fun e => hBA (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 (by rw [e] at eC'; exact eC'))).symm) hC'M
  set L1 := L.withUnit E' sE'.1 hE'A with hL1
  -- the frame on the line fm₀, with b and c on its side
  have hFp : G.Cong F P0 F Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl (bs bDE) : G.Col E D F) (Ne.symm hDE) hEp hDp
  have hM0p : G.Cong M0 P0 M0 Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bEM : G.Col F E M0) (Ne.symm hEF) hFp hEp
  obtain ⟨Lf, eA, eM, eP, eQ, sB, eU⟩ := frame_on ax hup hn L1 hPQ hFp hM0p hB (Or.inr ⟨N, kB⟩) kB.1.1
  subst eA eM eP eQ
  have sC : Lf.Side C := ⟨⟨Or.inr ⟨Pp, kC⟩, hCp⟩, Or.inr (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (sB.2.resolve_left hBF) osBC)⟩
  have bDM : G.Bet D E Lf.M := bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 bDE bEM
  have bFDM : G.Bet Lf.A D Lf.M := bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 bDE bEM
  have hDM : D ≠ Lf.M := fun e => hDE (by
    rw [← e] at bDM
    exact ax.h6 _ _ bDM)
  have uE : ∀ {X Y : P}, G.Le X Y L.A E' → G.Le X Y Lf.A Lf.E := fun h =>
    le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h (cong_refl ax.h1 ax.h2 _ _) eU
  -- §28 at b and at c
  have axB : ∀ {X N : P}, Lf.Side X → X ≠ Lf.A → G.Corr X N Lf.A Lf.M → G.Out X (Lf.axis ax X) N :=
    fun {X N} sX hX k => omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn
      ((Lf.axis_spec ax sX.1).1.resolve_left (fun h => hX h.1)).1 k.1
  have tl : ∀ {X Y : P}, G.Le X Y L.A L.E → G.Le X Y Lf.A Lf.E := fun h => uE (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h l0)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY₁, hZ₁, -⟩ := id t₁
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY₂, hZ₂, -⟩ := id t₂
  have z := Lf.bolyai_28_acute ax hup hn hS hArc sB hBF (uE l1) bEM hEF hEM fE t₁
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b₁ (out_refl ax.h3 ax.h4 hEB) (axB sB hBF kB) (out_refl ax.h3 ax.h4 hY₁)
      (out_refl ax.h3 ax.h4 hZ₁)) (tl u₁) (tl v₁)
  have v := Lf.bolyai_28_acute ax hup hn hS hArc sC hCF (uE l2) bFDM hDF hDM fD t₂
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b₂ (out_refl ax.h3 ax.h4 hDC) (axB sC hCF kC) (out_refl ax.h3 ax.h4 hY₂)
      (out_refl ax.h3 ax.h4 hZ₂)) (tl u₂) (tl v₂)
  -- §24: Z = V · Y
  have m := Lf.ratio_mul ax hup hn bFDM hDF hDM bDM (Ne.symm hDE) hEM bEM
  have hC'A : C' ≠ L.A := fun e => hBA (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 (by rw [e] at eC'; exact eC'))).symm
  have tr := L1.ratio_transport ax hup hn (Lf.shiftU ax hup hn D bFDM hDM)
    (cong_trans ax.h1 ax.h2 eU (cong_symm ax.h1 ax.h2 (Lf.unitPt_spec ax hup hn bFDM hDM).2.2.1))
    (C := C') (C' := E) bC' hC'A hC'M bDM (Ne.symm hDE) hEM (cong_trans ax.h1 ax.h2 eC' eDE)
  rw [tr, rU] at m
  have r0 := Lf.ratio_pos ax hup hn bFDM hDF hDM (hArc _)
  have r1 := L.ratio_pos ax hup hn bC' hC'A hC'M (hArc _)
  -- back to L's unit
  have hle : G.Le L.A L.E Lf.A Lf.E := uE l0
  have k0 := Lf.chordAlen_pos ax hup hn (hArc _) (Ne.symm L.hEA)
  rw [Lf.chordAlen_scale ax hup hn L hle v₁, Lf.chordAlen_scale ax hup hn L hle u₁] at z
  rw [Lf.chordAlen_scale ax hup hn L hle v₂, Lf.chordAlen_scale ax hup hn L hle u₂] at v
  unfold bigX at z v ⊢
  rw [m] at z
  have z' : L.chordAlen ax hup hn D₁ C₁ = Lf.ratio ax hup hn D bFDM hDM *
      L.ratio ax hup hn C' bC' hC'M * L.chordAlen ax hup hn A₁ C₁ := by
    rw [one_div, inv_mul_eq_iff_eq_mul₀ (mul_pos r0 r1).ne'] at z
    exact mul_left_cancel₀ k0.ne' (by linear_combination z)
  have v' : L.chordAlen ax hup hn D₂ C₂ = Lf.ratio ax hup hn D bFDM hDM *
      L.chordAlen ax hup hn A₂ C₂ := by
    rw [one_div, inv_mul_eq_iff_eq_mul₀ r0.ne'] at v
    exact mul_left_cancel₀ k0.ne' (by linear_combination v)
  rw [one_div, inv_mul_eq_iff_eq_mul₀ r1.ne', z', v']
  ring

/-! ### §30, stage a: arcs of L of any length, and ○ as a function of the radius -/

include hup hn in
/-- An L-frame whose unit is at least L's unit and four given segments (`big_frame`, twice). -/
theorem big_frame4 (X1 Y1 X2 Y2 X3 Y3 X4 Y4 : P) :
    ∃ L1 : G.LFrame, G.Le L.A L.E L1.A L1.E ∧ G.Le X1 Y1 L1.A L1.E ∧ G.Le X2 Y2 L1.A L1.E ∧
      G.Le X3 Y3 L1.A L1.E ∧ G.Le X4 Y4 L1.A L1.E := by
  obtain ⟨L1, h0, h1, h2, h3⟩ := L.big_frame ax hup hn X1 Y1 X2 Y2 X3 Y3
  obtain ⟨L2, k0, k1, -, -⟩ := L1.big_frame ax hup hn X4 Y4 X4 Y4 X4 Y4
  exact ⟨L2, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h0 k0, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h1 k0, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h2 k0, le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h3 k0, k1⟩

/-- **The arc of L over the chord xy, of any length**, in the unit arc of L: measured in a frame
whose unit holds the chord (`chordAlen` is cut off at its unit) and rescaled. -/
noncomputable def arc (X Y : P) : ℝ :=
  let L1 := Classical.choose (L.big_frame4 ax hup hn X Y X Y X Y X Y)
  L1.chordAlen ax hup hn X Y / L1.chordAlen ax hup hn L.A L.E

/-- The arc can be read in any frame whose unit holds L's unit and the chord. -/
theorem arc_eq (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) (L1 : G.LFrame)
    (hle : G.Le L.A L.E L1.A L1.E) {X Y : P} (h : G.Le X Y L1.A L1.E) :
    L.arc ax hup hn X Y = L1.chordAlen ax hup hn X Y / L1.chordAlen ax hup hn L.A L.E := by
  have sp := Classical.choose_spec (L.big_frame4 ax hup hn X Y X Y X Y X Y)
  have two : ∀ La Lb : G.LFrame, G.Le La.A La.E Lb.A Lb.E → G.Le L.A L.E La.A La.E →
      G.Le X Y La.A La.E → La.chordAlen ax hup hn X Y / La.chordAlen ax hup hn L.A L.E =
        Lb.chordAlen ax hup hn X Y / Lb.chordAlen ax hup hn L.A L.E := by
    intro La Lb hab h1 h2
    rw [Lb.chordAlen_scale ax hup hn La hab h1, Lb.chordAlen_scale ax hup hn La hab h2]
    have p := Lb.chordAlen_pos ax hup hn (hArc _) (Ne.symm La.hEA)
    rw [mul_div_mul_left _ _ p.ne']
  unfold arc
  rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Classical.choose (L.big_frame4 ax hup hn X Y X Y X Y X Y)).A
    (Classical.choose (L.big_frame4 ax hup hn X Y X Y X Y X Y)).E L1.A L1.E with q | q
  · exact two _ _ q sp.1 sp.2.1
  · exact (two _ _ q hle h).symm

/-- Within L's unit the arc is `chordAlen`. -/
theorem arc_unit (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {X Y : P}
    (h : G.Le X Y L.A L.E) : L.arc ax hup hn X Y = L.chordAlen ax hup hn X Y := by
  rw [L.arc_eq ax hup hn hArc L (le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _) h,
    ← L.alen_chord ax hup hn L (cong_refl ax.h1 ax.h2 _ _) (L.E_side ax), L.alen_unit ax hup hn, div_one]

theorem arc_congr (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {X Y X' Y' : P}
    (e : G.Cong X Y X' Y') : L.arc ax hup hn X Y = L.arc ax hup hn X' Y' := by
  obtain ⟨L1, h0, h1, h2, -, -⟩ := L.big_frame4 ax hup hn X Y X' Y' X Y X Y
  rw [L.arc_eq ax hup hn hArc L1 h0 h1, L.arc_eq ax hup hn hArc L1 h0 h2,
    L1.chordAlen_congr ax hup hn e]

theorem arc_pos (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {X Y : P} (h : X ≠ Y) :
    0 < L.arc ax hup hn X Y := by
  obtain ⟨L1, h0, h1, -, -, -⟩ := L.big_frame4 ax hup hn X Y X Y X Y X Y
  rw [L.arc_eq ax hup hn hArc L1 h0 h1]
  exact div_pos (L1.chordAlen_pos ax hup hn (hArc _) h)
    (L1.chordAlen_pos ax hup hn (hArc _) (Ne.symm L.hEA))

include hup hn in
/-- **The arc is a continuous function of its chord**: x and y in the frame of L, for a chord of
length ℓ > 0 and ε > 0 there is δ > 0 such that chords within δ of ℓ have arcs within ε. -/
theorem arc_cont (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) (Fr : G.Frame) {X Y : P}
    (hXY : X ≠ Y) {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ X' Y',
      |Fr.len ax X' Y' - Fr.len ax X Y| < δ → |L.arc ax hup hn X' Y' - L.arc ax hup hn X Y| < ε := by
  -- a frame whose unit is longer than xy
  obtain ⟨Z, bZ, hZ⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 X Y
  obtain ⟨L1, h0, h1, -, -, -⟩ := L.big_frame4 ax hup hn X Z X Z X Z X Z
  have hXYle : G.Le X Y L1.A L1.E := le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨Y, bZ, cong_refl ax.h1 ax.h2 _ _⟩ h1
  have kp := L1.chordAlen_pos ax hup hn (hArc _) (Ne.symm L.hEA)
  set k := L1.chordAlen ax hup hn L.A L.E with hk
  obtain ⟨sR, cR⟩ := L1.chordPt_spec ax hup hn X Y
  set R := L1.chordPt ax hup hn X Y with hR
  have ex : L1.chordAlen ax hup hn X Y = L1.alen ax hup hn R := rfl
  have hRE : G.Le L1.A R L1.A L1.E := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXYle (cong_symm ax.h1 ax.h2 cR) (cong_refl ax.h1 ax.h2 _ _)
  have x0 : 0 < L1.alen ax hup hn R := by rw [← ex]; exact L1.chordAlen_pos ax hup hn (hArc _) hXY
  have x1 : L1.alen ax hup hn R < 1 := by
    by_contra h
    have h' : L1.alen ax hup hn L1.E ≤ L1.alen ax hup hn R := by
      rw [L1.alen_unit ax hup hn]; exact not_lt.mp h
    have l := L1.chord_le_of_alen ax hup hn (hArc _) Fr (L1.E_side ax) sR
      (le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _) hRE h'
    have l2 := Fr.len_le_of_le ax h1
    have l3 := Fr.len_add ax bZ
    have l4 := Fr.len_pos ax hZ
    rw [Fr.len_cong ax cR] at l
    linarith [l, l2, l3, l4]
  set x := L1.alen ax hup hn R with hx
  -- points at arcs x ± η
  set η := min (min (x / 2) ((1 - x) / 2)) (ε * k / 2) with hη
  have η0 : 0 < η := lt_min (lt_min (by linarith [x0]) (by linarith [x1])) (by positivity)
  have η1 : η ≤ x / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have η2 : η ≤ (1 - x) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have η3 : η ≤ ε * k / 2 := min_le_right _ _
  obtain ⟨S, sS, hS, eS⟩ := L1.alen_surj ax hup hn (hArc _)
    (by linarith [η1, x0] : (0 : ℝ) ≤ x - η) (by linarith [x1, η0])
  obtain ⟨T, sT, hT, eT⟩ := L1.alen_surj ax hup hn (hArc _)
    (by linarith [η0, x0] : (0 : ℝ) ≤ x + η) (by linarith [x1, η2])
  have lS := L1.chord_lt_of_alen ax hup hn Fr (Y := S) (Z := R) (by rw [eS]; linarith [η0])
  have lT := L1.chord_lt_of_alen ax hup hn Fr (Y := R) (Z := T) (by rw [eT]; linarith [η0])
  rw [Fr.len_cong ax cR] at lS lT
  refine ⟨min (Fr.len ax X Y - Fr.len ax L1.A S) (Fr.len ax L1.A T - Fr.len ax X Y),
    lt_min (by linarith [lS]) (by linarith [lT]), fun X' Y' h => ?_⟩
  have h1' := (abs_lt.mp h).1
  have h2' := (abs_lt.mp h).2
  have m1 := min_le_left (Fr.len ax X Y - Fr.len ax L1.A S) (Fr.len ax L1.A T - Fr.len ax X Y)
  have m2 := min_le_right (Fr.len ax X Y - Fr.len ax L1.A S) (Fr.len ax L1.A T - Fr.len ax X Y)
  have lT1 := Fr.len_le_of_le ax hT
  have hXY' : G.Le X' Y' L1.A L1.E := Fr.le_of_len_le ax (by linarith [h2', m2, lT1])
  obtain ⟨sR', cR'⟩ := L1.chordPt_spec ax hup hn X' Y'
  have eR' := Fr.len_cong ax cR'
  have hRE' : G.Le L1.A (L1.chordPt ax hup hn X' Y') L1.A L1.E :=
    le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXY' (cong_symm ax.h1 ax.h2 cR') (cong_refl ax.h1 ax.h2 _ _)
  have b1 : x - η ≤ L1.alen ax hup hn (L1.chordPt ax hup hn X' Y') := by
    by_contra q
    have l := L1.chord_lt_of_alen ax hup hn Fr (Y := L1.chordPt ax hup hn X' Y') (Z := S) (by rw [eS]; exact not_le.mp q)
    linarith [l, eR', h1', m1]
  have b2 : L1.alen ax hup hn (L1.chordPt ax hup hn X' Y') ≤ x + η := by
    by_contra q
    have l := L1.chord_lt_of_alen ax hup hn Fr (Y := T) (Z := L1.chordPt ax hup hn X' Y') (by rw [eT]; exact not_le.mp q)
    linarith [l, eR', h2', m2]
  rw [L.arc_eq ax hup hn hArc L1 h0 hXY', L.arc_eq ax hup hn hArc L1 h0 hXYle, ← sub_div, abs_div,
    abs_of_pos kp, div_lt_iff₀ kp]
  change |L1.alen ax hup hn (L1.chordPt ax hup hn X' Y') - x| < ε * k
  have pk : 0 < ε * k := mul_pos hε kp
  rw [abs_lt]
  constructor
  · linarith [b1, η3, pk]
  · linarith [b2, η3, pk]

/-- **○ of radius kb as an L-radius**: half the arc of L over the chord 2kb (`rho_circ`: it is the
arc eb of the F through b with its axis perpendicular to kb at k, for every such figure). -/
noncomputable def rho (K B : P) : ℝ := L.arc ax hup hn B (psym ax K B) / 2

theorem rho_congr (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {K B K' B' : P}
    (e : G.Cong K B K' B') : L.rho ax hup hn K B = L.rho ax hup hn K' B' := by
  have m := psym_spec ax K B
  have m' := psym_spec ax K' B'
  unfold rho
  rw [L.arc_congr ax hup hn hArc]
  refine (L.amFrame ax).cong_iff_len_eq ax |>.2 ?_
  have a := (L.amFrame ax).len_add ax m.1
  have a' := (L.amFrame ax).len_add ax m'.1
  have b := (L.amFrame ax).len_cong ax m.2
  have b' := (L.amFrame ax).len_cong ax m'.2
  have d := (L.amFrame ax).len_cong ax e
  rw [(L.amFrame ax).len_comm ax K B, (L.amFrame ax).len_comm ax K' B'] at d
  linarith [a, a', b, b', d]

theorem rho_comm (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) (K B : P) :
    L.rho ax hup hn K B = L.rho ax hup hn B K :=
  L.rho_congr ax hup hn hArc (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 K B))

theorem rho_pos (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {K B : P} (h : K ≠ B) :
    0 < L.rho ax hup hn K B := by
  have m := psym_spec ax K B
  refine half_pos (L.arc_pos ax hup hn hArc fun e => h ?_)
  have b := m.1
  rw [← e] at b
  exact (ax.h6 _ _ b).symm

include hup hn in
/-- **The L-radius of any circle of radius kb** is `rho`: the side of a polygon is twice the
L-radius of its half (`poly_half`), for an isosceles triangle over the chord bb*, and all circles
about k through b have one L-radius (`circ_rot`). -/
theorem rho_circ (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {K N B D : P}
    (f : G.CircFig K N B D) : L.arc ax hup hn D B = L.rho ax hup hn K B := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have hBK : B ≠ K := fun e => f.2.1 (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  have m := psym_spec ax K B
  set B' := psym ax K B with hB'
  obtain ⟨Z, nZ⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hBK)
  obtain ⟨A, pA, oA⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ
  obtain ⟨_, -, tA⟩ := id oA
  have nA : ¬ G.Col K B A := tA.1
  have eA : G.Cong A B A B' := by
    obtain ⟨T, mT, e⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mT m] at e
    exact e
  have nBAB' : ¬ G.Col B A B' := fun k => nA (by
    have hBB' : B ≠ B' := fun e => hBK (by
      have b := m.1
      rw [← e] at b
      exact ax.h6 _ _ b)
    exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBB' (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 m.1))) (Or.inr (Or.inl (bt _ _)))
      (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))))
  obtain ⟨M, hMA, pB, pB'⟩ := hn A B B'
  have pMB := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB
  have hBA : B ≠ A := fun e => nA (by rw [e]; exact Or.inl (bt _ _))
  have nMB : ¬ G.Col A M B := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMB (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hMA hBA
  obtain ⟨E, fA⟩ := circfig_exists ax hup hn pMB nMB
  obtain ⟨L1, h0, h1, h2, -, -⟩ := L.big_frame4 ax hup hn B B' D B B B' B B'
  obtain ⟨N', D', fK, u, two⟩ := poly_half ax hup hn L1 fA (Ne.symm hMA) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB') eA nBAB' m h1
  unfold rho
  rw [L.arc_eq ax hup hn hArc L1 h0 h1, L.arc_eq ax hup hn hArc L1 h0 h2, two,
    L1.chordAlen_congr ax hup hn (circ_rot ax hup hn f fK)]
  ring

include hup hn in
/-- **§25 with ○ as a function of the radius**: in two triangles abc, a₂b₂c₂ right at b, b₂ with
cab ≡ c₂a₂b₂, ○bc : ○ac = ○b₂c₂ : ○a₂c₂, with no restriction on lengths (`bolyai_25_eq` in a frame
whose unit holds the four L-radii, `rho_circ`). -/
theorem rho_sin (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    {A B C A2 B2 C2 : P} (rB : G.Per A B C) (hAB : A ≠ B) (hCB : C ≠ B) (rB2 : G.Per A2 B2 C2)
    (hAB2 : A2 ≠ B2) (hCB2 : C2 ≠ B2) (ang : G.CongA C A B C2 A2 B2) :
    L.rho ax hup hn B2 C2 * L.rho ax hup hn A C = L.rho ax hup hn B C * L.rho ax hup hn A2 C2 := by
  have hAC : A ≠ C := fun e => by
    rw [← e] at rB
    exact hAB (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 rB)
  have hAC2 : A2 ≠ C2 := fun e => by
    rw [← e] at rB2
    exact hAB2 (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 rB2)
  obtain ⟨M1, E, fA⟩ := circ_exists ax hup hn hAC
  obtain ⟨N1, D, fB⟩ := circ_exists ax hup hn (Ne.symm hCB)
  obtain ⟨M2, E2, fA2⟩ := circ_exists ax hup hn hAC2
  obtain ⟨N2, D2, fB2⟩ := circ_exists ax hup hn (Ne.symm hCB2)
  obtain ⟨L1, h0, h1, h2, h3, h4⟩ := L.big_frame4 ax hup hn E C D C E2 C2 D2 C2
  have r := bolyai_25_eq ax hup hn hS hArc L1 rB hAB hCB fA fB rB2 hAB2 hCB2 fA2 fB2 ang h1 h2 h3 h4
  rw [← L.rho_circ ax hup hn hArc fA, ← L.rho_circ ax hup hn hArc fB,
    ← L.rho_circ ax hup hn hArc fA2, ← L.rho_circ ax hup hn hArc fB2,
    L.arc_eq ax hup hn hArc L1 h0 h1, L.arc_eq ax hup hn hArc L1 h0 h2,
    L.arc_eq ax hup hn hArc L1 h0 h3, L.arc_eq ax hup hn hArc L1 h0 h4, div_mul_div_comm,
    div_mul_div_comm, r]


/-! ### §30, stage b: κ, X and the sine through ○ -/

include hup hn in
/-- A unit on the same L at least as long as L's and three given segments. -/
theorem big_unit (X1 Y1 X2 Y2 X3 Y3 : P) : ∃ E' : P, L.Side E' ∧ E' ≠ L.A ∧
    G.Le L.A L.E L.A E' ∧ G.Le X1 Y1 L.A E' ∧ G.Le X2 Y2 L.A E' ∧ G.Le X3 Y3 L.A E' := by
  obtain ⟨L1, h0, h1, h2, h3⟩ := L.big_frame ax hup hn X1 Y1 X2 Y2 X3 Y3
  obtain ⟨E', s, e⟩ := L.side_at ax hup hn (C := L1.A) (D := L1.E)
  have t : ∀ {X Y : P}, G.Le X Y L1.A L1.E → G.Le X Y L.A E' := fun h =>
    le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h (cong_refl ax.h1 ax.h2 _ _) (cong_symm ax.h1 ax.h2 e)
  exact ⟨E', s, fun h => L1.hEA (by
    rw [h] at e
    exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 e)).symm), t h0, t h1, t h2, t h3⟩

include hup hn in
/-- **κ through ○** (§27's core, `kappa_ratio`, with no restriction on lengths): for ab ⊥ ca and
cm ⊥ ca, b on m's side, and e the foot of b on cm: κ(ab) · ○ca = ○eb — the curve at height ab
over ca is to ca as ○eb to ○ca. -/
theorem kappa_rho (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn) {C M A B E : P} (pA : G.Per M C A)
    (hMC : M ≠ C) (hAC : A ≠ C) (pB : G.Per C A B) (oB : G.OS C A M B) (cE : G.Col C M E)
    (fE : ∀ U, G.Col C M U → G.Per U E B) (hsb : SummitBound ax (L.amFrame ax) A B) :
    kappa ax (L.amFrame ax) A B * L.rho ax hup hn C A = L.rho ax hup hn E B := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have hCM : C ≠ M := Ne.symm hMC
  obtain ⟨_, -, tB⟩ := id oB
  have nA : ¬ G.Col C M A := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hMC hAC
  have nB : ¬ G.Col C M B := fun k =>
    hAC (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA hMC k) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB)).symm
  obtain ⟨Eb, fA⟩ := circfig_exists ax hup hn pA nA
  obtain ⟨M', cM', hEM'⟩ : ∃ M', G.Col C M M' ∧ E ≠ M' := by
    by_cases h : E = M
    · exact ⟨C, Or.inr (Or.inl (bt _ _)), by rw [h]; exact hMC⟩
    · exact ⟨M, Or.inl (bt _ _), h⟩
  have nB' : ¬ G.Col E M' B := fun k => nB (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hEM'
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM cE cM' (Or.inr (Or.inl (bt _ _)))) (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hCM cE cM' (Or.inl (bt _ _))) k)
  obtain ⟨Ed, fD⟩ := circfig_exists ax hup hn (fE M' cM') nB'
  obtain ⟨E', sE', hE'A, h0, h1, h2, -⟩ := L.big_unit ax hup hn Eb A Ed B Ed B
  have r := kappa_ratio ax hup hn hS hArc (L.withUnit E' sE'.1 hE'A) (hcb _) hCM fA hAC pB oB cE fE fD
    hEM' cM' hsb h1 h2
  rw [← L.rho_circ ax hup hn hArc fA, ← L.rho_circ ax hup hn hArc fD,
    L.arc_eq ax hup hn hArc (L.withUnit E' sE'.1 hE'A) h0 h1,
    L.arc_eq ax hup hn hArc (L.withUnit E' sE'.1 hE'A) h0 h2, ← r, mul_div_assoc]
  rfl

include hup hn in
/-- **A right L-triangle for every right triangle** (Bolyai's figure of §25, `bolyai_25_ratio`):
for abc right at b, one with the angle cab, hypotenuse ○ac and leg ○bc. -/
theorem rightL_of (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {A B C : P}
    (rB : G.Per A B C) (hAB : A ≠ B) (hCB : C ≠ B) :
    ∃ A' M' P0' Q0' P1' V1' C' D' Y' Z' : P, G.RightL A' M' P0' Q0' P1' V1' C' D' Y' Z' ∧
      G.CongA C A B Y' A' Z' ∧ L.arc ax hup hn A' C' = L.rho ax hup hn A C ∧
      L.arc ax hup hn D' C' = L.rho ax hup hn B C := by
  have hCA : C ≠ A := fun e => by
    rw [e] at rB
    exact hAB (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 rB)
  obtain ⟨M, hMA, pBM, pCM⟩ := hn A B C
  have pMB := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pBM
  have pMC := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pCM
  have nB : ¬ G.Col A M B := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMB (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hMA (fun e => hAB e.symm)
  have nC : ¬ G.Col A M C := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMC (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hMA hCA
  obtain ⟨N, pB⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nB
  obtain ⟨Pc, pC⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nC
  obtain ⟨P0, Q0, hPQ, hA0, hM0, hB0⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M B
  obtain ⟨D0, E0, fA0, fB0, ⟨W, P3, Q3, Y, Z, t, a0⟩, -⟩ := bolyai_25_ratio ax hup hn hS hArc L
    hPQ hA0 hM0 hB0 rB hAB hCB pMB pMC hMA pB pC
  exact ⟨E0, W, P3, Q3, P0, Q0, C, D0, Y, Z, t, conga_symm ax.h1 ax.h2 a0, L.rho_circ ax hup hn hArc fA0,
    L.rho_circ ax hup hn hArc fB0⟩

include hup hn in
/-- **§28 through ○** (right angle at c): for b on L with axis bn, c its foot on am and d the
foot of c on bn, X(ac) · ○dc = ○bc, with no restriction on lengths. -/
theorem bigX_rho (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {B C D : P}
    (sB : L.Side B) (hBA : B ≠ L.A) (bC : G.Bet L.A C L.M)
    (hCA : C ≠ L.A) (hCM : C ≠ L.M) (fC : ∀ U, G.Col L.A L.M U → G.Per U C B)
    (fD : ∀ U, G.Col B (L.axis ax B) U → G.Per U D C) (oD : G.Out B D (L.axis ax B)) :
    L.bigX ax hup hn C bC hCM * L.rho ax hup hn D C = L.rho ax hup hn B C := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have cBN : G.Corr B (L.axis ax B) L.A L.M := (L.axis_spec ax sB.1).1.resolve_left (fun h => hBA h.1)
  have hBC : B ≠ C := fun e => cBN.1.1 (by rw [e]; exact Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC)))
  have hCD : C ≠ D := fun e => by
    obtain ⟨P0, Q0, hPQ, hA0, hM0, hB0⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn L.A L.M B
    have cD := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oD
    rw [← e] at cD
    exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hA0 hM0 hB0 cBN.1 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot cD)))
      (Or.inr (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC)))
  obtain ⟨A', M', P0', Q0', P1', V1', C', D', Y', Z', t, a, e1, e2⟩ :=
    L.rightL_of ax hup hn hS hArc (fD B (Or.inr (Or.inl (bt _ _)))) (Ne.symm oD.1) hCD
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY, hZ, -⟩ := id t
  obtain ⟨E', sE', hE'A, h0, h1, h2, h3⟩ := L.big_unit ax hup hn L.A B A' C' D' C'
  have r := (L.withUnit E' sE'.1 hE'A).bolyai_28_right ax hup hn hS hArc
    ((L.side_withUnit ax sE'.1 hE'A sE').2 sB) hBA h1 bC hCA hCM fC fD oD t
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 a (out_refl ax.h3 ax.h4 (Ne.symm hBC)) (out_symm oD) (out_refl ax.h3 ax.h4 hY)
      (out_refl ax.h3 ax.h4 hZ)) h2 h3
  have u := L.ratio_withUnit ax hup hn sE'.1 hE'A sE' h0 (hArc _) bC hCA hCM
  unfold bigX at r ⊢
  rw [u] at r
  rw [← e1, ← e2, L.arc_eq ax hup hn hArc (L.withUnit E' sE'.1 hE'A) h0 h2,
    L.arc_eq ax hup hn hArc (L.withUnit E' sE'.1 hE'A) h0 h3, ← r, mul_div_assoc]


/-! ### §30, stage c: the ray cb tends to the parallel ("Crescat jam p … in infinitum") -/

include hup hn in
/-- §1 in space: every point of the ray am is inside the angle acn, for cn ∥ am. -/
theorem par_inangle3 {A C M N D : P} (h : G.BolyaiPar C N A M) (oD : G.Out A D M) :
    G.InAngle D A C N := by
  obtain ⟨P0, Q0, hPQ, hA, hM, hC⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M C
  have hN := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA hM hC h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hA hM hC h.1
  have hD := in_of_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oD hA hM
  exact (inangle_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).1 (par_inangle a1 a2 a3 a4 a5 a6 a7 a8 a9
    (A := ⟨A, hA⟩) (B := ⟨C, hC⟩) (M := ⟨M, hM⟩) (N := ⟨N, hN⟩) (D := ⟨D, hD⟩)
    (par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h) (out_T.2 oD)).1

include hup hn in
/-- **The ray cb comes as near to n as we like**: for cn ∥ am and δ > 0 there is b₁ on the ray am
such that for every b beyond b₁ the ray cb has a point within δ of n.  A point t of the segment
na near n is inside the angle acn, so the ray ct meets the ray am (§1), at b₁; for b beyond b₁
the ray cb crosses the segment na between t and n. -/
theorem ray_near (Fr : G.Frame) {A C M N : P} (h : G.BolyaiPar C N A M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B1, G.Out A B1 M ∧ ∀ B, G.Bet A B1 B → ∃ X, G.Out C X B ∧ Fr.len ax N X < δ := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have c132 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have nACN := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h).1
  have hNC : N ≠ C := h.2.1
  have hAC : A ≠ C := fun e => h.1 (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  have hNA : N ≠ A := fun e => nACN (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  have lNA := Fr.len_pos ax hNA
  -- t on the segment na, within δ of n
  obtain ⟨R, -, hR⟩ := Fr.len_surj ax (x := min (δ / 2) (Fr.len ax N A / 2))
    (le_min (by linarith [hδ]) (by linarith [lNA]))
  have rp : 0 < min (δ / 2) (Fr.len ax N A / 2) := lt_min (by linarith [hδ]) (by linarith [lNA])
  have hOR : Fr.O ≠ R := fun e => by
    rw [← e, Fr.len_self ax] at hR
    linarith [hR, rp]
  obtain ⟨T, oT, eT⟩ := ray_pt ax (Ne.symm hNA) hOR
  have lT := (Fr.len_cong ax eT).trans hR
  have r1 := min_le_left (δ / 2) (Fr.len ax N A / 2)
  have r2 := min_le_right (δ / 2) (Fr.len ax N A / 2)
  have bT : G.Bet N T A := bet_of_out_le ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oT (Fr.le_of_len_le ax (by linarith [lT, r2, lNA]))
  have hTN : T ≠ N := oT.1
  have hTA : T ≠ A := fun e => by
    rw [e] at lT
    linarith [lT, r2, lNA]
  have cANT : G.Col A N T := Or.inr (Or.inl bT)
  have hTC : T ≠ C := fun e => nACN (by rw [e] at cANT; exact c132 cANT)
  have noT : ¬ G.Out C T N := fun o => hTN (l6_21 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hNA) (Ne.symm hNC) (fun k => nACN (c132 k))
    cANT (Or.inl (bt _ _)) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm o)) (Or.inl (bt _ _)))
  have iT : G.InAngle T A C N := ⟨hAC, hNC, hTC, T, bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bT, Or.inr (out_refl ax.h3 ax.h4 hTC)⟩
  obtain ⟨B1, r3, r4⟩ := h.2.2.2 T iT noT
  have nCTA : ¬ G.Col C T A := fun k => by
    have : G.Col T A N := Or.inr (Or.inr bT)
    exact nACN (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hTA (Or.inl (bt _ _)) (col_rot k) this)
  have oB1 : G.Out C B1 T := by
    rcases r3 with e | o
    · exfalso
      rcases r4 with e' | o'
      · exact hAC (e'.symm.trans e)
      · rw [e] at o'
        exact h.1 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm o'))
    · exact o
  have oAB1 : G.Out A B1 M := by
    rcases r4 with e | o
    · exact absurd (by rw [e] at oB1; exact c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oB1)) nCTA
    · exact o
  refine ⟨B1, oAB1, fun B bB => ?_⟩
  have hBA : B ≠ A := fun e => oAB1.1 (by rw [e] at bB; exact (ax.h6 _ _ bB).symm)
  have oAB : G.Out A B M := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hBA, oAB1.1, Or.inr bB⟩ oAB1
  obtain ⟨-, -, hBC, X, bX, hX⟩ := par_inangle3 ax hup hn h oAB
  have oX : G.Out C X B := by
    rcases hX with e | o
    · exact absurd (by rw [e] at bX; exact Or.inl bX) nACN
    · exact o
  refine ⟨X, oX, ?_⟩
  have nCAB : ¬ G.Col C A B := fun k => h.1 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hBA) (Or.inr (Or.inl (bt _ _)))
    (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oAB) (col_rot k))
  have iB : G.InAngle B1 A C X := inangle_out_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nCAB
    ⟨hAC, hBC, oB1.1, B1, bB, Or.inr (out_refl ax.h3 ax.h4 oB1.1)⟩ (out_symm oX)
  obtain ⟨-, -, -, T', bT', hT'⟩ := iB
  have cANX : G.Col A N X := c132 (Or.inl bX)
  have hXA : X ≠ A := fun e => nCAB (by rw [e] at oX; exact col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX)
  have cANT' : G.Col A N T' := by
    have k : G.Col A X T' := c132 (Or.inl bT')
    exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hXA) (Or.inr (Or.inl (bt _ _))) (c132 cANX) k
  have oT' : G.Out C T' B1 := by
    rcases hT' with e | o
    · exact absurd (by rw [e] at cANT'; exact c132 cANT') nACN
    · exact o
  have eT' : T' = T := l6_21 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hNA) (Ne.symm hTC) (fun k => nACN (c132 k)) cANT' cANT
    (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oT' oB1))) (Or.inl (bt _ _))
  rw [eT'] at bT'
  have b2 : G.Bet T X N := bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 bT' bX
  have l1 := Fr.len_add ax b2
  have l2 := Fr.len_nonneg ax T X
  rw [Fr.len_comm ax N X]
  rw [Fr.len_comm ax N T] at lT
  linarith [l1, l2, lT, r1, hδ]

include hup hn in
/-- A leg is at most the hypotenuse, in lengths (`per_le` in the plane of the triangle). -/
theorem leg_le (Fr : G.Frame) {X H U : P} (p : G.Per U H X) : Fr.len ax H X ≤ Fr.len ax U X := by
  by_cases hUH : U = H
  · rw [hUH]
  by_cases hXH : X = H
  · rw [hXH, Fr.len_self ax]
    exact Fr.len_nonneg ax _ _
  have nC : ¬ G.Col U H X := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p k).elim hUH hXH
  obtain ⟨P0, Q0, hPQ, hU, hH, hX⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn U H X
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hU hH hX nC
  have l := le_of_T (per_le a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨X, hX⟩) (C := ⟨H, hH⟩) (Y := ⟨U, hU⟩)
    (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)))
  have l' := Fr.len_le_of_le ax l
  rw [Fr.len_comm ax H X, Fr.len_comm ax U X]
  exact l'

include hup hn in
/-- **Distances from a line are contracting**: with feet h, k of x, y on a line uv,
|xh − yk| ≤ xy (`leg_le`, `len_tri`). -/
theorem leg_near (Fr : G.Frame) {U V X Y H K : P} (cH : G.Col U V H) (cK : G.Col U V K)
    (fH : ∀ W, G.Col U V W → G.Per W H X) (fK : ∀ W, G.Col U V W → G.Per W K Y) :
    |Fr.len ax H X - Fr.len ax K Y| ≤ Fr.len ax X Y := by
  have a1 := leg_le ax hup hn Fr (fH K cK)
  have a2 := leg_le ax hup hn Fr (fK H cH)
  have t1 := len_tri ax hup hn Fr K Y X
  have t2 := len_tri ax hup hn Fr H X Y
  rw [Fr.len_comm ax Y X] at t1
  rw [abs_le]
  constructor <;> linarith [a1, a2, t1, t2]

include hup hn in
/-- **The complement of an acute angle is acute**: in the right angle acg, for x on g's side of
ca with acx acute, the angle gcx is acute. -/
theorem acute_compl {A C G' X : P} (p : G.Per A C G') (hA : A ≠ C) (hG : G' ≠ C)
    (os : G.OS C A X G') (a : G.Acute A C X) : G.Acute G' C X := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  obtain ⟨_, t1, t2⟩ := id os
  have nX : ¬ G.Col C A X := t1.1
  have nG : ¬ G.Col C A G' := t2.1
  have hXC : X ≠ C := fun e => nX (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  obtain ⟨U, V, W, q, hU, hW, l⟩ := a
  have nU : ¬ G.Col V U W := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hU hW
  obtain ⟨Z, iZ, nZ, cZ⟩ := lta_conga_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nU l (l11_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hU hW hA hG q p)
  have hZC : Z ≠ C := iZ.2.2.1
  have nCZ : ¬ G.Col C A Z := fun k => by
    rcases bet_or_out ax.h3 ax.h4 ax.h6 ax.h7 hA hZC (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k) with b | o
    · obtain ⟨-, -, -, X0, bX0, h⟩ := iZ
      have cX : G.Col C A X0 := by
        rcases h with e | o
        · rw [e]; exact Or.inr (Or.inl (bt _ _))
        · exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hZC) (Or.inr (Or.inl (bt _ _))) (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k)))
            (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm o))
      have eX : X0 = A := by
        by_contra hne
        exact nG (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hne) (col_rot cX) (Or.inr (Or.inl (bt _ _))) (Or.inl bX0))
      rcases h with e | o
      · exact hA (eX.symm.trans e)
      · rw [eX] at o
        rcases o.2.2 with b3 | b3
        · exact hA (bet_antisymm ax.h6 ax.h7 b b3)
        · exact hZC (bet_antisymm ax.h6 ax.h7 (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b) b3)
    · have o2 : G.Out C A X := conga_out_zero ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cZ o
      exact nX (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o2)
  have oZX : G.Out C X Z := conga_os_out3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn cZ
    (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os (os_symm (inangle_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nG iZ nCZ)))
  obtain ⟨-, -, -, X0, bX0, h⟩ := iZ
  have iX : G.InAngle X G' C A := by
    refine ⟨hG, hA, hXC, X0, bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bX0, ?_⟩
    rcases h with e | o
    · exact Or.inl e
    · exact Or.inr (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o (out_symm oZX))
  exact ⟨G', C, A, per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p, hG, hA,
    lta_of_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 iX (fun o => nX (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm o)))⟩

/-- **The figure of §30** (Fig. 15): ac ⊥ am, cn ∥ am, cg ⊥ ca on m's side, and the feet h, k of n
on ca and cg.  The angle acn is the angle of parallelism of ac, z = ncg its complement; nh : cn
and nk : cn are the straight legs for sin acn = cos z and sin z. -/
def _root_.Bolyai.Absolute.Tarski.ParFig (T : Tarski P) (A M C N G' H K : P) : Prop :=
  T.Per M A C ∧ C ≠ A ∧ T.BolyaiPar C N A M ∧ T.Per A C G' ∧ G' ≠ C ∧ T.OS C A N G' ∧
    T.Out C H A ∧ T.Out C K G' ∧ (∀ U, T.Col C A U → T.Per U H N) ∧ ∀ U, T.Col C G' U → T.Per U K N

include hup hn in
/-- The figure exists for every c ⊥ am at a (in S the angles acn and ncg are acute). -/
theorem parFig_exists (hS : G.SPar) {A M C N : P} (pC : G.Per M A C) (h : G.BolyaiPar C N A M) :
    ∃ G' H K, G.ParFig A M C N G' H K := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have hCA : C ≠ A := fun e => h.1 (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  have nACN := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h).1
  have nCAN : ¬ G.Col C A N := fun k => nACN (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  obtain ⟨G', pG, oG⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nCAN
  obtain ⟨_, -, tG⟩ := id oG
  have hGC : G' ≠ C := fun e => tG.1 (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  have a1 : G.Acute A C N := par_acute ax hup hn hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC) h
  have a2 := acute_compl ax hup hn pG (Ne.symm hCA) hGC oG a1
  have hNC : N ≠ C := h.2.1
  have nCGN : ¬ G.Col C G' N := fun k => by
    have pN : G.Per A C N := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG) hGC k)
    obtain ⟨U, V, W, q, hU, hW, l⟩ := a1
    exact per_not_lta3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn pN q (Ne.symm hCA) hNC hU hW l
  obtain ⟨H, oH, fH⟩ := foot_ray3 ax hup hn nCAN (acute_swap ax a1 (Ne.symm hCA) hNC)
  obtain ⟨K, oK, fK⟩ := foot_ray3 ax hup hn nCGN (acute_swap ax a2 hGC hNC)
  exact ⟨G', H, K, pC, hCA, h, pG, hGC, oG, oH, oK, fH, fK⟩

include hup hn in
/-- **○ is a continuous function of the radius** (`arc_cont`). -/
theorem rho_cont (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) (Fr : G.Frame) {K B : P}
    (hKB : K ≠ B) {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ K' B',
      |Fr.len ax K' B' - Fr.len ax K B| < δ → |L.rho ax hup hn K' B' - L.rho ax hup hn K B| < ε := by
  have two : ∀ X Y : P, Fr.len ax Y (psym ax X Y) = 2 * Fr.len ax X Y := fun X Y => by
    have m := psym_spec ax X Y
    have a := Fr.len_add ax m.1
    have b := Fr.len_cong ax m.2
    rw [Fr.len_comm ax Y X] at a b
    linarith [a, b]
  have hne : B ≠ psym ax K B := fun e => hKB (by
    have b := (psym_spec ax K B).1
    rw [← e] at b
    exact (ax.h6 _ _ b).symm)
  obtain ⟨δ, hδ, h⟩ := L.arc_cont ax hup hn hArc Fr hne hε
  refine ⟨δ / 2, by linarith, fun K' B' l => ?_⟩
  have s := h B' (psym ax K' B') (by
    rw [two, two, ← mul_sub, abs_mul, abs_two]
    linarith [l])
  unfold rho
  rw [← sub_div, abs_div, abs_two]
  have p := abs_nonneg (L.arc ax hup hn B' (psym ax K' B') - L.arc ax hup hn B (psym ax K B))
  linarith [s, p]

include hup hn in
/-- **One finite step of §30**: for b on the ray am and x on the ray cb with feet h′, k′ on ca and
cg: ○ac · ○xh′ · κ(ab) = ○ab · ○xk′ — that is ○y · tan u = ○p : κ(p), where u = acb, y = ac,
p = ab.  By §25 (`rho_sin`) in cab, ch′x and in ceb, ck′x, and §27's core (`kappa_rho`) over
ca.  The right side does not involve c. -/
theorem fig_step (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) {A M C N G' H K B X : P}
    (f : G.ParFig A M C N G' H K) (oB : G.Out A B M) (oX : G.Out C X B) :
    ∃ H' K', (G.Col C A H' ∧ ∀ U, G.Col C A U → G.Per U H' X) ∧
      (G.Col C G' K' ∧ ∀ U, G.Col C G' U → G.Per U K' X) ∧ K' ≠ X ∧
      L.rho ax hup hn C A * L.rho ax hup hn H' X * kappa ax (L.amFrame ax) A B =
        L.rho ax hup hn A B * L.rho ax hup hn K' X := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have c132 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  obtain ⟨pC, hCA, par, pG, hGC, oG, -, -, -, -⟩ := f
  have hBA : B ≠ A := oB.1
  have hMA : M ≠ A := oB.2.1
  have pBA : G.Per B A C := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC hMA (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm oB))
  have nCAB : ¬ G.Col C A B := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pBA (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot k))).elim hBA hCA
  have hBC : B ≠ C := fun e => nCAB (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  -- b, x, g on one side of ca
  have oNM : G.OS C A N M := os_swapline ax (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 par).2
  have oMB : G.OS C A M B := by
    have nM : ¬ G.Col C A M := fun k => nCAB (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hMA) (col_rot k)
      (Or.inr (Or.inl (bt _ _))) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm oB)))
    exact os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nM) (Or.inl (bt _ _)) (out_symm oB)
  have oGB : G.OS C A G' B := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oG) (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oNM oMB)
  -- the feet of b
  have acB : G.Acute A C B := ⟨B, A, C, pBA, hBA, hCA, lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hCA) hBC) (per_acute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pBA hBA hCA)⟩
  have acG := acute_compl ax hup hn pG (Ne.symm hCA) hGC (os_symm oGB) acB
  have nCGB : ¬ G.Col C G' B := fun k => by
    have pN : G.Per A C B := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG) hGC k)
    obtain ⟨U, V, W, q, hU, hW, l⟩ := acB
    exact per_not_lta3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn pN q (Ne.symm hCA) hBC hU hW l
  obtain ⟨E, oE, fE⟩ := foot_ray3 ax hup hn nCGB (acute_swap ax acG hGC hBC)
  have kr := L.kappa_rho ax hup hn hS hArc hcb (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG) hGC (Ne.symm hCA) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pBA)
    oGB (c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oE)) fE (hsb A B)
  -- the feet of x
  have hXC : X ≠ C := oX.1
  have cCXB : G.Col C X B := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have nCAX : ¬ G.Col C A X := fun k => nCAB (c132 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hXC)
    (Or.inr (Or.inl (bt _ _))) cCXB (c132 k)))
  have nCGX : ¬ G.Col C G' X := fun k => nCGB (c132 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hXC)
    (Or.inr (Or.inl (bt _ _))) cCXB (c132 k)))
  obtain ⟨H', oH', fH'⟩ := foot_ray3 ax hup hn nCAX
    (acute_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (acute_swap ax acB (Ne.symm hCA) hBC) oX (Ne.symm hCA))
  obtain ⟨K', oK', fK'⟩ := foot_ray3 ax hup hn nCGX
    (acute_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (acute_swap ax acG hGC hBC) oX hGC)
  have cH' := c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH')
  have cK' := c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oK')
  have hXH : X ≠ H' := fun e => nCAX (by rw [e]; exact cH')
  have hXK : X ≠ K' := fun e => nCGX (by rw [e]; exact cK')
  have hBE : B ≠ E := fun e => nCGB (by rw [e]; exact c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oE))
  have c0 : ∀ X Y : P, G.Col X Y X := fun X Y => Or.inr (Or.inl (bt _ _))
  -- §25 twice
  have s1 := L.rho_sin ax hup hn hS hArc (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pBA) hCA hBA (fH' C (c0 _ _))
    (Ne.symm oH'.1) hXH (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBC (Ne.symm hCA)) (out_refl ax.h3 ax.h4 hBC)
      (out_refl ax.h3 ax.h4 (Ne.symm hCA)) oX oH')
  have s2 := L.rho_sin ax hup hn hS hArc (fE C (c0 _ _)) (Ne.symm oE.1) hBE (fK' C (c0 _ _))
    (Ne.symm oK'.1) hXK (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBC hGC) (out_refl ax.h3 ax.h4 hBC)
      oE oX oK')
  refine ⟨H', K', ⟨cH', fH'⟩, ⟨cK', fK'⟩, Ne.symm hXK, ?_⟩
  have pos := L.rho_pos ax hup hn hArc (Ne.symm hBC)
  apply mul_left_cancel₀ pos.ne'
  rw [← kr] at s2
  linear_combination (L.rho ax hup hn C A * kappa ax (L.amFrame ax) A B) * s1 -
    L.rho ax hup hn A B * s2

include hup hn in
/-- **The limit of §30**: ○p : κ(p) → ○y · (○nh : ○nk) = ○y · tan(acn) as b goes out along the ray
am — in Bolyai's words, "crescat jam p ab a incipiendo in infinitum; tum w → z". -/
theorem fig_limit (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) {A M C N G' H K : P}
    (f : G.ParFig A M C N G' H K) {ε : ℝ} (hε : 0 < ε) :
    ∃ B1, G.Out A B1 M ∧ ∀ B, G.Bet A B1 B →
      |L.rho ax hup hn A B / kappa ax (L.amFrame ax) A B -
        L.rho ax hup hn C A * L.rho ax hup hn H N / L.rho ax hup hn K N| < ε := by
  have c132 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  obtain ⟨pC, hCA, par, pG, hGC, oG, oH, oK, fH, fK⟩ := id f
  have cH := c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH)
  have cK := c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oK)
  obtain ⟨_, tN, -⟩ := id oG
  have hHN : H ≠ N := fun e => tN.1 (by rw [← e]; exact cH)
  have hKN : K ≠ N := fun e => by
    have k : G.Col C G' N := by rw [← e]; exact cK
    have pN : G.Per A C N := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG) hGC k)
    obtain ⟨U, V, W, q, hU, hW, l⟩ := par_acute ax hup hn hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC) par
    exact per_not_lta3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn pN q (Ne.symm hCA) par.2.1 hU hW l
  have k0 := L.rho_pos ax hup hn hArc hKN
  have cont : ContinuousAt (fun p : ℝ × ℝ => L.rho ax hup hn C A * p.1 / p.2)
      (L.rho ax hup hn H N, L.rho ax hup hn K N) :=
    (continuousAt_const.mul continuousAt_fst).div continuousAt_snd k0.ne'
  obtain ⟨η, hη, near⟩ := Metric.continuousAt_iff.mp cont ε hε
  obtain ⟨δ1, hδ1, c1⟩ := L.rho_cont ax hup hn hArc (L.amFrame ax) hHN hη
  obtain ⟨δ2, hδ2, c2⟩ := L.rho_cont ax hup hn hArc (L.amFrame ax) hKN hη
  obtain ⟨B1, oB1, hB⟩ := ray_near ax hup hn (L.amFrame ax) par (lt_min hδ1 hδ2)
  refine ⟨B1, oB1, fun B bB => ?_⟩
  obtain ⟨X, oX, lX⟩ := hB B bB
  have hBA : B ≠ A := fun e => oB1.1 (by rw [e] at bB; exact (ax.h6 _ _ bB).symm)
  have oB : G.Out A B M := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hBA, oB1.1, Or.inr bB⟩ oB1
  obtain ⟨H', K', ⟨cH', fH'⟩, ⟨cK', fK'⟩, hK'X, st⟩ := L.fig_step ax hup hn hS hArc hcb hsb f oB oX
  have d1 := leg_near ax hup hn (L.amFrame ax) cH' cH fH' fH
  have d2 := leg_near ax hup hn (L.amFrame ax) cK' cK fK' fK
  rw [(L.amFrame ax).len_comm ax X N] at d1 d2
  have e1 := c1 H' X (_root_.lt_of_le_of_lt d1 (_root_.lt_of_lt_of_le lX (min_le_left _ _)))
  have e2 := c2 K' X (_root_.lt_of_le_of_lt d2 (_root_.lt_of_lt_of_le lX (min_le_right _ _)))
  have n := near (x := (L.rho ax hup hn H' X, L.rho ax hup hn K' X))
    (by rw [Prod.dist_eq]; exact max_lt e1 e2)
  have k1 := _root_.lt_of_lt_of_le one_pos (one_le_kappa ax hup hn (L.amFrame ax) (Ne.symm hBA) (hsb A B))
  have k2 := L.rho_pos ax hup hn hArc hK'X
  have e : L.rho ax hup hn A B / kappa ax (L.amFrame ax) A B =
      L.rho ax hup hn C A * L.rho ax hup hn H' X / L.rho ax hup hn K' X := by
    rw [div_eq_div_iff k1.ne' k2.ne']
    linear_combination -st
  rw [e]
  exact n

include hup hn in
/-- **○y · tan(acn) is the same for every c** ("r : r′ = tang z : tang z′"), over one line am:
both are the limit of ○p : κ(p) (`fig_limit`). -/
theorem fig_const (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) {A M C N G' H K C' N' G'' H' K' : P}
    (f : G.ParFig A M C N G' H K) (f' : G.ParFig A M C' N' G'' H' K') :
    L.rho ax hup hn C A * L.rho ax hup hn H N / L.rho ax hup hn K N =
      L.rho ax hup hn C' A * L.rho ax hup hn H' N' / L.rho ax hup hn K' N' := by
  by_contra ne
  have pos : 0 < |L.rho ax hup hn C A * L.rho ax hup hn H N / L.rho ax hup hn K N -
      L.rho ax hup hn C' A * L.rho ax hup hn H' N' / L.rho ax hup hn K' N'| :=
    abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨B1, o1, h1⟩ := L.fig_limit ax hup hn hS hArc hcb hsb f (half_pos pos)
  obtain ⟨B2, o2, h2⟩ := L.fig_limit ax hup hn hS hArc hcb hsb f' (half_pos pos)
  obtain ⟨B, b1, b2⟩ : ∃ B, G.Bet A B1 B ∧ G.Bet A B2 B := by
    rcases (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o1 (out_symm o2)).2.2 with b | b
    · exact ⟨B2, b, bet_trivial ax.h3 ax.h4 _ _⟩
    · exact ⟨B1, bet_trivial ax.h3 ax.h4 _ _, b⟩
  have a1 := h1 B b1
  have a2 := h2 B b2
  rw [abs_sub_comm] at a1
  have t := abs_sub_le (L.rho ax hup hn C A * L.rho ax hup hn H N / L.rho ax hup hn K N)
    (L.rho ax hup hn A B / kappa ax (L.amFrame ax) A B)
    (L.rho ax hup hn C' A * L.rho ax hup hn H' N' / L.rho ax hup hn K' N')
  linarith [a1, a2, t]


/-! ### §30, stage d: the constant, for figures anywhere in space -/

include hup hn in
/-- A motion keeps parallels (it keeps corresponding points; every parallel has some). -/
theorem iso_par {φ : P → P} (iφ : G.IsIso φ) {A M C N : P} (h : G.BolyaiPar C N A M) :
    G.BolyaiPar (φ C) (φ N) (φ A) (φ M) := by
  have hAM : A ≠ M := fun e => h.1 (by rw [e]; exact Or.inl (bet_trivial_left ax.h3 ax.h4 ax.h6 ax.h7 _ _))
  obtain ⟨F, W, cF, k⟩ := corr_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (par_swap ax hup hn h)
  obtain ⟨Y, oY, bY, hYF⟩ : ∃ Y, G.Out A Y M ∧ (G.Bet F A Y ∨ G.Bet A F Y) ∧ Y ≠ F := by
    by_cases hFA : F = A
    · exact ⟨M, out_refl ax.h3 ax.h4 (Ne.symm hAM), Or.inr (by rw [hFA]; exact bet_trivial_left ax.h3 ax.h4 ax.h6 ax.h7 _ _),
        by rw [hFA]; exact Ne.symm hAM⟩
    · rcases bet_or_out ax.h3 ax.h4 ax.h6 ax.h7 hFA (Ne.symm hAM) (col_rot (col_rot cF)) with b | o
      · exact ⟨M, out_refl ax.h3 ax.h4 (Ne.symm hAM), Or.inl b, fun e => hFA (by
          rw [e] at b; exact ax.h6 _ _ b)⟩
      · obtain ⟨Y, bY, hY⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 A F
        have hYA : Y ≠ A := fun e => hFA (by rw [e] at bY; exact (ax.h6 _ _ bY).symm)
        exact ⟨Y, out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hYA, hFA, Or.inr bY⟩ o, Or.inr bY, Ne.symm hY⟩
  have p1 : G.BolyaiPar C N F Y := par_tgt_any ax hup hn h oY bY.symm hYF
  have o1 : G.Out F W Y := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn k.1 (par_swap ax hup hn p1)
  have k2 := iφ.2.1 _ _ _ _ (corr_out ax (corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn k) o1)
  have hYA := oY.1
  have p2 := par_tgt_any ax hup hn k2.1 (out_refl ax.h3 ax.h4 (iso_ne ax iφ hYF))
    (bY.imp (iso_bet ax iφ) (iso_bet ax iφ)) (iso_ne ax iφ hYA)
  exact bolyai_par_tgt_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p2 (iso_out ax iφ oY)

include hup hn in
/-- **Two figures over congruent distances ac ≡ a′c′ have the same tangent**: a motion takes a, c
and the ray am to a′, c′ and the ray a′m′, so cn to c′n′ and cg to c′g′ as rays; the angles acn and
gcn are equal to a′c′n′ and g′c′n′, and §25 (`rho_sin`). -/
theorem fig_congr (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    {A M C N G' H K A' M' C' N' G'' H' K' : P}
    (f : G.ParFig A M C N G' H K) (f' : G.ParFig A' M' C' N' G'' H' K') (e : G.Cong A C A' C') :
    L.rho ax hup hn H N * L.rho ax hup hn K' N' = L.rho ax hup hn K N * L.rho ax hup hn H' N' := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have c132 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have c0 : ∀ X Y : P, G.Col X Y X := fun X Y => Or.inr (Or.inl (bt _ _))
  obtain ⟨pC, hCA, par, pG, hGC, oG, oH, oK, fH, fK⟩ := id f
  obtain ⟨pC', hCA', par', pG', hGC', oG', oH', oK', fH', fK'⟩ := id f'
  have hAM : A ≠ M := fun e => par.1 (by rw [e]; exact Or.inl (bet_trivial_left ax.h3 ax.h4 ax.h6 ax.h7 _ _))
  have hAM' : A' ≠ M' := fun e => par'.1 (by rw [e]; exact Or.inl (bet_trivial_left ax.h3 ax.h4 ax.h6 ax.h7 _ _))
  -- the motion
  obtain ⟨φ₁, i₁, a₁⟩ := point_move ax A A'
  have hc₁ : φ₁ C ≠ A' := by rw [← a₁]; exact iso_ne ax i₁ hCA
  obtain ⟨φ₂, i₂, a₂, o₂⟩ := ray_rotation ax hup hn hc₁ hCA'
  have i₁₂ := isIso_comp ax i₁ i₂
  have a₁₂ : (φ₂ ∘ φ₁) A = A' := by rw [Function.comp_apply, a₁, a₂]
  have c₁₂ : (φ₂ ∘ φ₁) C = C' := by
    have q := i₁₂.1 A C
    rw [a₁₂] at q
    exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o₂ (cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 q) e)
  have pM₁ : G.Per C' A' ((φ₂ ∘ φ₁) M) := by
    have q := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC)
      ⟨i₁₂.1 C A, i₁₂.1 C M, i₁₂.1 A M⟩
    rwa [a₁₂, c₁₂] at q
  have hM₁ : (φ₂ ∘ φ₁) M ≠ A' := by
    have q := iso_ne ax i₁₂ (Ne.symm hAM)
    rwa [a₁₂] at q
  obtain ⟨φ₃, i₃, a₃, c₃, o₃⟩ := axis_rotation ax hup hn (Ne.symm hCA') pM₁ (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC')
    hM₁ (Ne.symm hAM')
  have i := isIso_comp ax i₁₂ i₃
  set φ := φ₃ ∘ (φ₂ ∘ φ₁) with hφ
  have aφ : φ A = A' := by rw [hφ, Function.comp_apply, a₁₂, a₃]
  have cφ : φ C = C' := by rw [hφ, Function.comp_apply, c₁₂, c₃]
  -- the ray cn goes to c′n′
  have hNC : N ≠ C := par.2.1
  have hNC' : N' ≠ C' := par'.2.1
  have p := iso_par ax hup hn i par
  rw [aφ, cφ] at p
  have oN : G.Out C' (φ N) N' := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn (bolyai_par_tgt_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p o₃) par'
  -- the ray cg goes to c′g′
  have pG₁ : G.Per A' C' (φ G') := by
    have q := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 pG ⟨i.1 A C, i.1 A G', i.1 C G'⟩
    rwa [aφ, cφ] at q
  have hG₁ : φ G' ≠ C' := by
    have q := iso_ne ax i hGC
    rwa [cφ] at q
  have os₁ : G.OS C' A' (φ G') G'' := by
    have q := i.2.2 _ _ _ _ oG
    rw [aφ, cφ] at q
    have nN : ¬ G.Col C' A' (φ N) := by obtain ⟨_, t, -⟩ := q; exact t.1
    exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm q)
      (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nN) (c0 _ _) oN) oG')
  have oGG : G.Out C' (φ G') G'' := conga_os_out3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn
    (l11_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hCA') hG₁ (Ne.symm hCA') hGC' pG₁ pG') os₁
  have an : ∀ X : P, X ≠ C → G.CongA N C X (φ N) C' (φ X) := fun X hX => by
    have h1 := i.1 C N
    have h2 := i.1 C X
    have hN := iso_ne ax i hNC
    have hX' := iso_ne ax i hX
    rw [cφ] at h1 h2 hN hX'
    exact l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_refl ax.h3 ax.h4 hNC) (out_refl ax.h3 ax.h4 hX) (out_refl ax.h3 ax.h4 hN)
      (out_refl ax.h3 ax.h4 hX') h1 h2 (i.1 N X)
  obtain ⟨_, tN, -⟩ := id oG
  obtain ⟨_, tN', -⟩ := id oG'
  have cH := c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH)
  have cH' := c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH')
  have cK := c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oK)
  have cK' := c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oK')
  have nK : ∀ {A M C N G' K : P}, G.Per M A C → C ≠ A → G.BolyaiPar C N A M → G.Per A C G' → G' ≠ C →
      G.Col C G' K → N ≠ K := by
    intro A M C N G' K pC hCA par pG hGC cK e
    have k : G.Col C G' N := by rw [e]; exact cK
    have pN : G.Per A C N := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG) hGC k)
    obtain ⟨U, V, W, q, hU, hW, l⟩ := par_acute ax hup hn hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC) par
    exact per_not_lta3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn pN q (Ne.symm hCA) par.2.1 hU hW l
  have hNH : N ≠ H := fun e => tN.1 (by rw [e]; exact cH)
  have hNH' : N' ≠ H' := fun e => tN'.1 (by rw [e]; exact cH')
  have g₁ := an A (Ne.symm hCA)
  rw [aφ] at g₁
  have g₂ := an G' hGC
  have s1 := L.rho_sin ax hup hn hS hArc (fH C (c0 _ _)) (Ne.symm oH.1) hNH (fH' C' (c0 _ _))
    (Ne.symm oH'.1) hNH' (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g₁ (out_refl ax.h3 ax.h4 hNC) oH (out_symm oN) oH')
  have s2 := L.rho_sin ax hup hn hS hArc (fK C (c0 _ _)) (Ne.symm oK.1)
    (nK pC hCA par pG hGC cK) (fK' C' (c0 _ _)) (Ne.symm oK'.1) (nK pC' hCA' par' pG' hGC' cK')
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g₂ (out_refl ax.h3 ax.h4 hNC) oK (out_symm oN) (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oK' (out_symm oGG)))
  have q0 := L.rho_pos ax hup hn hArc (Ne.symm hNC)
  have q1 := L.rho_pos ax hup hn hArc (Ne.symm hNC')
  apply mul_left_cancel₀ (mul_pos q0 q1).ne'
  linear_combination (L.rho ax hup hn C' N' * L.rho ax hup hn H N) * s2 -
    (L.rho ax hup hn C' N' * L.rho ax hup hn K N) * s1

include hup hn in
/-- **The constant of §30** ("Constans r : tang z (ab r independens)"): there is one j > 0 such
that for every c ⊥ am and cn ∥ am, anywhere in space, ○ac · tan(acn) = j, i.e.
○ac = j · tan z with z = R − acn (`fig_const` over one line, `fig_congr` between lines). -/
theorem fig_constant (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) :
    ∃ j : ℝ, 0 < j ∧ ∀ {A M C N G' H K : P}, G.ParFig A M C N G' H K →
      L.rho ax hup hn C A * L.rho ax hup hn H N = j * L.rho ax hup hn K N := by
  have posf : ∀ {A M C N G' H K : P}, G.ParFig A M C N G' H K →
      0 < L.rho ax hup hn C A ∧ 0 < L.rho ax hup hn H N ∧ 0 < L.rho ax hup hn K N := by
    intro A M C N G' H K f
    obtain ⟨pC, hCA, par, pG, hGC, oG, oH, oK, fH, fK⟩ := f
    obtain ⟨_, tN, -⟩ := oG
    refine ⟨L.rho_pos ax hup hn hArc hCA, L.rho_pos ax hup hn hArc (fun e => tN.1 (by
      rw [← e]; exact col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH))))),
      L.rho_pos ax hup hn hArc (fun e => ?_)⟩
    have k : G.Col C G' N := by
      rw [← e]; exact col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oK)))
    have pN : G.Per A C N := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG) hGC k)
    obtain ⟨U, V, W, q, hU, hW, l⟩ := par_acute ax hup hn hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC) par
    exact per_not_lta3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn pN q (Ne.symm hCA) par.2.1 hU hW l
  -- a first figure, over L's axis
  obtain ⟨Z, nZ⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.hAM
  obtain ⟨C, pC, oC⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ
  obtain ⟨_, -, tC⟩ := id oC
  obtain ⟨N, pN⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn tC.1
  obtain ⟨G', H, K, f⟩ := parFig_exists ax hup hn hS pC pN
  obtain ⟨q1, q2, q3⟩ := posf f
  refine ⟨L.rho ax hup hn C L.A * L.rho ax hup hn H N / L.rho ax hup hn K N,
    div_pos (mul_pos q1 q2) q3, fun {A' M' C' N' G'' H' K'} f' => ?_⟩
  obtain ⟨r1, r2, r3⟩ := posf f'
  -- the congruent figure over L's axis
  have hCA' : C' ≠ A' := f'.2.1
  have hCA : C ≠ L.A := f.2.1
  obtain ⟨C0, o0, e0⟩ := ray_pt ax hCA (Ne.symm hCA')
  have p0 : G.Per L.M L.A C0 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC) hCA
    (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm o0)))
  have n0 : ¬ G.Col L.A L.M C0 := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p0 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim (fun e => L.hAM e.symm) o0.1
  obtain ⟨N0, pN0⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn n0
  obtain ⟨G0, H0, K0, f0⟩ := parFig_exists ax hup hn hS p0 pN0
  obtain ⟨-, s2, s3⟩ := posf f0
  have k1 := L.fig_const ax hup hn hS hArc hcb hsb f f0
  have k2 := L.fig_congr ax hup hn hS hArc f0 f' e0
  have k3 : L.rho ax hup hn C0 L.A = L.rho ax hup hn C' A' := by
    rw [L.rho_comm ax hup hn hArc C0, L.rho_comm ax hup hn hArc C',
      L.rho_congr ax hup hn hArc e0]
  rw [k1, k3, div_mul_eq_mul_div, eq_div_iff s3.ne']
  linear_combination -(L.rho ax hup hn C' A') * k2


/-! ### §30, stage e: 2○y = j(Y − Y⁻¹), from Fig. 14 -/

include hup hn in
/-- **The bisector of the supplement is perpendicular to the bisector**: for bn ≡ bn₁ with midpoint
x₀ of nn₁ and v₁ opposite to n₁ at b, the midpoint i of nv₁ is on the perpendicular bg to bx₀, on
n's side.  (Reflecting i in bx₀ and in b gives the same point.) -/
theorem half_supp {B X0 N N1 V1 G' : P} (mX : G.Midpoint X0 N N1) (pX : G.Per B X0 N)
    (nN : ¬ G.Col B N N1) (mV : G.Midpoint B N1 V1) (pG : G.Per X0 B G') (hG : G' ≠ B)
    (os : G.OS B X0 N G') :
    ∃ I, G.Midpoint I N V1 ∧ G.Out B I G' ∧ G.Per B I N ∧ I ≠ B ∧ N ≠ I := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have c0 : ∀ X Y : P, G.Col X Y X := fun X Y => Or.inr (Or.inl (bt _ _))
  have c1 : ∀ X Y : P, G.Col X Y Y := fun X Y => Or.inl (bt _ _)
  have c132 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have hN1B : N1 ≠ B := fun e => nN (by rw [e]; exact c0 _ _)
  have hV1B : V1 ≠ B := fun e => hN1B (by rw [e] at mV; exact ax.h3 _ _ _ mV.2)
  have hNN1 : N ≠ N1 := fun e => nN (by rw [e]; exact c1 _ _)
  have hX0B : X0 ≠ B := fun e => nN (by
    have b := mX.1
    rw [e] at b
    exact Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b)))
  have cBV : G.Col B N1 V1 := Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mV.1))
  have hNV : N ≠ V1 := fun e => nN (by rw [e]; exact c132 cBV)
  have e1 : G.Cong B N B N1 := by
    obtain ⟨T, mT, e⟩ := pX
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mT mX] at e
    exact e
  have e2 : G.Cong B N B V1 := cong_trans ax.h1 ax.h2 e1 (cong_left_comm ax.h1 ax.h2 mV.2)
  obtain ⟨I, mI⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 N V1
  have pI : G.Per B I N := ⟨V1, mI, e2⟩
  have hIB : I ≠ B := fun e => nN (by
    have b := mI.1
    rw [e] at b
    exact c132 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hV1B) (c0 _ _) (c132 cBV) (Or.inr (Or.inr b))))
  have hNI : N ≠ I := fun e => hNV (by rw [← e] at mI; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mI.2))
  -- the reflection in bx₀ and the point reflection in b agree at i
  have rN : G.ReflectL B X0 N N1 := by
    have pN : G.Per N X0 B := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX
    exact reflectL_sameline ax hX0B (Ne.symm hX0B) (c1 _ _) (c0 _ _)
      (reflectL_perp ax (Ne.symm hX0B) pN (fun e => hNN1 (by
        rw [e] at mX; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mX.2))) (c1 _ _) mX)
  have i := isIso_refl ax (Ne.symm hX0B)
  have eN : refl ax B X0 N = N1 := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (refl_spec ax B X0 N) rN
  have eB : refl ax B X0 B = B := reflectL_on_line ax (refl_spec ax B X0 B) (c0 _ _)
  have eX : refl ax B X0 X0 = X0 := reflectL_on_line ax (refl_spec ax B X0 X0) (c1 _ _)
  have eN1 : refl ax B X0 N1 = N := reflectL_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (refl_spec ax B X0 N1)
    (reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 rN)
  set V2 := refl ax B X0 V1 with hV2
  have mV2 : G.Midpoint B N V2 := by
    have b := iso_bet ax i mV.1
    have q := iso_cong ax i mV.2
    simp only [eN1, eB] at b q
    exact ⟨b, q⟩
  set I2 := refl ax B X0 I with hI2
  have mI2 : G.Midpoint I2 N1 V2 := by
    have b := iso_bet ax i mI.1
    have q := iso_cong ax i mI.2
    simp only [eN] at b q
    exact ⟨b, q⟩
  have mI3 : G.Midpoint B I I2 := by
    have m := psym_spec ax B I
    have b1 : psym ax B N = V2 := reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 (psym_spec ax B N) mV2
    have b2 : psym ax B V1 = N1 := reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 (psym_spec ax B V1)
      (midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 mV)
    have j := isIso_psym ax B
    have b := iso_bet ax j mI.1
    have q := iso_cong ax j mI.2
    rw [b1, b2] at b q
    have e : psym ax B I = I2 := l7_17 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (⟨b, q⟩ : G.Midpoint (psym ax B I) V2 N1)
      (midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 mI2)
    rwa [e] at m
  have pI2 : G.Per X0 B I := ⟨I2, mI3, by
    have q := i.1 X0 I
    simp only [eX] at q
    exact q⟩
  -- i and g on one side of bx₀
  have nBXN : ¬ G.Col B X0 N := by obtain ⟨_, t, -⟩ := id os; exact t.1
  have oI : G.OS B X0 N I := by
    have nI : ¬ G.Col B X0 I := fun k => by
      rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pI2 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k) with e | e
      · exact hX0B e
      · exact hIB e
    have hXN1 : X0 ≠ N1 := fun e => hNN1 (by rw [e] at mX; exact ax.h3 _ _ _ mX.2)
    have nN1 : ¬ G.Col B X0 N1 := fun k => nBXN (by
      have k1 : G.Col X0 N1 B := col_rot k
      have k2 : G.Col X0 N1 N := Or.inr (Or.inr mX.1)
      exact col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hXN1 k1 (c0 _ _) k2)
    obtain ⟨Q, bQ1, bQ2⟩ := l3_17 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 mX.1 (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mV.1) mI.1
    have cQ : G.Col B X0 Q := Or.inr (Or.inl bQ2)
    exact ⟨N1, ⟨nBXN, nN1, X0, c1 _ _, mX.1⟩, ⟨nI, nN1, Q, cQ, bQ1⟩⟩
  exact ⟨I, mI, conga_os_out3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn (l11_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hX0B hIB hX0B hG pI2 pG)
    (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oI) os), pI, hIB, hNI⟩

/-- The midpoint of the base of an isosceles triangle halves the angle at the apex. -/
theorem mid_bis {B N V I : P} (mI : G.Midpoint I N V) (pI : G.Per B I N) (hN : N ≠ B) (hV : V ≠ B)
    (hI : I ≠ B) : G.InAngle I N B V ∧ G.CongA N B I I B V := by
  have e : G.Cong B N B V := by
    obtain ⟨T, mT, e⟩ := pI
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mT mI] at e
    exact e
  exact ⟨⟨hN, hV, hI, I, mI.1, Or.inr (out_refl ax.h3 ax.h4 hI)⟩, conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_refl ax.h3 ax.h4 hN) (out_refl ax.h3 ax.h4 hI) (out_refl ax.h3 ax.h4 hV)
      (out_refl ax.h3 ax.h4 hI) e (cong_refl ax.h1 ax.h2 B I) (cong_right_comm ax.h1 ax.h2 mI.2))
    (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hV hI)⟩

/-- Another base frame rescales every arc by one factor. -/
theorem arc_base (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) (Lf : G.LFrame) (X Y : P) :
    Lf.arc ax hup hn X Y = Lf.arc ax hup hn L.A L.E * L.arc ax hup hn X Y := by
  obtain ⟨L1, h0, h1, h2, -, -⟩ := L.big_frame4 ax hup hn X Y Lf.A Lf.E X Y X Y
  have p := L1.chordAlen_pos ax hup hn (hArc _) (Ne.symm L.hEA)
  rw [Lf.arc_eq ax hup hn hArc L1 h2 h1, Lf.arc_eq ax hup hn hArc L1 h2 h0,
    L.arc_eq ax hup hn hArc L1 h0 h1, div_mul_div_comm, mul_comm (L1.chordAlen ax hup hn L.A L.E),
    mul_div_mul_right _ _ p.ne']

theorem rho_base (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) (Lf : G.LFrame) (X Y : P) :
    Lf.rho ax hup hn X Y = Lf.arc ax hup hn L.A L.E * L.rho ax hup hn X Y := by
  unfold rho
  rw [L.arc_base ax hup hn hArc Lf, mul_div_assoc]

include hup hn in
/-- **X = 1 : sin v** (§28, right angle at c) read on the figure of §30 at b: for b on L (axis the
ray bn), c its foot on am and the feet of n on bc and on the perpendicular to it. -/
theorem bigX_sin (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) (Lb : G.LFrame)
    {B C N M' G' H K : P} (sB : L.Side B) (hBA : B ≠ L.A) (kB : G.Corr B N L.A L.M)
    (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (fC : ∀ U, G.Col L.A L.M U → G.Per U C B) (f : G.ParFig C M' B N G' H K) :
    L.bigX ax hup hn C bC hCM * Lb.rho ax hup hn H N = Lb.rho ax hup hn B N := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have c0 : ∀ X Y : P, G.Col X Y X := fun X Y => Or.inr (Or.inl (bt _ _))
  have c132 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have cBN : G.Corr B (L.axis ax B) L.A L.M := (L.axis_spec ax sB.1).1.resolve_left (fun h => hBA h.1)
  have oN : G.Out B (L.axis ax B) N := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn cBN.1 kB.1
  have p : G.BolyaiPar B (L.axis ax B) C L.M :=
    par_tgt_any ax hup hn cBN.1 (out_refl ax.h3 ax.h4 (Ne.symm L.hAM)) (Or.inl bC) (Ne.symm hCM)
  have a := par_acute ax hup hn hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (fC L.M (Or.inl (bt _ _)))) p
  have nC := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p).1
  obtain ⟨D, oD, fD⟩ := foot_ray3 ax hup hn (fun k => nC (col_rot (col_rot k))) a
  have x := L.bigX_rho ax hup hn hS hArc sB hBA bC hCA hCM fC fD oD
  obtain ⟨-, hBC, -, -, -, oG, oH, -, fH, -⟩ := f
  obtain ⟨_, tN, -⟩ := oG
  have hNH : N ≠ H := fun e => tN.1 (by rw [e]; exact c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH))
  have hNB : N ≠ B := oN.2.1
  have hCD : C ≠ D := fun e => nC (by
    have k := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oD
    rw [← e] at k
    exact col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  have s := Lb.rho_sin ax hup hn hS hArc (fD B (c0 _ _)) (Ne.symm oD.1) hCD (fH B (c0 _ _))
    (Ne.symm oH.1) hNH (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hBC) hNB)
      (out_refl ax.h3 ax.h4 (Ne.symm hBC)) (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oD oN) (out_refl ax.h3 ax.h4 hNB) oH)
  rw [Lb.rho_base ax hup hn hArc L D C, Lb.rho_base ax hup hn hArc L B C, mul_left_comm] at x
  have q := L.arc_pos ax hup hn hArc (Ne.symm Lb.hEA)
  have x' := mul_left_cancel₀ q.ne' x
  have r := Lb.rho_pos ax hup hn hArc hBC
  apply mul_left_cancel₀ r.ne'
  linear_combination (L.bigX ax hup hn C bC hCM) * s + (Lb.rho ax hup hn B N) * x'

include hup hn in
/-- **○y = j·½(Y − Y⁻¹)** (§30: "Ex §29 fit tang z = ½(Y − Y⁻¹)"), y = ab, bn ∥ am, Y Bolyai's
ratio at the distance y.  In Fig. 14 (`fig14`) the arcs of the L-line through f, c, b are
fb = ○eb and fc = ○dc, and cb = 2○ab; with the constant j of `fig_constant` at the feet e, d and
§28 (`bigX_sin`), ½u and R − ½u being complementary (`half_supp`, `half_conga3`), ○eb = j·Z/V = jY and
○dc = j·V/Z = j/Y.  So 2○ab = jY − j/Y. -/
theorem two_rho (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {j : ℝ} (hj0 : 0 < j)
    (hj : ∀ {A M C N G' H K : P}, G.ParFig A M C N G' H K →
      L.rho ax hup hn C A * L.rho ax hup hn H N = j * L.rho ax hup hn K N)
    {A M B N C' : P} (pA : G.Per M A B) (pBN : G.BolyaiPar B N A M)
    (bC' : G.Bet L.A C' L.M) (hC'M : C' ≠ L.M) (eC' : G.Cong L.A C' A B) :
    2 * L.rho ax hup hn A B =
      j * (L.bigX ax hup hn C' bC' hC'M - (L.bigX ax hup hn C' bC' hC'M)⁻¹) := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm ax.h3 ax.h4 ax.h6 ax.h7 h
  have c0 : ∀ X Y : P, G.Col X Y X := fun X Y => Or.inr (Or.inl (bt _ _))
  have c1 : ∀ X Y : P, G.Col X Y Y := fun X Y => Or.inl (bt _ _)
  have c132 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have rf : ∀ {X Y : P}, X ≠ Y → G.Out Y X X := fun h => out_refl ax.h3 ax.h4 h
  have nAMB := pBN.1
  have hAM : A ≠ M := fun e => nAMB (by rw [e]; exact Or.inl (bet_trivial_left ax.h3 ax.h4 ax.h6 ax.h7 _ _))
  have hBA : B ≠ A := fun e => nAMB (by rw [e]; exact c0 _ _)
  have hNB : N ≠ B := pBN.2.1
  have nABN := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pBN).1
  have nBAN : ¬ G.Col B A N := fun k => nABN (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  obtain ⟨P0, Q0, hPQ, hA, hM, hB⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M B
  have hN := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA hM hB pBN
  have mC := psym_spec ax A B
  set C := psym ax A B with hC
  have rP := refl_spec ax A M N
  obtain ⟨F, D, E, M0, Q1, K0, N1, X0, kB, kC, osBC, bDE, bEM, hDF, hDE, hEM, eDE, fE, fD,
    ⟨nCPQ, bQ1, hQ1C, mK0, oK0, pK0⟩, ⟨oN1, mX0, oX0, pX0⟩, hPp, hDp, hEp⟩ :=
    fig14 ax hup hn hS hPQ hA hM hB pA pBN mC rP
  set Pp := refl ax A M N with hPpd
  have hCA : C ≠ A := fun e => hBA (by rw [e] at mC; exact ax.h3 _ _ _ mC.2)
  have hBC : B ≠ C := fun e => hBA (by
    have b := mC.1
    rw [← e] at b
    exact ax.h6 _ _ b)
  have hPC : Pp ≠ C := kC.1.2.1
  have hCp : G.Cong C P0 C Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl mC.1 : G.Col B A C) hBA hB hA
  have hQ1p : G.Cong Q1 P0 Q1 Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bQ1 : G.Col B C Q1) hBC hB hCp
  have hEF : E ≠ F := fun e => hDF (by rw [e] at bDE; exact (ax.h6 _ _ bDE).symm)
  have hEB : E ≠ B := oX0.2.1
  have hDC : D ≠ C := oK0.2.1
  have hBF : B ≠ F := fun e => kB.1.1 (by rw [e]; exact c0 _ _)
  have hCF : C ≠ F := fun e => kC.1.1 (by rw [e]; exact c0 _ _)
  have hFM : F ≠ M0 := fun e => hEF (by rw [← e] at bEM; exact (ax.h6 _ _ bEM).symm)
  have oN1A : G.Out B N1 A := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oN1 ⟨Ne.symm hBC, Ne.symm hBA, Or.inr mC.1⟩
  have hN1p : G.Cong N1 P0 N1 Q0 := in_of_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oN1A hB hA
  have nN : ¬ G.Col B N N1 := fun k => nBAN
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm oN1.1) (c0 _ _) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oN1A) (c132 k))
  -- the angles: abn ≡ acp, and the supplements
  have rB : G.ReflectL A M B C := reflectL_perp ax (Ne.symm hAM) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA) (Ne.symm hBA)
    (c1 _ _) mC
  have rA : G.ReflectL A M A A := by
    have r := refl_spec ax A M A
    rwa [reflectL_on_line ax r (c0 _ _)] at r
  have cgBC : G.CongA A B N A C Pp := reflectL_conga_img ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM rA rB rP (Ne.symm hBA) hNB
  have bAQ : G.Bet A C Q1 := bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 mC.1 bQ1
  have mV := psym_spec ax B N1
  set V := psym ax B N1 with hV
  have mV2 := psym_spec ax C Q1
  set V2 := psym ax C Q1 with hV2
  have hVB : V ≠ B := fun e => oN1.1 (by rw [e] at mV; exact ax.h3 _ _ _ mV.2)
  have hV2C : V2 ≠ C := fun e => hQ1C (by rw [e] at mV2; exact ax.h3 _ _ _ mV2.2)
  have hVp : G.Cong V P0 V Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl mV.1 : G.Col N1 B V) oN1.1 hN1p hB
  have hV2p : G.Cong V2 P0 V2 Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl mV2.1 : G.Col Q1 C V2) hQ1C hQ1p hCp
  have oV2 : G.Out C V2 A := ⟨hV2C, Ne.symm hCA, l5_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hQ1C mV2.1 (bs bAQ)⟩
  have cN1 : G.CongA N B N1 Pp C V2 := conga_comm ax.h1 ax.h2
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cgBC oN1A (rf hNB) oV2 (rf hPC))
  have cS : G.CongA N B V Pp C Q1 := conga_comm ax.h1 ax.h2
    (conga_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cgBC oN1A (rf hNB) (rf (Ne.symm hCA)) (rf hPC)) mV.1 hVB bAQ hQ1C)
  -- the figures of §30 at b over e and at c over d
  have pEN : G.BolyaiPar B N E M0 :=
    par_tgt_any ax hup hn kB.1 (rf (Ne.symm hFM)) (Or.inl bEM) (Ne.symm hEM)
  have bFDM : G.Bet F D M0 := bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 bDE bEM
  have bDM : G.Bet D E M0 := bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 bDE bEM
  have hDM : D ≠ M0 := fun e => hDE (by
    rw [← e] at bDM
    exact ax.h6 _ _ bDM)
  have pDP : G.BolyaiPar C Pp D M0 :=
    par_tgt_any ax hup hn kC.1 (rf (Ne.symm hFM)) (Or.inl bFDM) (Ne.symm hDM)
  obtain ⟨Gb, Hb, Kb, fb⟩ := parFig_exists ax hup hn hS (fE M0 (c1 _ _)) pEN
  obtain ⟨Gc, Hc, Kc, fc⟩ := parFig_exists ax hup hn hS (fD M0 (c1 _ _)) pDP
  obtain ⟨-, -, -, pGb, hGb, oGb, oHb, oKb, fHb, fKb⟩ := id fb
  obtain ⟨-, -, -, pGc, hGc, oGc, oHc, oKc, fHc, fKc⟩ := id fc
  have cBX : G.Col B E X0 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm oX0)
  have cCK : G.Col C D K0 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm oK0)
  obtain ⟨I, mI, oI, pI, hIB, hNI⟩ := half_supp ax hup hn mX0 pX0 nN mV
    (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pGb hEB cBX)
    hGb (os_sameline ax (Ne.symm hEB) (Ne.symm oX0.1) (c0 _ _) cBX oGb)
  obtain ⟨J, mJ, oJ, pJ, hJC, hPJ⟩ := half_supp ax hup hn mK0 pK0 nCPQ mV2
    (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pGc hDC cCK) hGc
    (os_sameline ax (Ne.symm hDC) (Ne.symm oK0.1) (c0 _ _) cCK oGc)
  have hIp : G.Cong I P0 I Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (c132 (Or.inl mI.1) : G.Col N V I)
    (fun e => hNI (by rw [← e] at mI; exact ax.h6 _ _ mI.1)) hN hVp
  have hJp : G.Cong J P0 J Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (c132 (Or.inl mJ.1) : G.Col Pp V2 J)
    (fun e => hPJ (by rw [← e] at mJ; exact ax.h6 _ _ mJ.1)) hPp hV2p
  have hX0p : G.Cong X0 P0 X0 Q0 := in_of_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oX0 hB hEp
  have hK0p : G.Cong K0 P0 K0 Q0 := in_of_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oK0 hCp hDp
  have nNV : ¬ G.Col B N V := fun k => nN (c132 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hVB) (c0 _ _)
    (Or.inr (Or.inr mV.1)) (c132 k)))
  have nPV : ¬ G.Col C Pp V2 := fun k => nCPQ (c132 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hV2C) (c0 _ _)
    (Or.inr (Or.inr mV2.1)) (c132 k)))
  have hNX : N ≠ X0 := fun e => nN (by
    rw [← e] at mX0
    rw [← ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mX0.2)]
    exact c1 _ _)
  have hPK : Pp ≠ K0 := fun e => nCPQ (by
    rw [← e] at mK0
    rw [← ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mK0.2)]
    exact c1 _ _)
  have offN : ∀ {B N I : P}, G.Per B I N → I ≠ B → N ≠ I → ¬ G.Col B N I := fun p h1 h2 k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p (c132 k)).elim (fun e => h1 e.symm) h2
  obtain ⟨i1, b1⟩ := mid_bis ax mX0 pX0 hNB oN1.1 oX0.1
  obtain ⟨i2, b2⟩ := mid_bis ax mI pI hNB hVB hIB
  obtain ⟨i3, b3⟩ := mid_bis ax mK0 pK0 hPC hQ1C oK0.1
  obtain ⟨i4, b4⟩ := mid_bis ax mJ pJ hPC hV2C hJC
  -- ½u at b is the complement at c, and R − ½u at b is the angle at c
  have g1 : G.CongA N B X0 Pp C J := half_conga3 ax hup hPQ hN hB hN1p hX0p hPp hCp hV2p hJp nN nPV
    (offN pX0 oX0.1 hNX) (offN pJ hJC hPJ) i1 b1 i4 b4 cN1
  have g2 : G.CongA N B I Pp C K0 := half_conga3 ax hup hPQ hN hB hVp hIp hPp hCp hQ1p hK0p nNV nCPQ
    (offN pI hIB hNI) (offN pK0 oK0.1 hPK) i2 b2 i3 b3 cS
  have ne : ∀ {A M C N G' H K : P}, G.ParFig A M C N G' H K → N ≠ H ∧ N ≠ K := by
    intro A M C N G' H K f
    obtain ⟨pC, hCA, par, pG, hGC, oG, oH, oK, fH, fK⟩ := f
    obtain ⟨_, tN, -⟩ := oG
    refine ⟨fun e => tN.1 (by rw [e]; exact c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH)), fun e => ?_⟩
    have k : G.Col C G' N := by rw [e]; exact c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oK)
    have pN : G.Per A C N := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG) hGC k)
    obtain ⟨U, V, W, q, hU, hW, l⟩ := par_acute ax hup hn hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC) par
    exact per_not_lta3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn pN q (Ne.symm hCA) par.2.1 hU hW l
  have s1 := L.rho_sin ax hup hn hS hArc (fHb B (c0 _ _)) (Ne.symm oHb.1) (ne fb).1
    (fKc C (c0 _ _)) (Ne.symm oKc.1) (ne fc).2
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g1 (rf hNB) (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oHb (out_symm oX0)) (rf hPC)
      (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oKc (out_symm oJ)))
  have s2 := L.rho_sin ax hup hn hS hArc (fKb B (c0 _ _)) (Ne.symm oKb.1) (ne fb).2
    (fHc C (c0 _ _)) (Ne.symm oHc.1) (ne fc).1
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g2 (rf hNB) (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oKb (out_symm oI)) (rf hPC)
      (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oHc (out_symm oK0)))
  have jb := hj fb
  have jc := hj fc
  -- the frame on the L-line through f, b, c
  obtain ⟨E', sE', hE'A, l0, l1, l2, -⟩ := L.big_unit ax hup hn F B F C F C
  have hC'A : C' ≠ L.A := fun e => hBA (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 (by rw [e] at eC'; exact eC'))).symm
  have rU := L.ratio_withUnit ax hup hn sE'.1 hE'A sE' l0 (hArc _) bC' hC'A hC'M
  set L1 := L.withUnit E' sE'.1 hE'A with hL1
  have hFp : G.Cong F P0 F Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl (bs bDE) : G.Col E D F) (Ne.symm hDE) hEp hDp
  have hM0p : G.Cong M0 P0 M0 Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bEM : G.Col F E M0) (Ne.symm hEF) hFp hEp
  obtain ⟨Lf, eA, eM, eP, eQ, sB, eU⟩ := frame_on ax hup hn L1 hPQ hFp hM0p hB (Or.inr ⟨N, kB⟩) kB.1.1
  subst eA eM eP eQ
  have sC : Lf.Side C := ⟨⟨Or.inr ⟨Pp, kC⟩, hCp⟩, Or.inr (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (sB.2.resolve_left hBF) osBC)⟩
  have z := Lf.bigX_sin ax hup hn hS hArc L sB hBF kB bEM hEF hEM fE fb
  have v := Lf.bigX_sin ax hup hn hS hArc L sC hCF kC bFDM hDF hDM fD fc
  -- Z = V · Y
  have m := Lf.ratio_mul ax hup hn bFDM hDF hDM bDM (Ne.symm hDE) hEM bEM
  have tr := L1.ratio_transport ax hup hn (Lf.shiftU ax hup hn D bFDM hDM)
    (cong_trans ax.h1 ax.h2 eU (cong_symm ax.h1 ax.h2 (Lf.unitPt_spec ax hup hn bFDM hDM).2.2.1))
    (C := C') (C' := E) bC' hC'A hC'M bDM (Ne.symm hDE) hEM (cong_trans ax.h1 ax.h2 eC' eDE)
  rw [tr, rU] at m
  have r0 := Lf.ratio_pos ax hup hn bFDM hDF hDM (hArc _)
  have r1 := L.ratio_pos ax hup hn bC' hC'A hC'M (hArc _)
  -- the arcs: fb = ○eb, fc = ○dc, cb = 2○ab
  have a1 : L.arc ax hup hn Lf.A B = L.rho ax hup hn E B := L.rho_circ ax hup hn hArc
    (⟨fE _ (c1 _ _), pEN.1, col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hFM (c132 (Or.inl bEM)) (c1 _ _) (c0 _ _), N, pEN,
      Or.inr ⟨_, corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn kB⟩⟩ : G.CircFig E Lf.M B Lf.A)
  have a2 : L.arc ax hup hn Lf.A C = L.rho ax hup hn D C := L.rho_circ ax hup hn hArc
    (⟨fD _ (c1 _ _), pDP.1, col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hFM (c132 (Or.inl bFDM)) (c1 _ _) (c0 _ _), Pp, pDP,
      Or.inr ⟨_, corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn kC⟩⟩ : G.CircFig D Lf.M C Lf.A)
  have a3 : L.arc ax hup hn B C = 2 * L.rho ax hup hn A B := by
    unfold rho
    rw [← hC]; ring
  have hle : G.Le L.A L.E L1.A L1.E := l0
  have uBC : ∀ {X Y : P}, Lf.Side X → Lf.Side Y → G.Le Lf.A X Lf.A Y → G.Le Lf.A Y L1.A L1.E →
      L.arc ax hup hn Lf.A Y = L.arc ax hup hn Lf.A X + L.arc ax hup hn X Y := by
    intro X Y sX sY h1 h2
    have s := chordAlen_split ax hup hn L1 Lf eU sX sY h1 (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h2 (cong_refl ax.h1 ax.h2 _ _) eU)
    have h3 : G.Le X Y L1.A L1.E := by
      refine le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ?_ h2
      by_cases q : G.Cong Lf.A X Lf.A Y
      · rw [Lf.side_cong_eq ax hup hn sX sY q]
        exact le_zero ax.h3 ax.h4 ax.h6 ax.h7 _ _ _
      · by_cases hX : X = Lf.A
        · rw [hX]; exact le_refl ax.h1 ax.h2 ax.h3 ax.h4 _ _
        · have l := Lf.far_chord_lt ax hup hn (W := Lf.A) ⟨Lf.A_L, Or.inl rfl⟩ sX sY
            ⟨le_zero ax.h3 ax.h4 ax.h6 ax.h7 _ _ _, fun k => hX (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 k)).symm⟩ ⟨h1, q⟩
          exact le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l.1 (ax.h1 Y X) (ax.h1 Y Lf.A)
    rw [L.arc_eq ax hup hn hArc L1 hle h2, L.arc_eq ax hup hn hArc L1 hle (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h1 h2),
      L.arc_eq ax hup hn hArc L1 hle h3, s, add_div]
  -- the values: ○eb = j/t and ○dc = j·t, with t = 1/Y
  have pBN' := L.rho_pos ax hup hn hArc (Ne.symm hNB)
  have pCP := L.rho_pos ax hup hn hArc (Ne.symm hPC)
  set t := L.ratio ax hup hn C' bC' hC'M with ht
  set d := Lf.ratio ax hup hn D bFDM hDM with hd
  unfold bigX at z v ⊢
  rw [m, one_div, inv_mul_eq_iff_eq_mul₀ (mul_pos r0 r1).ne'] at z
  rw [← hd, one_div, inv_mul_eq_iff_eq_mul₀ r0.ne'] at v
  rw [z] at s1 jb
  rw [v] at s2 jc
  have kc : L.rho ax hup hn Kc Pp = d * t * L.rho ax hup hn C Pp :=
    mul_right_cancel₀ pBN'.ne' (by linear_combination s1)
  have kb : L.rho ax hup hn Kb N = d * L.rho ax hup hn B N :=
    mul_right_cancel₀ pCP.ne' (by linear_combination -s2)
  rw [kb] at jb
  rw [kc] at jc
  have eb : L.rho ax hup hn B E * t = j :=
    mul_right_cancel₀ (mul_pos r0 pBN').ne' (by linear_combination jb)
  have dc : L.rho ax hup hn C D = j * t :=
    mul_right_cancel₀ (mul_pos r0 pCP).ne' (by linear_combination jc)
  rw [L.rho_comm ax hup hn hArc E B] at a1
  rw [L.rho_comm ax hup hn hArc D C] at a2
  have pAB := L.rho_pos ax hup hn hArc (Ne.symm hBA)
  have eb' : L.rho ax hup hn B E = j * t⁻¹ := by
    rw [← eb, mul_assoc, mul_inv_cancel₀ r1.ne', mul_one]
  rw [one_div, inv_inv]
  rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 Lf.A C Lf.A B with h | h
  · have s := uBC sC sB h l1
    rw [L.arc_congr ax hup hn hArc (ax.h1 C B)] at s
    rw [a1, a2, a3, eb', dc] at s
    linear_combination -s
  · exfalso
    have s := uBC sB sC h l2
    rw [a1, a2, a3, eb', dc] at s
    have t1 : t ≤ 1 := L.ratio_le_one ax hup hn bC' hC'M
    have t2 : 1 ≤ t⁻¹ := (one_le_inv₀ r1).mpr t1
    have q := mul_le_mul_of_nonneg_left (t1.trans t2) hj0.le
    linarith [s, q, pAB]


/-! ### §30, stage f: the natural unit i -/

/-- **Change of the unit of length**: lengths in two frames differ by the factor of the units. -/
theorem _root_.Bolyai.Absolute.Tarski.Frame.len_change (F F' : G.Frame) (X Y : P) :
    F'.len ax X Y = F'.len ax F.O F.E * F.len ax X Y := by
  set c := F'.len ax F.O F.E with hc
  have c0 : 0 ≤ c := F'.len_nonneg ax _ _
  have hh : ∀ n : ℕ, F'.len ax F.O (F.half ax n) = c / 2 ^ n := by
    intro n
    induction n with
    | zero => simp only [pow_zero, div_one]; rfl
    | succ n ih =>
      have m := F.half_succ ax n
      have a := F'.len_add ax m.1
      have b := F'.len_cong ax m.2
      rw [ih] at a
      rw [pow_succ, ← div_div]
      linarith [a, b]
  have hm : ∀ n k : ℕ, F'.len ax F.O (F.mult ax n k) = k * (c / 2 ^ n) := by
    intro n k
    induction k with
    | zero =>
      have e : F.mult ax n 0 = F.O := rfl
      rw [e, F'.len_self ax]; simp
    | succ k ih =>
      have m := F.mult_succ ax n k
      have a := F'.len_add ax (bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 (F.mult_bet ax n k) m.1)
      have b := F'.len_cong ax m.2
      rw [ih] at a
      rw [a, b, hh]
      push_cast
      ring
  have x0 := F.len_nonneg ax X Y
  set x := F.len ax X Y with hx
  have near : ∀ n : ℕ, |F'.len ax X Y - c * x| ≤ c / 2 ^ n := by
    intro n
    have p : (0 : ℝ) < 2 ^ n := by positivity
    have f1 := Nat.floor_le (mul_nonneg x0 p.le)
    have f2 := Nat.lt_floor_add_one (x * 2 ^ n)
    set k := ⌊x * 2 ^ n⌋₊ with hk
    have l1 : F'.len ax F.O (F.mult ax n k) ≤ F'.len ax X Y :=
      F'.len_le_of_le ax (F.le_of_len_le ax (by
        rw [F.len_mult ax n k, div_le_iff₀ p]
        exact f1))
    have l2 : F'.len ax X Y ≤ F'.len ax F.O (F.mult ax n (k + 1)) :=
      F'.len_le_of_le ax (F.le_of_len_le ax (by
        rw [F.len_mult ax n (k + 1), le_div_iff₀ p]
        push_cast
        exact f2.le))
    rw [hm] at l1 l2
    push_cast at l2
    have q : c / 2 ^ n * 2 ^ n = c := div_mul_cancel₀ c p.ne'
    have q0 : 0 ≤ c / 2 ^ n := div_nonneg c0 p.le
    have m1 := mul_le_mul_of_nonneg_left f1 q0
    have m2 := mul_le_mul_of_nonneg_left f2.le q0
    have e : c / 2 ^ n * (x * 2 ^ n) = c * x := by rw [mul_comm x, ← mul_assoc, q]
    rw [e] at m1 m2
    rw [abs_le]
    constructor <;> linarith
  by_contra ne
  have pos : 0 < |F'.len ax X Y - c * x| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / |F'.len ax X Y - c * x|) (by norm_num : (1 : ℝ) < 2)
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have l := near n
  rw [le_div_iff₀ p] at l
  rw [div_lt_iff₀ pos] at hn
  linarith

include hup hn L in
/-- For every length y > 0 there is a figure ab ⊥ am, bn ∥ am with ab of length y. -/
theorem seg_fig (F : G.Frame) {y : ℝ} (hy : 0 < y) : ∃ A M B N, G.Per M A B ∧
    G.BolyaiPar B N A M ∧ F.len ax A B = y := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  obtain ⟨Z, nZ⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.hAM
  obtain ⟨C, pC, oC⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ
  obtain ⟨_, -, tC⟩ := id oC
  have hCA : C ≠ L.A := fun e => tC.1 (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  obtain ⟨R, -, hR⟩ := F.len_surj ax hy.le
  have hOR : F.O ≠ R := fun e => by
    rw [← e, F.len_self ax] at hR
    linarith
  obtain ⟨B, oB, eB⟩ := ray_pt ax hCA hOR
  have pB : G.Per L.M L.A B := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC) hCA
    (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm oB)))
  have nB : ¬ G.Col L.A L.M B := fun k =>
    (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim (fun e => L.hAM e.symm) oB.1
  obtain ⟨N, pN⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nB
  exact ⟨L.A, L.M, B, N, pB, pN, (F.len_cong ax eB).trans hR⟩

/-- A point of the axis at a given distance less than ac. -/
theorem axis_pt (F : G.Frame) {C : P} (bC : G.Bet L.A C L.M) (hCM : C ≠ L.M) {y : ℝ} (hy : 0 < y)
    (hyC : y ≤ F.len ax L.A C) :
    ∃ D, G.Bet L.A D L.M ∧ D ≠ L.A ∧ D ≠ L.M ∧ F.len ax L.A D = y := by
  have hCA : C ≠ L.A := fun e => by
    rw [e, F.len_self ax] at hyC
    linarith
  obtain ⟨R, -, hR⟩ := F.len_surj ax hy.le
  have hOR : F.O ≠ R := fun e => by
    rw [← e, F.len_self ax] at hR
    linarith
  obtain ⟨D, oD, eD⟩ := ray_pt ax hCA hOR
  have lD := (F.len_cong ax eD).trans hR
  have b : G.Bet L.A D C := bet_of_out_le ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oD (F.le_of_len_le ax (by rw [lD]; exact hyC))
  refine ⟨D, bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 b bC, oD.1, fun e => hCM ?_, lD⟩
  rw [e] at b
  exact bet_antisymm ax.h6 ax.h7 (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 b) (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bC)

omit ax in
/-- x − 1/x is injective on the positive reals. -/
theorem sub_inv_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a - a⁻¹ = b - b⁻¹) : a = b := by
  have h2 : (a - b) * (a * b + 1) = 0 := by
    have e1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    have e2 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
    linear_combination (a * b) * h - a * e2 + b * e1
  rcases mul_eq_zero.mp h2 with q | q
  · linarith
  · exact absurd q (by positivity)

omit ax in
/-- (e^{y/i} − e^{−y/i})/(2y) → 1/i as y → 0+ (from 1 + x ≤ eˣ alone). -/
theorem sinh_lim {i : ℝ} (hi : 0 < i) : Filter.Tendsto
    (fun y => (Real.exp (y / i) - (Real.exp (y / i))⁻¹) / (2 * y)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / i)) := by
  have lo : Filter.Tendsto (fun y : ℝ => (2 + y / i) / (2 * (1 + y / i)) * (1 / i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / i)) := by
    have c : ContinuousAt (fun y : ℝ => (2 + y / i) / (2 * (1 + y / i)) * (1 / i)) 0 := by
      have c1 : Continuous (fun y : ℝ => 2 + y / i) := by fun_prop
      have c2 : Continuous (fun y : ℝ => 2 * (1 + y / i)) := by fun_prop
      exact (c1.continuousAt.div c2.continuousAt (by simp)).mul_const _
    have h := c.tendsto
    simp only [zero_div, add_zero, mul_one, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have up : Filter.Tendsto (fun y : ℝ => (2 - y / i) / (2 * (1 - y / i)) * (1 / i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / i)) := by
    have c : ContinuousAt (fun y : ℝ => (2 - y / i) / (2 * (1 - y / i)) * (1 / i)) 0 := by
      have c1 : Continuous (fun y : ℝ => 2 - y / i) := by fun_prop
      have c2 : Continuous (fun y : ℝ => 2 * (1 - y / i)) := by fun_prop
      exact (c1.continuousAt.div c2.continuousAt (by simp)).mul_const _
    have h := c.tendsto
    simp only [zero_div, sub_zero, mul_one, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have small : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < y ∧ y < i := by
    filter_upwards [Ioo_mem_nhdsGT hi] with y hy
    exact ⟨hy.1, hy.2⟩
  have key : ∀ y : ℝ, 0 < y → y < i → ∃ x : ℝ, x = y / i ∧ 0 < x ∧ x < 1 ∧
      1 + x ≤ Real.exp x ∧ 1 - x ≤ (Real.exp x)⁻¹ := fun y h0 h1 =>
    ⟨y / i, rfl, div_pos h0 hi, (div_lt_one hi).mpr h1, by linarith [Real.add_one_le_exp (y / i)], by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(y / i))]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
  · filter_upwards [small] with y hy
    obtain ⟨x, hx, x0, x1, e1, e2⟩ := key y hy.1 hy.2
    have hyx : y = i * x := by rw [hx]; field_simp
    rw [← hx, hyx]
    have e3 : (Real.exp x)⁻¹ ≤ (1 + x)⁻¹ := inv_anti₀ (by linarith) e1
    have f : (2 + x) / (2 * (1 + x)) * (1 / i) = ((1 + x) - (1 + x)⁻¹) / (2 * (i * x)) := by
      have : 1 + x ≠ 0 := by linarith
      field_simp
      ring
    rw [f]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [small] with y hy
    obtain ⟨x, hx, x0, x1, e1, e2⟩ := key y hy.1 hy.2
    have hyx : y = i * x := by rw [hx]; field_simp
    rw [← hx, hyx]
    have e3 : Real.exp x ≤ (1 - x)⁻¹ := by
      have h := inv_anti₀ (by linarith : 0 < 1 - x) e2
      rwa [inv_inv] at h
    have f : (2 - x) / (2 * (1 - x)) * (1 / i) = ((1 - x)⁻¹ - (1 - x)) / (2 * (i * x)) := by
      have : 1 - x ≠ 0 := by linarith
      field_simp
      ring
    rw [f]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **The length of the arc of L over the chord xy**, in the unit of L's axis: Γ (the length of the
unit arc, lim chord : arc, `arcGamma_spec`) times the arc. -/
noncomputable def arcLen (X Y : P) : ℝ := L.arcGamma ax hup hn * L.arc ax hup hn X Y

include hup hn in
/-- **Bolyai, Appendix §30** ("Constans r : tang z dicatur i …"; "rectificatione ipsius L"): in S
there is one length i > 0 such that, lengths measured in one unit (that of L's axis),
1. **X = e^{x/i}** for the ratio X of corresponding arcs of L at any distance x, in every L-frame
   (so Bolyai's I, the X of the distance i, is e);
2. **the L-radius of the circle of radius y is r = i · ½(Y − Y⁻¹)**, Y = e^{y/i}: the arc eb of
   the F through b whose axis is perpendicular to kb at k (`CircFig`), kb = y;
3. **r = i · tang z**, z = R − (the angle of parallelism of y): r · ○nh = i · ○nk on the figure of
   §30 (`ParFig`), ○nk : ○cn = sin z and ○nh : ○cn = cos z.
Bolyai's way: ○y · tan u = ○p : κ(p) for finite p = ab by §25 and §27 (`fig_step`), p → ∞
(`fig_limit`), so ○y : tan z is one constant j (`fig_constant`); 2○y = j(Y − Y⁻¹) by §29's figure
(`two_rho`); Y = e^{y/i} by §24; and the chord 2y of the arc 2○y gives y : r → 1 as y → 0,
so Γ · j = i.
Hypotheses: S, arc continuity, and the chord and summit bounds (from §27).
Footprint: A1–A8, A11, `Upper3`, `Normal3`. -/
theorem bolyai_30 (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      (∀ {K N B E : P}, G.CircFig K N B E → L.arcLen ax hup hn E B =
        i * ((Real.exp ((L.amFrame ax).len ax K B / i) -
          (Real.exp ((L.amFrame ax).len ax K B / i))⁻¹) / 2)) ∧
      ∀ {A M C N G' H K E M' : P}, G.ParFig A M C N G' H K → G.CircFig A M' C E →
        L.arcLen ax hup hn E C * L.rho ax hup hn H N = i * L.rho ax hup hn K N := by
  set Fr := L.amFrame ax with hFr
  obtain ⟨j, hj0, hj⟩ := L.fig_constant ax hup hn hS hArc hcb hsb
  -- 2○y = j (Y − 1/Y) with Y read in any frame
  have two : ∀ (Lg : G.LFrame) {A M B N C : P} (bC : G.Bet Lg.A C Lg.M) (hCM : C ≠ Lg.M),
      G.Per M A B → G.BolyaiPar B N A M → G.Cong Lg.A C A B → 2 * L.rho ax hup hn A B =
        j * (Lg.bigX ax hup hn C bC hCM - (Lg.bigX ax hup hn C bC hCM)⁻¹) := by
    intro Lg A M B N C bC hCM pA pBN e
    have k0 := Lg.arc_pos ax hup hn hArc (Ne.symm L.hEA)
    set k := Lg.arc ax hup hn L.A L.E with hk
    have rb := fun X Y => L.rho_base ax hup hn hArc Lg X Y
    have t := Lg.two_rho ax hup hn hS hArc (j := k * j) (mul_pos k0 hj0) (fun {A M C N G' H K} f => by
      rw [rb, rb, rb]
      linear_combination (k * k) * hj f) pA pBN bC hCM e
    rw [rb] at t
    exact mul_left_cancel₀ k0.ne' (by linear_combination t)
  -- i from one distance on L
  obtain ⟨C1, mC1⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A L.M
  have hC1A : C1 ≠ L.A := fun e => L.hAM (by
    rw [e] at mC1; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mC1.2))
  have hC1M : C1 ≠ L.M := fun e => L.hAM (by rw [e] at mC1; exact ax.h3 _ _ _ mC1.2)
  have X1 := L.bigX_S ax hup hn mC1.1 hC1A hC1M hS (hArc _)
  have x1 := Fr.len_pos ax (Ne.symm hC1A)
  have ln1 := Real.log_pos X1
  set i := Fr.len ax L.A C1 / Real.log (L.bigX ax hup hn C1 mC1.1 hC1M) with hi
  have i0 : 0 < i := div_pos x1 ln1
  have Lexp : ∀ {D : P} (bD : G.Bet L.A D L.M) (_ : D ≠ L.A) (hDM : D ≠ L.M),
      L.bigX ax hup hn D bD hDM = Real.exp (Fr.len ax L.A D / i) := by
    intro D bD hDA hDM
    have p := L.bolyai_24 ax hup hn (fun C bC hCM => hArc _) mC1.1 hC1A hC1M bD hDA hDM
    rw [p, Real.rpow_def_of_pos (by linarith [X1]), hi, ← hFr]
    congr 1
    field_simp
  -- X = e^{x/i} in every frame
  have all : ∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp (Fr.len ax Lg.A C / i) := by
    intro Lg C bC hCA hCM
    have y0 := Fr.len_pos ax (Ne.symm hCA)
    have m0 : 0 < min (Fr.len ax Lg.A C) (Fr.len ax L.A C1) := lt_min y0 x1
    obtain ⟨D, bD, hDA, hDM, lD⟩ := Lg.axis_pt ax Fr bC hCM m0 (min_le_left _ _)
    obtain ⟨D', bD', hDA', hDM', lD'⟩ := L.axis_pt ax Fr mC1.1 hC1M m0 (min_le_right _ _)
    obtain ⟨A, M, B, N, pA, pN, lB⟩ := L.seg_fig ax hup hn Fr m0
    have e1 := two Lg bD hDM pA pN ((Fr.cong_iff_len_eq ax).2 (lD.trans lB.symm))
    have e2 := two L bD' hDM' pA pN ((Fr.cong_iff_len_eq ax).2 (lD'.trans lB.symm))
    have g1 := Lg.bigX_S ax hup hn bD hDA hDM hS (hArc _)
    have g2 := L.bigX_S ax hup hn bD' hDA' hDM' hS (hArc _)
    have g3 := Lg.bigX_S ax hup hn bC hCA hCM hS (hArc _)
    have eX := sub_inv_inj (by linarith [g1]) (by linarith [g2]) (mul_left_cancel₀ hj0.ne' (e1.symm.trans e2))
    rw [Lexp bD' hDA' hDM', lD', ← lD] at eX
    have p := Lg.bolyai_24 ax hup hn (fun C bC hCM => hArc _) bC hCA hCM bD hDA hDM
    have c0 : 0 < (Lg.amFrame ax).len ax Fr.O Fr.E := (Lg.amFrame ax).len_pos ax Fr.hOE
    rw [Fr.len_change ax (Lg.amFrame ax) Lg.A D, Fr.len_change ax (Lg.amFrame ax) Lg.A C,
      mul_div_mul_left _ _ c0.ne', eX, Real.rpow_def_of_pos (by linarith [g3])] at p
    have q := Real.exp_injective p
    have d0 : 0 < Fr.len ax Lg.A D := by rw [lD]; exact m0
    have ln : Real.log (Lg.bigX ax hup hn C bC hCM) = Fr.len ax Lg.A C / i := by
      have q2 : Fr.len ax Lg.A D * (Real.log (Lg.bigX ax hup hn C bC hCM) / Fr.len ax Lg.A C) =
          Fr.len ax Lg.A D * (1 / i) := by linear_combination -q
      have q3 := mul_left_cancel₀ d0.ne' q2
      rw [div_eq_iff y0.ne'] at q3
      rw [q3]; ring
    rw [← ln, Real.exp_log (by linarith [g3])]
  -- 2○y = j (e^{y/i} − e^{−y/i}) for every y
  have rhoE : ∀ {A B : P}, A ≠ B → 2 * L.rho ax hup hn A B =
      j * (Real.exp (Fr.len ax A B / i) - (Real.exp (Fr.len ax A B / i))⁻¹) := by
    intro A B hAB
    have y0 := Fr.len_pos ax hAB
    -- a frame with a longer axis
    obtain ⟨C, oC, eC⟩ := ray_pt ax (Ne.symm L.hAM) hAB
    obtain ⟨M', bM', hM'⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 L.A C
    have hM'A : M' ≠ L.A := fun e => oC.1 (by rw [e] at bM'; exact (ax.h6 _ _ bM').symm)
    have oM : G.Out L.A L.M M' := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm oC) ⟨oC.1, hM'A, Or.inl bM'⟩
    have fE : G.FSurf L.A M' L.E := by
      rcases L.hE.1 with e | ⟨N, k⟩
      · exact Or.inl e
      · exact Or.inr ⟨N, corr_out ax k oM⟩
    have nE : ¬ G.Col L.A M' L.E := by
      rcases fE with e | ⟨N, k⟩
      · exact absurd e L.hEA
      · exact k.1.1
    have hM'0 : G.Cong M' L.P0 M' L.Q0 := in_of_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm oM) L.hA L.hM
    obtain ⟨Lg, eA, eM, -, -, -, -⟩ := frame_on ax hup hn L L.hPQ L.hA hM'0 L.hE.2 fE nE
    have bC : G.Bet Lg.A C Lg.M := by rw [eA, eM]; exact bM'
    have hCA : C ≠ Lg.A := by rw [eA]; exact oC.1
    have hCM : C ≠ Lg.M := by rw [eM]; exact hM'
    have lC : Fr.len ax Lg.A C = Fr.len ax A B := by rw [eA]; exact Fr.len_cong ax eC
    obtain ⟨A', M1, B', N, pA, pN, lB⟩ := L.seg_fig ax hup hn Fr y0
    have t := two Lg bC hCM pA pN ((Fr.cong_iff_len_eq ax).2 (lC.trans lB.symm))
    rw [all Lg bC hCA hCM, lC, L.rho_congr ax hup hn hArc ((Fr.cong_iff_len_eq ax).2 lB)] at t
    exact t
  -- Γ · j = i: the chord 2y of the arc 2○y
  obtain ⟨gu, gl⟩ := L.arcGamma_spec ax hup hn (hArc L) (hcb L)
  set Γ := L.arcGamma ax hup hn with hΓ
  have chord : ∀ y : ℝ, 0 < y → 2 * y ≤ Fr.len ax L.A L.E →
      0 < j * (Real.exp (y / i) - (Real.exp (y / i))⁻¹) ∧
      j * (Real.exp (y / i) - (Real.exp (y / i))⁻¹) ≤ 1 ∧
        2 * y = L.arcChord ax hup hn (j * (Real.exp (y / i) - (Real.exp (y / i))⁻¹)) := by
    intro y hy hy2
    obtain ⟨A, M, B, N, pA, pN, lB⟩ := L.seg_fig ax hup hn Fr hy
    have hAB : A ≠ B := fun e => by
      rw [e, Fr.len_self ax] at lB
      linarith
    have m := psym_spec ax A B
    have l1 := Fr.len_add ax m.1
    have l2 := Fr.len_cong ax m.2
    rw [Fr.len_comm ax B A, lB] at l1 l2
    have l3 : Fr.len ax B (psym ax A B) = 2 * y := by linarith
    have u : G.Le B (psym ax A B) L.A L.E := Fr.le_of_len_le ax (by rw [l3]; exact hy2)
    have r := rhoE hAB
    rw [lB] at r
    have ra : 2 * L.rho ax hup hn A B = L.chordAlen ax hup hn B (psym ax A B) := by
      rw [← L.arc_unit ax hup hn hArc u]
      unfold rho; ring
    rw [← r, ra]
    refine ⟨?_, L.alen_le_one ax hup hn _, ?_⟩
    · rw [← ra]; linarith [L.rho_pos ax hup hn hArc hAB]
    · rw [← L.chord_arc ax hup hn (hArc L) u]; exact l3.symm
  have T := (sinh_lim i0).const_mul j
  have s0 : Filter.Tendsto (fun y : ℝ => j * (Real.exp (y / i) - (Real.exp (y / i))⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have c1 : Continuous (fun y : ℝ => Real.exp (y / i)) := by fun_prop
    have c2 : Continuous (fun y : ℝ => j * (Real.exp (y / i) - (Real.exp (y / i))⁻¹)) :=
      continuous_const.mul (c1.sub (c1.inv₀ (fun y => (Real.exp_pos _).ne')))
    have h := c2.tendsto 0
    simp only [zero_div, Real.exp_zero, inv_one, sub_self, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have u0 : 0 < Fr.len ax L.A L.E := Fr.len_pos ax (Ne.symm L.hEA)
  have ev : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < y ∧ 2 * y ≤ Fr.len ax L.A L.E := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos u0)] with y hy
    exact ⟨hy.1, by linarith [hy.2]⟩
  have up : 1 ≤ Γ * (j * (1 / i)) := by
    refine ge_of_tendsto (T.const_mul Γ) ?_
    filter_upwards [ev] with y hy
    obtain ⟨a0, a1, e⟩ := chord y hy.1 hy.2
    have g := gu _ a0 a1
    rw [← e, div_le_iff₀ a0] at g
    have y2 : 0 < 2 * y := by linarith [hy.1]
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ y2]
    linarith
  have lo : ∀ ε, 0 < ε → (Γ - ε) * (j * (1 / i)) ≤ 1 := by
    intro ε hε
    obtain ⟨η, hη, g⟩ := gl ε hε
    refine le_of_tendsto (T.const_mul (Γ - ε)) ?_
    filter_upwards [ev, s0.eventually (gt_mem_nhds hη)] with y hy hs
    obtain ⟨a0, a1, e⟩ := chord y hy.1 hy.2
    have q := g _ a0 hs
    rw [← e, lt_div_iff₀ a0] at q
    have y2 : 0 < 2 * y := by linarith [hy.1]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ y2]
    linarith
  have ji : 0 < j * (1 / i) := mul_pos hj0 (by positivity)
  have eq1 : Γ * (j * (1 / i)) = 1 := by
    refine _root_.le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) up
    have h := lo (ε / (j * (1 / i))) (div_pos hε ji)
    rw [sub_mul, div_mul_cancel₀ _ ji.ne'] at h
    linarith
  have GJ : Γ * j = i := by
    have e : Γ * (j * (1 / i)) = Γ * j / i := by ring
    rw [e, div_eq_one_iff_eq i0.ne'] at eq1
    exact eq1
  refine ⟨i, i0, all, fun {K N B E} f => ?_, fun {A M C N G' H K E M'} f f' => ?_⟩
  · have hKB : K ≠ B := fun e => f.2.1 (by
      rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
    have r := rhoE hKB
    unfold arcLen
    rw [L.rho_circ ax hup hn hArc f, ← hΓ]
    linear_combination (Γ / 2) * r + ((Real.exp (Fr.len ax K B / i) -
      (Real.exp (Fr.len ax K B / i))⁻¹) / 2) * GJ
  · have r := hj f
    unfold arcLen
    rw [L.rho_circ ax hup hn hArc f', ← hΓ, L.rho_comm ax hup hn hArc A C]
    linear_combination Γ * r + (L.rho ax hup hn K N) * GJ

/-! ### Bolyai §31: the trigonometry of right triangles in S -/

/-- **s is the sine of the angle xyz**: leg : hypotenuse of a right L-triangle with that angle
(Bolyai §25; it does not depend on the triangle, `sinOf_rho`). -/
def SinOf (X Y Z : P) (s : ℝ) : Prop :=
  ∃ A' M' P0' Q0' P1' V1' C' D' Y' Z' : P, G.RightL A' M' P0' Q0' P1' V1' C' D' Y' Z' ∧
    G.CongA X Y Z Y' A' Z' ∧ s * L.arc ax hup hn A' C' = L.arc ax hup hn D' C'

/-- **k is the cosine of the angle xyz**: the sine of its complement xyg, yg ⊥ yz on x's side. -/
def CosOf (X Y Z : P) (k : ℝ) : Prop :=
  ∃ G' : P, G.Per Z Y G' ∧ G' ≠ Y ∧ G.OS Y Z X G' ∧ L.SinOf ax hup hn X Y G' k

include hup hn in
/-- In a triangle abc right at b the sine of the angle at a is ○bc : ○ac (§25, `bolyai_25_circ`). -/
theorem sinOf_rho (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {A B C : P}
    (rB : G.Per A B C) (hAB : A ≠ B) (hCB : C ≠ B) {s : ℝ} (h : L.SinOf ax hup hn C A B s) :
    s * L.rho ax hup hn A C = L.rho ax hup hn B C := by
  obtain ⟨A', M', P0', Q0', P1', V1', C', D', Y', Z', t, ang, e⟩ := h
  have hAC : A ≠ C := fun e => by
    rw [← e] at rB
    exact hAB (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 rB)
  obtain ⟨M1, E, fA⟩ := circ_exists ax hup hn hAC
  obtain ⟨N1, D, fB⟩ := circ_exists ax hup hn (Ne.symm hCB)
  obtain ⟨L1, h0, h1, h2, h3, h4⟩ := L.big_frame4 ax hup hn E C D C A' C' D' C'
  have r := bolyai_25_circ ax hup hn hS hArc L1 rB hAB hCB fA fB t ang h1 h2 h3 h4
  have hA'C' : A' ≠ C' := by
    obtain ⟨-, -, -, -, -, -, -, k1, -, -, -, -, -, -, -, k2, -⟩ := t
    exact fun e => k2 (by rw [← e]; exact k1)
  have p := L.arc_pos ax hup hn hArc hA'C'
  rw [← L.rho_circ ax hup hn hArc fA, ← L.rho_circ ax hup hn hArc fB]
  have q : L.arc ax hup hn D' C' * L.arc ax hup hn E C =
      L.arc ax hup hn D C * L.arc ax hup hn A' C' := by
    rw [L.arc_eq ax hup hn hArc L1 h0 h1, L.arc_eq ax hup hn hArc L1 h0 h2,
      L.arc_eq ax hup hn hArc L1 h0 h3, L.arc_eq ax hup hn hArc L1 h0 h4, div_mul_div_comm,
      div_mul_div_comm, r]
  rw [← e] at q
  exact mul_right_cancel₀ p.ne' (by linear_combination q)

include hup hn in
/-- Every acute angle of a right triangle has a sine (`rightL_of`). -/
theorem sinOf_exists (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn) {A B C : P}
    (rB : G.Per A B C) (hAB : A ≠ B) (hCB : C ≠ B) : ∃ s, L.SinOf ax hup hn C A B s := by
  obtain ⟨A', M', P0', Q0', P1', V1', C', D', Y', Z', t, ang, e1, -⟩ :=
    L.rightL_of ax hup hn hS hArc rB hAB hCB
  have hAC : A ≠ C := fun e => by
    rw [← e] at rB
    exact hAB (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 rB)
  have p : 0 < L.arc ax hup hn A' C' := by rw [e1]; exact L.rho_pos ax hup hn hArc hAC
  exact ⟨L.arc ax hup hn D' C' / L.arc ax hup hn A' C', A', M', P0', Q0', P1', V1', C', D', Y', Z',
    t, ang, div_mul_cancel₀ _ p.ne'⟩

open Classical in
/-- κ depends only on the length of the height. -/
theorem kappa_congr (F : G.Frame) {U V U' V' : P} (e : G.Cong U V U' V') :
    kappa ax F U V = kappa ax F U' V' := by
  have s : ∀ t, summitLen ax F U V t = summitLen ax F U' V' t := fun t => by
    have h : ∀ A D : P, G.Cong A D U V ↔ G.Cong A D U' V' := fun A D =>
      ⟨fun k => cong_trans ax.h1 ax.h2 k e, fun k => cong_trans ax.h1 ax.h2 k (cong_symm ax.h1 ax.h2 e)⟩
    have key : ∀ p q : ℝ → Prop, p = q → (if h : ∃ s, p s then Classical.choose h else 0) =
        if h : ∃ s, q s then Classical.choose h else 0 := fun p q e => by subst e; rfl
    exact key _ _ (funext fun s => propext (by simp only [h]))
  unfold kappa
  simp only [s]

include hup hn in
/-- The foot of b on the perpendicular ag to ca, for acb right: it is on the ray ag, and
○ of its distance is κ(cb) · ○ac (§27, `kappa_rho`). -/
theorem compl_foot (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) {A B C G' : P} (pC : G.Per A C B)
    (hAC : A ≠ C) (hBC : B ≠ C) (pG : G.Per C A G') (hG : G' ≠ A) (os : G.OS A C B G') :
    ∃ E, G.Out A E G' ∧ G.Per A E B ∧ B ≠ E ∧
      kappa ax (L.amFrame ax) C B * L.rho ax hup hn A C = L.rho ax hup hn E B := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have c132 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have hBA : B ≠ A := fun e => by
    obtain ⟨_, t, -⟩ := os
    exact t.1 (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  have pB : G.Per B C A := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC
  have a1 : G.Acute C A B := ⟨B, C, A, pB, hBC, hAC, lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hAC) hBA) (per_acute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pB hBC hAC)⟩
  have a2 := acute_compl ax hup hn pG (Ne.symm hAC) hG os a1
  have nB : ¬ G.Col A G' B := fun k => by
    have pN : G.Per C A B := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG) hG k)
    obtain ⟨U, V, W, q, hU, hW, l⟩ := a1
    exact per_not_lta3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn pN q (Ne.symm hAC) hBA hU hW l
  obtain ⟨E, oE, fE⟩ := foot_ray3 ax hup hn nB (acute_swap ax a2 hG hBA)
  have cE := c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oE)
  exact ⟨E, oE, fE A (Or.inr (Or.inl (bt _ _))), fun e => nB (by rw [e]; exact cE),
    L.kappa_rho ax hup hn hS hArc hcb (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG) hG (Ne.symm hAC) pC (os_symm os) cE fE
      (hsb C B)⟩

include hup hn in
/-- In a triangle abc right at c: cos α · ○ab = κ(cb) · ○ac. -/
theorem cosOf_rho (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) {A B C : P} (pC : G.Per A C B)
    (hAC : A ≠ C) (hBC : B ≠ C) {k : ℝ} (h : L.CosOf ax hup hn B A C k) :
    k * L.rho ax hup hn A B = kappa ax (L.amFrame ax) C B * L.rho ax hup hn A C := by
  obtain ⟨G', pG, hG, os, A', M', P0', Q0', P1', V1', C', D', Y', Z', t, ang, e⟩ := h
  obtain ⟨E, oE, pE, hBE, kr⟩ := L.compl_foot ax hup hn hS hArc hcb hsb pC hAC hBC pG hG os
  have hBA : B ≠ A := ang.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY, hZ, -⟩ := id t
  rw [kr]
  exact L.sinOf_rho ax hup hn hS hArc pE (Ne.symm oE.1) hBE ⟨A', M', P0', Q0', P1', V1', C', D', Y',
    Z', t, conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ang (out_refl ax.h3 ax.h4 hBA) oE (out_refl ax.h3 ax.h4 hY)
      (out_refl ax.h3 ax.h4 hZ), e⟩

include hup hn in
/-- Every acute angle of a right triangle has a cosine. -/
theorem cosOf_exists (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) {A B C : P} (pC : G.Per A C B)
    (hAC : A ≠ C) (hBC : B ≠ C) : ∃ k, L.CosOf ax hup hn B A C k := by
  have nB : ¬ G.Col A C B := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC k).elim hAC hBC
  obtain ⟨G', pG, os⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nB
  obtain ⟨_, -, t⟩ := id os
  have hG : G' ≠ A := fun e => t.1 (by
    rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
  obtain ⟨E, oE, pE, hBE, -⟩ := L.compl_foot ax hup hn hS hArc hcb hsb pC hAC hBC pG hG os
  obtain ⟨k, A', M', P0', Q0', P1', V1', C', D', Y', Z', t, ang, e⟩ :=
    L.sinOf_exists ax hup hn hS hArc pE (Ne.symm oE.1) hBE
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY, hZ, -⟩ := id t
  exact ⟨k, G', pG, hG, os, A', M', P0', Q0', P1', V1', C', D', Y', Z', t,
    conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ang (out_refl ax.h3 ax.h4 ang.1) (out_symm oE) (out_refl ax.h3 ax.h4 hY)
      (out_refl ax.h3 ax.h4 hZ), e⟩

include hup hn in
/-- **κ from a half-turn**: for aho right at h, let q and h′ be the images of a and h in o.  Then
hh′ ⊥ ah and hh′ ⊥ h′q, so ○ of the distance d of q from the line ah is κ(ah) · ○hh′ (§27); and
○d : ○aq = ○ho : ○ao (§25 at a).  Hence κ(ah) · ○(2ho) · ○ao = ○ho · ○(2ao). -/
theorem kappa_turn (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) {A H O : P} (pH : G.Per A H O)
    (hAH : A ≠ H) (hOH : O ≠ H) :
    kappa ax (L.amFrame ax) A H * L.rho ax hup hn H (psym ax O H) * L.rho ax hup hn A O =
      L.rho ax hup hn H O * L.rho ax hup hn A (psym ax O A) := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have c0 : ∀ X Y : P, G.Col X Y X := fun X Y => Or.inr (Or.inl (bt _ _))
  have c1 : ∀ X Y : P, G.Col X Y Y := fun X Y => Or.inl (bt _ _)
  have c132 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k => col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  have nO : ¬ G.Col A H O := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pH k).elim hAH hOH
  have hAO : A ≠ O := fun e => nO (by rw [← e]; exact c0 _ _)
  have mQ := psym_spec ax O A
  have mH := psym_spec ax O H
  set Q := psym ax O A with hQ
  set H' := psym ax O H with hH'
  have hHH' : H' ≠ H := fun e => hOH (by
    have b := mH.1
    rw [e] at b
    exact (ax.h6 _ _ b).symm)
  have hH'O : H' ≠ O := fun e => hOH (by rw [e] at mH; exact (ax.h3 _ _ _ mH.2).symm)
  have hQO : Q ≠ O := fun e => hAO (by rw [e] at mQ; exact ax.h3 _ _ _ mQ.2)
  have hQA : Q ≠ A := fun e => hAO (by
    have b := mQ.1
    rw [e] at b
    exact ax.h6 _ _ b)
  have eAH : G.Cong A H Q H' := l7_13 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 mQ mH
  -- m beyond h, on q's side of hh′
  obtain ⟨M, mM⟩ := reflect_exists ax.h1 ax.h2 ax.h4 H A
  have hMH : M ≠ H := fun e => hAH (by rw [e] at mM; exact ax.h3 _ _ _ mM.2)
  have cHOH' : G.Col H O H' := Or.inl mH.1
  have cHH'O : G.Col H H' O := c132 cHOH'
  have cAHM : G.Col A H M := Or.inl mM.1
  have pMH : G.Per M H H' := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pH) hOH
    cHOH')) hAH (Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mM.1)))
  have pQ : G.Per H H' Q := by
    have q : G.Per O H' Q := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pH)
      ⟨cong_left_comm ax.h1 ax.h2 mH.2,
        cong_left_comm ax.h1 ax.h2 mQ.2, cong_comm ax.h1 ax.h2 eAH⟩
    exact per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q (Ne.symm hH'O) (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mH.1))
  have nA : ¬ G.Col H H' A := fun k => nO (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hHH') k (c0 _ _) cHH'O)
  have nM : ¬ G.Col H H' M := fun k => nA (c132 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hMH) (c0 _ _)
    (Or.inr (Or.inr mM.1)) (c132 k)))
  have nQ : ¬ G.Col H H' Q := fun k => nA (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hQO
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hHH') k cHH'O (c0 _ _)) (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hHH') k cHH'O (c1 _ _))
    (Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mQ.1)))
  have os : G.OS H H' M Q := ⟨A, ⟨nM, nA, H, c0 _ _, bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mM.1⟩,
    ⟨nQ, nA, O, cHH'O, bet_symm ax.h3 ax.h4 ax.h6 ax.h7 mQ.1⟩⟩
  -- t, the foot of q on the line ah
  have cHMA : G.Col H M A := Or.inr (Or.inr mM.1)
  have nHMQ : ¬ G.Col A H Q := fun k => nO (c132 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hQA) (c0 _ _)
    (c132 (Or.inl mQ.1)) (c132 k)))
  have aO : G.Acute O A H := ⟨O, H, A, per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pH, hOH, hAH, per_acute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pH) hOH hAH⟩
  have oQ : G.Out A Q O := ⟨hQA, Ne.symm hAO, Or.inr mQ.1⟩
  obtain ⟨T, oT, fT⟩ := foot_ray3 ax hup hn nHMQ (acute_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 aO oQ (Ne.symm hAH))
  have cAHT : G.Col A H T := c132 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oT)
  have toAH : ∀ {U : P}, G.Col H M U → G.Col A H U := fun k => col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hMH) cHMA (c0 _ _) k
  have hTQ : Q ≠ T := fun e => nHMQ (by rw [e]; exact cAHT)
  have k1 := L.kappa_rho ax hup hn hS hArc hcb pMH hMH hHH' pQ os
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAH (c1 _ _) cAHM cAHT) (fun U k => fT U (toAH k)) (hsb H' Q)
  have s1 := L.rho_sin ax hup hn hS hArc pH hAH hOH (fT A (c0 _ _)) (Ne.symm oT.1) hTQ
    (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hAO) (Ne.symm hAH)) (out_refl ax.h3 ax.h4 (Ne.symm hAO))
      (out_refl ax.h3 ax.h4 (Ne.symm hAH)) oQ oT)
  rw [kappa_congr ax (L.amFrame ax) (cong_right_comm ax.h1 ax.h2 eAH), k1]
  exact s1

omit ax in
theorem sinh_pos_of_pos {x : ℝ} (h : 0 < x) : 0 < Real.sinh x := by
  have e : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith [h])
  rw [Real.sinh_eq]
  linarith [e]

omit ax in
theorem cosh_mono_pos {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : Real.cosh x ≤ Real.cosh y := by
  have u0 := Real.exp_pos x
  have v0 := Real.exp_pos y
  have u1 : 1 ≤ Real.exp x := by linarith [Real.add_one_le_exp x, h0]
  have uv : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr h
  have e1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have p : 1 ≤ Real.exp x * Real.exp y := by nlinarith [u1, uv]
  have q : 0 ≤ (Real.exp y - Real.exp x) * (Real.exp x * Real.exp y - 1) :=
    mul_nonneg (by linarith [uv]) (by linarith [p])
  have r : (Real.exp y - Real.exp x) * (Real.exp x * Real.exp y - 1) = Real.exp x * Real.exp y *
      ((Real.exp y + Real.exp (-y)) - (Real.exp x + Real.exp (-x))) := by
    linear_combination Real.exp y * e1 - Real.exp x * e2
  rw [r] at q
  have s := nonneg_of_mul_nonneg_right q (mul_pos u0 v0)
  rw [Real.cosh_eq, Real.cosh_eq]
  linarith [s]

include hup hn in
/-- **○ of radius y is a fixed multiple of sinh (y/i)**, with the i of §30 (`bolyai_30`). -/
theorem rho_sinh (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) :
    ∃ i j : ℝ, 0 < i ∧ 0 < j ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      ∀ {K B : P}, K ≠ B →
        L.rho ax hup hn K B = j * Real.sinh ((L.amFrame ax).len ax K B / i) := by
  obtain ⟨i, i0, hX, hr, -⟩ := L.bolyai_30 ax hup hn hS hArc hcb hsb
  have e : ∀ {K B : P}, K ≠ B → L.arcGamma ax hup hn * L.rho ax hup hn K B =
      i * Real.sinh ((L.amFrame ax).len ax K B / i) := fun {K B} h => by
    obtain ⟨N, E, f⟩ := circ_exists ax hup hn h
    have r := hr f
    unfold arcLen at r
    rw [L.rho_circ ax hup hn hArc f, ← Real.exp_neg, ← Real.sinh_eq] at r
    exact r
  have g0 : 0 < L.arcGamma ax hup hn := by
    have h := e L.hAM
    have r := L.rho_pos ax hup hn hArc L.hAM
    have s : 0 < Real.sinh ((L.amFrame ax).len ax L.A L.M / i) :=
      sinh_pos_of_pos (div_pos ((L.amFrame ax).len_pos ax L.hAM) i0)
    have q : 0 < L.arcGamma ax hup hn * L.rho ax hup hn L.A L.M := by rw [h]; exact mul_pos i0 s
    exact (pos_iff_pos_of_mul_pos q).mpr r
  refine ⟨i, i / L.arcGamma ax hup hn, i0, div_pos i0 g0, hX, fun {K B} h => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff g0.ne', ← e h, mul_comm]

include hup hn in
/-- **Bolyai, Appendix §31**, the three equations that solve every right triangle in S ("3
aequationes sufficiunt"), and the one for the two acute angles: with the length i of §30
(X = e^{x/i} in every L-frame), for a triangle abc right at c with α = bac, β = abc,
a = bc/i, b = ac/i, c = ab/i:
- **I.**  1 : sin α = (C − C⁻¹) : (A − A⁻¹), i.e. sin α · sinh c = sinh a (and for β);
- **II.** cos α : sin β = ½(A + A⁻¹), i.e. cos α = cosh a · sin β (and for β, α);
- **III.** ½(C + C⁻¹) = ½(A + A⁻¹) · ½(B + B⁻¹), i.e. cosh c = cosh a · cosh b;
- cot α · cot β = ½(C + C⁻¹), i.e. cos α cos β = cosh c · sin α sin β.
Sine: leg : hypotenuse of right L-triangles (`SinOf`); cosine: the sine of the complement
(`CosOf`).  I is §25 and §30.  By §27 cos α : sin β is κ(a), the ratio of the curve at height a to
its base; the half-turn about the midpoint of a hypotenuse 2c (`kappa_turn`) gives
cosh c = κ(b) · cosh a, so κ(b) : cosh b is one number for all b, and it is 1 since
cosh c ≤ cosh (a + b), b → 0.  Hypotheses: S, arc continuity and §27's two bounds.
Footprint: A1–A8, A11, `Upper3`, `Normal3`. -/
theorem bolyai_31 (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      ∀ {A B C : P}, G.Per A C B → A ≠ C → B ≠ C → ∀ {a b c : ℝ},
        a = (L.amFrame ax).len ax B C / i → b = (L.amFrame ax).len ax A C / i →
        c = (L.amFrame ax).len ax A B / i →
          Real.cosh c = Real.cosh a * Real.cosh b ∧
          (∃ sα cα sβ cβ, L.SinOf ax hup hn B A C sα ∧ L.CosOf ax hup hn B A C cα ∧
            L.SinOf ax hup hn A B C sβ ∧ L.CosOf ax hup hn A B C cβ) ∧
          ∀ {sα cα sβ cβ : ℝ}, L.SinOf ax hup hn B A C sα → L.CosOf ax hup hn B A C cα →
            L.SinOf ax hup hn A B C sβ → L.CosOf ax hup hn A B C cβ →
              (sα * Real.sinh c = Real.sinh a ∧ sβ * Real.sinh c = Real.sinh b) ∧
              (cα = Real.cosh a * sβ ∧ cβ = Real.cosh b * sα) ∧
              cα * cβ = Real.cosh c * (sα * sβ) := by
  obtain ⟨i, j, i0, j0, hX, hρ⟩ := L.rho_sinh ax hup hn hS hArc hcb hsb
  set Fr := L.amFrame ax with hFr
  have lp : ∀ {X Y : P}, X ≠ Y → 0 < Fr.len ax X Y / i := fun h => div_pos (Fr.len_pos ax h) i0
  have sp : ∀ {X Y : P}, X ≠ Y → 0 < Real.sinh (Fr.len ax X Y / i) := fun h =>
    sinh_pos_of_pos (lp h)
  have two : ∀ X Y : P, Fr.len ax Y (psym ax X Y) = 2 * Fr.len ax X Y := fun X Y => by
    have m := psym_spec ax X Y
    have a := Fr.len_add ax m.1
    have b := Fr.len_cong ax m.2
    rw [Fr.len_comm ax Y X] at a b
    linarith [a, b]
  have ne2 : ∀ {X Y : P}, X ≠ Y → Y ≠ psym ax X Y := fun {X Y} h e => h (by
    have b := (psym_spec ax X Y).1
    rw [← e] at b
    exact (ax.h6 _ _ b).symm)
  -- the half-turn: cosh (hypotenuse) = κ(one leg) · cosh (other leg)
  have turn : ∀ {A H O : P}, G.Per A H O → A ≠ H → O ≠ H →
      Real.cosh (Fr.len ax A O / i) = kappa ax Fr A H * Real.cosh (Fr.len ax H O / i) := by
    intro A H O pH hAH hOH
    have hAO : A ≠ O := fun e => by
      rw [← e] at pH
      exact hAH (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pH)
    have k := L.kappa_turn ax hup hn hS hArc hcb hsb pH hAH hOH
    rw [hρ (ne2 hOH), hρ hAO, hρ (Ne.symm hOH), hρ (ne2 (Ne.symm hAO)), two, two, Fr.len_comm ax O H,
      Fr.len_comm ax O A, mul_div_assoc, mul_div_assoc, Real.sinh_two_mul, Real.sinh_two_mul] at k
    have q := mul_pos (mul_pos (mul_pos (mul_pos (two_pos : (0 : ℝ) < 2) j0) j0) (sp (Ne.symm hOH)))
      (sp hAO)
    exact mul_left_cancel₀ q.ne' (by linear_combination -k)
  -- a right triangle with legs ≡ uv and of length i·a
  have legs : ∀ {U V : P} {a : ℝ}, U ≠ V → 0 < a → ∃ X H O : P, G.Per X H O ∧ X ≠ H ∧ O ≠ H ∧
      G.Cong X H U V ∧ Fr.len ax H O / i = a := by
    intro U V a hUV ha
    obtain ⟨H, M, B, -, pB, -, lB⟩ := L.seg_fig ax hup hn Fr (Fr.len_pos ax hUV)
    have hBH : B ≠ H := fun e => by
      rw [e, Fr.len_self ax] at lB
      linarith [lB, Fr.len_pos ax hUV]
    obtain ⟨H1, M1, O1, -, pO, -, lO⟩ := L.seg_fig ax hup hn Fr (mul_pos ha i0)
    have hHO : H1 ≠ O1 := fun e => by
      rw [e, Fr.len_self ax] at lO
      linarith [lO, mul_pos ha i0]
    obtain ⟨Z, nZ⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hBH)
    obtain ⟨W, pW, oW⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ
    obtain ⟨_, -, tW⟩ := id oW
    have hWH : W ≠ H := fun e => tW.1 (by
      rw [e]; exact Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 _ _)))
    obtain ⟨O, oO, eO⟩ := ray_pt ax hWH hHO
    have p : G.Per B H O := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pW) hWH
      (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm oO)))
    refine ⟨B, H, O, p, hBH, oO.1, (Fr.cong_iff_len_eq ax).2 ((Fr.len_comm ax B H).trans lB), ?_⟩
    rw [Fr.len_cong ax eO, lO, mul_div_cancel_right₀ _ i0.ne']
  -- κ = cosh
  have hκ : ∀ {U V : P}, U ≠ V → kappa ax Fr U V = Real.cosh (Fr.len ax U V / i) := by
    intro U V hUV
    set y := Fr.len ax U V / i with hy
    have cy := Real.cosh_pos y
    -- for every a > 0, with k = κ(uv) : cosh y
    have each : ∀ a : ℝ, 0 < a → kappa ax Fr U V * Real.cosh a ≤ Real.cosh (a + y) ∧
        Real.cosh y ≤ kappa ax Fr U V * Real.cosh a := by
      intro a ha
      obtain ⟨X, H, O, p, hXH, hOH, e, l⟩ := legs hUV ha
      have t1 := turn p hXH hOH
      have t2 := turn (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hOH hXH
      have k1 := one_le_kappa ax hup hn Fr hOH (hsb O H)
      have lX : Fr.len ax H X / i = y := by rw [Fr.len_comm ax H X, Fr.len_cong ax e]
      rw [kappa_congr ax Fr e, l] at t1
      rw [lX, Fr.len_comm ax O X] at t2
      have tr := len_tri ax hup hn Fr X H O
      have hXO : X ≠ O := fun e => by
        rw [← e] at p
        exact hXH (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)
      have c1 : Fr.len ax X O / i ≤ a + y := by
        rw [← l, ← lX, Fr.len_comm ax H X, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith [tr]) i0.le
      constructor
      · rw [← t1]
        exact cosh_mono_pos (lp hXO).le c1
      · rw [← t1, t2]
        have q := mul_le_mul_of_nonneg_right k1 cy.le
        rwa [one_mul] at q
    have ev : ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < a := self_mem_nhdsWithin
    have c1 : Filter.Tendsto (fun a : ℝ => kappa ax Fr U V * Real.cosh a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (kappa ax Fr U V)) := by
      have h : Filter.Tendsto (fun a : ℝ => kappa ax Fr U V * Real.cosh a) (nhds 0)
          (nhds (kappa ax Fr U V * Real.cosh 0)) :=
        (continuous_const.mul Real.continuous_cosh).tendsto 0
      rw [Real.cosh_zero, mul_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    have c2 : Filter.Tendsto (fun a : ℝ => Real.cosh (a + y))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.cosh y)) := by
      have h : Filter.Tendsto (fun a : ℝ => Real.cosh (a + y)) (nhds 0) (nhds (Real.cosh (0 + y))) :=
        (Real.continuous_cosh.comp (continuous_id.add continuous_const)).tendsto 0
      rw [zero_add] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact _root_.le_antisymm (le_of_tendsto_of_tendsto c1 c2 (ev.mono fun a ha => (each a ha).1))
      (ge_of_tendsto c1 (ev.mono fun a ha => (each a ha).2))
  refine ⟨i, i0, hX, fun {A B C} pC hAC hBC {a b c} ha hb hc => ?_⟩
  have pB := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC
  have hAB : A ≠ B := fun e => by
    rw [← e] at pC
    exact hAC (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC)
  have III : Real.cosh c = Real.cosh a * Real.cosh b := by
    have t := turn pC hAC hBC
    rw [hκ hAC, Fr.len_comm ax C B, ← ha, ← hb, ← hc] at t
    rw [t, mul_comm]
  obtain ⟨s1, h1⟩ := L.sinOf_exists ax hup hn hS hArc pC hAC hBC
  obtain ⟨k1, h2⟩ := L.cosOf_exists ax hup hn hS hArc hcb hsb pC hAC hBC
  obtain ⟨s2, h3⟩ := L.sinOf_exists ax hup hn hS hArc pB hBC hAC
  obtain ⟨k2, h4⟩ := L.cosOf_exists ax hup hn hS hArc hcb hsb pB hBC hAC
  refine ⟨III, ⟨s1, k1, s2, k2, h1, h2, h3, h4⟩, fun {sα cα sβ cβ} g1 g2 g3 g4 => ?_⟩
  have r1 := L.sinOf_rho ax hup hn hS hArc pC hAC hBC g1
  have r2 := L.cosOf_rho ax hup hn hS hArc hcb hsb pC hAC hBC g2
  have r3 := L.sinOf_rho ax hup hn hS hArc pB hBC hAC g3
  have r4 := L.cosOf_rho ax hup hn hS hArc hcb hsb pB hBC hAC g4
  rw [hρ hAB, hρ (Ne.symm hBC), Fr.len_comm ax C B, ← ha, ← hc] at r1
  rw [← hFr, hκ (Ne.symm hBC), hρ hAB, hρ hAC, Fr.len_comm ax C B, ← ha, ← hb, ← hc] at r2
  rw [hρ (Ne.symm hAB), hρ (Ne.symm hAC), Fr.len_comm ax B A, Fr.len_comm ax C A, ← hb, ← hc] at r3
  rw [← hFr, hκ (Ne.symm hAC), hρ (Ne.symm hAB), hρ hBC, Fr.len_comm ax B A, Fr.len_comm ax C A, ← ha,
    ← hb, ← hc] at r4
  have sc : 0 < Real.sinh c := by rw [hc]; exact sp hAB
  have I1 : sα * Real.sinh c = Real.sinh a := mul_left_cancel₀ j0.ne' (by linear_combination r1)
  have I2 : sβ * Real.sinh c = Real.sinh b := mul_left_cancel₀ j0.ne' (by linear_combination r3)
  have II1 : cα = Real.cosh a * sβ := mul_right_cancel₀ (mul_pos j0 sc).ne' (by
    linear_combination r2 - (Real.cosh a * j) * I2)
  have II2 : cβ = Real.cosh b * sα := mul_right_cancel₀ (mul_pos j0 sc).ne' (by
    linear_combination r4 - (Real.cosh b * j) * I1)
  exact ⟨⟨I1, I2⟩, ⟨II1, II2⟩, by rw [II1, II2, III]; ring⟩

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
#print axioms chord_point
#print axioms LFrame.F_frame
#print axioms LFrame.F_curve_eq
#print axioms LFrame.lbet_of_lt
#print axioms LFrame.side_or_opp
#print axioms LFrame.before_total
#print axioms LFrame.before_lbet
#print axioms LFrame.lbet_before
#print axioms LFrame.lbet_inner
#print axioms LFrame.lbet_outer
#print axioms LFrame.lbet_three
#print axioms LFrame.lbet_construct
#print axioms LFrame.alen_image
#print axioms LFrame.turn_mid
#print axioms LFrame.translate
#print axioms axial_translation
#print axioms LFrame.axis_rotation
#print axioms LFrame.frame_transport
#print axioms LFrame.alen_transport
#print axioms LFrame.ratio_transport
#print axioms LFrame.alen_chord
#print axioms LFrame.carry_scale
#print axioms LFrame.leg_unique
#print axioms LFrame.leg_carry
#print axioms LFrame.scale_step
#print axioms LFrame.similar_legs
#print axioms LFrame.isIso_psym
#print axioms LFrame.sin_welldef
#print axioms LFrame.bolyai_25_ratio
#print axioms LFrame.circ_rot
#print axioms LFrame.bolyai_25_circ
#print axioms LFrame.bolyai_26
#print axioms LFrame.sacc_summit_cong
#print axioms LFrame.summitLen_spec
#print axioms LFrame.len_tri
#print axioms LFrame.summitLen_add
#print axioms LFrame.pathSum_mono
#print axioms LFrame.circPer_mono
#print axioms LFrame.revol_pair
#print axioms LFrame.circ_revol
#print axioms LFrame.equiPath_eq
#print axioms LFrame.circ_kappa
#print axioms LFrame.bolyai_27
#print axioms LFrame.alen_surj
#print axioms LFrame.arcGamma_spec
#print axioms LFrame.bolyai_25_eq
#print axioms LFrame.half_side_ratio
#print axioms LFrame.poly_half
#print axioms LFrame.poly_ratio
#print axioms LFrame.kappa_ratio
#print axioms LFrame.bolyai_27_sin
#print axioms LFrame.bolyai_28
#print axioms LFrame.bolyai_28_right
#print axioms LFrame.limit_perp3
#print axioms LFrame.fig14
#print axioms LFrame.bolyai_29
#print axioms LFrame.fig_limit
#print axioms LFrame.two_rho
#print axioms LFrame.bolyai_30
#print axioms LFrame.kappa_turn
#print axioms LFrame.bolyai_31

end Tarski
end Bolyai.Absolute
