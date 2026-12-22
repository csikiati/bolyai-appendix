import Bolyai.Construct

/-!
# The three assumptions removed (§24–§35, §43)

From §24 on the theorems were proved under up to three named hypotheses: arc continuity (`ArcCont`:
the halvings of an arc of L become as small as one wants), the summit bound (`SummitBound`, for §27)
and the chord bound (`ChordBound`, for the unit i).  Here they are proved.

* `Fan`, `fan_le`: a chain of equal chords p₀p₁…pₖ, with a line pⱼnⱼ through each point that makes
  angles ≤ R with the chords, is not longer than the piece of the tangent at p₀ that the last line
  cuts off (`base_le`: a segment is not longer than what two lines, at angles ≥ R, cut off).
* `perps_fan`: the perpendiculars at equal steps — `LFrame.summitBound_S`.
* `corr_fan`: the axes of L at equal steps — `LFrame.halving_le`: 2ⁿ chords of the n-th halving are
  at most the tangent; hence `LFrame.arcCont_S` and `LFrame.chordBound_S`.
* `sigma_summit`: in Σ the summit is as long as the base, so `LFrame.summitBound` holds in both.

**The results without assumptions**: names ending in `_S` assume the axioms and S; names ending in
`_abs` (§24, §27, §34) assume the axioms only, whether Σ or S holds.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Chains inscribed in a curve are bounded by a straight tangent -/

/-- A length: additive, equal for congruent segments, positive for proper ones. -/
structure IsLen (T : Tarski P) (d : P → P → ℝ) : Prop where
  add : ∀ {A B C : P}, T.Bet A B C → d A C = d A B + d B C
  cong : ∀ {A B C D : P}, T.Cong A B C D → d A B = d C D
  pos : ∀ {A B : P}, A ≠ B → 0 < d A B
  self : ∀ A : P, d A A = 0

section IsLen

variable (ax : G.Abs) {d : P → P → ℝ} (m : IsLen G d)
include m

theorem IsLen.nonneg (A B : P) : 0 ≤ d A B := by
  by_cases h : A = B
  · rw [h, m.self]
  · exact (m.pos h).le

include ax in
theorem IsLen.comm (A B : P) : d A B = d B A := m.cong (ax.h1 _ _)

theorem IsLen.mono {A B C D : P} (h : G.Le A B C D) : d A B ≤ d C D := by
  obtain ⟨Y, bY, eY⟩ := h
  rw [m.add bY, m.cong eY]
  linarith [m.nonneg Y D]

end IsLen

section Fan

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame)
include ax h9

/-- The side opposite to an angle ≥ R is the longest. -/
theorem obtuse_le {d : P → P → ℝ} (m : IsLen G d) {A B C : P} (n : ¬ G.Col A B C) (h : 1 ≤ ang ax Φ A B C) :
    d A B ≤ d A C := by
  have s := ang_two ax h9 Φ n
  have l2 := lt_of_lta ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (A := C) (B := A) (C := B) (fun k => n (by cp ax k))
    (lta_of_ang ax Φ h9 (fun k => n (by cp ax k)) (fun k => n (by cp ax k)) (by linarith [s, h]))
  exact m.mono l2.1

/-- The angles over the summit are not more than R (Saccheri, Legendre). -/
theorem quad_le_one {A O W B : P} (q : Quad G A O W B) : ang ax Φ O A B ≤ 1 := by
  by_contra hc
  have hA : Φ.A0 ≠ Φ.O := (ncne ax Φ.nE).1.symm
  have hE : Φ.E0 ≠ Φ.O := (ncne ax Φ.nE).2.1.symm
  have n := (quad_summit ax h9 Φ q).1
  have sq : G.Saccheri O W B A := ⟨q.pO, q.pW, q.e, os_symm q.os⟩
  refine sacc_not_obtuse ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 sq ⟨Φ.A0, Φ.O, Φ.E0, Φ.per, hA, hE, ?_⟩
  exact lta_of_ang ax Φ h9 Φ.nE n (by
    have := Φ.ameas_right ax h9
    simp only [ang] at *
    linarith [this, not_le.1 hc])

/-- **Projection on a line does not lengthen** (one side of the line, the first leg not longer). -/
theorem proj_le1 {d : P → P → ℝ} (m : IsLen G d) {f g X Y : P} (pX : G.Per X f g) (pY : G.Per f g Y)
    (os : G.OS f g X Y) (l : G.Le f X g Y) : d f g ≤ d X Y := by
  obtain ⟨Φ⟩ := aframe_exists ax
  obtain ⟨nX, nY⟩ : ¬ G.Col f g X ∧ ¬ G.Col f g Y := by
    obtain ⟨_, t1, t2⟩ := os; exact ⟨t1.1, t2.1⟩
  have hfX := (ncne ax nX).2.1
  have hgY := (ncne ax nY).2.2
  obtain ⟨Z, bZ, eZ⟩ := l
  have hZ : Z ≠ g := fun k => hfX (by rw [k] at eZ; exact ax.h3 _ _ _ eZ)
  have cZ : G.Col g Z Y := Or.inl bZ
  have pZ : G.Per f g Z := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pY) hgY.symm (by cp ax cZ))
  have oZ : G.OS f g X Z := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os (crr ax _ _) (out_symm (obet ax bZ hZ))
  have sq : G.Saccheri f g Z X := ⟨pX, pZ, eZ, os_symm oZ⟩
  have g1 := m.mono (sacc_summit_ge ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 sq)
  by_cases hZY : Z = Y
  · rw [hZY] at g1; exact g1
  have q : Quad G X f g Z := ⟨pX, pZ, eZ, oZ⟩
  obtain ⟨-, nZ, eA⟩ := quad_summit ax h9 Φ q
  have le1 := quad_le_one ax h9 Φ q
  have nZ' : ¬ G.Col Z g X := nZ
  have s := Φ.ameas_supp ax h9 (A := g) (B := Z) (C := X) (D := Y) nZ' bZ (Ne.symm hZY)
  have nT : ¬ G.Col X Z Y := fun k => nZ' (c3 ax hZY (cll ax _ _) (by cp ax cZ) (by cp ax k))
  have g2 := obtuse_le ax h9 Φ m nT (by
    simp only [ang] at *
    linarith [s, eA, le1])
  linarith [g1, g2]

/-- **Projection on a line does not lengthen**: f, g the feet of x, y on one side of fg. -/
theorem proj_le {d : P → P → ℝ} (m : IsLen G d) {f g X Y : P} (pX : G.Per X f g) (pY : G.Per f g Y)
    (os : G.OS f g X Y) : d f g ≤ d X Y := by
  rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 f X g Y with l | l
  · exact proj_le1 ax h9 m pX pY os l
  · rw [m.comm ax f g, m.comm ax X Y]
    exact proj_le1 ax h9 m (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pY) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX)
      (os_swap ax.h3 ax.h4 ax.h6 ax.h7 (os_symm os)) l

/-- The foot of x falls beyond p on the line qp, if the angle xpq is not less than R. -/
theorem foot_beyond {p q X f : P} (n : ¬ G.Col p q X) (h : 1 ≤ ang ax Φ X p q)
    (cf : G.Col p q f) (pf : ∀ U, G.Col p q U → G.Per U f X) : G.Bet f p q := by
  by_cases e : f = p
  · rw [e]; exact betl ax _ _
  by_contra hb
  have hpq := (ncne ax n).1
  have o : G.Out p f q := by
    refine ⟨e, hpq.symm, ?_⟩
    rcases cf with k | k | k
    · exact Or.inr k
    · exact Or.inl (bs ax k)
    · exact absurd k hb
  have nf : ¬ G.Col p f X := fun k => n (c3 ax (Ne.symm e) (cll ax _ _) (by cp ax cf) k)
  have r := right_le ax h9 Φ (pf p (cll ax _ _)) (Ne.symm e) (ncne ax nf).2.2.symm
  have a := ang_out ax Φ (X := X) (Y := p) (Z := q) (X' := X) (Z' := f) (fun k => n (by cp ax k))
    (orefl ax (ncne ax n).2.1.symm) o
  have c1 := ang_comm ax Φ (X := X) (Y := p) (Z := f) (fun k => nf (by cp ax k))
  have q0 := Φ.ameas_pos ax h9 (A := p) (B := X) (C := f) (fun k => nf (by cp ax k))
  simp only [ang] at *
  linarith [r, a, c1, q0, h]

/-- **The key lemma**: if the angles xpq and yqp are not less than R (x, y on one side of pq), then
pq ≤ xy. -/
theorem base_le {d : P → P → ℝ} (m : IsLen G d) {p q X Y : P} (os : G.OS p q X Y) (hp : 1 ≤ ang ax Φ X p q)
    (hq : 1 ≤ ang ax Φ Y q p) : d p q ≤ d X Y := by
  obtain ⟨nX, nY⟩ : ¬ G.Col p q X ∧ ¬ G.Col p q Y := by
    obtain ⟨_, t1, t2⟩ := os; exact ⟨t1.1, t2.1⟩
  have hpq := (ncne ax nX).1
  obtain ⟨f, cf, pf⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nX
  obtain ⟨g, cg, pg⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nY
  have b1 := foot_beyond ax h9 Φ nX hp cf pf
  have b2 := foot_beyond ax h9 Φ (fun k => nY (by cp ax k)) hq (by cp ax cg)
    (fun U k => pg U (by cp ax k))
  have b3 : G.Bet f q g := by
    exact bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 b1 (bs ax b2) hpq
  have l1 := m.add b1
  have l2 := m.add b3
  have n1 := m.nonneg f p
  have n2 := m.nonneg q g
  have p0 := m.pos hpq
  have hfg : f ≠ g := fun k => by
    rw [← k, m.self] at l2; rw [← k] at n2; linarith [l1, l2, n1, n2, p0]
  have o1 := os_sameline ax hpq hfg cf cg os
  have r := proj_le ax h9 m (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pf g cg)) (pg f cf) o1
  linarith [l1, l2, n1, n2, r]

/-- Two points of a line that does not meet uv are on one side of uv. -/
theorem os_of_disjoint {U V A B : P} (dis : ∀ X, G.Col U V X → ¬ G.Col A B X)
    (nA : ¬ G.Col U V A) (nB : ¬ G.Col U V B) : G.OS U V A B := by
  rcases ts_or_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nA nB with ⟨-, -, T, cT, bT⟩ | o
  · exact absurd (by cb ax bT) (dis T cT)
  · exact o

/-- **A fan**: a chain p₀, p₁, … with equal chords, a line pₖnₖ through each of its points, and a
straight line tz through p₀ = c, such that
* the lines pₖnₖ do not meet each other, and pₖ₊₁ is beyond pₖnₖ from c;
* the angles of the chords with the rays pₖnₖ are at most R, the nₖ on one side;
* where tz meets the line pₖnₖ (k ≥ 1), it does so on the other side of pₖ than nₖ. -/
structure Fan (T : Tarski P) (α : P → P → P → ℝ) (p N : ℕ → P) (Z : P) : Prop where
  ne : ∀ k, p k ≠ N k
  dis : ∀ j k, j ≠ k → ∀ X, T.Col (p j) (N j) X → ¬ T.Col (p k) (N k) X
  ts : ∀ k, 0 < k → T.TS (p k) (N k) (p 0) (p (k + 1))
  chord : ∀ k, T.Cong (p k) (p (k + 1)) (p 0) (p 1)
  os : ∀ k, T.OS (p k) (p (k + 1)) (N k) (N (k + 1))
  a1 : ∀ k, α (p (k + 1)) (p k) (N k) ≤ 1
  a2 : ∀ k, α (p k) (p (k + 1)) (N (k + 1)) ≤ 1
  hZ : p 0 ≠ Z
  tan : ∀ k X, 0 < k → T.Col (p 0) Z X → T.Col (p k) (N k) X → T.Bet X (p k) (N k) ∧ X ≠ p k

/-- **A chain in a curve is not longer than the tangent over it.** -/
theorem fan_le {d : P → P → ℝ} (m : IsLen G d) {p N : ℕ → P} {Z : P} (f : Fan G (ang ax Φ) p N Z) :
    ∀ k X, G.Col (p 0) Z X → G.Col (p k) (N k) X → k * d (p 0) (p 1) ≤ d (p 0) X := by
  have nN : ∀ k, ¬ G.Col (p k) (p (k + 1)) (N k) ∧ ¬ G.Col (p k) (p (k + 1)) (N (k + 1)) := fun k => by
    obtain ⟨_, t1, t2⟩ := f.os k; exact ⟨t1.1, t2.1⟩
  -- the supplementary angles
  have sup : ∀ {A B N X : P}, ¬ G.Col B A N → G.Bet X B N → X ≠ B → ang ax Φ A B N ≤ 1 →
      1 ≤ ang ax Φ X B A ∧ ¬ G.Col B A X := by
    intro A B N X n b hX h
    have nX : ¬ G.Col B A X := fun k => n (c3 ax hX.symm (cll ax _ _) (by cp ax k) (by cb ax b))
    have s := Φ.ameas_supp ax h9 (A := X) (B := B) (C := A) (D := N) (fun k => nX (by cp ax k)) b
      (ncne ax n).2.1.symm
    exact ⟨by simp only [ang] at *; linarith [s, h], nX⟩
  intro k
  induction k with
  | zero => intro X _ _; simp only [Nat.cast_zero, zero_mul]; exact m.nonneg _ _
  | succ k ih =>
    intro X cX cN
    obtain ⟨bX, hX⟩ := f.tan (k + 1) X (Nat.succ_pos k) cX cN
    obtain ⟨g2, nX2⟩ := sup (fun h => (nN k).2 (by cp ax h)) bX hX (f.a2 k)
    rcases Nat.eq_zero_or_pos k with k0 | k0
    · subst k0
      have := obtuse_le ax h9 Φ m (A := p 0) (B := p 1) (C := X) (fun h => nX2 (by cp ax h)) (by
        rw [ang_comm ax Φ (fun h => nX2 (by cp ax h))]; exact g2)
      simpa using this
    · -- the line through p k crosses the tangent
      have d := f.dis k (k + 1) (by omega)
      have nP : ¬ G.Col (p k) (N k) (p (k + 1)) := (f.ts k k0).2.1
      have nX : ¬ G.Col (p k) (N k) X := fun h => d X h cN
      have o := os_of_disjoint ax h9 (U := p k) (V := N k) (A := p (k + 1)) (B := X)
        (fun Y h1 h2 => d Y h1 (c3 ax hX.symm (cll ax _ _)
          (by cb ax bX) h2)) nP nX
      obtain ⟨-, -, Y, cY, bY⟩ := l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (f.ts k k0)) o
      have cY' : G.Col (p 0) Z Y := by
        have h0 : p 0 ≠ X := fun e => (f.dis 0 (k + 1) (by omega)) X (by rw [← e]; exact cll ax _ _) cN
        exact c3 ax h0 (c3 ax f.hZ (cll ax _ _) cX (cll ax _ _)) (c3 ax f.hZ (cll ax _ _) cX (crr ax _ _))
          (by cb ax bY)
      have r := ih Y cY' cY
      obtain ⟨bY2, hY⟩ := f.tan k Y k0 cY' cY
      obtain ⟨g1, nY1⟩ := sup (fun h => (nN k).1 (by cp ax h)) bY2 hY (f.a1 k)
      have oo : G.OS (p k) (p (k + 1)) Y X := by
        have t1 : G.TS (p k) (p (k + 1)) (N k) Y := ⟨(nN k).1, fun h => nY1 h, p k, cll ax _ _, bs ax bY2⟩
        have t2 : G.TS (p k) (p (k + 1)) (N (k + 1)) X :=
          ⟨(nN k).2, fun h => nX2 (by cp ax h), p (k + 1), crr ax _ _, bs ax bX⟩
        exact l9_8_1 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t1) (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t2 (os_symm (f.os k))))
      have key := base_le ax h9 Φ m oo g1 g2
      have e1 := m.cong (f.chord k)
      have e2 := m.add bY
      rw [m.add (bs ax bY), m.comm ax X Y, m.comm ax Y (p 0)] at *
      push_cast
      linarith [key, e1, e2, r]

end Fan

/-! ### The fan of the perpendiculars: the summit bound -/

section Perps

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame)
include ax h9

omit h9 in
/-- Two perpendiculars to a line at different points do not meet. -/
theorem perps_disjoint {U V f g p q : P} (cf : G.Col U V f) (cg : G.Col U V g) (hfg : f ≠ g)
    (hp : p ≠ f) (hq : q ≠ g) (pf : ∀ W, G.Col U V W → G.Per W f p)
    (pg : ∀ W, G.Col U V W → G.Per W g q) : ∀ X, G.Col p f X → ¬ G.Col q g X := fun X h1 h2 =>
  hfg (foot_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cf (fun W k => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pf W k)) hp (by cp ax h1)))
    cg (fun W k => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pg W k)) hq (by cp ax h2))))

/-- **The perpendicular to a leg at the summit runs over the summit** (S): in the quadrilateral
o w b a let ax ⊥ ao and let x be on the line wb.  Then x is beyond b from w. -/
theorem tan_above (hS : G.SPar) {A O W B X : P} (q : Quad G A O W B) (hX : X ≠ A)
    (pX : G.Per O A X) (cX : G.Col B W X) : G.Bet X B W ∧ X ≠ B := by
  obtain ⟨Φ⟩ := aframe_exists ax
  have nA := q.nA
  have nB := q.nB
  have hOW := (ncne ax nA).1
  have hOA := (ncne ax nA).2.1
  have hWB := (ncne ax nB).2.2
  have dA := defect_isArea ax h9 Φ hS
  have lt1 : ∀ {A O W B : P}, Quad G A O W B → ang ax Φ O A B < 1 := fun {A O W B} q => by
    have e := quad_defect ax h9 Φ q
    have n := q.nA
    have a1 := dA.pos (fun k => n (by cp ax k) : ¬ G.Col A O W)
    have a2 := mnonneg dA A W B
    unfold qarea at e
    linarith [e, a1, a2]
  -- the line ax does not meet the base
  have pOW : ∀ U, G.Col A O U → G.Per U O W := fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q.pO hOA.symm (by cp ax k)
  have pAX : ∀ U, G.Col A O U → G.Per U A X := fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX hOA k
  have dis := perps_disjoint ax (U := A) (V := O) (f := O) (g := A) (p := W) (q := X)
    (crr ax _ _) (cll ax _ _) hOA hOW.symm hX pOW pAX
  have hXW : X ≠ W := fun k => dis X (by rw [k]; exact cll ax _ _) (cll ax _ _)
  have osX : G.OS O W A X := os_of_disjoint ax h9 (fun Y h1 h2 => dis Y (by cp ax h1) (by cp ax h2))
    nA (fun k => dis X (by cp ax k) (cll ax _ _))
  have pWX : G.Per O W X := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q.pW) hWB.symm (by cp ax cX))
  -- x is higher than b
  have high : ¬ G.Le W X O A := by
    rintro ⟨Y, bY, eY⟩
    have hY : Y ≠ O := fun k => hXW (by rw [k] at eY; exact (ax.h3 _ _ _ eY).symm)
    have cY : G.Col O Y A := Or.inl bY
    have qY : Quad G Y O W X := ⟨per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q.pO hOA.symm (by cp ax cY), pWX, by cg ax eY,
      os_symm (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm osX) (cll ax _ _) (out_symm (obet ax bY hY)))⟩
    have r := lt1 qY
    have n1 := (quad_summit ax h9 Φ qY).1
    by_cases hYA : Y = A
    · rw [hYA] at r
      have := ang_right ax h9 Φ pX hOA hX
      linarith [this, r]
    · have nT : ¬ G.Col Y A X := fun k => n1 (c3 ax hYA (cll ax _ _) (by cp ax cY) k)
      have t := ang_two ax h9 Φ (A := X) (B := Y) (C := A) (fun k => nT (by cp ax k))
      have pA : G.Per Y A X := pAX Y (by cp ax cY)
      have r1 := ang_right ax h9 Φ pA hYA hX
      have c1 := ang_comm ax Φ (X := X) (Y := A) (Z := Y) (fun k => nT (by cp ax k))
      have s := Φ.ameas_supp ax h9 (A := O) (B := Y) (C := X) (D := A) (fun k => n1 (by exact k)) bY
        (Ne.symm hYA)
      simp only [ang] at *
      linarith [t, r1, c1, s, r]
  have oXB : G.Out W X B := by
    refine ⟨hXW, hWB.symm, ?_⟩
    have o : G.OS O W X B := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm osX) q.os
    rcases cX with k | k | k
    · exact absurd o (l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨fun h => dis X (by cp ax h) (cll ax _ _), nB, W, crr ax _ _, bs ax k⟩)
    · exact Or.inl k
    · exact Or.inr (bs ax k)
  have hXB : X ≠ B := fun k => high (by
    rw [k]; exact ⟨A, betr ax _ _, by have := q.e; cg ax this⟩)
  refine ⟨?_, hXB⟩
  rcases oXB.2.2 with k | k
  · exact absurd (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨X, k, cong_refl ax.h1 ax.h2 _ _⟩ (cong_refl ax.h1 ax.h2 _ _)
      (show G.Cong W B O A by have := q.e; cg ax this)) high
  · exact bs ax k

/-- **The perpendiculars at equal steps make a fan** over the base line uv, for the summits: nₖ the
feet, pₖ the points at the height, z on the perpendicular to the first leg at the summit. -/
theorem perps_fan (hS : G.SPar) {U V : P} {p N : ℕ → P} {Z : P} (cN : ∀ k, G.Col U V (N k))
    (hN : ∀ j k, j ≠ k → N j ≠ N k) (bN : ∀ k, 0 < k → G.Bet (N 0) (N k) (N (k + 1)))
    (pp : ∀ k W, G.Col U V W → G.Per W (N k) (p k))
    (hp : ∀ j k, G.Cong (N j) (p j) (N k) (p k)) (os : ∀ j k, G.OS U V (p j) (p k)) (hUV : U ≠ V)
    (ch : ∀ k, G.Cong (p k) (p (k + 1)) (p 0) (p 1)) (hZ : Z ≠ p 0) (pZ : G.Per (N 0) (p 0) Z) :
    Fan G (ang ax Φ) p N Z := by
  have nP : ∀ k, ¬ G.Col U V (p k) := fun k => by obtain ⟨_, t, -⟩ := os k k; exact t.1
  have ne : ∀ k, p k ≠ N k := fun k e => nP k (by rw [e]; exact cN k)
  have Q : ∀ j k, j ≠ k → Quad G (p j) (N j) (N k) (p k) := fun j k h =>
    ⟨per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pp j _ (cN k)), pp k _ (cN j), hp j k,
      os_sameline ax hUV (hN j k h) (cN j) (cN k) (os j k)⟩
  have dis : ∀ j k, j ≠ k → ∀ X, G.Col (p j) (N j) X → ¬ G.Col (p k) (N k) X := fun j k h =>
    perps_disjoint ax (cN j) (cN k) (hN j k h) (ne j) (ne k) (pp j) (pp k)
  refine ⟨ne, dis, fun k k0 => ?_, ch, fun k => ?_, fun k => ?_, fun k => ?_, hZ.symm, ?_⟩
  · have n0 : ∀ j, j ≠ k → ∀ X, G.Col (p j) (N j) X → ¬ G.Col (p k) (N k) X := fun j h => dis j k h
    have t0 : G.TS (p k) (N k) (N 0) (N (k + 1)) := ⟨n0 0 (by omega) _ (crr ax _ _),
      n0 (k + 1) (by omega) _ (crr ax _ _), N k, crr ax _ _, bN k k0⟩
    have o1 : G.OS (p k) (N k) (N 0) (p 0) := os_of_disjoint ax h9
      (fun X h1 h2 => n0 0 (by omega) X (by cp ax h2) h1) (n0 0 (by omega) _ (crr ax _ _))
      (n0 0 (by omega) _ (cll ax _ _))
    have o2 : G.OS (p k) (N k) (N (k + 1)) (p (k + 1)) := os_of_disjoint ax h9
      (fun X h1 h2 => n0 (k + 1) (by omega) X (by cp ax h2) h1) (n0 (k + 1) (by omega) _ (crr ax _ _))
      (n0 (k + 1) (by omega) _ (cll ax _ _))
    exact l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t0 o1)) o2)) (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (n0 0
      (by omega) _ (cll ax _ _)))
  · have q := Q k (k + 1) (by omega)
    obtain ⟨Y, y1, y2, n⟩ := sacc_cross ax h9 q.pO q.pW q.os
    have n2 := (quad_summit ax h9 Φ q).2.1
    have hY1 : Y ≠ p (k + 1) := fun e => n2 (by rw [e] at y1; cb ax y1)
    have hY2 : Y ≠ p k := fun e => n (by rw [e] at y2; cb ax y2)
    have m1 : ¬ G.Col (p k) (p (k + 1)) (N k) := fun h => n (by cp ax h)
    have a := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 m1) (crr ax _ _) (out_symm (obet ax (bs ax y2) hY1))
    exact os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 a (cll ax _ _) (obet ax y1 hY2)
  · have q := Q k (k + 1) (by omega)
    have n := (quad_summit ax h9 Φ q).1
    rw [ang_comm ax Φ (fun h => n (by cp ax h))]
    exact quad_le_one ax h9 Φ q
  · have q := Q (k + 1) k (by omega)
    have n := (quad_summit ax h9 Φ q).1
    rw [ang_comm ax Φ (fun h => n (by cp ax h))]
    exact quad_le_one ax h9 Φ q
  · intro k X k0 cX cX'
    have h0 : X ≠ p 0 := fun e => dis 0 k (by omega) X (by rw [e]; exact cll ax _ _) cX'
    exact tan_above ax h9 hS (Q 0 k (by omega)) h0
      (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pZ) hZ (by cp ax cX))) cX'

end Perps

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax

/-- The lengths of space are lengths in each of its planes. -/
theorem plane_isLen (F : G.Frame) {P0 Q0 : P} :
    IsLen (G.planeG P0 Q0) (fun X Y => F.len ax X.1 Y.1) :=
  ⟨fun b => F.len_add ax b, fun e => F.len_cong ax e, fun h => F.len_pos ax (fun e => h (Subtype.ext e)),
    fun A => F.len_self ax A.1⟩

/-- With no height there is no summit. -/
theorem summitLen_self (F : G.Frame) (V : P) (t : ℝ) : summitLen ax F V V t = 0 := by
  unfold summitLen
  split
  · rename_i h
    exfalso
    obtain ⟨A, B, C, D, sq, e, -⟩ := Classical.choose_spec h
    have hAD := ax.h3 _ _ _ e
    obtain ⟨_, -, t2⟩ := sq.2.2.2
    exact t2.1 (by rw [← hAD]; exact cll ax _ _)
  · rfl

include hup hn

/-- **The summit bound holds in S**: over a base of length t the summit is at most K t.  The chain of
the summits over n steps t is not longer than the straight perpendicular to the first leg over it. -/
theorem summitBound_S (hS : G.SPar) (F : G.Frame) (U V : P) : SummitBound ax F U V := by
  by_cases hUV : U = V
  · exact ⟨1, 1, one_pos, fun t ht _ => by rw [hUV, summitLen_self]; linarith [ht]⟩
  obtain ⟨P0, Q0, hPQ, hO, hE, hZ0⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn F.O F.E
    (eqZ ax F)
  have nZ0 := eqZ_spec ax F
  have fP : ∀ t, G.Cong (eqFoot ax F t) P0 (eqFoot ax F t) Q0 := fun t =>
    plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (eqFoot_col ax F t) F.hOE hO hE
  have yP : ∀ t, G.Cong (eqPt ax F hUV t) P0 (eqPt ax F hUV t) Q0 := fun t =>
    os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 F.hOE hO hE hZ0 (os_symm (eqPt_spec ax F hUV t).2.2)
  let T := G.planeG P0 Q0
  let o : {X : P // G.Cong X P0 X Q0} := ⟨F.O, hO⟩
  let e : {X : P // G.Cong X P0 X Q0} := ⟨F.E, hE⟩
  let f : ℝ → {X : P // G.Cong X P0 X Q0} := fun t => ⟨eqFoot ax F t, fP t⟩
  let y : ℝ → {X : P // G.Cong X P0 X Q0} := fun t => ⟨eqPt ax F hUV t, yP t⟩
  have nT : ¬ T.Col o e ⟨eqZ ax F, hZ0⟩ := nZ0
  obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ nT
  have sT : T.SPar := plane_S ax hup hn hS hPQ nT
  obtain ⟨Φ⟩ := aframe_exists axT
  have oe : o ≠ e := fun k => F.hOE (congrArg Subtype.val k)
  have cf : ∀ t, T.Col o e (f t) := fun t => eqFoot_col ax F t
  have py : ∀ t W, T.Col o e W → T.Per W (f t) (y t) := fun t W k =>
    per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ((eqPt_spec ax F hUV t).1 W.1 k)
  have cy : ∀ s t, T.Cong (f s) (y s) (f t) (y t) := fun s t =>
    ctr ax (eqPt_spec ax F hUV s).2.1 (cong_symm ax.h1 ax.h2 (eqPt_spec ax F hUV t).2.1)
  have oy : ∀ s t, T.OS o e (y s) (y t) := fun s t =>
    os_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (u := o) (v := e) (x := y s) (y := y t) F.hOE
      (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm (eqPt_spec ax F hUV s).2.2) (eqPt_spec ax F hUV t).2.2)
  have f0 : f 0 = o := Subtype.ext (eqFoot_zero ax F)
  have ny : ∀ t, ¬ T.Col o e (y t) := fun t => by obtain ⟨_, u, -⟩ := oy t t; exact u.1
  have fne : ∀ {s t : ℝ}, 0 ≤ s → s < t → f s ≠ f t := fun h1 h2 k =>
    V_ne ax F h1 h2 (congrArg Subtype.val k)
  -- the perpendicular at the first summit point, and its foot
  have n1 : ¬ T.Col (y 0) o e := fun k => ny 0 (by cp axT k)
  obtain ⟨Z, pZ, oZ⟩ := l10_15 axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 n1
  have nZ : ¬ T.Col (y 0) o Z := by obtain ⟨_, -, u⟩ := oZ; exact u.1
  have hyZ := (ncne axT nZ).2.1
  have hoy := (ncne axT n1).1
  have po : ∀ W, T.Col o e W → T.Per W o (y 0) := by have := py 0; rwa [f0] at this
  have disT : ∀ X, T.Col e o X → ¬ T.Col Z (y 0) X :=
    perps_disjoint axT (U := y 0) (V := o) (f := o) (g := y 0) (crr axT _ _) (cll axT _ _) hoy.symm
      oe.symm hyZ.symm (fun W k => per_col axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 (po e (crr axT _ _))) hoy (by cp axT k))
      (fun W k => per_col axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 pZ hoy.symm k)
  have nZb : ¬ T.Col o e Z := fun k => disT Z (by cp axT k) (cll axT _ _)
  obtain ⟨z, cz, pz⟩ := perp_foot axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 nZb
  have hZz : Z ≠ z := fun k => nZb (by rw [k]; exact cz)
  have hzo : z ≠ o := fun k => by
    rw [k] at pz
    have := per_per_col axT.h1 axT.h2 axT.h3 axT.h5 axT.h6 h9 (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 (pz e (crr axT _ _)))
      (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 (po e (crr axT _ _))) oe
    exact nZ (by cp axT this)
  have disV := perps_disjoint axT cz (cll axT o e) hzo hZz hoy pz po
  have oz : T.OS (y 0) o z Z := os_of_disjoint axT h9
    (fun X h1 h2 => disV X (by cp axT h2) h1) (fun k => disV z (crr axT _ _) k)
    (fun k => disV Z (cll axT _ _) k)
  have oze : T.Out o z e := by
    refine ⟨hzo, oe.symm, ?_⟩
    have os1 : T.OS (y 0) o z e := os_trans axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 oz (os_symm oZ)
    rcases cz with k | k | k
    · exact Or.inr k
    · exact Or.inl (bs axT k)
    · exact absurd os1 (l9_9 axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 ⟨fun h => disV z (crr axT _ _) h, n1, o, crr axT _ _, k⟩)
  -- z is the foot at t0
  set T0 := F.len ax F.O z.1 with hT0
  have ozG : G.Out F.O F.E z.1 := out_symm (out_T.1 oze)
  have bz : G.Bet F.Q F.O z.1 := bs ax (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ozG (bs ax F.bQ))
  have fz : f T0 = z := Subtype.ext (V_ray ax F bz)
  have T00 : 0 < T0 := F.len_pos ax (fun k => hzo (Subtype.ext k.symm))
  set R := F.len ax (y 0).1 Z.1 with hR
  -- n steps of length t ≤ t0 / n
  have steps : ∀ (n : ℕ) (t : ℝ), 0 < n → 0 < t → n * t ≤ T0 → n * summitLen ax F U V t ≤ R := by
    intro n t n0 t0 hnt
    have pos : ∀ k : ℕ, (0:ℝ) ≤ k * t := fun k => by positivity
    have mono : ∀ {j k : ℕ}, j < k → (j:ℝ) * t < k * t := fun {j k} h =>
      mul_lt_mul_of_pos_right (by exact_mod_cast h) t0
    let p : ℕ → {X : P // G.Cong X P0 X Q0} := fun k => y (k * t)
    let N : ℕ → {X : P // G.Cong X P0 X Q0} := fun k => f (k * t)
    have p0 : p 0 = y 0 := by change y _ = y 0; congr 1; simp
    have N0 : N 0 = o := by rw [← f0]; change f _ = f 0; congr 1; simp
    have hN : ∀ j k, j ≠ k → N j ≠ N k := fun j k h => by
      rcases lt_or_gt_of_ne h with u | u
      · exact fne (pos j) (mono u)
      · exact (fne (pos k) (mono u)).symm
    have chord : ∀ k : ℕ, F.len ax (p k).1 (p (k + 1)).1 = summitLen ax F U V t := fun k => by
      have s := eq_sacc ax F hUV (pos (k + 1)) (pos k) (mono (Nat.lt_succ_self k)).ne'
      have e1 := summitLen_spec ax hup hn F s (eqPt_spec ax F hUV _).2.1
      rw [F.len_comm ax (eqFoot ax F _), eqFoot_len ax F (pos k) (mono (Nat.lt_succ_self k)).le] at e1
      change F.len ax (eqPt ax F hUV (k * t)) (eqPt ax F hUV ((k + 1 : ℕ) * t)) = _
      rw [F.len_comm ax, e1]; congr 1; push_cast; ring
    have fan := perps_fan axT h9 Φ sT (p := p) (N := N) (Z := Z) (fun k => cf _) hN
      (fun k _ => V_bet ax F (pos 0) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.zero_le k) t0.le)
        (mono (Nat.lt_succ_self k)).le)
      (fun k => py _) (fun j k => cy _ _) (fun j k => oy _ _) oe
      (fun k => (F.cong_iff_len_eq ax).2 ((chord k).trans (chord 0).symm)) (by rw [p0]; exact hyZ.symm)
      (by rw [p0, N0]; exact pZ)
    -- where the last line meets the tangent
    obtain ⟨X, cX, cXn, lX⟩ : ∃ X, T.Col (p 0) Z X ∧ T.Col (p n) (N n) X ∧
        F.len ax (p 0).1 X.1 ≤ R := by
      rw [p0]
      rcases eq_or_lt_of_le hnt with h | h
      · refine ⟨Z, crr axT _ _, ?_, _root_.le_refl _⟩
        have hN : N n = z := by rw [← fz]; change f _ = f T0; rw [h]
        have := per_per_col axT.h1 axT.h2 axT.h3 axT.h5 axT.h6 h9
          (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 (pz o (cll axT _ _))) (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 (by
            have := py (n * t) o (cll axT _ _)
            change T.Per o (N n) (p n) at this
            rwa [hN] at this)) hzo
        rw [hN]; cp axT this
      · have hz : N n ≠ z := by rw [← fz]; exact fne (pos n) h
        have d0 := fan.dis 0 n (by omega)
        have dz : ∀ X, T.Col Z z X → ¬ T.Col (p n) (N n) X := perps_disjoint axT cz (cf _) hz.symm hZz
          (fan.ne n) pz (py _)
        have bN : T.Bet (N 0) (N n) z := by
          rw [← fz]
          exact V_bet ax F (pos 0) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.zero_le n) t0.le) h.le
        have t1 : T.TS (p n) (N n) (N 0) z := ⟨d0 _ (crr axT _ _), dz _ (crr axT _ _), N n,
          crr axT _ _, bN⟩
        have o1 : T.OS (p n) (N n) (N 0) (p 0) := os_of_disjoint axT h9
          (fun X h1 h2 => d0 X (by cp axT h2) h1) (d0 _ (crr axT _ _)) (d0 _ (cll axT _ _))
        have o2 : T.OS (p n) (N n) z Z := os_of_disjoint axT h9
          (fun X h1 h2 => dz X (by cp axT h2) h1) (dz _ (crr axT _ _)) (dz _ (cll axT _ _))
        obtain ⟨-, -, X, cX, bX⟩ := l9_8_2 axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 (ts_symm axT.h3 axT.h4 axT.h6 axT.h7 (l9_8_2 axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 t1 o1)) o2
        rw [p0] at bX
        have bX' : G.Bet (y 0).1 X.1 Z.1 := bs ax bX
        refine ⟨X, by cb axT bX, cX, ?_⟩
        have a := F.len_add ax bX'
        have b := F.len_nonneg ax X.1 Z.1
        linarith [a, b]
    have r := fan_le axT h9 Φ (plane_isLen ax F) fan n X cX cXn
    rw [chord 0] at r
    linarith [r, lX]
  refine ⟨2 * R / T0, T0, T00, fun t t0 ht => ?_⟩
  have q1 : 1 ≤ T0 / t := by rw [one_le_div t0]; exact ht
  have fl1 := Nat.floor_le (show 0 ≤ T0 / t by positivity)
  have fl2 := Nat.lt_floor_add_one (T0 / t)
  have fl0 : 1 ≤ ⌊T0 / t⌋₊ := Nat.one_le_floor_iff _ |>.2 q1
  have fl0' : (1:ℝ) ≤ ⌊T0 / t⌋₊ := by exact_mod_cast fl0
  rw [le_div_iff₀ t0] at fl1
  rw [div_lt_iff₀ t0] at fl2
  have s := steps _ t fl0 t0 fl1
  have hh : T0 ≤ 2 * (⌊T0 / t⌋₊ * t) := by
    have := mul_le_mul_of_nonneg_right fl0' t0.le
    linarith [fl2, this]
  have sp : 0 ≤ summitLen ax F U V t := (lt_of_lt_of_le t0 (summitLen_ge ax hup hn F hUV t0)).le
  rw [div_mul_eq_mul_div, le_div_iff₀ T00]
  have a1 := mul_le_mul_of_nonneg_left hh sp
  have a2 := mul_le_mul_of_nonneg_right s t0.le
  linarith [a1, a2]

end LFrame

/-! ### The fan of the axes of L: arc continuity and the chord bound -/

section Axes

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame)
include ax h9

/-- **The axes of L at equal steps make a fan** (S), in the plane: the rays pₖnₖ correspond to one
another, the chords are equal, and z is on the tangent at p₀. -/
theorem corr_fan (hS : G.SPar) {p N : ℕ → P} {Z : P} (co : ∀ j k, j ≠ k → G.Corr (p j) (N j) (p k) (N k))
    (ts : ∀ k, 0 < k → G.TS (p k) (N k) (p 0) (p (k + 1)))
    (ch : ∀ k, G.Cong (p k) (p (k + 1)) (p 0) (p 1)) (hZ : Z ≠ p 0) (pZ : G.Per (N 0) (p 0) Z) :
    Fan G (ang ax Φ) p N Z := by
  have os : ∀ j k, j ≠ k → G.OS (p j) (p k) (N j) (N k) := fun j k h =>
    os_symm (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (co k j h.symm).1).2
  have lt1 : ∀ j k, j ≠ k → ang ax Φ (p k) (p j) (N j) < 1 := fun j k h => by
    have s := par_sum_lt ax h9 Φ hS (co j k h).1
    obtain ⟨_, t1, t2⟩ := os j k h
    have e := Φ.ameas_conga ax (fun u => t1.1 (by cp ax u)) (co j k h).2
    simp only [ang] at *
    linarith [s, e]
  have ne : ∀ k, p k ≠ N k := fun k => (co k (k + 1) (by omega)).1.2.1.symm
  refine ⟨ne, fun j k h X h1 h2 => bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (co j k h).1 h1 h2, ts, ch,
    fun k => os k (k + 1) (by omega), fun k => (lt1 k (k + 1) (by omega)).le,
    fun k => (lt1 (k + 1) k (by omega)).le, hZ.symm, ?_⟩
  intro k X k0 cX cX'
  have h0 : (0:ℕ) ≠ k := by omega
  have hX0 : X ≠ p 0 := fun e =>
    bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (co k 0 h0.symm).1 cX' (by rw [e]; exact cll ax _ _)
  have pX : G.Per (N 0) (p 0) X := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pZ) hZ (by cp ax cX))
  have r1 := ang_right ax h9 Φ pX (ne 0).symm hX0
  have nX : ¬ G.Col (p 0) (N 0) X := fun h =>
    bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (co k 0 h0.symm).1 cX' h
  have l := lt1 0 k h0
  obtain ⟨_, t1, t2⟩ := os 0 k h0
  have c1 := ang_comm ax Φ (X := p k) (Y := p 0) (Z := N 0) (fun h => t1.1 (by cp ax h))
  have hXk : X ≠ p k := fun e => by rw [e] at r1; linarith [r1, l, c1]
  have no : ¬ G.Out (p k) X (N k) := fun o => by
    obtain ⟨i, -⟩ := par_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (co 0 k h0).1 o
    have nk : ¬ G.Out (p 0) X (p k) := fun o' =>
      t2.1 (by
        have c1 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
        have c2 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o'
        exact c3 ax hXk (by cp ax c2) (crr ax _ _) (by cp ax c1))
    have m := Φ.ameas_lt ax h9 nX (fun h => t1.1 (by cp ax h)) (lta_of_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 i) nk)
    simp only [ang] at *
    linarith [m, r1, l, c1]
  refine ⟨?_, hXk⟩
  rcases cX' with b | b | b
  · exact absurd ⟨hXk, (ne k).symm, Or.inr b⟩ no
  · exact absurd ⟨hXk, (ne k).symm, Or.inl (bs ax b)⟩ no
  · exact b

end Axes

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **The halvings of an arc are at most the tangent over it**, divided by 2ⁿ (S): if the tangent at a
meets the axis of e at x, then 2ⁿ chords of the n-th halving are not longer than ax. -/
theorem halving_le (hS : G.SPar) (F : G.Frame) {X : P} (cX : G.Col L.E (L.axis ax L.E) X)
    (pX : G.Per L.M L.A X) (n : ℕ) :
    2 ^ n * F.len ax L.A (L.hpt ax hup hn n) ≤ F.len ax L.A X := by
  have gs := fun k => (L.g_L ax hup hn n k).1
  have sp := fun k => L.axis_spec ax (gs k)
  have neg : ∀ j k, j ≠ k → L.g ax hup hn n j ≠ L.g ax hup hn n k := by
    have key : ∀ j k, j < k → L.g ax hup hn n j ≠ L.g ax hup hn n k := fun j k h e => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact (L.grad_mono ax hup hn n j d).2 (by rw [← e]; exact cong_refl ax.h1 ax.h2 _ _)
    intro j k h
    rcases lt_or_gt_of_ne h with u | u
    · exact key j k u
    · exact (key k j u).symm
  have cE := L.corr_of_ne ax L.hE L.hEA
  have spE := L.axis_spec ax L.hE
  have hXp : G.Cong X L.P0 X L.Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cX spE.2.1 L.hE.2 spE.2.2
  have hXA : X ≠ L.A := fun e => par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup L.hPQ L.hA L.hM L.hE.2 cE.1 cX
    (by rw [e]; exact cll ax _ _)
  let T := G.planeG L.P0 L.Q0
  let p : ℕ → {X : P // G.Cong X L.P0 X L.Q0} := fun k => ⟨L.g ax hup hn n k, (gs k).2⟩
  let N : ℕ → {X : P // G.Cong X L.P0 X L.Q0} := fun k => ⟨L.axis ax (L.g ax hup hn n k), (sp k).2.2⟩
  let x : {X : P // G.Cong X L.P0 X L.Q0} := ⟨X, hXp⟩
  have nT : ¬ T.Col (⟨L.A, L.hA⟩ : {X : P // G.Cong X L.P0 X L.Q0}) ⟨L.M, L.hM⟩ ⟨L.E, L.hE.2⟩ := cE.1.1
  obtain ⟨axT, h9⟩ := plane_abs ax hup L.hPQ nT
  have sT : T.SPar := plane_S ax hup hn hS L.hPQ nT
  obtain ⟨Φ⟩ := aframe_exists axT
  have eM : L.axis ax L.A = L.M := by
    rcases (L.axis_spec ax L.A_L).1 with h | h
    · exact h.2
    · exact absurd (crr ax _ _ : G.Col L.A L.M L.M) (fun _ => h.1.1 (cll ax _ _))
  have fan := corr_fan axT h9 Φ sT (p := p) (N := N) (Z := x)
    (fun j k h => by
      have c := L.axis_corr ax hup hn (gs k) (gs j) (neg k j h.symm)
      exact ⟨par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 c.1, (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 c.2⟩)
    (fun k k0 => by
      obtain ⟨-, t1, t2, W, cW, bW⟩ := L.grad_ts ax hup hn n k k0
      exact ⟨t1, t2, ⟨W, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cW (sp k).2.1 (gs k).2 (sp k).2.2⟩, cW, bW⟩)
    (fun k => L.g_step ax hup hn n k) (fun e => hXA (congrArg Subtype.val e))
    (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by change G.Per (L.axis ax L.A) L.A X; rw [eM]; exact pX))
  have hg : L.g ax hup hn n (2 ^ n) = L.E := L.g_unit ax hup hn n
  have r := fan_le axT h9 Φ (plane_isLen ax F) fan (2 ^ n) x (crr axT _ _) (by
    change G.Col (L.g ax hup hn n (2 ^ n)) (L.axis ax (L.g ax hup hn n (2 ^ n))) X
    rw [hg]; exact cX)
  have r' : ((2 ^ n : ℕ) : ℝ) * F.len ax L.A (L.hpt ax hup hn n) ≤ F.len ax L.A X := r
  push_cast at r'
  exact r'

/-- For such an L the halvings become as small as one wants. -/
theorem arcCont_of_tangent (hS : G.SPar) {X : P} (cX : G.Col L.E (L.axis ax L.E) X)
    (pX : G.Per L.M L.A X) : L.ArcCont ax hup hn := by
  intro U V hUV
  have F := L.amFrame ax
  have d0 := F.len_pos ax hUV
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (F.len ax L.A X / F.len ax U V) (by norm_num : (1:ℝ) < 2)
  refine ⟨n, (F.le_iff_len_le ax).2 ?_⟩
  have h := L.halving_le ax hup hn hS F cX pX n
  rw [div_lt_iff₀ d0] at hn'
  exact le_of_mul_le_mul_left (_root_.le_trans h hn'.le) (by positivity)

end LFrame

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- L with a farther point of the axis. -/
theorem far_axis {C : P} (oC : G.Out L.A C L.M) : ∃ L2 : G.LFrame, L2.A = L.A ∧ L2.E = L.E ∧
    G.Bet L2.A C L2.M ∧ C ≠ L2.M ∧ (∀ X, L.Side X → L2.Side X) ∧
    ∀ n k, k ≤ 2 ^ n → L2.g ax hup hn n k = L.g ax hup hn n k := by
  obtain ⟨M2, b, hM2⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 L.A C
  have hMA : M2 ≠ L.A := fun e => oC.1 (by rw [e] at b; exact (ax.h6 _ _ b).symm)
  have o : G.Out L.A L.M M2 := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm oC) ⟨oC.1, hMA, Or.inl b⟩
  have cM : G.Col L.A L.M M2 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
  let L2 : G.LFrame :=
    { A := L.A, M := M2, P0 := L.P0, Q0 := L.Q0, E := L.E, hPQ := L.hPQ, hAM := hMA.symm, hA := L.hA
      hM := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cM L.hAM L.hA L.hM
      hE := ⟨L.hE.1.imp id (fun ⟨N, c⟩ => ⟨N, corr_out ax c o⟩), L.hE.2⟩, hEA := L.hEA }
  have sd : ∀ X, L.Side X → L2.Side X := fun X ⟨h, k⟩ =>
    ⟨⟨h.1.imp id (fun ⟨N, c⟩ => ⟨N, corr_out ax c o⟩), h.2⟩,
      k.imp id (fun k => os_sameline ax L.hAM hMA.symm (cll ax _ _) cM k)⟩
  exact ⟨L2, rfl, rfl, b, hM2, sd, (L.transport ax hup hn L2 id rfl rfl sd (fun _ _ _ _ => Iff.rfl)
    (fun n k => L.g_step ax hup hn n k)).1⟩

/-- **From L to an L-line whose tangent meets the last axis** (S): let c be the foot of e on am.  The
L-line through c has e on the tangent at c. -/
theorem good_shift (hS : G.SPar) : ∃ (L2 : G.LFrame) (C : P) (bC : G.Bet L2.A C L2.M) (hCA : C ≠ L2.A)
    (hCM : C ≠ L2.M), L2.A = L.A ∧ L2.E = L.E ∧ (∀ X, L.Side X → L2.Side X) ∧
    (∀ n k, k ≤ 2 ^ n → L2.g ax hup hn n k = L.g ax hup hn n k) ∧
    G.Col (L2.shift ax hup hn C bC hCA hCM).E
      ((L2.shift ax hup hn C bC hCA hCM).axis ax (L2.shift ax hup hn C bC hCA hCM).E) L2.E ∧
    G.Per L2.M C L2.E := by
  have cE := L.corr_of_ne ax L.hE L.hEA
  obtain ⟨C, oC, pC⟩ := acute_foot3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn (A := L.E) (C := L.A) (E := L.M)
    (fun k => cE.1.1 (by cp ax k)) (corr_acute ax hup hn hS cE)
  obtain ⟨L2, eA, eE, b, hM, sd, gr⟩ := L.far_axis ax hup hn oC
  have hCA : C ≠ L2.A := by rw [eA]; exact oC.1
  refine ⟨L2, C, b, hCA, hM, eA, eE, sd, gr, ?_, ?_⟩
  · have cE2 := L2.corr_of_ne ax L2.hE L2.hEA
    have s := L2.carry_spec ax L2.hE hCA.symm
    let L' := L2.shift ax hup hn C b hCA hM
    have h1 : G.BolyaiPar L'.E (L'.axis ax L'.E) C L2.M := (L'.corr_of_ne ax L'.hE L'.hEA).1
    have h2 := par_tgt3 ax hup L2.hPQ L2.hA L'.hA L2.hM L'.hE.2 h1 b L2.hAM.symm hM.symm
    obtain ⟨S', h3, c3'⟩ := par_line_from ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn cE2.1 (H := L'.E)
      (show G.Col _ _ _ by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 s.1; cp ax this)
    have o := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn h3 h2
    have hS' : S' ≠ L'.E := h3.2.1
    -- e, its axis, the carried point and s' are on one line
    have c4 : G.Col L'.E S' L2.E := c3 ax cE2.1.2.1.symm
      (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 s.1; cp ax this) c3' (cll ax _ _)
    exact c3 ax hS'.symm (cll ax _ _) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o) c4
  · have h : G.Per L2.E C L2.A := by rw [eA, eE]; exact pC
    exact per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h) hCA.symm (by cb ax b)

/-- **Arc continuity holds in S**: the halvings of an arc of L become as small as one wants. -/
theorem arcCont_S (hS : G.SPar) : L.ArcCont ax hup hn := by
  obtain ⟨L2, C, bC, hCA, hCM, eA, -, sd, gr, cE, pE⟩ := L.good_shift ax hup hn hS
  have hc := (L2.shift ax hup hn C bC hCA hCM).arcCont_of_tangent ax hup hn hS cE pE
  intro U V hUV
  obtain ⟨S, sS, eS⟩ := L.side_at ax hup hn (C := U) (D := V)
  have hSA : S ≠ L2.A := fun e => hUV (by
    rw [e, eA] at eS; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eS))
  have s2 := sd S sS
  have ne : C ≠ L2.carry ax C S := (L2.carry_ne ax hup hn bC hCA hCM s2.1 hSA).symm
  obtain ⟨n, hl⟩ := hc _ _ ne
  have tr := (L2.transport ax hup hn (L2.shift ax hup hn C bC hCA hCM) (L2.carry ax C)
    (L2.carry_A ax bC hCA) rfl (fun _ sY => L2.shift_side ax hup hn bC hCA hCM sY)
    (fun _ _ sY sZ => L2.carry_le_iff ax hup hn bC hCA hCM sY sZ)
    (fun n k => (L2.bolyai_23_dyadic ax hup hn bC hCA hCM n k).2.1)).1 n 1 Nat.one_le_two_pow
  have hl' : G.Le C (L2.carry ax C (L2.g ax hup hn n 1)) C (L2.carry ax C S) := by rw [← tr]; exact hl
  have l := (L2.carry_le_iff ax hup hn bC hCA hCM (L2.grad_side ax hup hn n 1) s2).2 hl'
  rw [gr n 1 Nat.one_le_two_pow, eA] at l
  exact ⟨n, le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l (cong_refl ax.h1 ax.h2 _ _) eS⟩

/-- With 2ⁿ chords of the n-th halving at most R, a chord is at most 2R times its arc. -/
theorem chord_le_arc (hc : L.ArcCont ax hup hn) (F : G.Frame) {R : ℝ}
    (h : ∀ n : ℕ, 2 ^ n * F.len ax L.A (L.hpt ax hup hn n) ≤ R) {Y : P} (sY : L.Side Y)
    (hY : G.Le L.A Y L.A L.E) : F.len ax L.A Y ≤ 2 * R * L.alen ax hup hn Y := by
  by_cases hYA : Y = L.A
  · rw [hYA, F.len_self ax, L.alen_A ax hup hn]; simp
  have p := L.alen_pos ax hup hn hc hYA
  have l1 := L.alen_le_one ax hup hn Y
  obtain ⟨n, n1, n2⟩ := exists_nat_pow_near_of_lt_one p l1 (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have e := L.alen_grad ax hup hn (n := n) (k := 1) Nat.one_le_two_pow
  have a := L.chord_le_of_alen ax hup hn hc F sY (L.grad_side ax hup hn n 1) hY
    (by have := (L.grad_le_iff ax hup hn (n := n) (j := 1) (k := 2 ^ n)).2 Nat.one_le_two_pow
        rw [L.g_unit ax hup hn n] at this; exact this)
    (by rw [e, Nat.cast_one, ← one_div_pow]; exact n2)
  have b := h n
  have q : (0:ℝ) < 2 ^ n := by positivity
  have R0 : 0 ≤ R := _root_.le_trans (mul_nonneg q.le (F.len_nonneg ax _ _)) b
  have a' : F.len ax L.A Y ≤ F.len ax L.A (L.hpt ax hup hn n) := a
  rw [pow_succ, one_div_pow] at n1
  have n1' : 1 / 2 ^ n ≤ 2 * L.alen ax hup hn Y := by linarith [n1]
  have c : F.len ax L.A (L.hpt ax hup hn n) ≤ R * (1 / 2 ^ n) := by
    rw [mul_one_div, le_div_iff₀ q]; linarith [b]
  have d := mul_le_mul_of_nonneg_left n1' R0
  linarith [a', c, d]

/-- **The chord bound holds in S**: near 0 the chord of an arc of L is at most K times the arc. -/
theorem chordBound_S (hS : G.SPar) : L.ChordBound ax hup hn := by
  -- an L-line L' with the halvings under a tangent
  obtain ⟨L', X, hb⟩ : ∃ (L' : G.LFrame) (X : P), ∀ n : ℕ,
      2 ^ n * (L.amFrame ax).len ax L'.A (L'.hpt ax hup hn n) ≤ (L.amFrame ax).len ax L'.A X := by
    obtain ⟨L2, C, bC, hCA, hCM, -, -, -, -, cE, pE⟩ := L.good_shift ax hup hn hS
    exact ⟨_, _, (L2.shift ax hup hn C bC hCA hCM).halving_le ax hup hn hS (L.amFrame ax) cE pE⟩
  have hc := L.arcCont_S ax hup hn hS
  have hc' := L'.arcCont_S ax hup hn hS
  -- a common small unit
  obtain ⟨m, hm⟩ := hc L'.A L'.E L'.hEA.symm
  have hs := L.hpt_spec ax hup hn m
  have sH : L.Side (L.hpt ax hup hn m) := L.grad_side ax hup hn m 1
  have hE1 : G.Le L.A (L.hpt ax hup hn m) L.A L.E := by
    have := (L.grad_le_iff ax hup hn (n := m) (j := 1) (k := 2 ^ m)).2 Nat.one_le_two_pow
    rw [L.g_unit ax hup hn m] at this; exact this
  have aH : L.alen ax hup hn (L.hpt ax hup hn m) = 1 / 2 ^ m := by
    have e := L.alen_grad ax hup hn (n := m) (k := 1) Nat.one_le_two_pow
    rw [Nat.cast_one] at e; exact e
  let L0 := L.withUnit (L.hpt ax hup hn m) hs.1 hs.2
  set F := L.amFrame ax
  set R := F.len ax L'.A X
  have R0 : 0 ≤ R := F.len_nonneg ax _ _
  have same : ∀ {Y}, L.Side Y → L.chordAlen ax hup hn L.A Y = L.alen ax hup hn Y := fun sY =>
    (L.alen_chord ax hup hn L (cong_refl ax.h1 ax.h2 _ _) sY).symm
  refine ⟨2 * R * 2 ^ m, 1 / 2 ^ m, by positivity, fun x x0 hx => ?_⟩
  have h2 : (1:ℝ) / 2 ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  obtain ⟨Y, sY, hY, eY⟩ := L.alen_surj ax hup hn hc x0.le (_root_.le_trans hx h2)
  have lY : G.Le L.A Y L.A (L.hpt ax hup hn m) := (F.le_iff_len_le ax).2
    (L.chord_le_of_alen ax hup hn hc F sY sH hY hE1 (by rw [eY, aH]; exact hx))
  have q1 := L'.chordAlen_scale ax hup hn L0 hm (X := L.A) (Y := Y) lY
  have q2 := L.chordAlen_scale ax hup hn L0 hE1 (X := L.A) (Y := Y) lY
  have q3 : L.chordAlen ax hup hn L0.A L0.E = 1 / 2 ^ m := (same sH).trans aH
  rw [same sY, eY, q3] at q2
  obtain ⟨sW, cW⟩ := L'.chordPt_spec ax hup hn L.A Y
  have lW : G.Le L'.A (L'.chordPt ax hup hn L.A Y) L'.A L'.E :=
    le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 lY hm) (cong_symm ax.h1 ax.h2 cW) (cong_refl ax.h1 ax.h2 _ _)
  have b := L'.chord_le_arc ax hup hn hc' F hb sW lW
  rw [F.len_cong ax cW] at b
  have b' : F.len ax L.A Y ≤ 2 * R * L'.chordAlen ax hup hn L.A Y := b
  rw [q1] at b'
  have u1 : L'.chordAlen ax hup hn L0.A L0.E ≤ 1 := L'.alen_le_one ax hup hn _
  have u2 : 0 ≤ L0.chordAlen ax hup hn L.A Y := L0.alen_nonneg ax hup hn _
  have e2 : L0.chordAlen ax hup hn L.A Y = 2 ^ m * x := by
    rw [q2]; field_simp
  rw [e2] at u2 b'
  have w := mul_le_mul_of_nonneg_right u1 u2
  have w' := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 2 * R)
  have s := L.arcChord_spec ax hup hn hc sY hY
  rw [eY] at s
  rw [s]
  linarith [b', w']

end LFrame

/-! ### Σ: the summits are as long as the base -/

section SigmaQuad

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame)
include ax h9

/-- In Σ two parallels make angles of sum 2R with any cutting line. -/
theorem par_sum_eq (hS : ¬ G.SPar) {A B M N : P} (h : G.BolyaiPar B N A M) :
    ang ax Φ B A M + ang ax Φ A B N = 2 := by
  obtain ⟨nN, os⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h
  have nM : ¬ G.Col A B M := by obtain ⟨_, -, t⟩ := os; exact t.1
  rcases sum_le_2R ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h with ⟨X, bX, hX, k⟩ | k
  · have nX : ¬ G.Col A X M := fun k => nM (c3 ax hX.symm (cll ax _ _) (by cb ax bX) k)
    have e := Φ.ameas_conga ax nX k
    have s := Φ.ameas_supp ax h9 (A := B) (B := A) (C := M) (D := X) nM bX hX
    have c := ang_comm ax Φ (X := M) (Y := A) (Z := X) (fun k => nX (by cp ax k))
    simp only [ang] at *
    linarith [e, s, c]
  · exact absurd ⟨A, B, M, N, h, k⟩ hS

/-- **In Σ the summit is as long as the base**: aowb with ao ≡ bw ⊥ ow. -/
theorem sigma_summit (hS : ¬ G.SPar) {A O W B : P} (q : Quad G A O W B) : G.Cong A B O W := by
  obtain ⟨Φ⟩ := aframe_exists ax
  have nA := q.nA
  have nB := q.nB
  have hOW := (ncne ax nA).1
  have hOA := (ncne ax nA).2.1
  have hWB := (ncne ax nB).2.2
  obtain ⟨M0, h0⟩ := bolyai_par_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 (A := O) (M := A) (B := W) (fun k => nA (by cp ax k))
  have s0 := par_sum_eq ax h9 Φ hS h0
  have r1 := ang_right ax h9 Φ q.pO hOA.symm hOW.symm
  have r2 := ang_right ax h9 Φ q.pW hOW hWB.symm
  have c1 := ang_comm ax Φ (X := W) (Y := O) (Z := A) nA
  obtain ⟨nM, oM⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h0
  have k0 : G.CongA O W M0 O W B := (Φ.conga_iff_ameas_eq ax h9 (fun k => nM (by cp ax k))
    (fun k => nB (by cp ax k))).2 (by simp only [ang] at *; linarith [s0, r1, r2, c1])
  have o0 : G.Out W M0 B := conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 k0 (os_swap ax.h3 ax.h4 ax.h6 ax.h7 (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oM q.os))
  have h1 := bolyai_par_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h0 o0
  -- the same parallel, seen from a
  obtain ⟨A', bA, hA'⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 O A
  have hAO' : A' ≠ O := fun e => hOA (by rw [e] at bA; exact ax.h6 _ _ bA)
  have h2 := bolyai_par_fwd ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h1 (E := A) (W := A') ⟨hAO', hOA.symm, Or.inr bA⟩ bA hA'.symm
  have s1 := par_sum_eq ax h9 Φ hS h2
  have s2 := Φ.ameas_supp ax h9 (A := O) (B := A) (C := W) (D := A') (fun k => nA (by cp ax k)) bA hA'.symm
  have c2 := ang_comm ax Φ (X := W) (Y := A) (Z := A') (fun k => h2.1 (by cp ax k))
  have e : ang ax Φ O A W = ang ax Φ A W B := by simp only [ang] at *; linarith [s1, s2, c2]
  have c3' := ang_comm ax Φ (X := A) (Y := W) (Z := B) (fun k => h1.1 (by
    have k' : G.Col W B A := by cp ax k
    exact absurd k' (fun k'' => bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h1 k'' (crr ax _ _))))
  have nAWB : ¬ G.Col W B A := fun k => bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h1 k (crr ax _ _)
  have r := sas ax h9 Φ (X := O) (Y := A) (Z := W) (X' := B) (Y' := W) (Z' := A)
    (fun k => nA (by cp ax k)) nAWB (e.trans c3') (by have := q.e; cg ax this) (ax.h1 _ _)
  cg ax r

end SigmaQuad

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax hup hn

/-- **The summit bound holds in absolute space**, whether Σ or S holds. -/
theorem summitBound (F : G.Frame) (U V : P) : SummitBound ax F U V := by
  by_cases hS : G.SPar
  · exact summitBound_S ax hup hn hS F U V
  refine ⟨1, 1, one_pos, fun t t0 _ => ?_⟩
  by_cases hUV : U = V
  · rw [hUV, summitLen_self]; linarith [t0]
  obtain ⟨P0, Q0, hPQ, hO, hE, hZ0⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn F.O F.E
    (eqZ ax F)
  have fP : ∀ t, G.Cong (eqFoot ax F t) P0 (eqFoot ax F t) Q0 := fun t =>
    plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (eqFoot_col ax F t) F.hOE hO hE
  have yP : ∀ t, G.Cong (eqPt ax F hUV t) P0 (eqPt ax F hUV t) Q0 := fun t =>
    os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 F.hOE hO hE hZ0 (os_symm (eqPt_spec ax F hUV t).2.2)
  obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨F.O, hO⟩ ⟨F.E, hE⟩ ⟨eqZ ax F, hZ0⟩ from eqZ_spec ax F)
  have sq := eq_sacc ax F hUV (_root_.le_refl 0) t0.le t0.ne
  have hf : eqFoot ax F 0 ≠ eqFoot ax F t := V_ne ax F (_root_.le_refl 0) t0
  have q : Quad (G.planeG P0 Q0) ⟨eqPt ax F hUV 0, yP 0⟩ ⟨eqFoot ax F 0, fP 0⟩ ⟨eqFoot ax F t, fP t⟩
      ⟨eqPt ax F hUV t, yP t⟩ :=
    ⟨per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 sq.1, per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 sq.2.1, sq.2.2.1, os_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hf (os_symm sq.2.2.2)⟩
  have e : G.Cong _ _ _ _ := sigma_summit axT h9 (fun h => hS (S_of_plane ax hup hPQ h)) q
  have s := summitLen_spec ax hup hn F sq (eqPt_spec ax F hUV _).2.1
  rw [F.len_cong ax e, eqFoot_len ax F (_root_.le_refl 0) t0.le, sub_zero] at s
  linarith [s]

omit hn in
/-- Absolute space is a Σ or an S (§15). -/
theorem sigma_or_S (L : G.LFrame) : G.SigmaPar ∨ G.SPar := by
  by_cases hS : G.SPar
  · exact Or.inr hS
  left
  have c := L.corr_of_ne ax L.hE L.hEA
  obtain ⟨axT, h9⟩ := plane_abs ax hup L.hPQ
    (show ¬ (G.planeG L.P0 L.Q0).Col ⟨L.A, L.hA⟩ ⟨L.M, L.hM⟩ ⟨L.E, L.hE.2⟩ from c.1.1)
  have h : (G.planeG L.P0 L.Q0).BolyaiPar ⟨L.E, L.hE.2⟩ ⟨_, (L.axis_spec ax L.hE).2.2⟩ ⟨L.A, L.hA⟩
      ⟨L.M, L.hM⟩ := par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 c.1
  rcases sum_le_2R axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 h with ⟨X, bX, hX, k⟩ | k
  · exact ⟨_, _, _, _, c.1, X.1, bX, fun e => hX (Subtype.ext e), (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).1 k⟩
  · exact absurd (S_of_plane ax hup L.hPQ ⟨_, _, _, _, h, k⟩) hS

end LFrame

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- There is an L-line in every plane through a line. -/
theorem lframe_exists {P0 Q0 : P} (hPQ : P0 ≠ Q0) {a n d : {X : P // G.Cong X P0 X Q0}}
    (nd : ¬ (G.planeG P0 Q0).Col a n d) : Nonempty G.LFrame := by
  have nd' : ¬ G.Col a.1 n.1 d.1 := nd
  have hAM := (ncne ax nd').1
  obtain ⟨X, h0, os, ⟨N, c⟩, e⟩ := chord_point ax hup hn a.2 n.2 d.2 nd' hAM
  exact ⟨⟨a.1, n.1, P0, Q0, X, hPQ, hAM, a.2, n.2, ⟨Or.inr ⟨N, c⟩, h0⟩,
    fun k => c.1.1 (by rw [k]; exact cll ax _ _)⟩⟩

/-- **§24, the ratio form, in absolute space.** -/
theorem bolyai_24_ratio_abs {C D : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (bD : G.Bet L.A D L.M) (hDA : D ≠ L.A) (hDM : D ≠ L.M) :
    L.ratio ax hup hn D bD hDM =
      L.ratio ax hup hn C bC hCM ^ ((L.amFrame ax).len ax L.A D / (L.amFrame ax).len ax L.A C) := by
  rcases L.sigma_or_S ax hup with hS | hS
  · have r : ∀ {C : P} (bC : G.Bet L.A C L.M) (_ : C ≠ L.A) (hCM : C ≠ L.M), L.ratio ax hup hn C bC hCM = 1 :=
      fun bC hCA hCM => by
        have h := L.bigX_sigma ax hup hn bC hCA hCM hS
        unfold bigX at h
        rw [one_div, inv_eq_one] at h
        exact h
    rw [r bC hCA hCM, r bD hDA hDM, Real.one_rpow]
  · exact L.bolyai_24_ratio ax hup hn (fun _ _ _ => arcCont_S ax hup hn _ hS) bC hCA hCM bD hDA hDM

/-- **Bolyai, Appendix §24, in absolute space**: Y = X^(y/x). -/
theorem bolyai_24_abs {C D : P} (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (bD : G.Bet L.A D L.M) (hDA : D ≠ L.A) (hDM : D ≠ L.M) :
    L.bigX ax hup hn D bD hDM =
      L.bigX ax hup hn C bC hCM ^ ((L.amFrame ax).len ax L.A D / (L.amFrame ax).len ax L.A C) := by
  rcases L.sigma_or_S ax hup with hS | hS
  · rw [L.bigX_sigma ax hup hn bC hCA hCM hS, L.bigX_sigma ax hup hn bD hDA hDM hS, Real.one_rpow]
  · exact L.bolyai_24 ax hup hn (fun _ _ _ => arcCont_S ax hup hn _ hS) bC hCA hCM bD hDA hDM

/-- **§25 with its figures, in S.** -/
theorem bolyai_25_ratio_S (hS : G.SPar) (L0 : G.LFrame) {P0 Q0 A B C M N Pc : P} (hPQ : P0 ≠ Q0)
    (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0) (hB0 : G.Cong B P0 B Q0) (rB : G.Per A B C)
    (hAB : A ≠ B) (hCB : C ≠ B) (pMB : G.Per M A B) (pMC : G.Per M A C) (hMA : M ≠ A)
    (pB : G.BolyaiPar B N A M) (pCP : G.BolyaiPar C Pc A M) :
    ∃ D E, G.CircFig A M C E ∧ G.CircFig B N C D ∧
      (∃ W P3 Q3 Y Z, G.RightL E W P3 Q3 P0 Q0 C D Y Z ∧ G.CongA Y E Z C A B) ∧
      ∀ {A' M' P0' Q0' P1' V1' C' D' Y' Z' : P}, G.RightL A' M' P0' Q0' P1' V1' C' D' Y' Z' →
        G.CongA C A B Y' A' Z' → G.Le E C L0.A L0.E → G.Le D C L0.A L0.E →
        G.Le A' C' L0.A L0.E → G.Le D' C' L0.A L0.E →
        L0.chordAlen ax hup hn D' C' * L0.chordAlen ax hup hn E C =
          L0.chordAlen ax hup hn D C * L0.chordAlen ax hup hn A' C' :=
  bolyai_25_ratio ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS) L0 hPQ hA0 hM0 hB0 rB hAB hCB
    pMB pMC hMA pB pCP

/-- **§25 for circles, in S.** -/
theorem bolyai_25_circ_S (hS : G.SPar) (L0 : G.LFrame)
    {A B C M1 N1 E D A' M' P0' Q0' P1' V1' C' D' Y' Z' : P} (rB : G.Per A B C) (hAB : A ≠ B)
    (hCB : C ≠ B) (fA : G.CircFig A M1 C E) (fB : G.CircFig B N1 C D)
    (t' : G.RightL A' M' P0' Q0' P1' V1' C' D' Y' Z') (ang : G.CongA C A B Y' A' Z')
    (uE : G.Le E C L0.A L0.E) (uD : G.Le D C L0.A L0.E) (u1' : G.Le A' C' L0.A L0.E)
    (u2' : G.Le D' C' L0.A L0.E) :
    L0.chordAlen ax hup hn D' C' * L0.chordAlen ax hup hn E C =
      L0.chordAlen ax hup hn D C * L0.chordAlen ax hup hn A' C' :=
  bolyai_25_circ ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS) L0 rB hAB hCB fA fB t' ang uE
    uD u1' u2'

/-- **§25 for two right triangles, in S.** -/
theorem bolyai_25_eq_S (hS : G.SPar) (L0 : G.LFrame) {A B C M1 N1 E D A2 B2 C2 M2 N2 E2 D2 : P}
    (rB : G.Per A B C) (hAB : A ≠ B) (hCB : C ≠ B) (fA : G.CircFig A M1 C E)
    (fB : G.CircFig B N1 C D) (rB2 : G.Per A2 B2 C2) (hAB2 : A2 ≠ B2) (hCB2 : C2 ≠ B2)
    (fA2 : G.CircFig A2 M2 C2 E2) (fB2 : G.CircFig B2 N2 C2 D2) (ang : G.CongA C A B C2 A2 B2)
    (uE : G.Le E C L0.A L0.E) (uD : G.Le D C L0.A L0.E) (uE2 : G.Le E2 C2 L0.A L0.E)
    (uD2 : G.Le D2 C2 L0.A L0.E) :
    L0.chordAlen ax hup hn D2 C2 * L0.chordAlen ax hup hn E C =
      L0.chordAlen ax hup hn D C * L0.chordAlen ax hup hn E2 C2 :=
  bolyai_25_eq ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS) L0 rB hAB hCB fA fB rB2 hAB2
    hCB2 fA2 fB2 ang uE uD uE2 uD2

/-- **Bolyai, Appendix §26, in S.** -/
theorem bolyai_26_S (hS : G.SPar) (L0 : G.LFrame) {O A B C E D : P} (oE : G.Out O E A)
    (oD : G.Out O D B) (pE : G.Per O E C) (pD : G.Per O D C) (pR : G.Per E D C) (hCE : C ≠ E)
    (hCD : C ≠ D) (hED : E ≠ D)
    {A₁ M₁ R₁ S₁ U₁ W₁ C₁ D₁ Y₁ Z₁ A₂ M₂ R₂ S₂ U₂ W₂ C₂ D₂ Y₂ Z₂
      A₃ M₃ R₃ S₃ U₃ W₃ C₃ D₃ Y₃ Z₃ : P}
    (t₁ : G.RightL A₁ M₁ R₁ S₁ U₁ W₁ C₁ D₁ Y₁ Z₁) (t₂ : G.RightL A₂ M₂ R₂ S₂ U₂ W₂ C₂ D₂ Y₂ Z₂)
    (t₃ : G.RightL A₃ M₃ R₃ S₃ U₃ W₃ C₃ D₃ Y₃ Z₃) (g₁ : G.CongA C O A Y₁ A₁ Z₁)
    (g₂ : G.CongA C O B Y₂ A₂ Z₂) (g₃ : G.CongA C E D Y₃ A₃ Z₃) (u₁ : G.Le A₁ C₁ L0.A L0.E)
    (v₁ : G.Le D₁ C₁ L0.A L0.E) (u₂ : G.Le A₂ C₂ L0.A L0.E) (v₂ : G.Le D₂ C₂ L0.A L0.E)
    (u₃ : G.Le A₃ C₃ L0.A L0.E) (v₃ : G.Le D₃ C₃ L0.A L0.E) :
    L0.chordAlen ax hup hn D₂ C₂ * L0.chordAlen ax hup hn A₁ C₁ * L0.chordAlen ax hup hn A₃ C₃ =
      L0.chordAlen ax hup hn D₁ C₁ * L0.chordAlen ax hup hn D₃ C₃ *
        L0.chordAlen ax hup hn A₂ C₂ :=
  bolyai_26 ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS) L0 oE oD pE pD pR hCE hCD hED t₁ t₂
    t₃ g₁ g₂ g₃ u₁ v₁ u₂ v₂ u₃ v₃

/-- **Bolyai, Appendix §27, in absolute space.** -/
theorem bolyai_27_abs (F : G.Frame) {A M B1 D1 E : P} (hAM : A ≠ M) (pB1 : G.Per M A B1)
    (hB1 : B1 ≠ A) (pD1 : G.Per A B1 D1) (oD1 : G.OS A B1 M D1) (cE : G.Col A M E)
    (fE : ∀ U, G.Col A M U → G.Per U E D1) :
    equiPath ax F B1 D1 (F.len ax A B1) * circ ax F A B1 =
      ENNReal.ofReal (F.len ax A B1) * circ ax F E D1 :=
  bolyai_27 ax hup hn F hAM pB1 hB1 pD1 oD1 cE fE (summitBound ax hup hn F B1 D1)

/-- **§27 with the sines, in S.** -/
theorem bolyai_27_sin_S (hS : G.SPar) (L0 : G.LFrame) {A M B1 D1 E Eb M' Ed M1 Ead : P}
    (hAM : A ≠ M) (fA : G.CircFig A M B1 Eb) (hB1 : B1 ≠ A) (pD1 : G.Per A B1 D1)
    (oD1 : G.OS A B1 M D1) (cE : G.Col A M E) (fE : ∀ U, G.Col A M U → G.Per U E D1)
    (fD : G.CircFig E M' D1 Ed) (hEM' : E ≠ M') (cM' : G.Col A M M') (fAD : G.CircFig A M1 D1 Ead)
    {Au Mu Ru Su Uu Wu Cu Du Yu Zu Av Mv Rv Sv Uv Wv Cv Dv Yv Zv : P}
    (tu : G.RightL Au Mu Ru Su Uu Wu Cu Du Yu Zu) (tv : G.RightL Av Mv Rv Sv Uv Wv Cv Dv Yv Zv)
    (gu : G.CongA D1 A E Yu Au Zu) (gv : G.CongA A D1 B1 Yv Av Zv) (uEb : G.Le Eb B1 L0.A L0.E)
    (uEd : G.Le Ed D1 L0.A L0.E) (uEad : G.Le Ead D1 L0.A L0.E) (uu1 : G.Le Au Cu L0.A L0.E)
    (uu2 : G.Le Du Cu L0.A L0.E) (uv1 : G.Le Av Cv L0.A L0.E) (uv2 : G.Le Dv Cv L0.A L0.E) :
    equiPath ax (L0.amFrame ax) B1 D1 ((L0.amFrame ax).len ax A B1) *
        ENNReal.ofReal (L0.chordAlen ax hup hn Au Cu * L0.chordAlen ax hup hn Dv Cv) =
      ENNReal.ofReal ((L0.amFrame ax).len ax A B1 *
        (L0.chordAlen ax hup hn Du Cu * L0.chordAlen ax hup hn Av Cv)) :=
  bolyai_27_sin ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS) L0
    (L0.chordBound_S ax hup hn hS) hAM fA hB1 pD1 oD1 cE fE fD hEM' cM' fAD
    (summitBound ax hup hn (L0.amFrame ax) B1 D1) tu tv gu gv uEb uEd uEad uu1 uu2 uv1 uv2

/-- **Bolyai, Appendix §28, in S.** -/
theorem bolyai_28_S (hS : G.SPar) {B C F D M1 E1 : P} (sB : L.Side B) (hBA : B ≠ L.A)
    (uB : G.Le L.A B L.A L.E) (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (cF : G.Col L.A L.M F) (fF : ∀ U, G.Col L.A L.M U → G.Per U F B) (oF : G.Out C F L.A)
    (fD : ∀ U, G.Col B (L.axis ax B) U → G.Per U D C) (oD : G.Out B D (L.axis ax B))
    (fCB : G.CircFig C M1 B E1) (uE1 : G.Le E1 B L.A L.E)
    {Au Mu Ru Su Uu Wu Cu Du Yu Zu Av Mv Rv Sv Uv Wv Cv Dv Yv Zv : P}
    (tu : G.RightL Au Mu Ru Su Uu Wu Cu Du Yu Zu) (tv : G.RightL Av Mv Rv Sv Uv Wv Cv Dv Yv Zv)
    (gu : G.CongA B C L.A Yu Au Zu) (gv : G.CongA C B (L.axis ax B) Yv Av Zv)
    (uu1 : G.Le Au Cu L.A L.E) (uu2 : G.Le Du Cu L.A L.E) (uv1 : G.Le Av Cv L.A L.E)
    (uv2 : G.Le Dv Cv L.A L.E) :
    L.bigX ax hup hn C bC hCM * (L.chordAlen ax hup hn Dv Cv * L.chordAlen ax hup hn Au Cu) =
      L.chordAlen ax hup hn Du Cu * L.chordAlen ax hup hn Av Cv :=
  L.bolyai_28 ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS) sB hBA uB bC hCA hCM cF fF oF fD oD
    fCB uE1 tu tv gu gv uu1 uu2 uv1 uv2

/-- **§28 for the right angle, in S.** -/
theorem bolyai_28_right_S (hS : G.SPar) {B C D : P} (sB : L.Side B) (hBA : B ≠ L.A)
    (uB : G.Le L.A B L.A L.E) (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (fC : ∀ U, G.Col L.A L.M U → G.Per U C B) (fD : ∀ U, G.Col B (L.axis ax B) U → G.Per U D C)
    (oD : G.Out B D (L.axis ax B)) {Av Mv Rv Sv Uv Wv Cv Dv Yv Zv : P}
    (tv : G.RightL Av Mv Rv Sv Uv Wv Cv Dv Yv Zv) (gv : G.CongA C B (L.axis ax B) Yv Av Zv)
    (uv1 : G.Le Av Cv L.A L.E) (uv2 : G.Le Dv Cv L.A L.E) :
    L.bigX ax hup hn C bC hCM * L.chordAlen ax hup hn Dv Cv = L.chordAlen ax hup hn Av Cv :=
  L.bolyai_28_right ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS) sB hBA uB bC hCA hCM fC fD oD
    tv gv uv1 uv2

/-- **§28, the angle of parallelism, in S.** -/
theorem bolyai_28_acute_S (hS : G.SPar) {B C : P} (sB : L.Side B) (hBA : B ≠ L.A)
    (uB : G.Le L.A B L.A L.E) (bC : G.Bet L.A C L.M) (hCA : C ≠ L.A) (hCM : C ≠ L.M)
    (fC : ∀ U, G.Col L.A L.M U → G.Per U C B) {Av Mv Rv Sv Uv Wv Cv Dv Yv Zv : P}
    (tv : G.RightL Av Mv Rv Sv Uv Wv Cv Dv Yv Zv) (gv : G.CongA C B (L.axis ax B) Yv Av Zv)
    (uv1 : G.Le Av Cv L.A L.E) (uv2 : G.Le Dv Cv L.A L.E) :
    L.bigX ax hup hn C bC hCM * L.chordAlen ax hup hn Dv Cv = L.chordAlen ax hup hn Av Cv :=
  L.bolyai_28_acute ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS) sB hBA uB bC hCA hCM fC tv gv
    uv1 uv2

/-- **Bolyai, Appendix §29, in S.** -/
theorem bolyai_29_S (hS : G.SPar) {A M B N V W W₂ C' : P} (pA : G.Per M A B)
    (pBN : G.BolyaiPar B N A M) (iW : G.InAngle W A B N) (cW : G.CongA A B W W B N)
    (bV : G.Bet A B V) (hVB : V ≠ B) (iW₂ : G.InAngle W₂ N B V) (cW₂ : G.CongA N B W₂ W₂ B V)
    (bC' : G.Bet L.A C' L.M) (hC'M : C' ≠ L.M) (eC' : G.Cong L.A C' A B)
    {A₁ M₁ R₁ S₁ U₁ V₁ C₁ D₁ Y₁ Z₁ A₂ M₂ R₂ S₂ U₂ V₂ C₂ D₂ Y₂ Z₂ : P}
    (t₁ : G.RightL A₁ M₁ R₁ S₁ U₁ V₁ C₁ D₁ Y₁ Z₁) (t₂ : G.RightL A₂ M₂ R₂ S₂ U₂ V₂ C₂ D₂ Y₂ Z₂)
    (g₁ : G.CongA A B W Y₁ A₁ Z₁) (g₂ : G.CongA N B W₂ Y₂ A₂ Z₂) (u₁ : G.Le A₁ C₁ L.A L.E)
    (v₁ : G.Le D₁ C₁ L.A L.E) (u₂ : G.Le A₂ C₂ L.A L.E) (v₂ : G.Le D₂ C₂ L.A L.E) :
    L.bigX ax hup hn C' bC' hC'M * (L.chordAlen ax hup hn D₁ C₁ * L.chordAlen ax hup hn A₂ C₂) =
      L.chordAlen ax hup hn A₁ C₁ * L.chordAlen ax hup hn D₂ C₂ :=
  L.bolyai_29 ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS) pA pBN iW cW bV hVB iW₂ cW₂ bC'
    hC'M eC' t₁ t₂ g₁ g₂ u₁ v₁ u₂ v₂

/-- **Bolyai, Appendix §30, in S.** -/
theorem bolyai_30_S (hS : G.SPar) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      (∀ {K N B E : P}, G.CircFig K N B E → L.arcLen ax hup hn E B =
        i * ((Real.exp ((L.amFrame ax).len ax K B / i) -
          (Real.exp ((L.amFrame ax).len ax K B / i))⁻¹) / 2)) ∧
      ∀ {A M C N G' H K E M' : P}, G.ParFig A M C N G' H K → G.CircFig A M' C E →
        L.arcLen ax hup hn E C * L.rho ax hup hn H N = i * L.rho ax hup hn K N :=
  L.bolyai_30 ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS)
    (fun L' => L'.chordBound_S ax hup hn hS) (fun U V => summitBound ax hup hn (L.amFrame ax) U V)

/-- **Bolyai, Appendix §31, in S**: the trigonometry of S. -/
theorem bolyai_31_S (hS : G.SPar) :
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
              cα * cβ = Real.cosh c * (sα * sβ) :=
  L.bolyai_31 ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS)
    (fun L' => L'.chordBound_S ax hup hn hS) (fun U V => summitBound ax hup hn (L.amFrame ax) U V)

/-- **Bolyai, Appendix §34, in absolute space**: dm ∥ an with ruler and compass. -/
theorem bolyai_34_abs {P0 Q0 : P} (hPQ : P0 ≠ Q0) {a n d : {X : P // G.Cong X P0 X Q0}}
    (nd : ¬ (G.planeG P0 Q0).Col a n d) :
    ∃ m, RC (G.planeG P0 Q0) {a, n, d} m ∧ (G.planeG P0 Q0).BolyaiPar d m a n := by
  obtain ⟨L⟩ := lframe_exists ax hup hn hPQ nd
  exact L.bolyai_34 ax hup hn
    (fun hS => ⟨(fun L' => L'.arcCont_S ax hup hn hS), (fun L' => L'.chordBound_S ax hup hn hS), (fun U V => summitBound ax hup hn (L.amFrame ax) U V)⟩)
    hPQ nd

/-- **Bolyai, Appendix §35, in S.** -/
theorem bolyai_35_S (hS : G.SPar) {P0 Q0 : P} (hPQ : P0 ≠ Q0)
    {b n q : {X : P // G.Cong X P0 X Q0}} (nb : ¬ (G.planeG P0 Q0).Col b q n)
    (ac : (G.planeG P0 Q0).Acute n b q) :
    ∃ h o, RC (G.planeG P0 Q0) {b, n, q} h ∧ RC (G.planeG P0 Q0) {b, n, q} o ∧
      (G.planeG P0 Q0).Out b h q ∧ (G.planeG P0 Q0).Per b h o ∧ o ≠ h ∧
      (G.planeG P0 Q0).BolyaiPar h o b n := by
  obtain ⟨L⟩ := lframe_exists ax hup hn hPQ nb
  exact L.bolyai_35 ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS)
    (fun L' => L'.chordBound_S ax hup hn hS) (fun U V => summitBound ax hup hn (L.amFrame ax) U V)
    hPQ nb ac

/-- **Bolyai, Appendix §43, in S**: the area of a triangle. -/
theorem bolyai_43_S (hS : G.SPar) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame),
        (∀ {A B C : {X : P // G.Cong X P0 X Q0}}, ¬ (G.planeG P0 Q0).Col A C B →
          (G.planeG P0 Q0).Per A C B →
          Real.sin (Real.pi / 2 * defect axT Φ A C B) =
            Real.sinh ((L.amFrame ax).len ax B.1 C.1 / i) *
              Real.sinh ((L.amFrame ax).len ax A.1 C.1 / i) /
            (1 + Real.cosh ((L.amFrame ax).len ax B.1 C.1 / i) *
              Real.cosh ((L.amFrame ax).len ax A.1 C.1 / i))) ∧
        (IsArea (G.planeG P0 Q0) (fun A B C => i ^ 2 * (Real.pi / 2 * defect axT Φ A B C)) ∧
          FlatSmall (G.planeG P0 Q0) (fun A B C => i ^ 2 * (Real.pi / 2 * defect axT Φ A B C))
            (fun X Y => (L.amFrame ax).len ax X.1 Y.1)) ∧
        ∀ {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
            {X : P // G.Cong X P0 X Q0} → ℝ}, IsArea (G.planeG P0 Q0) μ →
          FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
          (∀ A B C, ¬ (G.planeG P0 Q0).Col A B C → μ A B C = i ^ 2 * (Real.pi -
            Real.pi / 2 * (Φ.ameas axT B A C + Φ.ameas axT A B C + Φ.ameas axT A C B))) ∧
          ∀ A B C, μ A B C < Real.pi * i ^ 2 :=
  L.bolyai_43 ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS)
    (fun L' => L'.chordBound_S ax hup hn hS) (fun U V => summitBound ax hup hn (L.amFrame ax) U V)

/-- **§43, the circle, in S.** -/
theorem bolyai_43_circle_S (hS : G.SPar) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
        {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
          {X : P // G.Cong X P0 X Q0} → ℝ}, IsArea (G.planeG P0 Q0) μ →
        FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
        (∀ {r : ℝ}, 0 < r → ∀ c : ℝ, DiscArea (G.planeG P0 Q0) (Φ.ameas axT) μ
          (fun X Y => (L.amFrame ax).len ax X.1 Y.1) r c ↔
            c = Real.pi * i ^ 2 * (Real.exp (r / i) - 2 + Real.exp (-(r / i)))) ∧
        ((∀ A B C, μ A B C < Real.pi * i ^ 2) ∧
          ∀ {ε : ℝ}, 0 < ε → ∃ A B C, ¬ (G.planeG P0 Q0).Col A B C ∧
            Real.pi * i ^ 2 - ε < μ A B C) ∧
        (∃ A B C, ¬ (G.planeG P0 Q0).Col A C B ∧ Φ.ameas axT A C B = 1 ∧
          Φ.ameas axT B A C = 1 / 2 ∧ Φ.ameas axT A B C = 1 / 4 ∧ 8 * μ A C B = Real.pi * i ^ 2) ∧
        DiscArea (G.planeG P0 Q0) (Φ.ameas axT) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
          (2 * i * Real.log ((1 + Real.sqrt 5) / 2)) (Real.pi * i ^ 2) :=
  L.bolyai_43_circle ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS)
    (fun L' => L'.chordBound_S ax hup hn hS) (fun U V => summitBound ax hup hn (L.amFrame ax) U V)

/-- **The circle squared with ruler and compass, in S.** -/
theorem bolyai_quadrature_S (hS : G.SPar) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
        {o e : {X : P // G.Cong X P0 X Q0}}, o ≠ e →
        ∃ a b c u v, (RC (G.planeG P0 Q0) {o, e} a ∧ RC (G.planeG P0 Q0) {o, e} b ∧
            RC (G.planeG P0 Q0) {o, e} c ∧ RC (G.planeG P0 Q0) {o, e} u ∧
            RC (G.planeG P0 Q0) {o, e} v) ∧
          (¬ (G.planeG P0 Q0).Col a c b ∧ Φ.ameas axT a c b = 1 ∧ Φ.ameas axT b a c = 1 / 2 ∧
            Φ.ameas axT a b c = 1 / 4) ∧ u ≠ v ∧
          ∀ {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
              {X : P // G.Cong X P0 X Q0} → ℝ}, IsArea (G.planeG P0 Q0) μ →
            FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
            8 * μ a c b = Real.pi * i ^ 2 ∧
            DiscArea (G.planeG P0 Q0) (Φ.ameas axT) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
              ((L.amFrame ax).len ax u.1 v.1) (8 * μ a c b) :=
  L.bolyai_quadrature ax hup hn hS (fun L' => L'.arcCont_S ax hup hn hS)
    (fun L' => L'.chordBound_S ax hup hn hS) (fun U V => summitBound ax hup hn (L.amFrame ax) U V)

end LFrame

end Tarski
end Bolyai.Absolute
