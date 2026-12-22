import Bolyai.Tangent

/-!
# The uniform lines of the plane (§32, V)

"Praeter L, lineas circulares, ac rectae ||las, nullas in plano alias lineas uniformes dari."
Bolyai gives no proof ("facile ostendi possit").

* `Uniform`: a line that can slide along itself;
* `LFrame.bolyai_32_uniform`: in S such a line lies on a circle, on a line at a constant distance
  from a straight line, on a straight line or on an L-line; and each of these is uniform.

The proof:
* `median`, `coord_dist`: the distance of two points by signed coordinates over an axis;
* `Model`: with a = cosh η cosh ξ, b = cosh η sinh ξ, c = sinh η the points are the triples with
  a² − b² − c² = 1, a > 0, and cosh of the distance is aa′ − bb′ − cc′;
* `Slide.four`: of four points in equal steps the outer two and the inner two are joined by
  parallel vectors, so the four lie in one plane;
* `Slide.steps`, `Slide.plane`: so all points in equal steps do; the steps are halved again and
  again, and by continuity the whole line lies in one plane of the three coordinates;
* `uniform_kind`: the plane gives a circle, a line at a constant distance, or L (`model_L`).
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Signed coordinates in the plane -/

section Coords

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
include ax h9 t

omit h9 in
theorem dself (X : P) : d X X = 0 := by
  have := t.add (betl ax X X); linarith

omit h9 in
theorem dcomm (X Y : P) : d X Y = d Y X := t.cong (ax.h1 X Y)

omit h9 in
theorem dnn (X Y : P) : 0 ≤ d X Y := by
  by_cases h : X = Y
  · rw [h, dself ax Φ t]
  · exact (t.pos h).le

/-- **The median**: cosh xy + cosh xy′ = 2 cosh ky cosh xk, for k the midpoint of yy′. -/
theorem median (hS : G.SPar) {X Y Y' K : P} (m : G.Midpoint K Y Y') :
    Real.cosh (d X Y) + Real.cosh (d X Y') = 2 * Real.cosh (d K Y) * Real.cosh (d X K) := by
  have e : d K Y' = d K Y := t.cong (by have := m.2; cg ax this)
  have cm := dcomm ax Φ t
  by_cases hY : Y = K
  · have : Y' = K := by rw [hY] at m; exact (ax.h3 _ _ _ (by have := m.2; cg ax this)).symm
    rw [this, hY, dself ax Φ t, Real.cosh_zero]; ring
  have hY' : Y' ≠ K := fun k => hY (by rw [k] at m; exact ax.h3 _ _ _ m.2)
  by_cases k : G.Col K Y X
  · -- x on the line yy'
    have add := fun {A B C : P} (b : G.Bet A B C) => t.add b
    have key : ∀ {U V : P}, G.Bet U K V → d K V = d K U → G.OnRay K U X →
        Real.cosh (d X U) + Real.cosh (d X V) = 2 * Real.cosh (d K U) * Real.cosh (d X K) := by
      intro U V b eV r
      rcases r with rfl | o
      · rw [eV, dself ax Φ t, Real.cosh_zero]; ring
      have hU : d X U = |d K U - d K X| := by
        rcases o.2.2 with b' | b'
        · have := add b'; rw [abs_of_nonneg (by linarith [dnn ax Φ t X U])]; linarith
        · have := add b'
          rw [abs_of_nonpos (by linarith [dnn ax Φ t U X]), cm X U]; linarith
      have hV : d X V = d K X + d K U := by
        have := add (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm o) b)
        rw [this, eV, cm X K]
      rw [hU, hV, Real.cosh_abs, Real.cosh_sub, Real.cosh_add, cm X K]; ring
    by_cases o : G.OnRay K Y X
    · exact key m.1 e o
    · have o' : G.OnRay K Y' X := by
        by_cases hX : X = K
        · exact Or.inl hX
        · right
          have b : G.Bet Y K X := by
            rcases k with b | b | b
            · exact absurd (Or.inr ⟨hX, hY, Or.inr b⟩) o
            · exact absurd (Or.inr ⟨hX, hY, Or.inl (bs ax b)⟩) o
            · exact bs ax b
          exact out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hX hY' hY (bs ax b) (bs ax m.1)
      have := key (bs ax m.1) e.symm o'
      rw [e] at this
      linarith
  · have k' : ¬ G.Col K Y' X := fun h => k (c3 ax (Ne.symm hY') (cll ax _ _) (by cb ax m.1) h)
    have l1 := law_cos ax h9 Φ t hS k
    have l2 := law_cos ax h9 Φ t hS k'
    have s : ang ax Φ Y K X + ang ax Φ X K Y' = 2 :=
      Φ.ameas_supp ax h9 (A := Y) (B := K) (C := X) (D := Y') k m.1 hY'
    have c := ang_comm ax Φ (X := X) (Y := K) (Z := Y') (fun h => k' (by cp ax h))
    have e2 : Real.cos (Real.pi / 2 * ang ax Φ Y' K X) = -Real.cos (Real.pi / 2 * ang ax Φ Y K X) := by
      rw [show ang ax Φ Y' K X = 2 - ang ax Φ Y K X by linarith,
        show Real.pi / 2 * (2 - ang ax Φ Y K X) = Real.pi - Real.pi / 2 * ang ax Φ Y K X by ring,
        Real.cos_pi_sub]
    rw [cm X Y, cm X Y', l1, l2, e2, e, cm X K]; ring

omit t h9 in
/-- A point of a line through two points of ab is on ab. -/
theorem line_through {A B H K X : P} (hAB : A ≠ B) (cH : G.Col A B H) (cK : G.Col A B K) (hHK : H ≠ K)
    (cX : G.Col H K X) : G.Col A B X :=
  c3 ax hHK (c3 ax hAB cH cK (cll ax _ _)) (c3 ax hAB cH cK (crr ax _ _)) cX

omit ax h9 t in
theorem os_refl_of {A B X Y : P} (os : G.OS A B X Y) : G.OS A B X X := by
  obtain ⟨C, h, -⟩ := os; exact ⟨C, h, h⟩

/-- Signed coordinates of a point x: its foot h on the line ab at the abscissa ξ, and its height η. -/
def HasCoord (T : Tarski P) (d : P → P → ℝ) (A B N X : P) (ξ η : ℝ) : Prop :=
  ∃ H, T.Col A B H ∧ (∀ W, T.Col A B W → T.Per W H X) ∧
    ((0 ≤ ξ ∧ T.OnRay A B H ∧ d A H = ξ) ∨ (ξ < 0 ∧ T.Bet H A B ∧ d A H = -ξ)) ∧
    ((η = 0 ∧ X = H) ∨ (0 < η ∧ T.OS A B N X ∧ d H X = η) ∨ (η < 0 ∧ T.TS A B N X ∧ d H X = -η))

theorem coord_exists {A B N : P} (n : ¬ G.Col A B N) (X : P) : ∃ ξ η, HasCoord G d A B N X ξ η := by
  have hAB := (ncne ax n).1
  obtain ⟨H, cH, p⟩ := foot_ex ax X A B
  obtain ⟨ξ, hξ⟩ : ∃ ξ, (0 ≤ ξ ∧ G.OnRay A B H ∧ d A H = ξ) ∨ (ξ < 0 ∧ G.Bet H A B ∧ d A H = -ξ) := by
    by_cases o : G.OnRay A B H
    · exact ⟨d A H, Or.inl ⟨dnn ax Φ t _ _, o, rfl⟩⟩
    · have hH : H ≠ A := fun e => o (Or.inl e)
      refine ⟨-d A H, Or.inr ⟨by linarith [t.pos hH.symm], ?_, by ring⟩⟩
      rcases cH with b | b | b
      · exact absurd (Or.inr ⟨hH, hAB.symm, Or.inr b⟩) o
      · exact absurd (Or.inr ⟨hH, hAB.symm, Or.inl (bs ax b)⟩) o
      · exact b
  by_cases h : X = H
  · exact ⟨ξ, 0, H, cH, p, hξ, Or.inl ⟨rfl, h⟩⟩
  have nX : ¬ G.Col A B X := fun k => h (by
    obtain ⟨W, cW, hW⟩ : ∃ W, G.Col A B W ∧ W ≠ H := by
      by_cases e : A = H
      · exact ⟨B, crr ax _ _, fun k => hAB (e.trans k.symm)⟩
      · exact ⟨A, cll ax _ _, e⟩
    exact (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p W cW) (c3 ax hAB cW cH k)).resolve_left hW)
  have q := t.pos (Ne.symm h)
  rcases ts_or_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 n nX with s | s
  · exact ⟨ξ, -d H X, H, cH, p, hξ, Or.inr (Or.inr ⟨by linarith, s, by ring⟩)⟩
  · exact ⟨ξ, d H X, H, cH, p, hξ, Or.inr (Or.inl ⟨q, s, rfl⟩)⟩

omit h9 in
/-- Distances on the line are differences of abscissas. -/
theorem coord_line {A B H K : P} {ξ ζ : ℝ}
    (h : (0 ≤ ξ ∧ G.OnRay A B H ∧ d A H = ξ) ∨ (ξ < 0 ∧ G.Bet H A B ∧ d A H = -ξ))
    (k : (0 ≤ ζ ∧ G.OnRay A B K ∧ d A K = ζ) ∨ (ζ < 0 ∧ G.Bet K A B ∧ d A K = -ζ)) (hAB : A ≠ B) :
    Real.cosh (d H K) = Real.cosh (ξ - ζ) := by
  have cm := dcomm ax Φ t
  have ray : ∀ {R H K : P}, G.OnRay A R H → G.OnRay A R K → d H K = |d A K - d A H| := by
    intro R H K oU oV
    rcases oU with k | k
    · rw [k, dself ax Φ t, sub_zero, abs_of_nonneg (dnn ax Φ t _ _)]
    rcases oV with k' | k'
    · rw [k', dself ax Φ t, zero_sub, abs_neg, abs_of_nonneg (dnn ax Φ t _ _), cm]
    rcases (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k (out_symm k')).2.2 with b | b
    · have a := t.add b
      rw [abs_of_nonneg (by linarith [dnn ax Φ t H K])]; linarith
    · have a := t.add b
      rw [cm H K, abs_of_nonpos (by linarith [dnn ax Φ t K H])]; linarith
  have opp : ∀ {H K : P}, G.OnRay A B H → G.Bet K A B → d H K = d A H + d A K := by
    intro H K o b
    rcases o with rfl | o
    · rw [dself ax Φ t, zero_add]
    have := t.add (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm o) (bs ax b))
    rw [this, cm H A]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases k with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · rw [ray h2 k2, Real.cosh_abs, h3, k3, ← Real.cosh_neg]; ring_nf
  · rw [opp h2 k2, h3, k3]; ring_nf
  · rw [cm, opp k2 h2, h3, k3, ← Real.cosh_neg]; ring_nf
  · -- both on the other ray
    have hH : H ≠ A := fun e => by rw [e, dself ax Φ t] at h3; linarith
    have hK : K ≠ A := fun e => by rw [e, dself ax Φ t] at k3; linarith
    have o := out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hH hK hAB.symm h2 k2
    rw [ray (R := K) (Or.inr o) (Or.inr (orefl ax hK)), Real.cosh_abs, h3, k3]; ring_nf

/-- **The distance of two points by their signed coordinates.** -/
theorem coord_dist (hS : G.SPar) {A B N X Y : P} (n : ¬ G.Col A B N) {ξ η ζ θ : ℝ}
    (hX : HasCoord G d A B N X ξ η) (hY : HasCoord G d A B N Y ζ θ) :
    Real.cosh (d X Y) = Real.cosh η * Real.cosh θ * Real.cosh (ξ - ζ) - Real.sinh η * Real.sinh θ := by
  have hAB := (ncne ax n).1
  have cm := dcomm ax Φ t
  -- two points at any distances over their feet, on the same side
  have same : ∀ {X Y H K : P}, G.Col A B H → G.Col A B K → (∀ W, G.Col A B W → G.Per W H X) →
      (∀ W, G.Col A B W → G.Per W K Y) → X ≠ H → Y ≠ K → G.OS A B X Y →
      Real.cosh (d X Y) = Real.cosh (d H X) * Real.cosh (d K Y) * Real.cosh (d H K) -
        Real.sinh (d H X) * Real.sinh (d K Y) := by
    intro X Y H K cH cK p q hX hY os
    by_cases hHK : H = K
    · subst hHK
      obtain ⟨W, cW, hW⟩ : ∃ W, G.Col A B W ∧ W ≠ H := by
        by_cases e : A = H
        · exact ⟨B, crr ax _ _, fun k => hAB (e.trans k.symm)⟩
        · exact ⟨A, cll ax _ _, e⟩
      -- both on one ray from h
      obtain ⟨Y', oY, eY⟩ := LFrame.ray_pt ax hX hY.symm
      have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
      have pY' : G.Per W H Y' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p W cW)) hX (by cp ax cY))
      have e : Y' = Y := perp_unique ax h9 pY' (q W cW) eY
        (os_sameline ax hAB hW cW cH (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl_of os) cH (out_symm oY))) os))
      rw [← e] at *
      rw [dself ax Φ t, Real.cosh_zero, mul_one, ← Real.cosh_sub]
      rcases oY.2.2 with b | b
      · have := t.add b
        rw [cm X Y', show d H X - d H Y' = d Y' X by linarith]
      · have := t.add b
        rw [show d H X - d H Y' = -d X Y' by linarith, Real.cosh_neg]
    · exact (over_line ax h9 Φ t hS hHK hX hY (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p K cK)) (q H cH)
        (os_sameline ax hAB hHK cH cK os)).1
  obtain ⟨H, cH, p, hξ, hη⟩ := hX
  obtain ⟨K, cK, q, hζ, hθ⟩ := hY
  have lHK := coord_line ax Φ t hξ hζ hAB
  -- a foot, seen from a point
  have foot : ∀ {X H K : P}, G.Col A B K → (∀ W, G.Col A B W → G.Per W H X) → G.Col A B H →
      Real.cosh (d X K) = Real.cosh (d H X) * Real.cosh (d H K) := by
    intro X H K cK p cH
    by_cases h1 : K = H
    · rw [h1, dself ax Φ t, Real.cosh_zero, mul_one, cm]
    by_cases h2 : X = H
    · rw [h2, dself ax Φ t, Real.cosh_zero, one_mul]
    · have := t.pyth (A := K) (B := X) (C := H)
        (fun k => h2 ((per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p K cK) k).resolve_left h1)) (p K cK)
      rw [cm X K, this, cm X H, cm K H]
  -- opposite sides, by the median
  have opp : ∀ {X Y H K : P}, G.Col A B H → G.Col A B K → (∀ W, G.Col A B W → G.Per W H X) →
      (∀ W, G.Col A B W → G.Per W K Y) → X ≠ H → Y ≠ K → G.TS A B X Y →
      Real.cosh (d X Y) = Real.cosh (d H X) * Real.cosh (d K Y) * Real.cosh (d H K) +
        Real.sinh (d H X) * Real.sinh (d K Y) := by
    intro X Y H K cH cK p q hX hY ts
    obtain ⟨Y', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 K Y
    have hY' : Y' ≠ K := half_ne ax m hY
    have pY' : ∀ W, G.Col A B W → G.Per W K Y' := fun W cW =>
      per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (q W cW)) hY (by
        have : G.Col Y K Y' := Or.inl m.1
        cp ax this))
    have nY' : ¬ G.Col A B Y' := fun k =>
      ts.2.1 (line_through ax hAB cK k (Ne.symm hY') (by cb ax m.1))
    have ts' : G.TS A B Y Y' := ⟨ts.2.1, nY', K, cK, m.1⟩
    have os : G.OS A B X Y' := ⟨Y, ts, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 ts'⟩
    have a := same cH cK p pY' hX hY' os
    have b := median ax h9 Φ t hS (X := X) m
    have e : d K Y' = d K Y := t.cong (by have := m.2; cg ax this)
    rw [foot cK p cH, a, e] at b
    linarith
  rcases hη with ⟨h0, h1⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [h0, Real.cosh_zero, Real.sinh_zero, h1, cm H Y, foot cH q cK, cm K H, lHK]
    rcases hθ with ⟨k0, k1⟩ | ⟨k0, k1, k2⟩ | ⟨k0, k1, k2⟩
    · rw [k0, k1, dself ax Φ t]; simp
    · rw [k2]; ring
    · rw [k2, Real.cosh_neg]; ring
  · have hXH : X ≠ H := fun e => by rw [← e, dself ax Φ t] at h2; linarith
    rcases hθ with ⟨k0, k1⟩ | ⟨k0, k1, k2⟩ | ⟨k0, k1, k2⟩
    · rw [k0, k1, foot cK p cH, lHK, h2, Real.cosh_zero, Real.sinh_zero]; ring
    · have hYK : Y ≠ K := fun e => by rw [← e, dself ax Φ t] at k2; linarith
      rw [same cH cK p q hXH hYK (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm h1) k1), h2, k2, lHK]
    · have hYK : Y ≠ K := fun e => by rw [← e, dself ax Φ t] at k2; linarith
      rw [opp cH cK p q hXH hYK (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k1 h1), h2, k2, lHK, Real.cosh_neg, Real.sinh_neg]; ring
  · have hXH : X ≠ H := fun e => by rw [← e, dself ax Φ t] at h2; linarith
    rcases hθ with ⟨k0, k1⟩ | ⟨k0, k1, k2⟩ | ⟨k0, k1, k2⟩
    · rw [k0, k1, foot cK p cH, lHK, h2, Real.cosh_zero, Real.sinh_zero, Real.cosh_neg]; ring
    · have hYK : Y ≠ K := fun e => by rw [← e, dself ax Φ t] at k2; linarith
      rw [opp cH cK p q hXH hYK (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h1 k1)), h2, k2, lHK, Real.cosh_neg, Real.sinh_neg]
      ring
    · have hYK : Y ≠ K := fun e => by rw [← e, dself ax Φ t] at k2; linarith
      rw [same cH cK p q hXH hYK ⟨N, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 h1, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 k1⟩, h2, k2, lHK, Real.cosh_neg,
        Real.cosh_neg, Real.sinh_neg, Real.sinh_neg]
      ring

omit h9 in
/-- Every pair of coordinates belongs to a point. -/
theorem coord_surj {A B N : P} (n : ¬ G.Col A B N) (ξ η : ℝ) : ∃ X, HasCoord G d A B N X ξ η := by
  have hAB := (ncne ax n).1
  obtain ⟨H, cH, hξ⟩ : ∃ H, G.Col A B H ∧
      ((0 ≤ ξ ∧ G.OnRay A B H ∧ d A H = ξ) ∨ (ξ < 0 ∧ G.Bet H A B ∧ d A H = -ξ)) := by
    rcases lt_trichotomy ξ 0 with h | h | h
    · obtain ⟨B', b, hB'⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 B A
      obtain ⟨H, o, e⟩ := t.lay hB' (show 0 < -ξ by linarith)
      have b' : G.Bet H A B := bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm o) (bs ax b)
      exact ⟨H, by cb ax b', Or.inr ⟨h, b', e⟩⟩
    · exact ⟨A, cll ax _ _, Or.inl ⟨h.ge, Or.inl rfl, by rw [dself ax Φ t, h]⟩⟩
    · obtain ⟨H, o, e⟩ := t.lay hAB h
      have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
      exact ⟨H, by cp ax this, Or.inl ⟨h.le, Or.inr o, e⟩⟩
  obtain ⟨W, cW, hW⟩ : ∃ W, G.Col A B W ∧ H ≠ W := by
    by_cases h : A = H
    · exact ⟨B, crr ax _ _, fun k => hAB (h.trans k)⟩
    · exact ⟨A, cll ax _ _, Ne.symm h⟩
  have n' : ¬ G.Col H W N := fun k => n (c3 ax hW (c3 ax hAB cH cW (cll ax _ _))
    (c3 ax hAB cH cW (crr ax _ _)) k)
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n'
  have hQ : Q ≠ H := fun e => by
    obtain ⟨_, -, t⟩ := oQ; exact t.1 (by rw [e]; exact cll ax _ _)
  have oQ' : G.OS A B N Q := os_sameline ax hW hAB (c3 ax hAB cH cW (cll ax _ _))
    (c3 ax hAB cH cW (crr ax _ _)) oQ
  have line : ∀ {X : P}, G.Col H Q X → ∀ V, G.Col A B V → G.Per V H X := fun {X} cX =>
    foot_all ax hAB cH cW hW.symm (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ) hQ cX))
  rcases lt_trichotomy η 0 with h | h | h
  · obtain ⟨Q', b, hQ'⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 Q H
    obtain ⟨X, o, e⟩ := t.lay hQ' (show 0 < -η by linarith)
    have b' : G.Bet X H Q := bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm o) (bs ax b)
    have cX : G.Col H Q X := by cb ax b'
    have nQ : ¬ G.Col A B Q := by obtain ⟨_, -, t⟩ := oQ'; exact t.1
    have nX : ¬ G.Col A B X := fun k => nQ (line_through ax hAB cH k o.1.symm (by cb ax b'))
    exact ⟨X, H, cH, line cX, hξ, Or.inr (Or.inr ⟨h, l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨nQ, nX, H, cH, bs ax b'⟩ (os_symm oQ'), e⟩)⟩
  · exact ⟨H, H, cH, fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W H, hξ, Or.inl ⟨h, rfl⟩⟩
  · obtain ⟨X, o, e⟩ := t.lay hQ.symm h
    have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    exact ⟨X, H, cH, line (by cp ax cX), hξ, Or.inr (Or.inl ⟨h, os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ' cH (out_symm o), e⟩)⟩

end Coords

/-! ### Uniform motion in three coordinates -/

section Algebra

open Filter Topology

/-- The product a a′ − b b′ − c c′. -/
def fm (u v : ℝ × ℝ × ℝ) : ℝ := u.1 * v.1 - u.2.1 * v.2.1 - u.2.2 * v.2.2

/-- The ordinary product. -/
def dot (u v : ℝ × ℝ × ℝ) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- The cross product. -/
def crs (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

/-- The determinant. -/
def dt (u v w : ℝ × ℝ × ℝ) : ℝ := dot u (crs v w)

theorem dt_sub (x y z : ℝ × ℝ × ℝ) : dt x (y - x) (z - x) = dt x y z := by
  simp only [dt, dot, crs, Prod.fst_sub, Prod.snd_sub]; ring

theorem perp2 {z d d' z' x y : ℝ × ℝ × ℝ} (h1 : fm d x = 0) (h2 : fm d y = 0) (h3 : fm d' x = 0)
    (h4 : fm d' y = 0) (h : dt z' x y ≠ 0) : dt z d d' = 0 := by
  refine mul_right_cancel₀ h ?_
  have e : dt z d d' * dt z' x y = fm z z' * (fm d x * fm d' y - fm d y * fm d' x) -
      fm z x * (fm d z' * fm d' y - fm d y * fm d' z') +
      fm z y * (fm d z' * fm d' x - fm d x * fm d' z') := by
    simp only [dt, dot, crs, fm]; ring
  rw [e, h1, h2, h3, h4]; ring

theorem cramer (n z d1 d2 d : ℝ × ℝ × ℝ) : dot n d * dt z d1 d2 =
    dot n z * dt d d1 d2 + dot n d1 * dt z d d2 + dot n d2 * dt z d1 d := by
  simp only [dt, dot, crs]; ring

/-- A plane through 0 that holds d₁, d₂ holds all that depends on them. -/
theorem in_plane {n z d1 d2 d : ℝ × ℝ × ℝ} (h1 : dot n d1 = 0) (h2 : dot n d2 = 0) (h : dt z d1 d2 ≠ 0)
    (hd : dt d d1 d2 = 0) : dot n d = 0 := by
  refine mul_right_cancel₀ h ?_
  rw [cramer, h1, h2, hd]; ring

/-- Two planes that hold d₁, d₂ are one. -/
theorem same_plane {n m z d1 d2 d : ℝ × ℝ × ℝ} (hn : n ≠ 0) (h1 : dot n d1 = 0) (h2 : dot n d2 = 0)
    (k1 : dot m d1 = 0) (k2 : dot m d2 = 0) (h : dt z d1 d2 ≠ 0) (hd : dot n d = 0) : dot m d = 0 := by
  refine in_plane k1 k2 h ?_
  have c := cramer n z d1 d2 d
  rw [hd, h1, h2] at c
  have hz : dot n z ≠ 0 := fun hz => hn (by
    have e : ∀ w, dot n w = 0 := fun w => by
      refine mul_right_cancel₀ h ?_
      rw [cramer, hz, h1, h2]; ring
    have a := e (1, 0, 0)
    have b := e (0, 1, 0)
    have c := e (0, 0, 1)
    simp only [dot] at a b c
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith)
  have : dot n z * dt d d1 d2 = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left hz

theorem dt_sq (u v w : ℝ × ℝ × ℝ) : dt u v w ^ 2 =
    fm u u * (fm v v * fm w w - fm v w ^ 2) - fm u v * (fm u v * fm w w - fm v w * fm u w) +
      fm u w * (fm u v * fm v w - fm v v * fm u w) := by
  simp only [dt, dot, crs, fm]; ring

theorem fm_sq (u v : ℝ × ℝ × ℝ) : fm u v ^ 2 - fm u u * fm v v =
    (crs u v).2.1 ^ 2 + (crs u v).2.2 ^ 2 - (crs u v).1 ^ 2 := by
  simp only [crs, fm]; ring

/-- **A line sliding in itself**, in three coordinates. -/
structure Slide (v : ℝ → ℝ × ℝ × ℝ) : Prop where
  one : ∀ t, fm (v t) (v t) = 1
  pos : ∀ t, 0 < (v t).1
  slide : ∀ s t h, fm (v (s + h)) (v (t + h)) = fm (v s) (v t)
  cont : Continuous v
  move : ∃ u, v u ≠ v 0

variable {v : ℝ → ℝ × ℝ × ℝ} (S : Slide v)
include S

omit S in
theorem fm_comm (x y : ℝ × ℝ × ℝ) : fm x y = fm y x := by
  simp only [fm]; ring

/-- The product depends on the difference only. -/
theorem Slide.diff {s t s' t' : ℝ} (h : t - s = t' - s') : fm (v s) (v t) = fm (v s') (v t') := by
  have := S.slide s' t' (s - s')
  rw [show s' + (s - s') = s by ring, show t' + (s - s') = t by linarith] at this
  exact this

/-- … and on its amount only. -/
theorem Slide.diff' {s t s' t' : ℝ} (h : t - s = s' - t') : fm (v s) (v t) = fm (v s') (v t') := by
  rw [fm_comm (v s') (v t')]; exact S.diff h

theorem Slide.dt_ne {p q r p' q' r' : ℝ} (h1 : q - p = q' - p') (h2 : r - q = r' - q')
    (h : dt (v p) (v q) (v r) ≠ 0) : dt (v p') (v q') (v r') ≠ 0 := fun k => h (by
  have a := dt_sq (v p) (v q) (v r)
  have b := dt_sq (v p') (v q') (v r')
  rw [S.one, S.one, S.one, S.diff h1, S.diff h2, S.diff (show r - p = r' - p' by linarith)] at a
  rw [S.one, S.one, S.one, ← a, k] at b
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

omit S in
/-- Equal products give one point. -/
theorem fm_eq {x y : ℝ × ℝ × ℝ} (a : fm x x = 1) (b : fm y y = 1) (h : fm x y = 1) : x = y := by
  simp only [fm] at a b h
  -- (x₂y₁ − y₂x₁)² + (x₃y₁ − y₃x₁)² + (x₂y₃ − x₃y₂)² − … = 0
  have k : (x.1 - y.1) ^ 2 = (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2 := by linear_combination a + b - 2 * h
  have m : (x.1 + y.1) ^ 2 = 4 + (x.2.1 + y.2.1) ^ 2 + (x.2.2 + y.2.2) ^ 2 := by
    linear_combination a + b + 2 * h
  have o : (x.1 - y.1) * (x.1 + y.1) =
      (x.2.1 - y.2.1) * (x.2.1 + y.2.1) + (x.2.2 - y.2.2) * (x.2.2 + y.2.2) := by
    linear_combination a - b
  obtain ⟨p1, h1⟩ : ∃ p1, p1 = x.1 - y.1 := ⟨_, rfl⟩
  obtain ⟨p2, h2⟩ : ∃ p2, p2 = x.2.1 - y.2.1 := ⟨_, rfl⟩
  obtain ⟨p3, h3⟩ : ∃ p3, p3 = x.2.2 - y.2.2 := ⟨_, rfl⟩
  obtain ⟨q1, e1⟩ : ∃ q1, q1 = x.1 + y.1 := ⟨_, rfl⟩
  obtain ⟨q2, e2⟩ : ∃ q2, q2 = x.2.1 + y.2.1 := ⟨_, rfl⟩
  obtain ⟨q3, e3⟩ : ∃ q3, q3 = x.2.2 + y.2.2 := ⟨_, rfl⟩
  rw [← h1, ← h2, ← h3] at k
  rw [← e1, ← e2, ← e3] at m
  rw [← h1, ← h2, ← h3, ← e1, ← e2, ← e3] at o
  have c : 4 * p1 ^ 2 = -(p2 * q3 - p3 * q2) ^ 2 := by
    have : (p1 * q1) ^ 2 = (p2 * q2 + p3 * q3) ^ 2 := by rw [o]
    linear_combination this - p1 ^ 2 * m + (-(q2 ^ 2) - q3 ^ 2) * k
  have z1 : p1 = 0 := by
    have : p1 ^ 2 = 0 := by linarith [sq_nonneg (p2 * q3 - p3 * q2), sq_nonneg p1]
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  rw [z1] at k
  have z2 : p2 = 0 := by
    have : p2 ^ 2 = 0 := by linarith [sq_nonneg p2, sq_nonneg p3]
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have z3 : p3 = 0 := by
    have : p3 ^ 2 = 0 := by linarith [sq_nonneg p2, sq_nonneg p3]
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  ext <;> linarith

theorem Slide.eq_of {s t : ℝ} (h : fm (v s) (v t) = 1) : v s = v t := fm_eq (S.one s) (S.one t) h

/-- **Four points in equal steps, the outer and the inner two, lie in one plane.** -/
theorem Slide.four {h p0 p1 p2 p3 m : ℝ} (hm : p0 + p3 = 2 * m) (hm' : p1 + p2 = 2 * m)
    (hD : dt (v 0) (v h) (v (2 * h)) ≠ 0) (z : ℝ × ℝ × ℝ) : dt z (v p3 - v p0) (v p2 - v p1) = 0 := by
  have D : dt (v (m - h)) (v m) (v (m + h)) ≠ 0 := S.dt_ne (by ring) (by ring) hD
  have lin : ∀ x y w : ℝ × ℝ × ℝ, fm (x - y) w = fm x w - fm y w := fun x y w => by
    simp only [fm, Prod.fst_sub, Prod.snd_sub]; ring
  have lin2 : ∀ x y w : ℝ × ℝ × ℝ, fm x (y + w) = fm x y + fm x w := fun x y w => by
    simp only [fm, Prod.fst_add, Prod.snd_add]; ring
  refine perp2 (z' := v (m + h)) (x := v m) (y := v (m + h) + v (m - h)) ?_ ?_ ?_ ?_ ?_
  · rw [lin, S.diff' (s := p3) (t := m) (s' := p0) (t' := m) (by linarith), sub_self]
  · rw [lin, lin2, lin2, S.diff' (s := p3) (t := m + h) (s' := p0) (t' := m - h) (by linarith),
      S.diff' (s := p3) (t := m - h) (s' := p0) (t' := m + h) (by linarith)]; ring
  · rw [lin, S.diff' (s := p2) (t := m) (s' := p1) (t' := m) (by linarith), sub_self]
  · rw [lin, lin2, lin2, S.diff' (s := p2) (t := m + h) (s' := p1) (t' := m - h) (by linarith),
      S.diff' (s := p2) (t := m - h) (s' := p1) (t' := m + h) (by linarith)]; ring
  · intro k; apply D; rw [← neg_eq_zero, ← k]
    simp only [dt, dot, crs, Prod.fst_add, Prod.snd_add]; ring

/-- The points at equal steps h lie in one plane: the case of a bent line. -/
theorem Slide.steps {h : ℝ} (hD : dt (v 0) (v h) (v (2 * h)) ≠ 0) (j : ℤ) :
    dot (crs (v h - v 0) (v (2 * h) - v 0)) (v (j * h) - v 0) = 0 := by
  set n := crs (v h - v 0) (v (2 * h) - v 0) with hn
  have sub : ∀ x y w : ℝ × ℝ × ℝ, dot n (x - y) = dot n (x - w) - dot n (y - w) := fun x y w => by
    simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring
  have Q : ∀ j : ℤ, dot n (v (j * h) - v 0) = 0 ∧ dot n (v ((j + 1) * h) - v 0) = 0 ∧
      dot n (v ((j + 2) * h) - v 0) = 0 := by
    intro j
    induction j using Int.induction_on with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp [dot]
      · simp only [Int.cast_zero, zero_add, one_mul, hn, dot, crs, Prod.fst_sub, Prod.snd_sub]; ring
      · simp only [Int.cast_zero, zero_add, hn, dot, crs, Prod.fst_sub, Prod.snd_sub]; ring
    | succ j ih =>
      obtain ⟨a, b, c⟩ := ih
      push_cast at a b c ⊢
      have D : dt (v (j * h)) (v ((j + 1) * h)) (v ((j + 2) * h)) ≠ 0 := S.dt_ne (by ring) (by ring) hD
      have f := S.four (p0 := j * h) (p1 := (j + 1) * h) (p2 := (j + 2) * h) (p3 := (j + 3) * h)
        (m := (j + 3 / 2) * h) (by ring) (by ring) hD (v ((j + 1) * h) - v (j * h))
      refine ⟨b, by rw [show ((j:ℝ) + 1 + 1) = j + 2 by ring]; exact c, ?_⟩
      have r := in_plane (n := n) (z := v (j * h)) (d1 := v ((j + 1) * h) - v (j * h))
        (d2 := v ((j + 2) * h) - v (j * h)) (d := v ((j + 3) * h) - v (j * h))
        (by rw [sub _ _ (v 0), a, b, sub_zero]) (by rw [sub _ _ (v 0), a, c, sub_zero])
        (by
          intro k; apply D; rw [← k]
          simp only [dt, dot, crs, Prod.fst_sub, Prod.snd_sub]; ring)
        (by
          rw [← neg_eq_zero, ← f]
          simp only [dt, dot, crs, Prod.fst_sub, Prod.snd_sub]; ring)
      rw [sub _ _ (v 0), a, sub_zero] at r
      rw [show ((j:ℝ) + 1 + 2) = j + 3 by ring]; exact r
    | pred j ih =>
      obtain ⟨a, b, c⟩ := ih
      push_cast at a b c ⊢
      have D : dt (v ((-j) * h)) (v ((-j + 1) * h)) (v ((-j + 2) * h)) ≠ 0 :=
        S.dt_ne (by ring) (by ring) hD
      have f := S.four (p0 := (-j - 1) * h) (p1 := (-j) * h) (p2 := (-j + 1) * h) (p3 := (-j + 2) * h)
        (m := (-j + 1 / 2) * h) (by ring) (by ring) hD (v ((-j + 1) * h) - v ((-j + 2) * h))
      refine ⟨?_, by rw [show (-(j:ℝ) - 1 + 1) = -j by ring]; exact a,
        by rw [show (-(j:ℝ) - 1 + 2) = -j + 1 by ring]; exact b⟩
      have r := in_plane (n := n) (z := v ((-j + 2) * h)) (d1 := v ((-j + 1) * h) - v ((-j + 2) * h))
        (d2 := v ((-j) * h) - v ((-j + 2) * h)) (d := v ((-j - 1) * h) - v ((-j + 2) * h))
        (by rw [sub _ _ (v 0), c, b, sub_zero]) (by rw [sub _ _ (v 0), c, a, sub_zero])
        (by
          intro k; apply D; rw [← neg_eq_zero, ← k]
          simp only [dt, dot, crs, Prod.fst_sub, Prod.snd_sub]; ring)
        (by
          rw [← neg_eq_zero, ← f]
          simp only [dt, dot, crs, Prod.fst_sub, Prod.snd_sub]; ring)
      rw [sub _ _ (v 0), c, sub_zero] at r
      exact r
  exact (Q j).1

omit S in
theorem dt_crs (x y : ℝ × ℝ × ℝ) : dt (crs x y) x y = (crs x y).1 ^ 2 + (crs x y).2.1 ^ 2 +
    (crs x y).2.2 ^ 2 := by
  simp only [dt, dot]; ring

/-- Two points of the line span a plane. -/
theorem Slide.span {s t : ℝ} (h : v s ≠ v t) : dt (crs (v s) (v t)) (v s) (v t) ≠ 0 := fun k => by
  rw [dt_crs] at k
  have a := fm_sq (v s) (v t)
  rw [S.one, S.one, mul_one] at a
  have b1 := sq_nonneg (crs (v s) (v t)).1
  have b2 := sq_nonneg (crs (v s) (v t)).2.1
  have b3 := sq_nonneg (crs (v s) (v t)).2.2
  refine h (S.eq_of ?_)
  have p : 0 < fm (v s) (v t) := by
    have p1 := S.pos s
    have p2 := S.pos t
    have n1 := S.one s
    have n2 := S.one t
    simp only [fm] at n1 n2 ⊢
    by_contra q
    have q := not_lt.1 q
    have r : ((v s).1 * (v t).1) ^ 2 ≤ ((v s).2.1 * (v t).2.1 + (v s).2.2 * (v t).2.2) ^ 2 :=
      pow_le_pow_left₀ (mul_pos p1 p2).le (by linarith) 2
    have e1 : (v s).1 ^ 2 = 1 + (v s).2.1 ^ 2 + (v s).2.2 ^ 2 := by linear_combination n1
    have e2 : (v t).1 ^ 2 = 1 + (v t).2.1 ^ 2 + (v t).2.2 ^ 2 := by linear_combination n2
    rw [mul_pow, e1, e2] at r
    nlinarith [sq_nonneg ((v s).2.1 * (v t).2.2 - (v s).2.2 * (v t).2.1), sq_nonneg (v s).2.1,
      sq_nonneg (v s).2.2, sq_nonneg (v t).2.1, sq_nonneg (v t).2.2]
  nlinarith

/-- The case of a straight line. -/
theorem Slide.steps0 {h : ℝ} (hD : dt (v 0) (v h) (v (2 * h)) = 0) (hh : v h ≠ v 0) (j : ℤ) :
    dot (crs (v 0) (v h)) (v (j * h)) = 0 := by
  set n := crs (v 0) (v h) with hn
  have ne : ∀ s, v s ≠ v (s + h) := fun s e => hh (by
    refine (S.eq_of ?_).symm
    rw [S.diff (s' := s) (t' := s + h) (by ring), ← e, S.one])
  have z : ∀ {p q r : ℝ}, q - p = h → r - q = h → dt (v p) (v q) (v r) = 0 := fun h1 h2 => by
    by_contra k
    exact S.dt_ne (p' := 0) (q' := h) (r' := 2 * h) (by linarith) (by linarith) k hD
  have Q : ∀ j : ℤ, dot n (v (j * h)) = 0 ∧ dot n (v ((j + 1) * h)) = 0 := by
    intro j
    induction j using Int.induction_on with
    | zero =>
      constructor
      · simp only [Int.cast_zero, zero_mul, hn, dot, crs]; ring
      · simp only [Int.cast_zero, zero_add, one_mul, hn, dot, crs]; ring
    | succ j ih =>
      obtain ⟨a, b⟩ := ih
      push_cast at a b ⊢
      have w := S.span (ne (j * h))
      rw [show (j:ℝ) * h + h = (j + 1) * h by ring] at w
      refine ⟨b, in_plane a b w ?_⟩
      have := z (p := j * h) (q := (j + 1) * h) (r := (j + 1 + 1) * h) (by ring) (by ring)
      rw [← this]; simp only [dt, dot, crs]; ring
    | pred j ih =>
      obtain ⟨a, b⟩ := ih
      push_cast at a b ⊢
      have w := S.span (ne (-j * h))
      rw [show -(j:ℝ) * h + h = (-j + 1) * h by ring] at w
      refine ⟨in_plane a b w ?_, by rw [show (-(j:ℝ) - 1 + 1) = -j by ring]; exact a⟩
      exact z (p := (-j - 1) * h) (q := -j * h) (r := (-j + 1) * h) (by ring) (by ring)
  exact (Q j).1

omit S in
/-- A continuous function that is constant on the multiples of all u : 2ᵐ is constant. -/
theorem dyadic_const {g : ℝ → ℝ} {u k : ℝ} (hg : Continuous g) (hu : u ≠ 0)
    (h : ∀ (m : ℕ) (j : ℤ), g (j * (u / 2 ^ m)) = k) (t : ℝ) : g t = k := by
  have lim : Tendsto (fun m : ℕ => (⌊t / (u / 2 ^ m)⌋ : ℝ) * (u / 2 ^ m)) atTop (𝓝 t) := by
    have z : Tendsto (fun m : ℕ => |u| * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul |u|
      rwa [mul_zero] at this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) z
    have p : u / 2 ^ m ≠ 0 := div_ne_zero hu (by positivity)
    have a := Int.floor_le (t / (u / 2 ^ m))
    have b := Int.lt_floor_add_one (t / (u / 2 ^ m))
    have e : (⌊t / (u / 2 ^ m)⌋ : ℝ) * (u / 2 ^ m) - t =
        (⌊t / (u / 2 ^ m)⌋ - t / (u / 2 ^ m)) * (u / 2 ^ m) := by rw [sub_mul, div_mul_cancel₀ _ p]
    rw [Real.norm_eq_abs, e, abs_mul]
    have c : |(⌊t / (u / 2 ^ m)⌋ : ℝ) - t / (u / 2 ^ m)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    refine (mul_le_mul_of_nonneg_right c (abs_nonneg _)).trans (_root_.le_of_eq ?_)
    rw [one_mul, abs_div, abs_of_pos (show (0:ℝ) < 2 ^ m by positivity), one_div, inv_pow, div_eq_mul_inv]
  have a := (hg.tendsto t).comp lim
  have b : Tendsto (fun m : ℕ => g ((⌊t / (u / 2 ^ m)⌋ : ℝ) * (u / 2 ^ m))) atTop (𝓝 k) :=
    tendsto_const_nhds.congr fun m => (h m _).symm
  exact tendsto_nhds_unique a b

/-- **A line that slides in itself lies in one plane** of the three coordinates. -/
theorem Slide.plane : ∃ (n : ℝ × ℝ × ℝ) (k : ℝ), n ≠ 0 ∧ ∀ t, dot n (v t) = k := by
  have cn : ∀ n : ℝ × ℝ × ℝ, Continuous fun t => dot n (v t) := fun n => by
    have c1 := continuous_fst.comp S.cont
    have c2 := continuous_snd.comp S.cont
    exact ((c1.const_mul n.1).add ((continuous_fst.comp c2).const_mul n.2.1)).add
      ((continuous_snd.comp c2).const_mul n.2.2)
  have sub : ∀ n x y : ℝ × ℝ × ℝ, dot n (x - y) = dot n x - dot n y := fun n x y => by
    simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring
  have zero : ∀ x y z : ℝ × ℝ × ℝ, dt z x y ≠ 0 → crs x y ≠ 0 := fun x y z h e => h (by
    simp only [dt, e, dot, Prod.fst_zero, Prod.snd_zero]; ring)
  -- equal steps that do not move do not move at all
  have still : ∀ {h : ℝ}, v h = v 0 → ∀ j : ℕ, v (j * h) = v 0 := fun {h} e j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have : v ((j + 1) * h) = v (j * h) := by
        refine (S.eq_of ?_).symm
        rw [S.diff (s' := 0) (t' := h) (by ring), e, S.one]
      push_cast; rw [this, ih]
  have pw : ∀ (u : ℝ) (m : ℕ), ((2 ^ m : ℕ) : ℝ) * (u / 2 ^ m) = u := fun u m => by
    push_cast; field_simp
  by_cases C : ∃ u, dt (v 0) (v u) (v (2 * u)) ≠ 0
  · obtain ⟨u, hu⟩ := C
    have D : dt (v 0) (v u - v 0) (v (2 * u) - v 0) ≠ 0 := by
      rw [dt_sub]; exact hu
    have u0 : u ≠ 0 := fun e => hu (by rw [e]; simp only [mul_zero, dt, dot, crs]; ring)
    refine ⟨crs (v u - v 0) (v (2 * u) - v 0), dot (crs (v u - v 0) (v (2 * u) - v 0)) (v 0), zero _ _ _ D,
      dyadic_const (cn _) u0 fun m j => ?_⟩
    have e1 := pw u m
    have e2 : ((2 * 2 ^ m : ℕ) : ℝ) * (u / 2 ^ m) = 2 * u := by push_cast; field_simp
    obtain ⟨h, hh⟩ : ∃ h, h = u / 2 ^ m := ⟨_, rfl⟩
    rw [← hh] at e1 e2 ⊢
    have ne : v h ≠ v 0 := fun e => hu (by
      rw [← e1, still e, ← mul_assoc]
      simp only [dt, dot, crs]; ring)
    -- a plane for the steps h
    obtain ⟨n, n0, hn⟩ : ∃ n : ℝ × ℝ × ℝ, n ≠ 0 ∧ ∀ j : ℤ, dot n (v (j * h) - v 0) = 0 := by
      by_cases k : dt (v 0) (v h) (v (2 * h)) = 0
      · refine ⟨_, zero _ _ _ (S.span ne.symm), fun j => ?_⟩
        have a := S.steps0 k ne j
        have b := S.steps0 k ne 0
        rw [Int.cast_zero, zero_mul] at b
        rw [sub, a, b, sub_zero]
      · refine ⟨_, zero (v h - v 0) (v (2 * h) - v 0) (v 0) ?_, S.steps k⟩
        rw [dt_sub]; exact k
    have h1 := hn ((2 ^ m : ℕ) : ℤ)
    have h2 := hn ((2 * 2 ^ m : ℕ) : ℤ)
    rw [Int.cast_natCast, e1] at h1
    rw [Int.cast_natCast, e2] at h2
    have := same_plane n0 h1 h2 (m := crs (v u - v 0) (v (2 * u) - v 0))
      (by simp only [dot, crs]; ring) (by simp only [dot, crs]; ring) D (hn j)
    rw [sub] at this; linarith
  · have C' : ∀ u, dt (v 0) (v u) (v (2 * u)) = 0 := fun u => by
      by_contra k; exact C ⟨u, k⟩
    obtain ⟨u, hu⟩ := S.move
    have u0 : u ≠ 0 := fun e => hu (by rw [e])
    refine ⟨crs (v 0) (v u), 0, zero _ _ _ (S.span hu.symm), dyadic_const (cn _) u0 fun m j => ?_⟩
    have e1 := pw u m
    obtain ⟨h, hh⟩ : ∃ h, h = u / 2 ^ m := ⟨_, rfl⟩
    rw [← hh] at e1 ⊢
    have ne : v h ≠ v 0 := fun e => hu (by rw [← e1]; exact still e _)
    have h0 := S.steps0 (C' h) ne 0
    have h1 := S.steps0 (C' h) ne ((2 ^ m : ℕ) : ℤ)
    rw [Int.cast_zero, zero_mul] at h0
    rw [Int.cast_natCast, e1] at h1
    exact same_plane (zero _ _ _ (S.span ne.symm)) h0 h1 (by simp only [dot, crs]; ring)
      (by simp only [dot, crs]; ring) (S.span hu.symm) (S.steps0 (C' h) ne j)

end Algebra

/-! ### Uniform lines -/

section Uniform

open Filter Topology

/-- **A uniform line** ("linea uniformis"): it can slide along itself.  γ runs through the line, the
points γ(s + h) are placed like the points γ(s) for every h, γ is continuous, and it moves. -/
structure Uniform (T : Tarski P) (γ : ℝ → P) : Prop where
  slide : ∀ s t h, T.Cong (γ (s + h)) (γ (t + h)) (γ s) (γ t)
  cont : ∀ {U V : P}, U ≠ V → ∃ δ, 0 < δ ∧ ∀ s t, |s - t| < δ → T.Le (γ s) (γ t) U V
  move : ∃ s t, γ s ≠ γ t

/-- The circle about o through r. -/
def IsCircle (T : Tarski P) (K : Set P) : Prop := ∃ O R, R ≠ O ∧ K = {X | T.Cong O X O R}

/-- The points on the side of n at the distance uv from the line ab ("recta ||la"); for u = v it is the
straight line ab itself. -/
def IsEquidist (T : Tarski P) (K : Set P) : Prop := ∃ A B N U V, ¬ T.Col A B N ∧
  K = {X | ∃ H, IsFoot T A B H X ∧ T.Cong H X U V ∧ (X = H ∨ T.OS A B N X)}

/-- Bolyai's L of the ray am, in the plane. -/
def IsLLine (T : Tarski P) (K : Set P) : Prop := ∃ A M, A ≠ M ∧ K = {X | T.FSurf A M X}

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
  (hS : G.SPar)

/-- **Three coordinates**: a map of the plane to triples w with ww = 1, w₁ > 0, onto all of them, that
turns the distance into the product.  The coordinates come from an axis ab. -/
structure Model (T : Tarski P) (d : P → P → ℝ) (A B N : P) (V : P → ℝ × ℝ × ℝ) : Prop where
  one : ∀ X, fm (V X) (V X) = 1
  pos : ∀ X, 0 < (V X).1
  dist : ∀ X Y, Real.cosh (d X Y) = fm (V X) (V Y)
  surj : ∀ w, fm w w = 1 → 0 < w.1 → ∃ X, V X = w
  coord : ∀ {X ξ η}, HasCoord T d A B N X ξ η →
    V X = (Real.cosh η * Real.cosh ξ, Real.cosh η * Real.sinh ξ, Real.sinh η)
  ex : ∀ X, ∃ ξ η, HasCoord T d A B N X ξ η

omit t in
theorem sinh_onto (S : ℝ) : ∃ x, Real.sinh x = S := by
  rcases lt_trichotomy S 0 with h | h | h
  · obtain ⟨x, -, e⟩ := sinh_surj_pos (show 0 < -S by linarith)
    exact ⟨-x, by rw [Real.sinh_neg, e]; ring⟩
  · exact ⟨0, by rw [Real.sinh_zero, h]⟩
  · obtain ⟨x, -, e⟩ := sinh_surj_pos h
    exact ⟨x, e⟩

omit t in
theorem sinh_inj {x y : ℝ} (h : Real.sinh x = Real.sinh y) : x = y := by
  have key : ∀ {x y : ℝ}, x < y → Real.sinh x < Real.sinh y := fun {x y} h => by
    have a := Real.sinh_add ((x + y) / 2) ((y - x) / 2)
    have b := Real.sinh_sub ((x + y) / 2) ((y - x) / 2)
    rw [show (x + y) / 2 + (y - x) / 2 = y by ring] at a
    rw [show (x + y) / 2 - (y - x) / 2 = x by ring] at b
    have c := mul_pos (Real.cosh_pos ((x + y) / 2)) (LFrame.sinh_pos_of_pos (show 0 < (y - x) / 2 by linarith))
    linarith
  rcases lt_trichotomy x y with k | k | k
  · exact absurd h (key k).ne
  · exact k
  · exact absurd h (key k).ne'

include ax h9 t hS

theorem model_exists {A B N : P} (n : ¬ G.Col A B N) : ∃ V, Model G d A B N V := by
  have ex := fun X => coord_exists ax h9 Φ t n X
  choose ξ η h using ex
  let W : ℝ → ℝ → ℝ × ℝ × ℝ := fun ξ η =>
    (Real.cosh η * Real.cosh ξ, Real.cosh η * Real.sinh ξ, Real.sinh η)
  have W1 : ∀ ξ η, fm (W ξ η) (W ξ η) = 1 := fun ξ η => by
    have a := Real.cosh_sq ξ
    have b := Real.cosh_sq η
    simp only [W, fm]
    linear_combination Real.cosh η ^ 2 * a + b
  have dW : ∀ {X Y : P} {ξ η ζ θ : ℝ}, HasCoord G d A B N X ξ η → HasCoord G d A B N Y ζ θ →
      Real.cosh (d X Y) = fm (W ξ η) (W ζ θ) := fun {X Y ξ η ζ θ} hX hY => by
    rw [coord_dist ax h9 Φ t hS n hX hY, Real.cosh_sub]
    simp only [W, fm]; ring
  have co : ∀ {X : P} {ζ θ : ℝ}, HasCoord G d A B N X ζ θ → W (ξ X) (η X) = W ζ θ := fun {X ζ θ} hX => by
    refine fm_eq (W1 _ _) (W1 _ _) ?_
    rw [← dW (h X) hX, dself ax Φ t, Real.cosh_zero]
  refine ⟨fun X => W (ξ X) (η X), fun X => W1 _ _, fun X => mul_pos (Real.cosh_pos _) (Real.cosh_pos _),
    fun X Y => dW (h X) (h Y), fun w hw hp => ?_, fun hX => co hX, fun X => ⟨_, _, h X⟩⟩
  obtain ⟨θ, e1⟩ := sinh_onto w.2.2
  have c0 := Real.cosh_pos θ
  obtain ⟨ζ, e2⟩ := sinh_onto (w.2.1 / Real.cosh θ)
  obtain ⟨X, hX⟩ := coord_surj ax Φ t n ζ θ
  refine ⟨X, (co hX).trans ?_⟩
  have e3 : Real.cosh θ * Real.sinh ζ = w.2.1 := by rw [e2]; field_simp
  have e4 : Real.cosh θ * Real.cosh ζ = w.1 := by
    refine (pow_left_inj₀ (mul_pos c0 (Real.cosh_pos ζ)).le hp.le two_ne_zero).1 ?_
    have a := Real.cosh_sq ζ
    have b := Real.cosh_sq θ
    simp only [fm] at hw
    rw [mul_pow, a]
    have : (Real.cosh θ * Real.sinh ζ) ^ 2 = w.2.1 ^ 2 := by rw [e3]
    rw [e1] at b
    linear_combination this + b - hw
  change (Real.cosh θ * Real.cosh ζ, Real.cosh θ * Real.sinh ζ, Real.sinh θ) = w
  rw [e1, e3, e4]

omit h9 hS in
/-- ab ≤ cd, measured. -/
theorem le_iff_d {A B C D : P} : G.Le A B C D ↔ d A B ≤ d C D := by
  constructor
  · rintro ⟨Y, b, e⟩
    have := t.add b
    rw [t.cong e]; linarith [dnn ax Φ t Y D]
  · intro h
    by_cases hAB : A = B
    · exact ⟨C, betl ax _ _, by rw [hAB]; exact cong_null ax.h3 ax.h4 _ _⟩
    have p := t.pos hAB
    have hCD : C ≠ D := fun e => by rw [e, dself ax Φ t] at h; linarith
    obtain ⟨Y, o, e⟩ := t.lay hCD p
    refine ⟨Y, ?_, t.eq e.symm⟩
    rcases o.2.2 with b | b
    · exact b
    · have := t.add b
      have : D = Y := by
        by_contra k; have := t.pos k; linarith
      rw [← this]; exact betr ax _ _

omit h9 hS in
theorem d_eq_of_cosh {X Y Z W : P} (h : Real.cosh (d X Y) = Real.cosh (d Z W)) : d X Y = d Z W := by
  have a := dnn ax Φ t X Y
  have b := dnn ax Φ t Z W
  rcases eq_or_lt_of_le a with a' | a' <;> rcases eq_or_lt_of_le b with b' | b'
  · rw [← a', ← b']
  · rw [← a', Real.cosh_zero] at h; linarith [one_lt_cosh b']
  · rw [← b', Real.cosh_zero] at h; linarith [one_lt_cosh a']
  · exact cosh_inj a' b' h

omit h9 hS in
/-- A uniform line, in coordinates. -/
theorem uniform_slide {A B N : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A B N V) {γ : ℝ → P}
    (tri : ∀ X Y Z, d X Z ≤ d X Y + d Y Z) (u : Uniform G γ) : Slide fun s => V (γ s) := by
  have cm := dcomm ax Φ t
  -- distances from a fixed point are continuous
  have c : ∀ X, Continuous fun s => Real.cosh (d (γ s) X) := fun X => by
    refine Real.continuous_cosh.comp (Metric.continuous_iff.2 fun s ε hε => ?_)
    obtain ⟨X1, X2, h12⟩ : ∃ X1 X2 : P, X1 ≠ X2 := by obtain ⟨a, b, h⟩ := u.move; exact ⟨_, _, h⟩
    obtain ⟨Y, o, e⟩ := t.lay h12 (show 0 < ε / 2 by linarith)
    obtain ⟨δ, d0, H⟩ := u.cont o.1.symm
    refine ⟨δ, d0, fun r hr => ?_⟩
    rw [Real.dist_eq] at hr ⊢
    have k := (le_iff_d ax Φ t).1 (H r s hr)
    rw [e] at k
    have a := tri (γ r) (γ s) X
    have b := tri (γ s) (γ r) X
    rw [cm (γ s) (γ r)] at b
    rw [abs_lt]; constructor <;> linarith
  have s2 : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have s0 : 0 < √(2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨E0, h0⟩ := M.surj (1, 0, 0) (by simp [fm]) one_pos
  obtain ⟨E1, h1⟩ := M.surj (√2, 1, 0) (by simp only [fm]; linarith) s0
  obtain ⟨E2, h2⟩ := M.surj (√2, 0, 1) (by simp only [fm]; linarith) s0
  have f0 : ∀ X, (V X).1 = Real.cosh (d X E0) := fun X => by rw [M.dist, h0]; simp only [fm]; ring
  have f1 : ∀ X, (V X).2.1 = √2 * Real.cosh (d X E0) - Real.cosh (d X E1) := fun X => by
    rw [M.dist, M.dist, h0, h1]; simp only [fm]; ring
  have f2 : ∀ X, (V X).2.2 = √2 * Real.cosh (d X E0) - Real.cosh (d X E2) := fun X => by
    rw [M.dist, M.dist, h0, h2]; simp only [fm]; ring
  refine ⟨fun s => M.one _, fun s => M.pos _, fun s r h => ?_, ?_, ?_⟩
  · rw [← M.dist, ← M.dist, t.cong (u.slide s r h)]
  · have e : (fun s => V (γ s)) = fun s => (Real.cosh (d (γ s) E0),
        √2 * Real.cosh (d (γ s) E0) - Real.cosh (d (γ s) E1),
        √2 * Real.cosh (d (γ s) E0) - Real.cosh (d (γ s) E2)) := by
      funext s; ext
      · exact f0 _
      · exact f1 _
      · exact f2 _
    rw [e]
    exact (c E0).prodMk ((((c E0).const_mul _).sub (c E1)).prodMk (((c E0).const_mul _).sub (c E2)))
  · obtain ⟨a, b, h⟩ := u.move
    refine ⟨a - b, fun e => h ?_⟩
    have k := u.slide (a - b) 0 b
    have z : d (γ (a - b)) (γ 0) = 0 := by
      by_contra q
      have p := lt_of_le_of_ne (dnn ax Φ t _ _) (Ne.symm q)
      have := M.dist (γ (a - b)) (γ 0)
      rw [show V (γ (a - b)) = V (γ 0) from e, M.one] at this
      linarith [one_lt_cosh p]
    rw [sub_add_cancel, zero_add] at k
    have k' := t.cong k
    by_contra q
    linarith [t.pos q]

omit ax h9 t hS in
/-- A linear function of the coordinates is one in any other coordinates. -/
theorem transfer3 {A B N A' B' N' : P} {V V' : P → ℝ × ℝ × ℝ} (M : Model G d A B N V)
    (M' : Model G d A' B' N' V') (w : ℝ × ℝ × ℝ) : ∃ w', ∀ X, fm w (V X) = fm w' (V' X) := by
  have s2 : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have s0 : 0 < √(2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨E0, h0⟩ := M.surj (1, 0, 0) (by simp [fm]) one_pos
  obtain ⟨E1, h1⟩ := M.surj (√2, 1, 0) (by simp only [fm]; linarith) s0
  obtain ⟨E2, h2⟩ := M.surj (√2, 0, 1) (by simp only [fm]; linarith) s0
  refine ⟨(w.1 - √2 * w.2.1 - √2 * w.2.2) • V' E0 + w.2.1 • V' E1 + w.2.2 • V' E2, fun X => ?_⟩
  have a : ∀ E, fm (V E) (V X) = fm (V' E) (V' X) := fun E => by rw [← M.dist, ← M'.dist]
  have b : fm w (V X) = (w.1 - √2 * w.2.1 - √2 * w.2.2) * fm (V E0) (V X) + w.2.1 * fm (V E1) (V X) +
      w.2.2 * fm (V E2) (V X) := by
    rw [h0, h1, h2]; simp only [fm]; ring
  rw [b, a, a, a]
  simp only [fm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

omit h9 hS in
/-- The ends of the axis. -/
theorem model_axis {A B N : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A B N V) (hAB : A ≠ B) :
    V A = (1, 0, 0) ∧ V B = (Real.cosh (d A B), Real.sinh (d A B), 0) := by
  constructor
  · have := M.coord (X := A) (ξ := 0) (η := 0) ⟨A, cll ax _ _,
      fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W A, Or.inl ⟨le_rfl, Or.inl rfl, dself ax Φ t _⟩,
      Or.inl ⟨rfl, rfl⟩⟩
    rw [this]; simp
  · have := M.coord (X := B) (ξ := d A B) (η := 0) ⟨B, crr ax _ _,
      fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W B,
      Or.inl ⟨dnn ax Φ t _ _, Or.inr (orefl ax hAB.symm), rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    rw [this]; simp

/-- **L in coordinates**: x is on the L-line of ab when its coordinates satisfy w₁ − w₂ = 1. -/
theorem model_L {A B N : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A B N V) (hAB : A ≠ B) (X : P) :
    G.FSurf A B X ↔ (V X).1 - (V X).2.1 = 1 := by
  have t1 : Trig G (ang ax Φ) (fun X Y => d X Y / 1) := by simpa only [div_one] using t
  obtain ⟨ξ, η, co⟩ := M.ex X
  have eV := M.coord co
  have form : (V X).1 - (V X).2.1 = Real.cosh η * Real.exp (-ξ) := by
    rw [eV, ← Real.cosh_sub_sinh]; ring
  have key : (V X).1 - (V X).2.1 = 1 ↔ Real.exp ξ = Real.cosh η := by
    rw [form, Real.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Real.exp_pos ξ).ne', eq_comm]
  rw [key]
  obtain ⟨H, cH, p, hξ, hη⟩ := id co
  have ce : Real.cosh η = Real.cosh (d H X) := by
    rcases hη with ⟨h0, h1⟩ | ⟨-, -, h2⟩ | ⟨-, -, h2⟩
    · rw [h0, h1, dself ax Φ t]
    · rw [h2]
    · rw [h2, Real.cosh_neg]
  constructor
  · rintro (rfl | ⟨N', c⟩)
    · have a := (model_axis ax Φ t M hAB).1
      rw [← key, a]; simp
    · obtain ⟨o, e⟩ := corr_exp ax h9 Φ t1 hS c cH p
      simp only [div_one] at e
      rw [ce, ← e]
      rcases hξ with ⟨-, -, k⟩ | ⟨-, b, -⟩
      · rw [k]
      · exact absurd (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o b) (fun b' => o.2.1 (ax.h6 _ _ b'))
  · intro e
    have x0 : 0 ≤ ξ := by
      have := cosh_ge η
      rw [← e, ← Real.exp_zero] at this
      exact Real.exp_le_exp.1 this
    rcases hξ with ⟨-, r, k⟩ | ⟨k, -, -⟩
    swap
    · linarith
    by_cases n : G.Col A B X
    · -- on the axis only a
      have hXH : X = H := by
        rcases hη with ⟨-, h1⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
        · exact h1
        · obtain ⟨_, -, q⟩ := h1; exact absurd n q.1
        · exact absurd n h1.2.1
      left
      rw [ce, hXH, dself ax Φ t, Real.cosh_zero, ← Real.exp_zero] at e
      have := Real.exp_injective e
      rw [this] at k
      rw [hXH]; by_contra q; linarith [t.pos (Ne.symm q)]
    · right
      refine line_eq_conv ax h9 Φ one_pos t1 hS n ⟨cH, p⟩ r ?_
      simp only [div_one]
      rw [k]
      exact (line_real (dnn ax Φ t H X) (by rw [e, ce])).2

/-- **A line that slides in itself is a circle, a line at a constant distance from a straight line (or a
straight line), or an L-line**: it lies on one of these. -/
theorem uniform_kind (tri : ∀ X Y Z, d X Z ≤ d X Y + d Y Z) {γ : ℝ → P} (u : Uniform G γ) :
    ∃ K, (IsCircle G K ∨ IsEquidist G K ∨ IsLLine G K) ∧ ∀ s, γ s ∈ K := by
  obtain ⟨V, M⟩ := model_exists ax h9 Φ t hS (A := Φ.O) (B := Φ.A0) (N := Φ.E0) Φ.nE
  have S := uniform_slide ax Φ t M tri u
  obtain ⟨n, k0, n0, hn⟩ := S.plane
  -- as a product
  obtain ⟨w, w0, k, hw⟩ : ∃ w : ℝ × ℝ × ℝ, w ≠ 0 ∧ ∃ k, ∀ s, fm w (V (γ s)) = k := by
    refine ⟨(n.1, -n.2.1, -n.2.2), fun e => n0 ?_, k0, fun s => ?_⟩
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg (fun z => z.2.1) e
      have e3 := congrArg (fun z => z.2.2) e
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at e1 e2 e3
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> assumption
    · rw [← hn s]; simp only [fm, dot]; ring
  have zero : ∀ x : ℝ × ℝ × ℝ, x.1 = 0 → x.2.1 = 0 → x.2.2 = 0 → x = 0 := fun x a b c => by
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> assumption
  rcases lt_trichotomy (fm w w) 0 with q | q | q
  · -- a line at a constant distance: the axis ab is where the product is 0
    obtain ⟨m, hm⟩ : ∃ m, m = w.2.1 ^ 2 + w.2.2 ^ 2 := ⟨_, rfl⟩
    have q' : w.1 ^ 2 < m := by rw [hm]; simp only [fm] at q; linarith [q, sq w.1, sq w.2.1, sq w.2.2]
    have m0 : 0 < m := lt_of_le_of_lt (sq_nonneg _) q'
    have pt : ∀ ζ : ℝ, ∃ X, fm w (V X) = 0 ∧ (V X).2.2 * w.2.1 - (V X).2.1 * w.2.2 = ζ * √m := fun ζ => by
      obtain ⟨μ, hμ, μ2⟩ : ∃ μ, 0 < μ ∧ μ ^ 2 = m := ⟨√m, Real.sqrt_pos.2 m0, Real.sq_sqrt m0.le⟩
      have eμ : √m = μ := by rw [← μ2]; exact Real.sqrt_sq hμ.le
      obtain ⟨R, hR, R2⟩ : ∃ R, 0 < R ∧ R ^ 2 = m - w.1 ^ 2 :=
        ⟨√(m - w.1 ^ 2), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
      obtain ⟨r, hr, r2⟩ : ∃ r, 0 < r ∧ r ^ 2 = 1 + ζ ^ 2 :=
        ⟨√(1 + ζ ^ 2), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
      obtain ⟨X, hX⟩ := M.surj (μ * r / R, (w.1 * r / R * w.2.1 - ζ * w.2.2) / μ,
        (w.1 * r / R * w.2.2 + ζ * w.2.1) / μ) (by
          have e : ((w.1 * r / R * w.2.1 - ζ * w.2.2) / μ) ^ 2 + ((w.1 * r / R * w.2.2 + ζ * w.2.1) / μ) ^ 2
              = (w.1 * r / R) ^ 2 + ζ ^ 2 := by
            rw [div_pow, div_pow, μ2, hm]
            rw [hm] at m0
            field_simp; ring
          simp only [fm]
          rw [← pow_two, ← pow_two, ← pow_two, sub_sub, e]
          field_simp
          rw [R2, μ2, r2]; ring) (by positivity)
      refine ⟨X, ?_, ?_⟩
      · rw [hX]; simp only [fm]
        have e : w.2.1 * ((w.1 * r / R * w.2.1 - ζ * w.2.2) / μ) +
            w.2.2 * ((w.1 * r / R * w.2.2 + ζ * w.2.1) / μ) = w.1 * r / R * (m / μ) := by
          rw [hm]; ring
        have e2 : m / μ = μ := by rw [← μ2]; field_simp
        rw [e2] at e
        linear_combination -e
      · rw [hX, eμ]
        have : (w.1 * r / R * w.2.2 + ζ * w.2.1) / μ * w.2.1 - (w.1 * r / R * w.2.1 - ζ * w.2.2) / μ * w.2.2 =
            ζ * (m / μ) := by rw [hm]; ring
        rw [this, ← μ2]; field_simp
    obtain ⟨A, a1, a2⟩ := pt 0
    obtain ⟨B, b1, b2⟩ := pt 1
    have hAB : A ≠ B := fun e => by
      rw [e, b2] at a2
      have := Real.sqrt_pos.2 m0
      linarith
    obtain ⟨N, nN⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAB
    obtain ⟨V', M'⟩ := model_exists ax h9 Φ t hS nN
    obtain ⟨w', T⟩ := transfer3 M M' w
    obtain ⟨eA, eB⟩ := model_axis ax Φ t M' hAB
    have z1 : w'.1 = 0 := by
      have := T A; rw [a1, eA] at this; simp only [fm] at this; linarith
    have z2 : w'.2.1 = 0 := by
      have := T B; rw [b1, eB] at this; simp only [fm, z1] at this
      have p := trig_sinh_pos ax Φ t hAB
      have : w'.2.1 * Real.sinh (d A B) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right p.ne'
    have val : ∀ X, fm w (V X) = -(w'.2.2 * (V' X).2.2) := fun X => by
      rw [T]; simp only [fm, z1, z2]; ring
    have z3 : w'.2.2 ≠ 0 := fun e => w0 (by
      have all : ∀ X, fm w (V X) = 0 := fun X => by rw [val, e]; ring
      have s2 : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
      have s0 : 0 < √(2:ℝ) := Real.sqrt_pos.2 (by norm_num)
      obtain ⟨E0, h0⟩ := M.surj (1, 0, 0) (by simp [fm]) one_pos
      obtain ⟨E1, h1⟩ := M.surj (√2, 1, 0) (by simp only [fm]; linarith) s0
      obtain ⟨E2, h2⟩ := M.surj (√2, 0, 1) (by simp only [fm]; linarith) s0
      have g0 := all E0
      have g1 := all E1
      have g2 := all E2
      rw [h0] at g0
      rw [h1] at g1
      rw [h2] at g2
      simp only [fm] at g0 g1 g2
      have y0 : w.1 = 0 := by linarith
      rw [y0] at g1 g2
      exact zero w y0 (by linarith) (by linarith))
    -- the height is constant
    have co := fun s => M'.ex (γ s)
    choose ξ η hc using co
    have ht : ∀ s, η s = η 0 := fun s => by
      have a := (val (γ s)).symm.trans ((hw s).trans ((hw 0).symm.trans (val (γ 0))))
      rw [M'.coord (hc s), M'.coord (hc 0)] at a
      exact sinh_inj (mul_left_cancel₀ z3 (neg_injective a))
    obtain ⟨H0, c0, p0, -, k2⟩ := hc 0
    rcases k2 with ⟨h0, h1⟩ | h2
    · refine ⟨_, Or.inr (Or.inl ⟨A, B, N, A, A, nN, rfl⟩), fun s => ?_⟩
      obtain ⟨H, cH, p, -, r⟩ := hc s
      rw [ht s, h0] at r
      have e : γ s = H := by
        rcases r with r | r | r
        · exact r.2
        · exact absurd r.1 (_root_.lt_irrefl _)
        · exact absurd r.1 (_root_.lt_irrefl _)
      exact ⟨H, ⟨cH, p⟩, by rw [e]; exact cong_null ax.h3 ax.h4 _ _, Or.inl e⟩
    · have n0' : ¬ G.Col A B (γ 0) := by
        rcases h2 with ⟨-, ⟨_, -, q⟩, -⟩ | ⟨-, q, -⟩
        · exact q.1
        · exact q.2.1
      refine ⟨_, Or.inr (Or.inl ⟨A, B, γ 0, H0, γ 0, n0', rfl⟩), fun s => ?_⟩
      obtain ⟨H, cH, p, -, r⟩ := hc s
      rw [ht s] at r
      refine ⟨H, ⟨cH, p⟩, ?_, Or.inr ?_⟩
      · refine t.eq ?_
        rcases h2 with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ <;> rcases r with r | r | r <;>
          first
          | (exfalso; linarith [r.1])
          | rw [r.2.2, h3]
      · rcases h2 with ⟨h1, h3, -⟩ | ⟨h1, h3, -⟩ <;> rcases r with r | r | r <;>
          first
          | (exfalso; linarith [r.1])
          | exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm h3) r.2.1
          | exact ⟨N, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 h3, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 r.2.1⟩
  · -- an L-line
    have q2 : w.1 ^ 2 = w.2.1 ^ 2 + w.2.2 ^ 2 := by simp only [fm] at q; linear_combination q
    have w1 : w.1 ≠ 0 := fun e => w0 (by
      rw [e] at q2
      have a := sq_nonneg w.2.1
      have b := sq_nonneg w.2.2
      exact zero w e (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
        (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
    -- with w₁ > 0
    obtain ⟨w, p1, q, q2, k, hw⟩ : ∃ w : ℝ × ℝ × ℝ, 0 < w.1 ∧ fm w w = 0 ∧
        w.1 ^ 2 = w.2.1 ^ 2 + w.2.2 ^ 2 ∧ ∃ k, ∀ s, fm w (V (γ s)) = k := by
      rcases lt_or_gt_of_ne w1 with h | h
      · refine ⟨(-w.1, -w.2.1, -w.2.2), by simp only; linarith, ?_, by simp only; linear_combination q2,
          -k, fun s => ?_⟩
        · rw [← q]; simp only [fm]; ring
        · rw [← hw s]; simp only [fm]; ring
      · exact ⟨w, h, q, q2, k, hw⟩
    have k1 : 0 < k := by
      rw [← hw 0]
      have a := M.one (γ 0)
      have b := M.pos (γ 0)
      simp only [fm] at a ⊢
      obtain ⟨x, hx⟩ : ∃ x, x = V (γ 0) := ⟨_, rfl⟩
      rw [← hx] at a b ⊢
      by_contra h
      have h := not_lt.1 h
      have r : (w.1 * x.1) ^ 2 ≤ (w.2.1 * x.2.1 + w.2.2 * x.2.2) ^ 2 :=
        pow_le_pow_left₀ (mul_pos p1 b).le (by linarith) 2
      have e1 : x.1 ^ 2 = 1 + x.2.1 ^ 2 + x.2.2 ^ 2 := by linear_combination a
      have p2 : 0 < w.1 ^ 2 := by positivity
      rw [mul_pow, e1] at r
      have r' : w.1 ^ 2 + (w.2.1 ^ 2 + w.2.2 ^ 2) * (x.2.1 ^ 2 + x.2.2 ^ 2) ≤
          (w.2.1 * x.2.1 + w.2.2 * x.2.2) ^ 2 := by rw [← q2]; linarith
      linarith [sq_nonneg (w.2.1 * x.2.2 - w.2.2 * x.2.1)]
    -- the axis from γ(0) towards w
    obtain ⟨x, hx⟩ : ∃ x, x = V (γ 0) := ⟨_, rfl⟩
    have x1 := M.one (γ 0)
    have x2 := M.pos (γ 0)
    have x3 := hw 0
    rw [← hx] at x1 x2 x3
    obtain ⟨c, hc⟩ : ∃ c, c = 3 / (4 * k) := ⟨_, rfl⟩
    have c0 : 0 < c := by rw [hc]; positivity
    have ck : c * k = 3 / 4 := by rw [hc]; field_simp
    obtain ⟨B, hB⟩ := M.surj (1 / 2 * x.1 + c * w.1, 1 / 2 * x.2.1 + c * w.2.1, 1 / 2 * x.2.2 + c * w.2.2)
      (by simp only [fm] at x1 x3 q ⊢; linear_combination 1 / 4 * x1 + c * x3 + c ^ 2 * q + ck) (by positivity)
    have dB : ∀ X, Real.cosh (d X B) = 1 / 2 * Real.cosh (d X (γ 0)) + c * fm w (V X) := fun X => by
      rw [M.dist, M.dist, hB, ← hx]; simp only [fm]; ring
    have cAB : Real.cosh (d (γ 0) B) = 5 / 4 := by
      rw [dB, dself ax Φ t, Real.cosh_zero, hw]; linarith
    have hAB : γ 0 ≠ B := fun e => by
      rw [← e, dself ax Φ t, Real.cosh_zero] at cAB; norm_num at cAB
    have sAB : Real.sinh (d (γ 0) B) = 3 / 4 := by
      have p := trig_sinh_pos ax Φ t hAB
      have a := Real.cosh_sq (d (γ 0) B)
      rw [cAB] at a
      exact (pow_left_inj₀ p.le (by norm_num) two_ne_zero).1 (by linarith)
    obtain ⟨N, nN⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAB
    obtain ⟨V', M'⟩ := model_exists ax h9 Φ t hS nN
    obtain ⟨eA, eB⟩ := model_axis ax Φ t M' hAB
    rw [cAB, sAB] at eB
    refine ⟨_, Or.inr (Or.inr ⟨γ 0, B, hAB, rfl⟩), fun s => ?_⟩
    refine (model_L ax h9 Φ t hS M' hAB (γ s)).2 ?_
    have a := dB (γ s)
    rw [M'.dist, M'.dist, eA, eB, hw s, ck] at a
    simp only [fm] at a
    linarith
  · -- a circle
    obtain ⟨r, hr, r2⟩ : ∃ r, 0 < r ∧ r ^ 2 = fm w w := ⟨√(fm w w), Real.sqrt_pos.2 q, Real.sq_sqrt q.le⟩
    have w1 : w.1 ≠ 0 := fun e => by
      simp only [fm, e] at q; linarith [mul_self_nonneg w.2.1, mul_self_nonneg w.2.2]
    obtain ⟨σ, s1, s2⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * w.1 := by
      rcases lt_or_gt_of_ne w1 with h | h
      · exact ⟨-1, by norm_num, by linarith⟩
      · exact ⟨1, by norm_num, by linarith⟩
    obtain ⟨O, hO⟩ := M.surj (σ * w.1 / r, σ * w.2.1 / r, σ * w.2.2 / r) (by
      have : fm (σ * w.1 / r, σ * w.2.1 / r, σ * w.2.2 / r) (σ * w.1 / r, σ * w.2.1 / r, σ * w.2.2 / r) =
          σ ^ 2 * fm w w / r ^ 2 := by simp only [fm]; ring
      rw [this, s1, ← r2]; field_simp) (div_pos s2 hr)
    have e : ∀ s, Real.cosh (d O (γ s)) = σ / r * k := fun s => by
      rw [M.dist, hO, ← hw s]; simp only [fm]; ring
    have e' : ∀ s, G.Cong O (γ s) O (γ 0) := fun s =>
      t.eq (d_eq_of_cosh ax Φ t (by rw [e, e]))
    refine ⟨_, Or.inl ⟨O, γ 0, fun h => ?_, rfl⟩, e'⟩
    obtain ⟨a, b, ne⟩ := u.move
    have z : ∀ s, γ s = O := fun s => by
      have := e' s; rw [h] at this; exact (ax.h3 _ _ _ this).symm
    exact ne ((z a).trans (z b).symm)

end Uniform

/-! ### The circle, the lines at a constant distance and L are uniform -/

section UniformConv

open Filter Topology

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
  (hS : G.SPar)
include ax t

/-- A line is uniform if the distances depend continuously on the difference of the parameters. -/
theorem uniform_of {γ : ℝ → P} {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ r s, Real.cosh (d (γ r) (γ s)) = g (s - r)) (mv : ∃ s, g s ≠ 1) : Uniform G γ := by
  have g0 : g 0 = 1 := by have := h 0 0; rw [dself ax Φ t, Real.cosh_zero, sub_self] at this; exact this.symm
  refine ⟨fun r s k => t.eq (d_eq_of_cosh ax Φ t (by rw [h, h]; congr 1; ring)), fun {U W} hUW => ?_, ?_⟩
  · have p := t.pos hUW
    have q := one_lt_cosh p
    obtain ⟨δ, d0, H⟩ := Metric.continuous_iff.1 hg 0 (Real.cosh (d U W) - 1) (by linarith)
    refine ⟨δ, d0, fun r s hrs => (le_iff_d ax Φ t).2 ?_⟩
    have k := H (s - r) (by rw [Real.dist_eq, sub_zero, abs_sub_comm]; exact hrs)
    rw [Real.dist_eq, g0, ← h, abs_lt] at k
    by_contra l
    have := cosh_mono p.le (not_le.1 l).le
    linarith [k.2]
  · obtain ⟨s, hs⟩ := mv
    refine ⟨0, s, fun e => hs ?_⟩
    have := h 0 s
    rw [e, dself ax Φ t, Real.cosh_zero, sub_zero] at this
    exact this.symm

omit ax t in
/-- The angle of a point of the circle. -/
theorem angle_exists {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ∃ θ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    have := sq_nonneg y
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by linarith [pow_two x]))
  have c := Real.cos_arccos hx.1 hx.2
  have s := Real.sin_arccos x
  rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs] at s
  rcases le_total 0 y with k | k
  · exact ⟨Real.arccos x, c, by rw [s, abs_of_nonneg k]⟩
  · exact ⟨-Real.arccos x, by rw [Real.cos_neg, c], by rw [Real.sin_neg, s, abs_of_nonpos k, neg_neg]⟩

include h9 hS

/-- **Each of these lines is uniform**: a point can run through all of it so that it slides in itself. -/
theorem kind_uniform {K : Set P} (h : IsCircle G K ∨ IsEquidist G K ∨ IsLLine G K) :
    ∃ γ, Uniform G γ ∧ Set.range γ = K := by
  -- a curve with given coordinates
  have run : ∀ {A B N : P} {V : P → ℝ × ℝ × ℝ} (_ : Model G d A B N V) (w : ℝ → ℝ × ℝ × ℝ)
      (_ : ∀ s, fm (w s) (w s) = 1) (_ : ∀ s, 0 < (w s).1), ∃ γ : ℝ → P, ∀ s, V (γ s) = w s := by
    intro A B N V M w h1 h2
    choose γ hγ using fun s => M.surj (w s) (h1 s) (h2 s)
    exact ⟨γ, hγ⟩
  have inj : ∀ {A B N : P} {V : P → ℝ × ℝ × ℝ} (_ : Model G d A B N V) {X Y : P}, V X = V Y → X = Y := by
    intro A B N V M X Y e
    by_contra k
    have := M.dist X Y
    rw [e, M.one] at this
    linarith [one_lt_cosh (t.pos k)]
  rcases h with ⟨O, R, hR, rfl⟩ | ⟨A, B, N, U, W, n, rfl⟩ | ⟨A, B, hAB, rfl⟩
  · -- the circle
    obtain ⟨N, nN⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hR.symm
    obtain ⟨V, M⟩ := model_exists ax h9 Φ t hS nN
    obtain ⟨eO, -⟩ := model_axis ax Φ t M hR.symm
    obtain ⟨S, hs⟩ : ∃ S, S = Real.sinh (d O R) := ⟨_, rfl⟩
    obtain ⟨C, hc⟩ : ∃ C, C = Real.cosh (d O R) := ⟨_, rfl⟩
    have S0 : 0 < S := by rw [hs]; exact trig_sinh_pos ax Φ t hR.symm
    have C0 : 0 < C := by rw [hc]; exact Real.cosh_pos _
    have CS : C ^ 2 = S ^ 2 + 1 := by rw [hc, hs]; exact Real.cosh_sq _
    obtain ⟨γ, hγ⟩ := run M (fun s => (C, S * Real.cos s, S * Real.sin s)) (fun s => by
      simp only [fm]; linear_combination CS - S ^ 2 * Real.sin_sq_add_cos_sq s) (fun _ => C0)
    refine ⟨γ, uniform_of ax Φ t (g := fun s => C ^ 2 - S ^ 2 * Real.cos s) ?_ (fun r s => ?_) ⟨Real.pi, ?_⟩, ?_⟩
    · exact continuous_const.sub (continuous_const.mul Real.continuous_cos)
    · rw [M.dist, hγ, hγ, Real.cos_sub]; simp only [fm]; ring
    · simp only [Real.cos_pi]
      have : 0 < S ^ 2 := by positivity
      intro k; linarith
    · ext X
      have mem : G.Cong O X O R ↔ (V X).1 = C := by
        have e : Real.cosh (d O X) = (V X).1 := by rw [M.dist, eO]; simp only [fm]; ring
        constructor
        · intro k; rw [← e, t.cong k, hc]
        · intro k; exact t.eq (d_eq_of_cosh ax Φ t (by rw [e, k, hc]))
      change X ∈ Set.range γ ↔ G.Cong O X O R
      rw [mem]
      constructor
      · rintro ⟨s, rfl⟩; rw [hγ]
      · intro k
        have o := M.one X
        simp only [fm, k] at o
        obtain ⟨θ, h1, h2⟩ := angle_exists (x := (V X).2.1 / S) (y := (V X).2.2 / S) (by
          rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
          linear_combination CS - o)
        refine ⟨θ, inj M ?_⟩
        rw [hγ]
        ext
        · exact k.symm
        · change S * Real.cos θ = _; rw [h1]; field_simp
        · change S * Real.sin θ = _; rw [h2]; field_simp
  · -- a line at a constant distance
    obtain ⟨V, M⟩ := model_exists ax h9 Φ t hS n
    obtain ⟨q, hq⟩ : ∃ q, q = d U W := ⟨_, rfl⟩
    have q0 : 0 ≤ q := by rw [hq]; exact dnn ax Φ t _ _
    have cq := Real.cosh_sq q
    have c0 := Real.cosh_pos q
    obtain ⟨γ, hγ⟩ := run M (fun s => (Real.cosh q * Real.cosh s, Real.cosh q * Real.sinh s, Real.sinh q))
      (fun s => by simp only [fm]; linear_combination Real.cosh q ^ 2 * Real.cosh_sq s + cq)
      (fun s => mul_pos c0 (Real.cosh_pos _))
    -- membership by coordinates
    have mem : ∀ X, (∃ H, IsFoot G A B H X ∧ G.Cong H X U W ∧ (X = H ∨ G.OS A B N X)) ↔
        ∃ ξ, V X = (Real.cosh q * Real.cosh ξ, Real.cosh q * Real.sinh ξ, Real.sinh q) := by
      intro X
      obtain ⟨ξ, η, co⟩ := M.ex X
      have eV := M.coord co
      obtain ⟨H, cH, p, -, r⟩ := id co
      constructor
      · rintro ⟨H', ⟨cH', p'⟩, e, s⟩
        have eH : H' = H := foot_one ax cH' cH p' p
        rw [eH] at e s
        have dq : d H X = q := by rw [t.cong e, hq]
        have : η = q := by
          rcases r with ⟨r1, r2⟩ | ⟨-, -, r3⟩ | ⟨r1, r2, r3⟩
          · rw [r1, ← dq, ← r2, dself ax Φ t]
          · rw [← r3, dq]
          · rcases s with s | s
            · rw [s, dself ax Φ t] at r3; linarith
            · exact absurd s (l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 r2)
        exact ⟨ξ, by rw [eV, this]⟩
      · rintro ⟨ζ, e⟩
        have : η = q := by rw [eV] at e; exact sinh_inj (congrArg (fun z => z.2.2) e)
        rw [this] at r
        refine ⟨H, ⟨cH, p⟩, ?_, ?_⟩
        · refine t.eq ?_
          rcases r with ⟨r1, r2⟩ | ⟨-, -, r3⟩ | ⟨r1, -, -⟩
          · rw [← hq, r1, ← r2, dself ax Φ t]
          · rw [r3, hq]
          · linarith
        · rcases r with ⟨-, r2⟩ | ⟨-, r2, -⟩ | ⟨r1, -, -⟩
          · exact Or.inl r2
          · exact Or.inr r2
          · linarith
    refine ⟨γ, uniform_of ax Φ t (g := fun s => Real.cosh q ^ 2 * Real.cosh s - Real.sinh q ^ 2) ?_
      (fun r s => ?_) ⟨1, ?_⟩, ?_⟩
    · exact (continuous_const.mul Real.continuous_cosh).sub continuous_const
    · rw [M.dist, hγ, hγ, Real.cosh_sub]; simp only [fm]; ring
    · have := mul_lt_mul_of_pos_left (one_lt_cosh one_pos) (show 0 < Real.cosh q ^ 2 by positivity)
      intro k; linarith
    · ext X
      refine Iff.trans ?_ (mem X).symm
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨s, hγ s⟩
      · rintro ⟨ξ, e⟩; exact ⟨ξ, inj M (by rw [hγ, e])⟩
  · -- L
    obtain ⟨N, nN⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAB
    obtain ⟨V, M⟩ := model_exists ax h9 Φ t hS nN
    obtain ⟨γ, hγ⟩ := run M (fun s => (1 + s ^ 2 / 2, s ^ 2 / 2, s))
      (fun s => by simp only [fm]; ring) (fun s => by positivity)
    refine ⟨γ, uniform_of ax Φ t (g := fun s => 1 + s ^ 2 / 2) ?_ (fun r s => ?_) ⟨1, by norm_num⟩, ?_⟩
    · exact continuous_const.add ((continuous_id.pow 2).div_const 2)
    · rw [M.dist, hγ, hγ]; simp only [fm]; ring
    · ext X
      refine Iff.trans ?_ (model_L ax h9 Φ t hS M hAB X).symm
      constructor
      · rintro ⟨s, rfl⟩; rw [hγ]; ring
      · intro e
        refine ⟨(V X).2.2, inj M ?_⟩
        rw [hγ]
        have o := M.one X
        simp only [fm] at o
        have a : (V X).1 = 1 + (V X).2.1 := by linarith
        rw [a] at o
        have b : (V X).2.1 = (V X).2.2 ^ 2 / 2 := by linear_combination 1 / 2 * o
        ext
        · change 1 + (V X).2.2 ^ 2 / 2 = _; rw [a, b]
        · exact b.symm
        · rfl

end UniformConv

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax hup hn

/-- **Bolyai, Appendix §32, V: the uniform lines of the plane.**  "Cum e praecedentibus facile ostendi
possit, praeter L, lineas circulares, ac rectae ||las, nullas in plano alias lineas uniformes dari."
A uniform line is one that slides along itself (`Uniform`).  In every plane of S
1. a uniform line lies on a circle, or on a line at a constant distance from a straight line (the
   straight line itself included), or on an L-line;
2. each of these is uniform: a point runs through the whole of it, so that it slides along itself. -/
theorem bolyai_32_uniform (hS : G.SPar) {P0 Q0 : P} (hPQ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs)
    (h9 : (G.planeG P0 Q0).A9) :
    (∀ {γ : ℝ → {X : P // G.Cong X P0 X Q0}}, Uniform (G.planeG P0 Q0) γ →
      ∃ K, (IsCircle (G.planeG P0 Q0) K ∨ IsEquidist (G.planeG P0 Q0) K ∨ IsLLine (G.planeG P0 Q0) K) ∧
        ∀ s, γ s ∈ K) ∧
    ∀ {K : Set {X : P // G.Cong X P0 X Q0}},
      IsCircle (G.planeG P0 Q0) K ∨ IsEquidist (G.planeG P0 Q0) K ∨ IsLLine (G.planeG P0 Q0) K →
      ∃ γ, Uniform (G.planeG P0 Q0) γ ∧ Set.range γ = K := by
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨L⟩ := lframe_exists ax hup hn hPQ Φ.nE
  obtain ⟨i, hi, -, H⟩ := L.s_plane ax hup hn hS
  obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
  exact ⟨fun u => uniform_kind axT h9 Φ t hT (fun X Y Z => by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (LFrame.len_tri ax hup hn (L.amFrame ax) _ _ _) hi.le) u,
    fun h => kind_uniform axT h9 Φ t hT h⟩

end LFrame

end Tarski
end Bolyai.Absolute
