import Bolyai.Quodnam
import Bolyai.Sine

/-!
# "Num Σ": every space Σ is ℝ³, so an absolute space is one of exactly two

`Quodnam.lean` proves that every space S is, point by point, the hyperboloid.  Here the other half:

* `pyth_sigma3`, `stewart`: the theorem of Pythagoras, and Stewart's, in space, for Σ;
* `cart`, `gap`, `gap_zero`: three coordinates; the square of a length is the sum of three squares;
* `space_Sigma_model`: a space Σ is ℝ³, with the same "between" and the same "equally far";
* `space_two`: a space with the axioms of Bolyai is ℝ³ or the hyperboloid, and not both, and
  Axiom XI alone says which.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

section SpaceSigma

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) (hS : ¬ G.SPar)
include ax

/-! ### The theorem of Pythagoras in space, and points that divide a segment -/

include hup hn hS in
/-- **a² + b² = c² in Σ**, for any right angle of space. -/
theorem pyth_sigma3 {W H Y : P} (p : G.Per W H Y) :
    F.len ax W Y ^ 2 = F.len ax W H ^ 2 + F.len ax H Y ^ 2 := by
  by_cases h1 : W = H
  · rw [h1, F.len_self ax]; ring
  by_cases h2 : H = Y
  · rw [← h2, F.len_self ax]; ring
  have n : ¬ G.Col W H Y := fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p k with e | e
    · exact h1 e
    · exact h2 e.symm
  obtain ⟨R, S, hRS, r1, r2, r3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn W H Y
  have nT : ¬ (G.planeG R S).Col ⟨W, r1⟩ ⟨H, r2⟩ ⟨Y, r3⟩ := n
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hRS nT
  obtain ⟨Φ⟩ := aframe_exists axT
  have hT : ¬ (G.planeG R S).SPar := fun h => hS (S_of_plane ax hup hRS h)
  have q := per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨W, r1⟩) (b := ⟨H, r2⟩) (c := ⟨Y, r3⟩) p
  have s1 := sin_len axT h9 Φ (LFrame.plane_isLen ax F) hT nT q
  have s2 := cos_len axT h9 Φ (LFrame.plane_isLen ax F) hT nT q
  beta_reduce at s1 s2
  rw [F.len_comm ax Y H] at s1
  rw [s1, s2]
  linear_combination -(F.len ax W Y ^ 2) * Real.sin_sq_add_cos_sq (Real.pi / 2 * ang axT Φ ⟨Y, r3⟩ ⟨W, r1⟩ ⟨H, r2⟩)

/-- Stewart's equation for a point x of the line ab, w between a and b. -/
theorem stewart_line {A W B X : P} (b : G.Bet A W B) (k : G.Col A B X) :
    (F.len ax A W + F.len ax W B) * F.len ax X W ^ 2 = F.len ax W B * F.len ax X A ^ 2 + F.len ax A W * F.len ax X B ^ 2 -
      F.len ax A W * F.len ax W B * (F.len ax A W + F.len ax W B) := by
  have tr := fun {A B C D : P} (h : G.Bet A B C) (h' : G.Bet A C D) => bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 h h'
  -- x beyond b
  have out : ∀ {A W B : P}, G.Bet A W B → G.Bet A B X →
      (F.len ax A W + F.len ax W B) * F.len ax X W ^ 2 = F.len ax W B * F.len ax X A ^ 2 + F.len ax A W * F.len ax X B ^ 2 -
        F.len ax A W * F.len ax W B * (F.len ax A W + F.len ax W B) := fun {A W B} b h => by
    have e1 := F.len_add ax h
    have e2 := F.len_add ax b
    have e3 := F.len_add ax (tr b h)
    rw [F.len_comm ax X W, F.len_comm ax X A, F.len_comm ax X B, e3, e1, e2]; ring
  -- x between w and b
  have inn : ∀ {A W B : P}, G.Bet A W B → G.Bet A X B → G.Bet A W X →
      (F.len ax A W + F.len ax W B) * F.len ax X W ^ 2 = F.len ax W B * F.len ax X A ^ 2 + F.len ax A W * F.len ax X B ^ 2 -
        F.len ax A W * F.len ax W B * (F.len ax A W + F.len ax W B) := fun {A W B} b h h' => by
    have e1 := F.len_add ax h'
    have e2 := F.len_add ax (tr h' h)
    rw [F.len_comm ax X W, F.len_comm ax X A, e1, e2]; ring
  have flip : ∀ {A W B : P}, (F.len ax B W + F.len ax W A) * F.len ax X W ^ 2 =
      F.len ax W A * F.len ax X B ^ 2 + F.len ax B W * F.len ax X A ^ 2 - F.len ax B W * F.len ax W A * (F.len ax B W + F.len ax W A) →
      (F.len ax A W + F.len ax W B) * F.len ax X W ^ 2 = F.len ax W B * F.len ax X A ^ 2 + F.len ax A W * F.len ax X B ^ 2 -
        F.len ax A W * F.len ax W B * (F.len ax A W + F.len ax W B) := fun {A W B} h => by
    rw [F.len_comm ax B W, F.len_comm ax W A] at h; linarith
  rcases k with k | k | k
  · exact out b k
  · have k' := bs ax k
    rcases l5_3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b k' with h | h
    · exact inn b k' h
    · exact flip (inn (bs ax b) k (tr h b |> bs ax))
  · exact flip (out (bs ax b) (bs ax k))

include hup hn hS in
/-- **Stewart's equation** in Σ, for any point x of space. -/
theorem stewart {A W B : P} (b : G.Bet A W B) (X : P) :
    (F.len ax A W + F.len ax W B) * F.len ax X W ^ 2 = F.len ax W B * F.len ax X A ^ 2 + F.len ax A W * F.len ax X B ^ 2 -
      F.len ax A W * F.len ax W B * (F.len ax A W + F.len ax W B) := by
  obtain ⟨H, cH, f⟩ := foot_ex ax X A B
  have p := fun {V} (k : G.Col A B V) => pyth_sigma3 ax hup hn F hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (f V k))
  have s := stewart_line ax F b cH
  rw [p (cll ax _ _), p (crr ax _ _), p (by cb ax b)]
  linear_combination s

/-! ### Three coordinates -/

/-- The coordinate along the unit segment oe. -/
noncomputable def cart (O E X : P) : ℝ := (F.len ax O X ^ 2 + 1 - F.len ax E X ^ 2) / 2

/-- The difference between the square of the length and the sum of the squares of the differences. -/
noncomputable def gap (O E1 E2 E3 X Y : P) : ℝ := F.len ax X Y ^ 2 - ((cart ax F O E1 X - cart ax F O E1 Y) ^ 2 +
  (cart ax F O E2 X - cart ax F O E2 Y) ^ 2 + (cart ax F O E3 X - cart ax F O E3 Y) ^ 2)

include hup hn hS in
theorem cart_bet (O E : P) {A W B : P} (b : G.Bet A W B) :
    (F.len ax A W + F.len ax W B) * cart ax F O E W = F.len ax W B * cart ax F O E A + F.len ax A W * cart ax F O E B := by
  have s1 := stewart ax hup hn F hS b O
  have s2 := stewart ax hup hn F hS b E
  simp only [cart]
  linear_combination (s1 - s2) / 2

theorem gap_comm (O E1 E2 E3 X Y : P) : gap ax F O E1 E2 E3 X Y = gap ax F O E1 E2 E3 Y X := by
  simp only [gap]; rw [F.len_comm ax X Y]; ring

include hup hn hS in
theorem gap_bet (O E1 E2 E3 Y : P) {A W B : P} (b : G.Bet A W B) :
    (F.len ax A W + F.len ax W B) ^ 2 * gap ax F O E1 E2 E3 W Y = (F.len ax A W + F.len ax W B) *
      (F.len ax W B * gap ax F O E1 E2 E3 A Y + F.len ax A W * gap ax F O E1 E2 E3 B Y) -
        F.len ax A W * F.len ax W B * gap ax F O E1 E2 E3 A B := by
  have s := stewart ax hup hn F hS b Y
  have c1 := cart_bet ax hup hn F hS O E1 b
  have c2 := cart_bet ax hup hn F hS O E2 b
  have c3 := cart_bet ax hup hn F hS O E3 b
  have e := F.len_add ax b
  simp only [gap]
  rw [F.len_comm ax W Y, F.len_comm ax A Y, F.len_comm ax B Y, e]
  generalize cart ax F O E1 W = w1 at *
  generalize cart ax F O E2 W = w2 at *
  generalize cart ax F O E3 W = w3 at *
  generalize cart ax F O E1 A = a1 at *
  generalize cart ax F O E2 A = a2 at *
  generalize cart ax F O E3 A = a3 at *
  generalize cart ax F O E1 B = b1 at *
  generalize cart ax F O E2 B = b2 at *
  generalize cart ax F O E3 B = b3 at *
  generalize cart ax F O E1 Y = y1 at *
  generalize cart ax F O E2 Y = y2 at *
  generalize cart ax F O E3 Y = y3 at *
  generalize F.len ax A W = u at *
  generalize F.len ax W B = w at *
  have key : ∀ {x a b y : ℝ}, (u + w) * x = w * a + u * b →
      (u + w) ^ 2 * (x - y) ^ 2 = (u + w) * (w * (a - y) ^ 2 + u * (b - y) ^ 2) - u * w * (a - b) ^ 2 := fun {x a b y} h => by
    have : (u + w) * (x - y) = w * (a - y) + u * (b - y) := by linear_combination h
    calc _ = ((u + w) * (x - y)) ^ 2 := by ring
      _ = _ := by rw [this]; ring
  linear_combination (u + w) * s - key (y := y1) c1 - key (y := y2) c2 - key (y := y3) c3

include hup hn hS in
/-- **The line through two points spreads the zeros.** -/
theorem gap_line {O E1 E2 E3 Y A B W : P} (hAB : A ≠ B) (k : G.Col A B W) (hA : gap ax F O E1 E2 E3 A Y = 0)
    (hB : gap ax F O E1 E2 E3 B Y = 0) (h : gap ax F O E1 E2 E3 A B = 0) : gap ax F O E1 E2 E3 W Y = 0 := by
  have g0 : ∀ X, gap ax F O E1 E2 E3 X X = 0 := fun X => by simp only [gap]; rw [F.len_self ax]; ring
  -- b between a and w
  have beyond : ∀ {A B : P}, A ≠ B → G.Bet A B W → gap ax F O E1 E2 E3 A Y = 0 → gap ax F O E1 E2 E3 B Y = 0 →
      gap ax F O E1 E2 E3 A B = 0 → gap ax F O E1 E2 E3 W Y = 0 := fun {A B} hAB b hA hB h => by
    have p := F.len_pos ax hAB
    have q := F.len_nonneg ax B W
    have s1 := gap_bet ax hup hn F hS O E1 E2 E3 A b
    have s2 := gap_bet ax hup hn F hS O E1 E2 E3 Y b
    rw [gap_comm ax F O E1 E2 E3 B A, h, g0, gap_comm ax F O E1 E2 E3 W A] at s1
    have k1 : gap ax F O E1 E2 E3 A W = 0 := by
      have : F.len ax A B ^ 2 * gap ax F O E1 E2 E3 A W = 0 := by linear_combination -s1
      exact (mul_eq_zero.1 this).resolve_left (pow_pos p 2).ne'
    rw [hA, hB, k1] at s2
    have : (F.len ax A B + F.len ax B W) * F.len ax A B * gap ax F O E1 E2 E3 W Y = 0 := by linear_combination -s2
    exact (mul_eq_zero.1 this).resolve_left (mul_pos (by linarith) p).ne'
  rcases k with b | b | b
  · exact beyond hAB b hA hB h
  · have s := gap_bet ax hup hn F hS O E1 E2 E3 Y (bs ax b)
    have p := F.len_pos ax hAB
    rw [F.len_add ax (bs ax b)] at p
    rw [hA, hB, h] at s
    simp only [mul_zero, add_zero, sub_zero] at s
    exact (mul_eq_zero.1 s).resolve_left (pow_pos p 2).ne'
  · exact beyond hAB.symm (bs ax b) hB hA (by rw [gap_comm]; exact h)

include hup hn hS in
theorem cart_mid (O E : P) {M X Y : P} (m : G.Midpoint M X Y) : cart ax F O E X + cart ax F O E Y = 2 * cart ax F O E M := by
  by_cases h : X = Y
  · have b := m.1
    rw [← h] at b ⊢
    rw [ax.h6 _ _ b]; ring
  have s := cart_bet ax hup hn F hS O E m.1
  have e := F.len_cong ax m.2
  have p := F.len_pos ax h
  rw [F.len_add ax m.1] at p
  rw [← e] at s p
  refine mul_left_cancel₀ (show F.len ax X M ≠ 0 by intro k; rw [k] at p; linarith) ?_
  linear_combination -s

include hup hn hS in
/-- Every multiple of a unit point is a point. -/
theorem cart_smul {O E : P} (l : F.len ax O E = 1) (a : ℝ) :
    ∃ W, ∀ U, F.len ax O U = 1 → cart ax F O U W = a * cart ax F O U E := by
  have o0 : ∀ U, F.len ax O U = 1 → cart ax F O U O = 0 := fun U h => by
    simp only [cart]; rw [F.len_self ax, F.len_comm ax U O, h]; ring
  have pos : ∀ {E}, F.len ax O E = 1 → ∀ {a : ℝ}, 0 < a → ∃ W, ∀ U, F.len ax O U = 1 → cart ax F O U W = a * cart ax F O U E := by
    intro E l a ha
    have hOE : O ≠ E := fun e => by rw [← e, F.len_self ax] at l; exact zero_ne_one l
    obtain ⟨W, o, lW⟩ := ray_len ax F hOE ha
    refine ⟨W, fun U hU => ?_⟩
    rcases o.2.2 with b | b
    · have s := cart_bet ax hup hn F hS O U b
      have e := F.len_add ax b
      rw [← e, l, o0 U hU, lW] at s
      linarith
    · have s := cart_bet ax hup hn F hS O U b
      have e := F.len_add ax b
      rw [← e, l, o0 U hU, lW] at s
      linarith
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨E', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O E
    have l' : F.len ax O E' = 1 := by rw [← F.len_cong ax m.2, F.len_comm ax E O, l]
    obtain ⟨W, k⟩ := pos l' (show 0 < -a by linarith)
    refine ⟨W, fun U hU => ?_⟩
    have s := cart_mid ax hup hn F hS O U m
    rw [o0 U hU] at s
    rw [k U hU]; linear_combination -a * s
  · exact ⟨O, fun U hU => by rw [o0 U hU, h, zero_mul]⟩
  · exact pos l h

include hup hn hS in
/-- The sum of two points is a point. -/
theorem cart_sum (O X Y : P) : ∃ Z, ∀ U, F.len ax O U = 1 → cart ax F O U Z = cart ax F O U X + cart ax F O U Y := by
  obtain ⟨M, m⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 X Y
  obtain ⟨Z, m'⟩ := reflect_exists ax.h1 ax.h2 ax.h4 M O
  refine ⟨Z, fun U hU => ?_⟩
  have s1 := cart_mid ax hup hn F hS O U m
  have s2 := cart_mid ax hup hn F hS O U m'
  have o0 : cart ax F O U O = 0 := by simp only [cart]; rw [F.len_self ax, F.len_comm ax U O, hU]; ring
  linarith

/-- **Four points span space by lines**: a set of points q that holds the whole line of any two of its points with
g(a, b) = 0 is all of space, if it holds o, e₁, e₂, e₃, and g(a, b) = 0 between any point of q and these four. -/
theorem span4 {q : P → Prop} {g : P → P → Prop} {O E1 E2 E3 P0 Q0 : P} (hPQ : P0 ≠ Q0)
    (hup : G.Upper3) (hn : G.Normal3)
    (rO : G.Cong O P0 O Q0) (r1 : G.Cong E1 P0 E1 Q0) (r2 : G.Cong E2 P0 E2 Q0) (n : ¬ G.Col O E1 E2) (r3 : ¬ G.Cong E3 P0 E3 Q0)
    (hO : q O) (h1 : q E1) (h2 : q E2) (h3 : q E3) (gO : ∀ {X}, q X → g O X) (g2 : ∀ {X}, q X → g E2 X)
    (g3 : ∀ {X}, q X → g E3 X)
    (line : ∀ {A B W}, A ≠ B → G.Col A B W → g A B → q A → q B → q W)
    (gline : ∀ {A B W Y}, A ≠ B → G.Col A B W → g A B → g A Y → g B Y → g W Y) (X : P) : q X := by
  have nO1 := (ncne ax n).1
  have nO2 := (ncne ax n).2.1
  have nO3 : O ≠ E3 := fun e => r3 (by rw [← e]; exact rO)
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ (u := ⟨O, rO⟩) (v := ⟨E1, r1⟩) (w := ⟨E2, r2⟩) n
  -- a point across, on the line through e
  have across : ∀ {E T X : P}, q E → q T → g E T → E ≠ T → G.Bet E T X → q X := fun hE hT h ne b =>
    line ne (Or.inl b) h hE hT
  -- the plane
  have plane : ∀ X, G.Cong X P0 X Q0 → q X := fun X rX => by
    by_cases k : G.Col O E1 X
    · exact line nO1 k (gO h1) hO h1
    obtain ⟨E', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O E2
    have hE' : E' ≠ O := fun e => nO2 (by have := m.2; rw [e] at this; exact (ax.h3 _ _ _ (by cg ax this)))
    have cE' : G.Col O E2 E' := by cb ax m.1
    have qE' : q E' := line nO2 cE' (gO h2) hO h2
    have nE' : ¬ G.Col O E1 E' := fun k => n (c3 ax hE'.symm (cll ax _ _) (by cp ax k) (by cp ax cE'))
    have rE' := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cE' nO2 rO r2
    have side : ∀ {E}, q E → (∀ {T}, q T → g E T) → G.TS O E1 E X → q X := fun {E} hE hg ts => by
      obtain ⟨nE, -, T, cT, bT⟩ := ts
      have qT : q T := line nO1 (by cp ax cT) (gO h1) hO h1
      exact across hE qT (hg qT) (fun e => nE (by rw [e]; exact cT)) bT
    have ts' : G.TS O E1 E2 E' := ⟨by intro k; exact n (by cp ax k), by intro k; exact nE' (by cp ax k), O, cll ax _ _, m.1⟩
    by_cases s : G.TS O E1 E2 X
    · exact side h2 g2 s
    · have os : G.OS O E1 E2 X := by
        have nT2 : ¬ (G.planeG P0 Q0).Col ⟨O, rO⟩ ⟨E1, r1⟩ ⟨E2, r2⟩ := n
        have nTX : ¬ (G.planeG P0 Q0).Col ⟨O, rO⟩ ⟨E1, r1⟩ ⟨X, rX⟩ := k
        rcases ts_or_os axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 nT2 nTX with h | h
        · obtain ⟨a, b, T, c, d⟩ := h
          exact absurd ⟨a, b, T.1, c, d⟩ s
        · exact LFrame.os_of_T h
      refine side qE' (fun {T} hT => gline nO2 cE' (gO h2) (gO hT) (g2 hT)) ?_
      have := l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ts' os
      obtain ⟨a, b, T, c, d⟩ := this
      exact ⟨b, a, T, c, bs ax d⟩
  -- space
  by_cases rX : G.Cong X P0 X Q0
  · exact plane X rX
  obtain ⟨E', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O E3
  have hE' : E' ≠ O := fun e => nO3 (by have := m.2; rw [e] at this; exact (ax.h3 _ _ _ (by cg ax this)))
  have cE' : G.Col O E3 E' := by cb ax m.1
  have qE' : q E' := line nO3 cE' (gO h3) hO h3
  have rE' : ¬ G.Cong E' P0 E' Q0 := fun k => r3 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by cp ax cE') hE'.symm rO k)
  have side : ∀ {E}, q E → (∀ {T}, q T → g E T) → G.TSP P0 Q0 E X → q X := fun {E} hE hg ts => by
    obtain ⟨nE, -, T, cT, bT⟩ := ts
    have qT : q T := plane T cT
    exact across hE qT (hg qT) (fun e => nE (by rw [e]; exact cT)) bT
  have ts' : G.TSP P0 Q0 E3 E' := ⟨r3, rE', O, rO, m.1⟩
  by_cases s : G.TSP P0 Q0 E' X
  · exact side qE' (fun {T} hT => gline nO3 cE' (gO h3) (gO hT) (g3 hT)) s
  · exact side h3 g3 ((tsp_parity ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ rO r1 r2 n rX ts').2 s)

include hup hn hS in
/-- **The square of any length is the sum of three squares.** -/
theorem gap_zero {O E1 E2 E3 P0 Q0 : P} (hPQ : P0 ≠ Q0)
    (rO : G.Cong O P0 O Q0) (r1 : G.Cong E1 P0 E1 Q0) (r2 : G.Cong E2 P0 E2 Q0) (n : ¬ G.Col O E1 E2) (r3 : ¬ G.Cong E3 P0 E3 Q0)
    (l1 : F.len ax O E1 = 1) (l2 : F.len ax O E2 = 1) (l3 : F.len ax O E3 = 1) (p12 : G.Per E1 O E2) (p13 : G.Per E1 O E3)
    (p23 : G.Per E2 O E3) (X Y : P) : gap ax F O E1 E2 E3 X Y = 0 := by
  have py := fun {A B C} (p : G.Per A B C) => pyth_sigma3 ax hup hn F hS p
  have e12 := py p12
  have e13 := py p13
  have e23 := py p23
  have k1 := F.len_comm ax E1 O
  have k2 := F.len_comm ax E2 O
  have k3 := F.len_comm ax E3 O
  have k21 := F.len_comm ax E2 E1
  have k31 := F.len_comm ax E3 E1
  have k32 := F.len_comm ax E3 E2
  rw [k1, l1, l2] at e12
  rw [k1, l1, l3] at e13
  rw [k2, l2, l3] at e23
  have s := fun X => F.len_self ax X
  have base : ∀ {A}, A = O ∨ A = E1 ∨ A = E2 ∨ A = E3 → ∀ {B}, B = O ∨ B = E1 ∨ B = E2 ∨ B = E3 → gap ax F O E1 E2 E3 A B = 0 := by
    rintro A (rfl | rfl | rfl | rfl) B (rfl | rfl | rfl | rfl) <;>
      simp only [gap, cart, k1, k2, k3, k21, k31, k32, l1, l2, l3, e12, e13, e23, s] <;> norm_num
  -- first the distances from the four points
  let K : P → Prop := fun X => gap ax F O E1 E2 E3 O X = 0 ∧ gap ax F O E1 E2 E3 E1 X = 0 ∧ gap ax F O E1 E2 E3 E2 X = 0 ∧
    gap ax F O E1 E2 E3 E3 X = 0
  have gl := fun {Y A B W : P} (hAB : A ≠ B) (k : G.Col A B W) (h : gap ax F O E1 E2 E3 A B = 0) (hA : gap ax F O E1 E2 E3 A Y = 0)
    (hB : gap ax F O E1 E2 E3 B Y = 0) => gap_line ax hup hn F hS hAB k hA hB h
  have sy := fun {X Y} (h : gap ax F O E1 E2 E3 X Y = 0) => (gap_comm ax F O E1 E2 E3 Y X).trans h
  have hK : ∀ X, K X := by
    refine span4 ax (q := K) (g := fun X Y => gap ax F O E1 E2 E3 X Y = 0) hPQ hup hn rO r1 r2 n r3 ?_ ?_ ?_ ?_
      (fun h => h.1) (fun h => h.2.2.1) (fun h => h.2.2.2) ?_ gl
    · exact ⟨base (by simp) (by simp), base (by simp) (by simp), base (by simp) (by simp), base (by simp) (by simp)⟩
    · exact ⟨base (by simp) (by simp), base (by simp) (by simp), base (by simp) (by simp), base (by simp) (by simp)⟩
    · exact ⟨base (by simp) (by simp), base (by simp) (by simp), base (by simp) (by simp), base (by simp) (by simp)⟩
    · exact ⟨base (by simp) (by simp), base (by simp) (by simp), base (by simp) (by simp), base (by simp) (by simp)⟩
    · intro A B W hAB k h hA hB
      exact ⟨sy (gl hAB k h (sy hA.1) (sy hB.1)), sy (gl hAB k h (sy hA.2.1) (sy hB.2.1)),
        sy (gl hAB k h (sy hA.2.2.1) (sy hB.2.2.1)), sy (gl hAB k h (sy hA.2.2.2) (sy hB.2.2.2))⟩
  -- then all distances
  refine span4 ax (q := fun X => gap ax F O E1 E2 E3 X Y = 0) (g := fun X Y => gap ax F O E1 E2 E3 X Y = 0) hPQ hup hn
    rO r1 r2 n r3 (hK Y).1 (hK Y).2.1 (hK Y).2.2.1 (hK Y).2.2.2 (fun {X} _ => (hK X).1)
    (fun {X} _ => (hK X).2.2.1) (fun {X} _ => (hK X).2.2.2) (fun hAB k h hA hB => gl hAB k h hA hB) gl X

end SpaceSigma

/-- **Every space Σ is ℝ³**, point by point. -/
theorem space_Sigma_model {P : Type*} {G : Tarski P} (h : G.IsAbsolute3) (hS : ¬ G.SPar) : ∃ φ : P ≃ E3,
    (∀ X Y Z W, G.Cong X Y Z W ↔ euclid3.Cong (φ X) (φ Y) (φ Z) (φ W)) ∧
      ∀ X Y Z, G.Bet X Y Z ↔ euclid3.Bet (φ X) (φ Y) (φ Z) := by
  have ax : G.Abs := IsAbsolute3.abs h
  have aT : euclid3.Abs := IsAbsolute3.abs euclid3_absolute3
  have hn := h.normal3
  have hup := h.upper3
  -- a length
  obtain ⟨O, A, N, n1, n2, n3⟩ := ax.h8
  have n0 : ¬ G.Col O A N := fun k => by
    rcases k with k | k | k
    · exact n1 k
    · exact n2 k
    · exact n3 k
  have hOA := (ncne ax n0).1
  obtain ⟨Φ⟩ := aframe_exists ax
  let F : G.Frame := ⟨Φ.Ap, Φ.O, Φ.A0, bs ax Φ.bA, Φ.hAp, (ncne ax Φ.nE).1⟩
  -- three perpendicular units
  have unit : ∀ {X : P}, X ≠ O → ∃ E, F.len ax O E = 1 ∧ E ≠ O ∧ ∀ {B}, G.Per B O X → G.Per B O E := fun {X} hX => by
    obtain ⟨E, o, l⟩ := ray_len ax F hX.symm one_pos
    refine ⟨E, l, o.1, fun p => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hX ?_)⟩
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    cp ax this
  obtain ⟨U1, l1, m1, -⟩ := unit hOA.symm
  obtain ⟨X2, hX2, p2, -⟩ := hn O U1 U1
  obtain ⟨U2, l2, m2, q2⟩ := unit hX2
  have p12 := q2 p2
  have n : ¬ G.Col O U1 U2 := fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p12 (by cp ax k) with e | e
    · exact m1 e
    · exact m2 e
  obtain ⟨X3, hX3, p3, p3'⟩ := hn O U1 U2
  obtain ⟨U3, l3, m3, q3⟩ := unit hX3
  have p13 := q3 p3
  have p23 := q3 p3'
  obtain ⟨P0, Q0, hPQ, rO, r1, r2⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O U1 U2
  have r3 := normal_off ax (normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ rO r1 r2 (fun k => n (by cp ax k)) m3 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p13) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p23)) m3
  have key := gap_zero ax hup hn F hS hPQ rO r1 r2 n r3 l1 l2 l3 p12 p13 p23
  let ψ : P → E3 := fun X => ⟨cart ax F O U1 X, cart ax F O U2 X, cart ax F O U3 X⟩
  have dist : ∀ X Y, F.len ax X Y ^ 2 = ((ψ X).x - (ψ Y).x) ^ 2 + ((ψ X).y - (ψ Y).y) ^ 2 + ((ψ X).z - (ψ Y).z) ^ 2 := fun X Y => by
    have := key X Y
    simp only [gap] at this
    simp only [ψ]; linarith
  have inj : Function.Injective ψ := fun X Y e => by
    by_contra k
    have := dist X Y
    rw [e] at this
    linarith [pow_pos (F.len_pos ax k) 2]
  have k12 := pyth_sigma3 ax hup hn F hS p12
  have k13 := pyth_sigma3 ax hup hn F hS p13
  have k23 := pyth_sigma3 ax hup hn F hS p23
  rw [F.len_comm ax U1 O, l1, l2] at k12
  rw [F.len_comm ax U1 O, l1, l3] at k13
  rw [F.len_comm ax U2 O, l2, l3] at k23
  have sur : Function.Surjective ψ := fun p => by
    obtain ⟨W1, w1⟩ := cart_smul ax hup hn F hS l1 p.x
    obtain ⟨W2, w2⟩ := cart_smul ax hup hn F hS l2 p.y
    obtain ⟨W3, w3⟩ := cart_smul ax hup hn F hS l3 p.z
    obtain ⟨Z, z⟩ := cart_sum ax hup hn F hS O W1 W2
    obtain ⟨X, x⟩ := cart_sum ax hup hn F hS O Z W3
    refine ⟨X, E3.ext ?_ ?_ ?_⟩
    · change cart ax F O U1 X = _
      rw [x _ l1, z _ l1, w1 _ l1, w2 _ l1, w3 _ l1]
      simp only [cart, l1, l2, l3, F.len_self ax, k12, k13]; ring
    · change cart ax F O U2 X = _
      rw [x _ l2, z _ l2, w1 _ l2, w2 _ l2, w3 _ l2]
      simp only [cart, l1, l2, l3, F.len_self ax, F.len_comm ax U2 U1, k12, k23]; ring
    · change cart ax F O U3 X = _
      rw [x _ l3, z _ l3, w1 _ l3, w2 _ l3, w3 _ l3]
      simp only [cart, l1, l2, l3, F.len_self ax, F.len_comm ax U3 U1, F.len_comm ax U3 U2, k13, k23]; ring
  have cong : ∀ X Y Z W, G.Cong X Y Z W ↔ euclid3.Cong (ψ X) (ψ Y) (ψ Z) (ψ W) := fun X Y Z W => by
    change _ ↔ ((ψ X).x - (ψ Y).x) ^ 2 + ((ψ X).y - (ψ Y).y) ^ 2 + ((ψ X).z - (ψ Y).z) ^ 2 =
      ((ψ Z).x - (ψ W).x) ^ 2 + ((ψ Z).y - (ψ W).y) ^ 2 + ((ψ Z).z - (ψ W).z) ^ 2
    rw [← dist, ← dist, F.cong_iff_len_eq ax]
    exact (sq_eq_sq₀ (F.len_nonneg ax _ _) (F.len_nonneg ax _ _)).symm
  have fwd : ∀ {X Y Z}, G.Bet X Y Z → euclid3.Bet (ψ X) (ψ Y) (ψ Z) := fun {X Y Z} b => by
    by_cases e : X = Z
    · rw [← e] at b ⊢
      rw [← ax.h6 _ _ b]; exact betr aT _ _
    have a0 := F.len_nonneg ax X Y
    have b0 := F.len_nonneg ax Y Z
    have p := F.len_pos ax e
    rw [F.len_add ax b] at p
    have c := fun U => cart_bet ax hup hn F hS O U b
    refine ⟨F.len ax X Y / (F.len ax X Y + F.len ax Y Z), by positivity, (div_le_one p).2 (by linarith), ?_, ?_, ?_⟩
    · refine mul_left_cancel₀ p.ne' ?_
      change _ * cart ax F O U1 Y = _ * (cart ax F O U1 X + _ * (cart ax F O U1 Z - cart ax F O U1 X))
      rw [c]; field_simp; ring
    · refine mul_left_cancel₀ p.ne' ?_
      change _ * cart ax F O U2 Y = _ * (cart ax F O U2 X + _ * (cart ax F O U2 Z - cart ax F O U2 X))
      rw [c]; field_simp; ring
    · refine mul_left_cancel₀ p.ne' ?_
      change _ * cart ax F O U3 Y = _ * (cart ax F O U3 X + _ * (cart ax F O U3 Z - cart ax F O U3 X))
      rw [c]; field_simp; ring
  exact ⟨Equiv.ofBijective ψ ⟨inj, sur⟩, cong, fun _ _ _ => ⟨fwd, bet_back ax aT inj (fun h => (cong _ _ _ _).1 h) fwd⟩⟩

/-- Two geometries are **the same**: there is a one-to-one map between them that keeps "equally far" and "between". -/
def SameAs {P Q : Type*} (G : Tarski P) (T : Tarski Q) : Prop :=
  ∃ φ : P ≃ Q, (∀ X Y Z W, G.Cong X Y Z W ↔ T.Cong (φ X) (φ Y) (φ Z) (φ W)) ∧
    ∀ X Y Z, G.Bet X Y Z ↔ T.Bet (φ X) (φ Y) (φ Z)

theorem SameAs.symm {P Q : Type*} {G : Tarski P} {T : Tarski Q} (h : SameAs G T) : SameAs T G := by
  obtain ⟨φ, a, b⟩ := h
  exact ⟨φ.symm, fun X Y Z W => by rw [a]; simp, fun X Y Z => by rw [b]; simp⟩

theorem SameAs.trans {P Q R : Type*} {G : Tarski P} {T : Tarski Q} {U : Tarski R} (h : SameAs G T) (h' : SameAs T U) :
    SameAs G U := by
  obtain ⟨φ, a, b⟩ := h
  obtain ⟨χ, a', b'⟩ := h'
  exact ⟨φ.trans χ, fun X Y Z W => by rw [a, a']; rfl, fun X Y Z => by rw [b, b']; rfl⟩

/-- Axiom XI speaks of "between" only, so it passes from one to the other. -/
theorem SameAs.a10 {P Q : Type*} {G : Tarski P} {T : Tarski Q} (h : SameAs G T) (hG : G.A10) : T.A10 := by
  obtain ⟨φ, -, b⟩ := h
  have k := fun X Y Z => (b (φ.symm X) (φ.symm Y) (φ.symm Z)).trans (by simp : _ ↔ T.Bet X Y Z)
  intro A B C D E h1 h2 h3
  obtain ⟨X, Y, a1, a2, a3⟩ := hG _ _ _ _ _ ((k _ _ _).2 h1) ((k _ _ _).2 h2) (fun e => h3 (φ.symm.injective e))
  refine ⟨φ X, φ Y, ?_, ?_, ?_⟩
  · have := (b _ _ _).1 a1; simpa using this
  · have := (b _ _ _).1 a2; simpa using this
  · have := (b _ _ _).1 a3; simpa using this

theorem IsAbsolute3.is_R3 {P : Type*} {G : Tarski P} (h : G.IsAbsolute3) (k : G.A10) : SameAs G euclid3 :=
  space_Sigma_model h ((axiomXI_iff (IsAbsolute3.abs h) h.upper3 h.normal3).1 k)

theorem IsAbsolute3.is_hyper {P : Type*} {G : Tarski P} (h : G.IsAbsolute3) (k : ¬ G.A10) : SameAs G hyper3 :=
  space_S_model h (by
    by_contra n
    exact k ((axiomXI_iff (IsAbsolute3.abs h) h.upper3 h.normal3).2 n))

/-- **"Num Σ, aut aliquod (et quodnam) S sit"**, answered as far as it can be.  Let a space satisfy the axioms that Bolyai
assumes in Σ and in S.
1. It is, point by point, ℝ³ or the hyperboloid, and not both: ℝ³ if it is Σ (if Axiom XI holds in it), the hyperboloid if it is S.
2. Two such spaces are the same if and only if Axiom XI holds in both or in neither. -/
theorem space_two {P : Type*} {G : Tarski P} (h : G.IsAbsolute3) :
    (G.A10 ↔ SameAs G euclid3) ∧ (¬ G.A10 ↔ SameAs G hyper3) ∧ ¬ (SameAs G euclid3 ∧ SameAs G hyper3) ∧
      ∀ {Q : Type*} {T : Tarski Q}, T.IsAbsolute3 → (SameAs G T ↔ (G.A10 ↔ T.A10)) := by
  have nH : ¬ hyper3.A10 := fun k => (axiomXI_iff (IsAbsolute3.abs hyper3_absolute3) hyper3_upper3 hyper3_normal3).1 k hyper3_S
  have c1 : G.A10 ↔ SameAs G euclid3 := ⟨h.is_R3, fun s => s.symm.a10 euclid3_a10⟩
  have c2 : ¬ G.A10 ↔ SameAs G hyper3 := ⟨h.is_hyper, fun s k => nH (s.a10 k)⟩
  refine ⟨c1, c2, fun k => c2.2 k.2 (c1.2 k.1), fun {Q T} h' => ⟨fun s => ⟨s.a10, s.symm.a10⟩, fun k => ?_⟩⟩
  by_cases a : G.A10
  · exact (h.is_R3 a).trans (h'.is_R3 (k.1 a)).symm
  · exact (h.is_hyper a).trans (h'.is_hyper fun b => a (k.2 b)).symm

end Tarski
end Bolyai.Absolute
