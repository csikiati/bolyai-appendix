import Bolyai.Midline

/-!
# The sphere and the solids of revolution (§32, VI and VII)

`LFrame.bolyai_32_round`: in S, with ○r the circumference of the circle of radius r,
* ○r = πi(e^{r/i} − e^{−r/i}), as the limit of the inscribed regular polygons (`circ_value`);
* a segment of the sphere of radius x, up to the angle u from its pole, has the area
  (1 − cos u) p² : 2π with p = ○x, which is π · fc², fc the arc of the L-line from the pole to the
  edge; the whole sphere has the area p² : π;
* the ball has the volume ½πi³(e^{2x/i} − e^{−2x/i}) − 2πi²x;
* the line at the distance q from ab = p describes about ab the area ½πip(e^{2q/i} − e^{−2q/i}),
  and the figure between them the volume ¼πi²p(e^{q/i} − e^{−q/i})², as the Errata have it.

Area and volume are taken by their properties.  A surface of revolution is cut into bands
(`IsBand`): bands add up, and a narrow band is nearly its width times the circle it runs along.  A
solid is cut into rings (`IsRing`): rings add up, and a thin ring is nearly its cross-section times
its circle.  Such areas and volumes exist (`sphere_band`, `sphere_ring`, `tube_band`, `tube_ring`),
and they are determined by these properties (`band_unique`, `ring_unique`).  No integral is used.

* `pol_chord`, `pol_dist`: the chord between two angles, and the distance from the axis.
* `tube_along`, `tube_up`: the same for the points at the distance r from a line.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Real estimates for bands and rings -/

theorem neg_le_sin_half {d : ℝ} (hd : 0 ≤ d) : -(d / 2) ≤ Real.sin (d / 2) := by
  by_cases h : d / 2 ≤ Real.pi
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ d / 2 by linarith) h
    linarith
  · linarith [Real.neg_one_le_sin (d / 2), Real.two_le_pi, not_le.1 h]

theorem cos_ge {d : ℝ} (hd : 0 ≤ d) : 1 - d ^ 2 / 2 ≤ Real.cos d := by
  have h := Real.cos_two_mul (d / 2)
  have h2 := Real.sin_sq_add_cos_sq (d / 2)
  rw [show 2 * (d / 2) = d by ring] at h
  have a := sin_le_self (show 0 ≤ d / 2 by linarith)
  have c : Real.sin (d / 2) ^ 2 ≤ (d / 2) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (show 0 ≤ d / 2 by linarith), abs_le]
    refine ⟨?_, a⟩
    exact neg_le_sin_half hd
  linarith

/-- The half chord y of a small angle 2d: sinh y = S sin d makes y nearly Sd. -/
theorem half_chord_near {S y d η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hS : 0 ≤ S) (hy : 0 ≤ y)
    (hd : 0 ≤ d) (e : Real.sinh y = S * Real.sin d) (h1 : S * d ≤ η / (1 + η)) (h2 : d ≤ η) :
    |y - S * d| ≤ 2 * η * (S * d) ∧ y ≤ S * d ∧ 1 - η ≤ Real.cos d := by
  have a1 : y ≤ S * d := by
    have := mul_le_mul_of_nonneg_left (sin_le_self hd) hS
    have := self_le_sinh hy
    linarith
  have a2 := mul_le_mul_of_nonneg_left (cosh_near hη hy (_root_.le_trans a1 h1)) hy
  have a3 := sinh_le_mul_cosh hy
  have a4 : 1 - η ≤ Real.cos d := by
    have := cos_ge hd
    have q := mul_le_mul h2 (_root_.le_trans h2 hη1) hd hη.le
    linarith
  have a5 := mul_le_mul_of_nonneg_left (mul_cos_le_sin hd (by linarith)) hS
  have a6 := mul_le_mul_of_nonneg_left a4 (mul_nonneg hS hd)
  have a7 := mul_le_mul_of_nonneg_left a1 hη.le
  exact ⟨by rw [abs_le]; constructor <;> linarith, a1, a4⟩

/-- The band of a circle between the angles φ and φ + 2d, against its chord times its circle. -/
theorem zone_near {S y d φ η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hS : 0 ≤ S) (hy : 0 ≤ y)
    (hd : 0 ≤ d) (e : Real.sinh y = S * Real.sin d) (h1 : S * d ≤ η / (1 + η)) (h2 : d ≤ η) :
    |S * (Real.sin (φ + d) * Real.sin d) - y * Real.sin φ| ≤ 5 * η * (S * d) := by
  obtain ⟨n1, -, n2⟩ := half_chord_near hη hη1 hS hy hd e h1 h2
  have s1 := Real.abs_sin_le_one φ
  have c1 := Real.abs_cos_le_one φ
  have sd0 : Real.sin d ≤ d := sin_le_self hd
  have sd1 : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith [Real.two_le_pi])
  have sd2 : d * (1 - η) ≤ Real.sin d :=
    _root_.le_trans (mul_le_mul_of_nonneg_left n2 hd) (mul_cos_le_sin hd (by linarith))
  have cd := Real.cos_le_one d
  -- sin (φ + d) sin d − d sin φ
  have k : Real.sin (φ + d) * Real.sin d - d * Real.sin φ =
      Real.sin φ * (Real.cos d * Real.sin d - d) + Real.cos φ * (Real.sin d * Real.sin d) := by
    rw [Real.sin_add]; ring
  have k1 : |Real.cos d * Real.sin d - d| ≤ 2 * η * d := by
    have b1 := mul_le_mul n2 sd2 (mul_nonneg hd (by linarith)) (by linarith)
    have b2 := mul_le_mul_of_nonneg_right cd sd1
    have b3 : 0 ≤ d * (η * η) := by positivity
    rw [abs_le]; constructor <;> linarith [mul_nonneg hη.le hd]
  have k2 : |Real.sin d * Real.sin d| ≤ η * d := by
    rw [abs_of_nonneg (mul_nonneg sd1 sd1)]
    have := mul_le_mul (_root_.le_trans sd0 h2) sd0 sd1 hη.le
    linarith
  have p1 : |Real.sin φ * (Real.cos d * Real.sin d - d)| ≤ 2 * η * d := by
    rw [abs_mul]
    have := mul_le_mul s1 k1 (abs_nonneg _) zero_le_one
    linarith
  have p2 : |Real.cos φ * (Real.sin d * Real.sin d)| ≤ η * d := by
    rw [abs_mul]
    have := mul_le_mul c1 k2 (abs_nonneg _) zero_le_one
    linarith
  have p3 : |(S * d - y) * Real.sin φ| ≤ 2 * η * (S * d) := by
    rw [abs_mul, abs_sub_comm]
    have := mul_le_mul n1 s1 (abs_nonneg _) (by positivity)
    linarith
  have S1 : S * (Real.sin (φ + d) * Real.sin d) - y * Real.sin φ =
      S * (Real.sin φ * (Real.cos d * Real.sin d - d)) + S * (Real.cos φ * (Real.sin d * Real.sin d)) +
        (S * d - y) * Real.sin φ := by
    rw [← mul_add, ← k]; ring
  rw [S1]
  rw [abs_le] at p1 p2 p3
  have q1 := mul_le_mul_of_nonneg_left p1.1 hS
  have q2 := mul_le_mul_of_nonneg_left p1.2 hS
  have q3 := mul_le_mul_of_nonneg_left p2.1 hS
  have q4 := mul_le_mul_of_nonneg_left p2.2 hS
  rw [abs_le]; constructor <;> linarith [p3.1, p3.2]

/-- The thin shell: cosh² − 1 = sinh². -/
theorem shell_near {i u v ε : ℝ} (hi : 0 < i) (hu : 0 ≤ u) (huv : u ≤ v) (hε : 0 < ε)
    (h : 2 * ((v - u) / i) ≤ ε / (1 + ε)) :
    |solidF i v - v - (solidF i u - u) - Real.sinh (u / i) ^ 2 * (v - u)| ≤
      ε * (Real.cosh (u / i) ^ 2 * (v - u)) := by
  have := solidF_near hi hu huv hε h
  rw [Real.sinh_sq]
  have e : solidF i v - v - (solidF i u - u) - (Real.cosh (u / i) ^ 2 - 1) * (v - u) =
      solidF i v - solidF i u - Real.cosh (u / i) ^ 2 * (v - u) := by ring
  rw [e]; exact this

/-- The thin layer around an axis: ½i(sinh² v − sinh² u) is nearly sinh u cosh u (v − u). -/
theorem coat_near {i u v ε : ℝ} (hi : 0 < i) (hu : 0 ≤ u) (huv : u ≤ v) (hε : 0 < ε)
    (h : 2 * ((v - u) / i) ≤ ε / (1 + ε)) :
    |i / 2 * (Real.sinh (v / i) ^ 2 - Real.sinh (u / i) ^ 2) -
      Real.sinh (u / i) * Real.cosh (u / i) * (v - u)| ≤ ε * (Real.cosh (u / i) ^ 2 * (v - u)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = u / i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (v - u) / i := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have w0 : 0 ≤ w := by rw [hw]; exact div_nonneg (by linarith) hi.le
  have ew : v - u = i * w := by rw [hw]; field_simp
  have ev : v / i = a + w := by rw [ha, hw]; ring
  rw [← hw] at h
  rw [← ha, ev, ew]
  have C := Real.cosh_pos a
  have S0 := sinh_nn a0
  have SC := (Real.sinh_lt_cosh a).le
  have s0 := sinh_nn w0
  have c1 := cosh_ge w
  have sl := self_le_sinh w0
  have E := exp_near hε h
  have E2 : Real.exp (2 * w) = Real.exp w * Real.exp w := by rw [← Real.exp_add]; ring_nf
  have ew' := Real.cosh_add_sinh w
  have su : Real.sinh w * Real.exp w ≤ w * (1 + ε) := by
    have a1 := sinh_le_mul_cosh w0
    have a2 := mul_le_mul_of_nonneg_left (show Real.cosh w ≤ Real.exp w by linarith) w0
    have a3 := mul_le_mul_of_nonneg_right (_root_.le_trans a1 a2) (Real.exp_pos w).le
    have a4 := mul_le_mul_of_nonneg_left E w0
    rw [E2] at a4; linarith
  have key : i / 2 * (Real.sinh (a + w) ^ 2 - Real.sinh a ^ 2) - Real.sinh a * Real.cosh a * (i * w) =
      i * (Real.sinh a * Real.cosh a * (Real.sinh w * Real.cosh w - w)) +
        i / 2 * ((Real.cosh a ^ 2 + Real.sinh a ^ 2) * Real.sinh w ^ 2) := by
    have e1 := Real.cosh_sq w
    rw [Real.sinh_add, show (Real.sinh a * Real.cosh w + Real.cosh a * Real.sinh w) ^ 2 =
      Real.sinh a ^ 2 * Real.cosh w ^ 2 + 2 * (Real.sinh a * Real.cosh a * (Real.sinh w * Real.cosh w)) +
        Real.cosh a ^ 2 * Real.sinh w ^ 2 by ring, e1]
    ring
  have b0 : 0 ≤ Real.sinh w * Real.cosh w - w := by
    have := mul_le_mul_of_nonneg_left c1 s0
    linarith
  have b1 : Real.sinh a * Real.cosh a ≤ Real.cosh a ^ 2 := by
    have := mul_le_mul_of_nonneg_right SC C.le
    linarith [pow_two (Real.cosh a)]
  have b2 : Real.cosh a ^ 2 + Real.sinh a ^ 2 ≤ 2 * Real.cosh a ^ 2 := by
    linarith [Real.cosh_sq a]
  have c2 := mul_le_mul_of_nonneg_right b1 b0
  have c3 := mul_le_mul_of_nonneg_right b2 (sq_nonneg (Real.sinh w))
  have c4 : Real.sinh w * Real.cosh w - w + Real.sinh w ^ 2 ≤ ε * w := by
    rw [← ew'] at su; linarith [pow_two (Real.sinh w)]
  have c5 := mul_le_mul_of_nonneg_left c4 (sq_nonneg (Real.cosh a))
  have c6 := mul_le_mul_of_nonneg_left c5 hi.le
  have c7 := mul_le_mul_of_nonneg_left c2 hi.le
  have c8 := mul_le_mul_of_nonneg_left c3 (half_pos hi).le
  rw [key, abs_of_nonneg (add_nonneg (mul_nonneg hi.le (mul_nonneg (mul_nonneg S0 C.le) b0))
    (mul_nonneg (half_pos hi).le (mul_nonneg (by positivity) (sq_nonneg _))))]
  linarith

/-! ### Adding up thin parts -/

/-- An additive function of the interval, at most K times the length on short intervals, is at most K
times the length. -/
theorem bound_add {D : ℝ → ℝ → ℝ} {b K δ : ℝ} (hδ : 0 < δ)
    (add : ∀ {u v w : ℝ}, 0 ≤ u → u < v → v < w → w ≤ b → D u w = D u v + D v w)
    (thin : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ b → v - u < δ → |D u v| ≤ K * (v - u))
    {s : ℝ} (hs : 0 < s) (hsb : s ≤ b) : |D 0 s| ≤ K * s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (s / δ)
  have n0 : (0 : ℝ) < n := _root_.lt_trans (div_pos hs hδ) hn
  have s0 : 0 < s / n := div_pos hs n0
  have s1 : s / n < δ := by rw [div_lt_iff₀ n0]; rw [div_lt_iff₀ hδ] at hn; linarith
  have en : (n : ℝ) * (s / n) = s := by field_simp
  have le : ∀ j : ℕ, j ≤ n → (j : ℝ) * (s / n) ≤ b := fun j hj => by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj
    have := mul_le_mul_of_nonneg_right this s0.le
    linarith
  have ind : ∀ k : ℕ, k + 1 ≤ n → |D 0 ((k + 1 : ℕ) * (s / n))| ≤ K * ((k + 1 : ℕ) * (s / n)) := by
    intro k
    induction k with
    | zero =>
      intro h
      have := thin le_rfl (v := (0 + 1 : ℕ) * (s / n)) (by simpa using s0) (le _ h) (by simpa using s1)
      simpa using this
    | succ k ih =>
      intro h
      have I := ih (by omega)
      have k0 : (0 : ℝ) < (k + 1 : ℕ) * (s / n) := by positivity
      have st : ((k + 1 + 1 : ℕ) : ℝ) * (s / n) = (k + 1 : ℕ) * (s / n) + s / n := by push_cast; ring
      have lt : ((k + 1 : ℕ) : ℝ) * (s / n) < (k + 1 + 1 : ℕ) * (s / n) := by rw [st]; linarith
      have J := thin k0.le lt (le _ h) (by rw [st]; linarith)
      rw [add le_rfl k0 lt (le _ h)]
      rw [abs_le] at I J ⊢
      constructor <;> linarith [I.1, I.2, J.1, J.2]
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by
    have : n ≠ 0 := fun h => by rw [h] at n0; simp at n0
    omega⟩
  have := ind k (by omega)
  rw [← hk, en] at this
  exact this

theorem zero_of_small {x c : ℝ} (hc : 0 < c) (h : ∀ ε : ℝ, 0 < ε → |x| ≤ ε * c) : x = 0 := by
  by_contra hne
  have p := abs_pos.2 hne
  have := h (|x| / (2 * c)) (by positivity)
  have e : |x| / (2 * c) * c = |x| / 2 := by field_simp
  rw [e] at this; linarith

/-! ### Bands and rings around an axis -/

/-- h is the foot of the perpendicular from x to the line uv (h = x if x is on it). -/
def IsFoot (T : Tarski P) (U V H X : P) : Prop :=
  T.Col U V H ∧ ∀ W, T.Col U V W → T.Per W H X

/-- **The area of a surface of revolution, by bands.**  A curve in a half-plane beside the axis uv is
given by the positions `At s x`: x is the point of the curve at s, for 0 ≤ s ≤ b.  It turns about uv,
and B s t is the area of the band that the piece from s to t describes; o h x is the circle that x
describes about its foot h on the axis.
* `add`: bands add up;
* `thin`: a narrow band is nearly its width times the circle it runs along: the error is as small as we
  please compared with the step t − s. -/
structure IsBand (T : Tarski P) (U V : P) (l o : P → P → ℝ) (At : ℝ → P → Prop) (b : ℝ)
    (B : ℝ → ℝ → ℝ) : Prop where
  add : ∀ {s t u : ℝ}, 0 ≤ s → s < t → t < u → u ≤ b → B s u = B s t + B t u
  thin : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ b → t - s < δ →
    ∀ {X Y H : P}, At s X → At t Y → IsFoot T U V H X → |B s t - l X Y * o H X| ≤ ε * (t - s)

/-- **The volume of a solid of revolution, by rings.**  A figure in a half-plane beside the axis uv is
covered by two families of lines that cross at right angles: `At r s x` says that x is the point where
the lines r and s meet, 0 ≤ r ≤ a, 0 ≤ s ≤ b.  V r r' s t is the volume of the ring that the cell
between r and r', s and t describes about uv.
* `addr`, `adds`: rings add up in both directions;
* `thin`: a thin ring is nearly its cross-section, the product of the sides of the cell, times the circle
  it runs along: the error is as small as we please compared with the steps. -/
structure IsRing (T : Tarski P) (U V : P) (l o : P → P → ℝ) (At : ℝ → ℝ → P → Prop) (a b : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  addr : ∀ {r r' r'' s t : ℝ}, 0 ≤ r → r < r' → r' < r'' → r'' ≤ a → 0 ≤ s → s < t → t ≤ b →
    R r r'' s t = R r r' s t + R r' r'' s t
  adds : ∀ {r r' s t u : ℝ}, 0 ≤ r → r < r' → r' ≤ a → 0 ≤ s → s < t → t < u → u ≤ b →
    R r r' s u = R r r' s t + R r r' t u
  thin : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {r r' s t : ℝ}, 0 ≤ r → r < r' → r' ≤ a → r' - r < δ →
    0 ≤ s → s < t → t ≤ b → t - s < δ → ∀ {X X' Y H : P}, At r s X → At r' s X' → At r t Y →
      IsFoot T U V H X → |R r r' s t - l X X' * l X Y * o H X| ≤ ε * ((r' - r) * (t - s))

/-- The area of a band is determined by its properties. -/
theorem band_unique (ax : G.Abs) {U V : P} {l o : P → P → ℝ} {At : ℝ → P → Prop} {b : ℝ}
    (ex : ∀ {s : ℝ}, 0 ≤ s → s ≤ b → ∃ X, At s X) {B B' : ℝ → ℝ → ℝ} (h : IsBand G U V l o At b B)
    (h' : IsBand G U V l o At b B') {s : ℝ} (hs : 0 < s) (hsb : s ≤ b) : B 0 s = B' 0 s := by
  have k := zero_of_small (x := B 0 s - B' 0 s) (c := 2 * s) (by linarith) (fun ε hε => by
    obtain ⟨δ, d0, H⟩ := h.thin ε hε
    obtain ⟨δ', d0', H'⟩ := h'.thin ε hε
    have r := bound_add (D := fun s t => B s t - B' s t) (b := b) (K := 2 * ε) (lt_min d0 d0')
      (fun h1 h2 h3 h4 => by simp only [h.add h1 h2 h3 h4, h'.add h1 h2 h3 h4]; ring)
      (fun {u v} h1 h2 h3 h4 => by
        obtain ⟨X, hX⟩ := ex h1 (by linarith)
        obtain ⟨Y, hY⟩ := ex (show 0 ≤ v by linarith) h3
        obtain ⟨F, cF, pF⟩ := foot_ex ax X U V
        obtain ⟨h5, h6⟩ := lt_min_iff.1 h4
        have a := H h1 h2 h3 h5 hX hY ⟨cF, pF⟩
        have a' := H' h1 h2 h3 h6 hX hY ⟨cF, pF⟩
        rw [abs_le] at a a' ⊢
        constructor <;> linarith [a.1, a.2, a'.1, a'.2]) hs hsb
    linarith)
  linarith

/-- The volume of a ring is determined by its properties. -/
theorem ring_unique (ax : G.Abs) {U V : P} {l o : P → P → ℝ} {At : ℝ → ℝ → P → Prop} {a b : ℝ}
    (ex : ∀ {r s : ℝ}, 0 ≤ r → r ≤ a → 0 ≤ s → s ≤ b → ∃ X, At r s X)
    {R R' : ℝ → ℝ → ℝ → ℝ → ℝ} (h : IsRing G U V l o At a b R) (h' : IsRing G U V l o At a b R')
    {r s : ℝ} (hr : 0 < r) (hra : r ≤ a) (hs : 0 < s) (hsb : s ≤ b) : R 0 r 0 s = R' 0 r 0 s := by
  have k := zero_of_small (x := R 0 r 0 s - R' 0 r 0 s) (c := 2 * s * r) (by positivity) (fun ε hε => by
    obtain ⟨δ, d0, H⟩ := h.thin ε hε
    obtain ⟨δ', d0', H'⟩ := h'.thin ε hε
    have m0 := lt_min d0 d0'
    have q := bound_add (D := fun r r' => R r r' 0 s - R' r r' 0 s) (b := a) (K := 2 * ε * s) m0
      (fun h1 h2 h3 h4 => by
        simp only [h.addr h1 h2 h3 h4 le_rfl hs hsb, h'.addr h1 h2 h3 h4 le_rfl hs hsb]; ring)
      (fun {u u'} g1 g2 g3 g4 => by
        obtain ⟨g5, g6⟩ := lt_min_iff.1 g4
        have q := bound_add (D := fun s t => R u u' s t - R' u u' s t) (b := b)
          (K := 2 * ε * (u' - u)) m0
          (fun h1 h2 h3 h4 => by
            simp only [h.adds g1 g2 g3 h1 h2 h3 h4, h'.adds g1 g2 g3 h1 h2 h3 h4]; ring)
          (fun {v w} h1 h2 h3 h4 => by
            obtain ⟨X, hX⟩ := ex g1 (by linarith) h1 (by linarith)
            obtain ⟨X', hX'⟩ := ex (show 0 ≤ u' by linarith) g3 h1 (by linarith)
            obtain ⟨Y, hY⟩ := ex g1 (by linarith) (show 0 ≤ w by linarith) h3
            obtain ⟨F, cF, pF⟩ := foot_ex ax X U V
            obtain ⟨h5, h6⟩ := lt_min_iff.1 h4
            have a := H g1 g2 g3 g5 h1 h2 h3 h5 hX hX' hY ⟨cF, pF⟩
            have a' := H' g1 g2 g3 g6 h1 h2 h3 h6 hX hX' hY ⟨cF, pF⟩
            rw [abs_le] at a a' ⊢
            constructor <;> linarith [a.1, a.2, a'.1, a'.2]) hs hsb
        linarith) hr hra
    linarith)
  linarith

/-! ### Positions on a circle and on a tube -/

/-- **x at the distance r from a, at the angle φ from the ray au** (0 ≤ φ ≤ π, in radians), on n's side
of the axis au. -/
def AtPol (T : Tarski P) (α : P → P → P → ℝ) (l : P → P → ℝ) (A U N : P) (r φ : ℝ) (X : P) : Prop :=
  l A X = r ∧ (X = A ∨ (φ = 0 ∧ T.Out A X U) ∨ (φ = Real.pi ∧ X ≠ A ∧ T.Bet X A U) ∨
    (T.OS A U N X ∧ Real.pi / 2 * α U A X = φ))

/-- **x at the distance r from the line ab, over the point of the ray ab at the distance s from a**, on
n's side. -/
def AtTube (T : Tarski P) (l : P → P → ℝ) (A B N : P) (r s : ℝ) (X : P) : Prop :=
  ∃ H, T.OnRay A B H ∧ l A H = s ∧ (∀ W, T.Col A B W → T.Per W H X) ∧ l H X = r ∧
    (X = H ∨ T.OS A B N X)

section TrigLen

variable (ax : G.Abs) {α : P → P → P → ℝ} {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
  (t : Trig G α (fun X Y => l X Y / i))
include hi t

include ax in
theorem tself (A : P) : l A A = 0 := by
  have h := t.add (betr ax A A)
  have h' : l A A / i = 0 := by linarith
  exact (div_eq_zero_iff.1 h').resolve_right hi.ne'

theorem tpos {A B : P} (h : A ≠ B) : 0 < l A B := by
  have := mul_pos (t.pos h) hi
  rwa [div_mul_cancel₀ _ hi.ne'] at this

theorem teq {A B : P} (h : l A B = 0) : A = B := by
  by_contra k
  linarith [tpos hi t k]

theorem tadd {A B C : P} (b : G.Bet A B C) : l A C = l A B + l B C := by
  have h : l A C / i = l A B / i + l B C / i := t.add b
  rwa [← add_div, div_left_inj₀ hi.ne'] at h

theorem tcong {A B C D : P} : G.Cong A B C D ↔ l A B = l C D :=
  ⟨fun h => (div_left_inj₀ hi.ne').1 (t.cong h), fun h => t.eq (by rw [h])⟩

include ax in
theorem tcomm (A B : P) : l A B = l B A := (tcong hi t).1 (ax.h1 A B)

include ax in
theorem tnn (A B : P) : 0 ≤ l A B := by
  by_cases h : A = B
  · rw [h, tself ax hi t]
  · exact (tpos hi t h).le

end TrigLen

section Positions

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i))
include ax hi t

include h9

omit hi in
/-- The base of an isosceles triangle: sinh ½xy = sinh r · sin of half the angle. -/
theorem iso_chord (hS : G.SPar) {A X Y : P} {r : ℝ} (n : ¬ G.Col X A Y) (eX : l A X = r)
    (eY : l A Y = r) :
    Real.sinh (l X Y / i / 2) = Real.sinh (r / i) * Real.sin (Real.pi / 2 * ang ax Φ X A Y / 2) := by
  have c : G.Cong A X A Y := t.eq (by rw [eX, eY])
  obtain ⟨M, mM⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 X Y
  have hXY := (ncne ax n).2.1
  have hMX : M ≠ X := fun e => hXY (by rw [e] at mM; exact ax.h3 _ _ _ (by have := mM.2; cg ax this))
  have nM : ¬ G.Col A M X := fun k => n (c3 ax hMX.symm (cll ax _ _) (by cp ax k) (by cb ax mM.1))
  have pM : G.Per A M X := ⟨Y, mM, c⟩
  obtain ⟨-, a1, -⟩ := iso_of_right ax h9 Φ (defect_isArea ax h9 Φ hS) nM mM c
  have s := trig_sin ax h9 Φ t hS nM pM
  have e1 : l X Y / i = l X M / i + l X M / i := by
    have a := t.add mM.1
    have b : l X M / i = l M Y / i := t.cong mM.2
    rw [a, ← b]
  simp only [eX] at s
  rw [e1, add_self_div_two, s, a1, show Real.pi / 2 * (2 * ang ax Φ X A M) / 2 =
    Real.pi / 2 * ang ax Φ X A M by ring]
  ring

/-- The chord between two positions at one distance r: sinh ½xy = sinh r · sin ½(ψ − φ). -/
theorem pol_chord (hS : G.SPar) {A U N X Y : P} {r φ ψ : ℝ} (hr : 0 ≤ r)
    (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ ≤ Real.pi) (pX : AtPol G (ang ax Φ) l A U N r φ X)
    (pY : AtPol G (ang ax Φ) l A U N r ψ Y) :
    Real.sinh (l X Y / i / 2) = Real.sinh (r / i) * Real.sin ((ψ - φ) / 2) := by
  have pi0 := Real.pi_pos
  obtain ⟨eX, dX⟩ := pX
  obtain ⟨eY, dY⟩ := pY
  rcases eq_or_lt_of_le hr with e | hr
  · rw [← e] at eX eY
    rw [← teq hi t eX, ← teq hi t eY, tself ax hi t A, ← e]; simp
  have hX : X ≠ A := fun e => by rw [e, tself ax hi t A] at eX; linarith
  have hY : Y ≠ A := fun e => by rw [e, tself ax hi t A] at eY; linarith
  have reg : ∀ {Z : P} {χ : ℝ}, G.OS A U N Z → Real.pi / 2 * ang ax Φ U A Z = χ →
      ¬ G.Col A U Z ∧ 0 < χ ∧ χ < Real.pi := fun {Z χ} o e => by
    obtain ⟨_, -, k⟩ := o
    have a := Φ.ameas_pos ax h9 k.1
    have b := Φ.ameas_lt_two ax h9 k.1
    refine ⟨k.1, by rw [← e]; exact mul_pos (half_pos pi0) a, ?_⟩
    have := mul_lt_mul_of_pos_left b (half_pos pi0)
    rw [← e]; simp only [ang]; linarith
  have key : ∀ {θ : ℝ}, ¬ G.Col X A Y → Real.pi / 2 * ang ax Φ X A Y = θ →
      Real.sinh (l X Y / i / 2) = Real.sinh (r / i) * Real.sin (θ / 2) := fun n e => by
    rw [iso_chord ax h9 Φ t hS n eX eY, e]
  rcases dX.resolve_left hX with ⟨eφ, oX⟩ | ⟨eφ, -, -⟩ | ⟨oX, aX⟩
  · have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
    rcases dY.resolve_left hY with ⟨eψ, -⟩ | ⟨eψ, -, bY⟩ | ⟨oY, aY⟩
    · linarith
    · have b := bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm oX) (bs ax bY)
      rw [tadd hi t b, tcomm ax hi t X A, eX, eY, eφ, eψ, sub_zero, Real.sin_pi_div_two, mul_one]
      congr 1; ring
    · obtain ⟨nY, -, -⟩ := reg oY aY
      have a := ang_out ax Φ (X := U) (Y := A) (Z := Y) (X' := X) (Z' := Y) nY oX (orefl ax hY)
      exact key (fun k => nY (c3 ax hX.symm (cll ax _ _) (by cp ax cX) (by cp ax k)))
        (by rw [← a, aY, eφ, sub_zero])
  · linarith
  · obtain ⟨nX, p1, p2⟩ := reg oX aX
    rcases dY.resolve_left hY with ⟨eψ, -⟩ | ⟨eψ, -, bY⟩ | ⟨oY, aY⟩
    · linarith
    · have s := Φ.ameas_supp ax h9 (A := U) (B := A) (C := X) (D := Y) nX (bs ax bY) hY
      refine key (fun k => nX (c3 ax hY.symm (cll ax _ _) (by cb ax bY) (by cp ax k))) ?_
      rw [eψ, ← aX]; simp only [ang] at *
      rw [show AFrame.ameas ax Φ X A Y = 2 - AFrame.ameas ax Φ U A X by linarith]; ring
    · obtain ⟨nY, -, -⟩ := reg oY aY
      obtain ⟨a, n, -⟩ := ang_between ax h9 Φ (O := A) (H := U) (N := X) (R := Y) nX nY
        (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oX) oY) (by
          have := mul_pos (half_pos pi0) (half_pos pi0)
          refine lt_of_mul_lt_mul_left (a := Real.pi / 2) ?_ (half_pos pi0).le
          rw [aX, aY]; exact h1)
      exact key (fun k => n (by cp ax k)) (by rw [← aX, ← aY, a]; ring)

/-- The distance of a position from the axis: sinh hx = sinh r · sin φ. -/
theorem pol_dist (hS : G.SPar) {A U N X H : P} (hAU : A ≠ U) {r φ : ℝ}
    (pX : AtPol G (ang ax Φ) l A U N r φ X) (f : IsFoot G A U H X) :
    Real.sinh (l H X / i) = Real.sinh (r / i) * Real.sin φ := by
  obtain ⟨eX, dX⟩ := pX
  have on : G.Col A U X → l H X = 0 := fun k => by
    have e : H = X := foot_one ax f.1 k f.2 (fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W X)
    rw [e, tself ax hi t]
  rcases dX with e | ⟨eφ, oX⟩ | ⟨eφ, -, bX⟩ | ⟨oX, aX⟩
  · rw [on (by rw [e]; exact cll ax _ _), ← eX, e, tself ax hi t]; simp
  · have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
    rw [on (by cp ax cX), eφ]; simp
  · rw [on (by cb ax bX), eφ]; simp
  · have nX : ¬ G.Col A U X := by obtain ⟨_, -, k⟩ := oX; exact k.1
    have hAX := (ncne ax nX).2.1
    by_cases h : H = A
    · have r1 := ang_right ax h9 Φ (X := U) (Y := A) (Z := X) (by rw [← h]; exact f.2 U (crr ax _ _))
        hAU.symm hAX.symm
      rw [h, eX, ← aX, r1, mul_one, Real.sin_pi_div_two, mul_one]
    · have n : ¬ G.Col A H X := fun k => nX (c3 ax (Ne.symm h) (cll ax _ _) (by have := f.1; cp ax this) k)
      have s := trig_sin ax h9 Φ t hS n (f.2 A (cll ax _ _))
      have c1 := ang_comm ax Φ (X := X) (Y := A) (Z := H) (fun k => n (by cp ax k))
      rw [tcomm ax hi t H X, s, eX, c1, ← aX]
      suffices e : Real.sin (Real.pi / 2 * ang ax Φ H A X) = Real.sin (Real.pi / 2 * ang ax Φ U A X) by
        rw [e]; ring
      rcases bet_or_out ax.h3 ax.h4 ax.h6 ax.h7 h hAU.symm (show G.Col H A U by have := f.1; cp ax this) with b | o
      · have s := Φ.ameas_supp ax h9 (A := U) (B := A) (C := X) (D := H) nX (bs ax b) h
        have c2 := ang_comm ax Φ (X := X) (Y := A) (Z := H) (fun k => n (by cp ax k))
        simp only [ang] at *
        rw [← c2, show AFrame.ameas ax Φ X A H = 2 - AFrame.ameas ax Φ U A X by linarith,
          show Real.pi / 2 * (2 - AFrame.ameas ax Φ U A X) =
            Real.pi - Real.pi / 2 * AFrame.ameas ax Φ U A X by ring, Real.sin_pi_sub]
      · rw [ang_out ax Φ (X := U) (Y := A) (Z := X) (X' := H) (Z' := X) nX o (orefl ax hAX.symm)]

/-- Two positions at one angle are on one ray. -/
theorem pol_ray {A U N X X' : P} (hAU : A ≠ U) {r r' φ : ℝ} (hr : 0 ≤ r) (hrr : r < r')
    (pX : AtPol G (ang ax Φ) l A U N r φ X) (pX' : AtPol G (ang ax Φ) l A U N r' φ X') :
    l X X' = r' - r := by
  have pi0 := Real.pi_pos
  obtain ⟨eX, dX⟩ := pX
  obtain ⟨eY, dY⟩ := pX'
  rcases eq_or_lt_of_le hr with e | hr
  · rw [← e] at eX
    rw [← teq hi t eX, eY, ← e, sub_zero]
  have hX : X ≠ A := fun e => by rw [e, tself ax hi t A] at eX; linarith
  have hY : X' ≠ A := fun e => by rw [e, tself ax hi t A] at eY; linarith
  have reg : ∀ {Z : P} {χ : ℝ}, G.OS A U N Z → Real.pi / 2 * ang ax Φ U A Z = χ →
      ¬ G.Col A U Z ∧ 0 < χ ∧ χ < Real.pi := fun {Z χ} o e => by
    obtain ⟨_, -, k⟩ := o
    have a := Φ.ameas_pos ax h9 k.1
    have b := Φ.ameas_lt_two ax h9 k.1
    refine ⟨k.1, by rw [← e]; exact mul_pos (half_pos pi0) a, ?_⟩
    have := mul_lt_mul_of_pos_left b (half_pos pi0)
    rw [← e]; simp only [ang]; linarith
  have o : G.Out A X X' := by
    rcases dX.resolve_left hX with ⟨eφ, oX⟩ | ⟨eφ, -, bX⟩ | ⟨oX, aX⟩
    · rcases dY.resolve_left hY with ⟨-, oY⟩ | ⟨e, -, -⟩ | ⟨oY, aY⟩
      · exact out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oX (out_symm oY)
      · linarith
      · linarith [(reg oY aY).2.1]
    · rcases dY.resolve_left hY with ⟨e, -⟩ | ⟨-, -, bY⟩ | ⟨oY, aY⟩
      · linarith
      · exact out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hX hY hAU.symm bX bY
      · linarith [(reg oY aY).2.2]
    · obtain ⟨nX, p1, p2⟩ := reg oX aX
      rcases dY.resolve_left hY with ⟨e, -⟩ | ⟨e, -, -⟩ | ⟨oY, aY⟩
      · linarith
      · linarith
      · obtain ⟨nY, -, -⟩ := reg oY aY
        have k : G.CongA U A X U A X' := (Φ.conga_iff_ameas_eq ax h9 nX nY).2
          (mul_left_cancel₀ (half_pos pi0).ne' (aX.trans aY.symm))
        exact conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 k (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oX) oY)
  rcases o.2.2 with b | b
  · have := tadd hi t b; linarith
  · have := tadd hi t b
    linarith [tnn ax hi t X' X]

/-- There is a point at every position. -/
theorem pol_exists {A U N : P} (n : ¬ G.Col A U N) {r φ : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ φ)
    (h1 : φ ≤ Real.pi) : ∃ X, AtPol G (ang ax Φ) l A U N r φ X := by
  have pi0 := Real.pi_pos
  have hAU := (ncne ax n).1
  rcases eq_or_lt_of_le hr with e | hr
  · exact ⟨A, by rw [tself ax hi t, e], Or.inl rfl⟩
  have lay : ∀ {Z : P}, A ≠ Z → ∃ X, G.Out A X Z ∧ l A X = r := fun h => by
    obtain ⟨X, o, e⟩ := t.lay h (div_pos hr hi)
    exact ⟨X, o, (div_left_inj₀ hi.ne').1 e⟩
  rcases eq_or_lt_of_le h0 with e | h0
  · obtain ⟨X, o, l⟩ := lay hAU
    exact ⟨X, l, Or.inr (Or.inl ⟨e.symm, o⟩)⟩
  rcases eq_or_lt_of_le h1 with e | h1
  · obtain ⟨U', b, hU'⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 U A
    obtain ⟨X, o, l⟩ := lay hU'
    exact ⟨X, l, Or.inr (Or.inr (Or.inl ⟨e, o.1, bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm o) (bs ax b)⟩))⟩
  · obtain ⟨Z, nZ, eZ⟩ := Φ.ameas_surj ax h9 (x := φ / (Real.pi / 2)) (by positivity)
      (by rw [div_lt_iff₀ (half_pos pi0)]; linarith)
    obtain ⟨Y, k, oY⟩ := l11_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ hAU.symm (Pp := N) n
    have nY : ¬ G.Col A U Y := by obtain ⟨_, k, -⟩ := oY; exact k.1
    obtain ⟨X, o, lX⟩ := lay (ncne ax nY).2.1
    have e1 := Φ.ameas_conga ax nZ k
    have e2 := ang_out ax Φ (X := U) (Y := A) (Z := Y) (X' := U) (Z' := X) nY (orefl ax hAU.symm) o
    refine ⟨X, lX, Or.inr (Or.inr (Or.inr ⟨os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oY) (cll ax _ _) (out_symm o), ?_⟩))⟩
    rw [← e2]; simp only [ang]
    rw [← e1, eZ]; field_simp

/-! ### The tube -/

omit h9 hi t in
theorem tube_foot {A B N X H : P} {r s : ℝ} (pX : AtTube G l A B N r s X) (f : IsFoot G A B H X) :
    G.OnRay A B H ∧ l A H = s ∧ l H X = r ∧ (X = H ∨ G.OS A B N X) := by
  obtain ⟨H', o, e, p, e2, d⟩ := pX
  have cH : G.Col A B H' := by
    rcases o with k | k
    · rw [k]; exact cll ax _ _
    · have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 k; cp ax this
  have k := foot_one ax cH f.1 p f.2
  rw [← k]; exact ⟨o, e, e2, d⟩

omit h9 in
/-- Two positions over one point are on one perpendicular. -/
theorem tube_up (h9 : G.A9) {A B N X X' : P} (hAB : A ≠ B) {r r' s : ℝ} (hr : 0 ≤ r) (hrr : r < r')
    (pX : AtTube G l A B N r s X) (pX' : AtTube G l A B N r' s X') : l X X' = r' - r := by
  obtain ⟨H, cH, p⟩ := foot_ex ax X A B
  obtain ⟨H', cH', p'⟩ := foot_ex ax X' A B
  obtain ⟨o, e1, e2, d⟩ := tube_foot ax pX ⟨cH, p⟩
  obtain ⟨o', e1', e2', d'⟩ := tube_foot ax pX' ⟨cH', p'⟩
  have eH : H = H' := by
    rcases o with k | k
    · rw [k, tself ax hi t] at e1
      rw [← e1] at e1'
      rw [k]; exact teq hi t e1'
    · rcases o' with k' | k'
      · rw [k', tself ax hi t] at e1'
        rw [← e1'] at e1
        rw [k']; exact (teq hi t e1).symm
      · exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k (out_symm k')) ((tcong hi t).2 (e1.trans e1'.symm))
  rw [← eH] at e2' d' p'
  have hX' : X' ≠ H := fun k => by rw [k, tself ax hi t] at e2'; linarith
  rcases eq_or_lt_of_le hr with e | hr
  · rw [← e] at e2
    rw [← teq hi t e2, e2', ← e, sub_zero]
  have hX : X ≠ H := fun k => by rw [k, tself ax hi t] at e2; linarith
  have os := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm (d.resolve_left hX)) (d'.resolve_left hX')
  obtain ⟨W, cW, hW⟩ : ∃ W, G.Col A B W ∧ W ≠ H := by
    by_cases h : A = H
    · exact ⟨B, crr ax _ _, fun k => hAB (h.trans k.symm)⟩
    · exact ⟨A, cll ax _ _, h⟩
  -- the point at r on hx' is x
  obtain ⟨Y, oY, eY⟩ := t.lay (A := H) (B := X') hX'.symm (div_pos hr hi)
  have eY' : l H Y = r := (div_left_inj₀ hi.ne').1 eY
  have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  have pY : G.Per W H Y := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p' W cW)) hX' (by cp ax cY))
  have e : X = Y := perp_unique ax h9 (p W cW) pY ((tcong hi t).2 (e2.trans eY'.symm))
    (os_sameline ax hAB hW cW cH (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os cH (out_symm oY)))
  rw [← e] at oY
  rcases oY.2.2 with b | b
  · have := tadd hi t b; linarith
  · have := tadd hi t b
    linarith [tnn ax hi t X' X]

omit h9 in
/-- The chord along the tube: sinh ½xy = cosh r · sinh ½(s' − s). -/
theorem tube_along (h9 : G.A9) {A B N X Y : P} (hAB : A ≠ B) {r s s' : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ s)
    (hs : s < s') (pX : AtTube G l A B N r s X) (pY : AtTube G l A B N r s' Y) :
    Real.sinh (l X Y / i / 2) = Real.cosh (r / i) * Real.sinh ((s' - s) / i / 2) := by
  obtain ⟨H, cH, p⟩ := foot_ex ax X A B
  obtain ⟨K, cK, q⟩ := foot_ex ax Y A B
  obtain ⟨o, e1, e2, d⟩ := tube_foot ax pX ⟨cH, p⟩
  obtain ⟨o', e1', e2', d'⟩ := tube_foot ax pY ⟨cK, q⟩
  have hK : K ≠ A := fun k => by rw [k, tself ax hi t] at e1'; linarith
  have b : G.Bet A H K := by
    rcases o with k | k
    · rw [k]; exact betl ax _ _
    · have ok := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k (out_symm (o'.resolve_left hK))
      rcases ok.2.2 with b | b
      · exact b
      · have := tadd hi t b
        linarith [tnn ax hi t K H]
  have lHK : l H K = s' - s := by have := tadd hi t b; linarith
  have hHK : H ≠ K := fun k => by rw [k, tself ax hi t] at lHK; linarith
  rcases eq_or_lt_of_le hr with e | hr
  · rw [← e] at e2 e2'
    rw [← teq hi t e2, ← teq hi t e2', lHK, ← e]; simp
  have hX : X ≠ H := fun k => by rw [k, tself ax hi t] at e2; linarith
  have hY : Y ≠ K := fun k => by rw [k, tself ax hi t] at e2'; linarith
  have os := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm (d'.resolve_left hY)) (d.resolve_left hX)
  have s : G.Saccheri H K Y X := ⟨per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p K cK), q H cH,
    (tcong hi t).2 (e2.trans e2'.symm), os_sameline ax hAB hHK cH cK os⟩
  have r := summit_formula ax h9 Φ t s
  rw [e2, lHK] at r
  exact r

omit h9 in
/-- There is a point at every position. -/
theorem tube_exists {A B N : P} (n : ¬ G.Col A B N) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ X, AtTube G l A B N r s X := by
  have hAB := (ncne ax n).1
  obtain ⟨H, oH, lH⟩ : ∃ H, G.OnRay A B H ∧ l A H = s := by
    rcases eq_or_lt_of_le hs with e | hs
    · exact ⟨A, Or.inl rfl, by rw [tself ax hi t, e]⟩
    · obtain ⟨H, o, e⟩ := t.lay hAB (div_pos hs hi)
      exact ⟨H, Or.inr o, (div_left_inj₀ hi.ne').1 e⟩
  have cH : G.Col A B H := by
    rcases oH with k | k
    · rw [k]; exact cll ax _ _
    · have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 k; cp ax this
  rcases eq_or_lt_of_le hr with e | hr
  · exact ⟨H, H, oH, lH, fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W H,
      by rw [tself ax hi t, e], Or.inl rfl⟩
  obtain ⟨W, cW, hW⟩ : ∃ W, G.Col A B W ∧ H ≠ W := by
    by_cases h : A = H
    · exact ⟨B, crr ax _ _, fun k => hAB (h.trans k)⟩
    · exact ⟨A, cll ax _ _, Ne.symm h⟩
  have n' : ¬ G.Col H W N := fun k => n (c3 ax hW (c3 ax hAB cH cW (cll ax _ _))
    (c3 ax hAB cH cW (crr ax _ _)) k)
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n'
  have hQ : Q ≠ H := fun e => by
    obtain ⟨_, -, t⟩ := oQ; exact t.1 (by rw [e]; exact cll ax _ _)
  obtain ⟨X, oX, eX⟩ := t.lay (A := H) (B := Q) hQ.symm (div_pos hr hi)
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have pX : G.Per W H X := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ) hQ (by cp ax cX))
  exact ⟨X, H, oH, lH, foot_all ax hAB cH cW hW.symm pX, (div_left_inj₀ hi.ne').1 eX,
    Or.inr (os_sameline ax hW hAB (c3 ax hAB cH cW (cll ax _ _)) (c3 ax hAB cH cW (crr ax _ _))
      (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ (cll ax _ _) (out_symm oX)))⟩

end Positions

/-! ### The circle, measured -/

section Circle

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) {u v w : {X : P // G.Cong X P0 X Q0}}
    (_ : ¬ (G.planeG P0 Q0).Col u v w), ∃ (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar)
include hup hn T3

omit hup in
/-- The side of the regular 4·2ⁿ-gon in the circle of radius uv: sinh of its half is
sinh uv · sin (π : 4·2ⁿ). -/
theorem polygon_side {U V : P} (hUV : U ≠ V) (n : ℕ) :
    Real.sinh (LFrame.circChord ax F U V n / i / 2) =
      Real.sinh (F.len ax U V / i) * Real.sin (Real.pi / (4 * 2 ^ n)) := by
  obtain ⟨P0, Q0, hPQ, hO, hE, hZ⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn F.O F.E (LFrame.eqZ ax F)
  have nZ := LFrame.eqZ_spec ax F
  obtain ⟨axT, h9, Φ, t, hT⟩ := T3 hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨F.O, hO⟩ ⟨F.E, hE⟩ ⟨LFrame.eqZ ax F, hZ⟩ from nZ)
  have hW : ∀ n, G.Cong (LFrame.angW ax F n) P0 (LFrame.angW ax F n) Q0 := fun n =>
    os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 F.hOE hO hE hZ (os_symm (LFrame.angW_inv ax F n).2)
  have nW : ∀ n, ¬ G.Col F.O F.E (LFrame.angW ax F n) := fun n => by
    obtain ⟨_, -, k⟩ := (LFrame.angW_inv ax F n).2; exact k.1
  -- the angles are halved
  have an : ∀ n, ang axT Φ ⟨F.E, hE⟩ ⟨F.O, hO⟩ ⟨LFrame.angW ax F n, hW n⟩ = 1 / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      have p : G.Per F.E F.O (LFrame.angW ax F 0) := by
        have := (LFrame.eqPt_spec ax F F.hOE 0).1 F.E (crr ax _ _)
        rw [LFrame.eqFoot_zero ax F] at this
        exact this
      have r := ang_right axT h9 Φ (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨F.E, hE⟩) (b := ⟨F.O, hO⟩)
        (c := ⟨LFrame.angW ax F 0, hW 0⟩) p) (fun e => F.hOE (congrArg Subtype.val e).symm)
        (fun e => LFrame.angW_ne ax F 0 (congrArg Subtype.val e))
      rw [r]; norm_num
    | succ n ih =>
      obtain ⟨M, mM, hMO, oM⟩ := LFrame.angW_mid ax F n
      have hEW : F.E ≠ LFrame.angW ax F n := fun e => nW n (by rw [← e]; exact crr ax _ _)
      have hM := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col F.E (LFrame.angW ax F n) M by cb ax mM.1) hEW hE (hW n)
      have hME : M ≠ F.E := fun e => hEW (by
        rw [e] at mM; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mM.2))
      have hMW : M ≠ LFrame.angW ax F n := fun e => hEW (by rw [e] at mM; exact ax.h3 _ _ _ mM.2)
      have nT : ¬ (G.planeG P0 Q0).Col ⟨F.O, hO⟩ ⟨F.E, hE⟩ ⟨LFrame.angW ax F n, hW n⟩ := nW n
      have s := ang_split axT h9 Φ (D := ⟨M, hM⟩) nT mM.1
        (fun e => hME (congrArg Subtype.val e)) (fun e => hMW (congrArg Subtype.val e))
      have oT : (G.planeG P0 Q0).Out ⟨F.O, hO⟩ ⟨LFrame.angW ax F (n + 1), hW (n + 1)⟩ ⟨M, hM⟩ := out_T.2 oM
      have n1 : ¬ (G.planeG P0 Q0).Col ⟨F.O, hO⟩ ⟨F.E, hE⟩ ⟨M, hM⟩ := fun k => by
        have k' : G.Col F.O F.E M := k
        exact nW n (c3 ax hME (by cp ax k') (crr ax _ _) (by cb ax mM.1))
      have n2 : ¬ (G.planeG P0 Q0).Col ⟨F.O, hO⟩ ⟨M, hM⟩ ⟨LFrame.angW ax F n, hW n⟩ := fun k => by
        have k' : G.Col F.O M (LFrame.angW ax F n) := k
        exact nW n (c3 ax hMW (by cp ax k') (by cb ax mM.1) (crr ax _ _))
      have hET : (⟨F.E, hE⟩ : {X : P // G.Cong X P0 X Q0}) ≠ ⟨F.O, hO⟩ :=
        fun e => F.hOE (congrArg Subtype.val e).symm
      have hWT : (⟨LFrame.angW ax F n, hW n⟩ : {X : P // G.Cong X P0 X Q0}) ≠ ⟨F.O, hO⟩ :=
        fun e => LFrame.angW_ne ax F n (congrArg Subtype.val e)
      have e1 := ang_out axT Φ n1 (orefl axT hET) oT
      have e2 := ang_out axT Φ n2 oT (orefl axT hWT)
      have nS : ¬ (G.planeG P0 Q0).Col ⟨F.O, hO⟩ ⟨F.E, hE⟩ ⟨LFrame.angW ax F (n + 1), hW (n + 1)⟩ :=
        nW (n + 1)
      have e3 := ang_cong axT Φ (X' := ⟨LFrame.angW ax F n, hW n⟩) (Y' := ⟨F.O, hO⟩)
        (Z' := ⟨LFrame.angW ax F (n + 1), hW (n + 1)⟩) nS
        (cong_symm ax.h1 ax.h2 (LFrame.angW_inv ax F n).1 : G.Cong _ _ _ _) (cong_refl ax.h1 ax.h2 _ _ : G.Cong _ _ _ _)
        (LFrame.angW_half ax F n : G.Cong _ _ _ _)
      have e4 := ang_comm axT Φ (X := ⟨LFrame.angW ax F (n + 1), hW (n + 1)⟩) (Y := ⟨F.O, hO⟩)
        (Z := ⟨LFrame.angW ax F n, hW n⟩) (fun k => by
          have k' : G.Col F.O (LFrame.angW ax F (n + 1)) (LFrame.angW ax F n) := k
          have cM := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oM
          exact n2 (show G.Col F.O M (LFrame.angW ax F n) from
            c3 ax oM.1.symm (cll ax _ _) cM k'))
      rw [ih] at s
      have h : ang axT Φ ⟨F.E, hE⟩ ⟨F.O, hO⟩ ⟨LFrame.angW ax F (n + 1), hW (n + 1)⟩ * 2 = 1 / 2 ^ n := by
        linarith
      rw [pow_succ, ← div_div, ← h]; ring
  -- the isosceles triangle with legs uv
  obtain ⟨X, oX, eX⟩ := LFrame.ray_pt ax F.hOE.symm hUV
  obtain ⟨Y, oY, eY⟩ := LFrame.ray_pt ax (LFrame.angW_ne ax F n) hUV
  have g : G.CongA X F.O Y F.E F.O (LFrame.angW ax F n) :=
    conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 F.hOE.symm (LFrame.angW_ne ax F n)) oX oY
      (orefl ax F.hOE.symm) (orefl ax (LFrame.angW_ne ax F n))
  have ec := LFrame.isoBase_spec ax F g eX eY
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  have hX := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col F.O F.E X by cp ax cX) F.hOE hO hE
  have hY := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col F.O (LFrame.angW ax F n) Y by cp ax cY)
    (LFrame.angW_ne ax F n).symm hO (hW n)
  have nT : ¬ (G.planeG P0 Q0).Col ⟨F.O, hO⟩ ⟨F.E, hE⟩ ⟨LFrame.angW ax F n, hW n⟩ := nW n
  have e1 := ang_out axT Φ (X' := ⟨X, hX⟩) (Z' := ⟨Y, hY⟩) nT (out_T.2 oX) (out_T.2 oY)
  have nXY : ¬ (G.planeG P0 Q0).Col ⟨X, hX⟩ ⟨F.O, hO⟩ ⟨Y, hY⟩ := fun k => by
    have k' : G.Col X F.O Y := k
    have h := c3 ax oX.1.symm (cll ax _ _) (by cp ax k') (by cp ax cX)
    exact nW n (c3 ax oY.1.symm (cll ax _ _) (by cp ax h) (by cp ax cY))
  have r := iso_chord axT h9 Φ t hT nXY (F.len_cong ax eX) (F.len_cong ax eY)
  rw [← e1, an n] at r
  unfold LFrame.circChord
  rw [← ec]
  refine r.trans ?_
  congr 2
  field_simp
  norm_num

include hi in
/-- **The circumference ○r = πi(e^{r/i} − e^{−r/i})** (§30), as the limit of the inscribed regular
polygons, with the π of the circle. -/
theorem circ_value (U V : P) :
    LFrame.circ ax F U V = ENNReal.ofReal (2 * Real.pi * i * Real.sinh (F.len ax U V / i)) := by
  by_cases hUV : U = V
  · have z : ∀ n, LFrame.circPer ax F U V n = 0 := fun n => by
      unfold LFrame.circPer LFrame.circChord LFrame.isoBase
      split
      · rename_i h
        exfalso
        obtain ⟨A, B, C, g, e, -, -⟩ := Classical.choose_spec h
        rw [hUV] at e
        exact g.1 (ax.h3 _ _ _ e).symm
      · ring
    unfold LFrame.circ
    simp only [z]
    rw [hUV, F.len_self ax]; simp
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sinh (F.len ax U V / i) := ⟨_, rfl⟩
  have S0 : 0 < S := by
    rw [hS]; exact LFrame.sinh_pos_of_pos (div_pos (F.len_pos ax hUV) hi)
  have lim : Filter.Tendsto (LFrame.circPer ax F U V) Filter.atTop (nhds (2 * Real.pi * i * S)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, η0, η1, η2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 4 * Real.pi * i * S * η < ε := by
      refine ⟨min 1 (ε / (8 * Real.pi * i * S)), by positivity, min_le_left _ _, ?_⟩
      have := min_le_right 1 (ε / (8 * Real.pi * i * S))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have k0 : 0 < η / (1 + η) / (S + 1) := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / (η / (1 + η) / (S + 1)))
    refine ⟨N, fun n hNn => ?_⟩
    have pw : (N : ℝ) ≤ 2 ^ n := by
      have h1 : n < 2 ^ n := Nat.lt_two_pow_self
      have h2 : N ≤ 2 ^ n := by omega
      exact_mod_cast h2
    have p0 : (0 : ℝ) < 4 * 2 ^ n := by positivity
    obtain ⟨d, hd⟩ : ∃ d, d = Real.pi / (4 * 2 ^ n) := ⟨_, rfl⟩
    have d0 : 0 < d := by rw [hd]; positivity
    have d1 : d ≤ η / (1 + η) / (S + 1) := by
      rw [hd, div_le_iff₀ p0]
      rw [div_lt_iff₀ k0] at hN
      have := mul_le_mul_of_nonneg_right pw k0.le
      have : 0 ≤ 2 ^ n * (η / (1 + η) / (S + 1)) := by positivity
      linarith
    rw [le_div_iff₀ (by linarith)] at d1
    have d2 : η / (1 + η) ≤ η := div_le_self η0.le (by linarith)
    have dS : 0 ≤ S * d := by positivity
    have r := polygon_side ax hn F T3 hUV n
    rw [← hS, ← hd] at r
    have y0 : 0 ≤ LFrame.circChord ax F U V n / i / 2 := by
      by_contra h
      have h1 := self_le_sinh (show 0 ≤ -(LFrame.circChord ax F U V n / i / 2) by linarith)
      rw [Real.sinh_neg, r] at h1
      have h2 : 0 ≤ Real.sin d := by
        have := mul_cos_le_sin d0.le (by linarith)
        have h3 := cos_ge d0.le
        have h4 : d * d ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith) d0.le zero_le_one
        have := mul_nonneg d0.le (show 0 ≤ Real.cos d by linarith)
        linarith
      linarith [mul_nonneg S0.le h2]
    obtain ⟨a, -, -⟩ := half_chord_near η0 η1 S0.le y0 d0.le r (by linarith) (by linarith)
    have e1 : LFrame.circPer ax F U V n - 2 * Real.pi * i * S =
        2 * i * (Real.pi / d) * (LFrame.circChord ax F U V n / i / 2 - S * d) := by
      unfold LFrame.circPer
      have e2 : Real.pi / d = 4 * 2 ^ n := by rw [hd]; field_simp
      have e3 : Real.pi / d * d = Real.pi := by field_simp
      have e4 : 2 * i * (Real.pi / d) * (LFrame.circChord ax F U V n / i / 2 - S * d) =
        Real.pi / d * (2 * i * (LFrame.circChord ax F U V n / i / 2)) - 2 * i * S * (Real.pi / d * d) := by ring
      rw [e4, e3, e2]; field_simp
    have c0 : 0 ≤ 2 * i * (Real.pi / d) := by positivity
    rw [Real.dist_eq, e1, abs_mul, abs_of_nonneg c0]
    have b := mul_le_mul_of_nonneg_left a c0
    have e5 : 2 * i * (Real.pi / d) * (2 * η * (S * d)) = 4 * Real.pi * i * S * η := by field_simp; ring
    linarith
  have m : Monotone (fun n => ENNReal.ofReal (LFrame.circPer ax F U V n)) := fun a b h =>
    ENNReal.ofReal_le_ofReal (LFrame.circPer_mono ax hup hn F hUV h)
  have l1 := tendsto_atTop_iSup m
  have l2 := ENNReal.tendsto_ofReal lim
  rw [hS] at l2
  exact tendsto_nhds_unique l1 l2

end Circle

/-! ### Sphere and tube: the values have the properties -/

section Values

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hS : G.SPar) {o : P → P → ℝ}
  (ho : ∀ X Y, o X Y = 2 * Real.pi * i * Real.sinh (l X Y / i))
include hi

omit hi in
theorem cos_diff (s d : ℝ) : Real.cos s - Real.cos (s + 2 * d) = 2 * (Real.sin (s + d) * Real.sin d) := by
  have a := Real.cos_sub (s + d) d
  have b := Real.cos_add (s + d) d
  rw [show s + d - d = s by ring] at a
  rw [show s + d + d = s + 2 * d by ring] at b
  rw [a, b]; ring

/-- A step small enough for a given relative error, with chords up to a factor S. -/
theorem step_small {C S ε : ℝ} (hC : 0 < C) (hS0 : 0 ≤ S) (hε : 0 < ε) :
    ∃ η δ : ℝ, 0 < η ∧ η ≤ 1 ∧ C * η ≤ ε ∧ 0 < δ ∧ δ ≤ η ∧ (∀ d : ℝ, 0 ≤ d → d ≤ δ →
      S * d ≤ η / (1 + η)) ∧ ∀ h : ℝ, h ≤ i * δ → 2 * (h / i) ≤ η / (1 + η) := by
  obtain ⟨η, η0, η1, η2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ C * η ≤ ε := by
    refine ⟨min 1 (ε / C), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right 1 (ε / C)
    rw [le_div_iff₀ hC] at this; linarith
  have k : 0 < η / (1 + η) := by positivity
  refine ⟨η, η / (1 + η) / (S + 2), η0, η1, η2, by positivity, ?_, fun d d0 d1 => ?_, fun h hh => ?_⟩
  · have a := div_le_self η0.le (show 1 ≤ 1 + η by linarith)
    exact _root_.le_trans (div_le_self k.le (by linarith)) a
  · rw [le_div_iff₀ (by linarith)] at d1
    linarith
  · have a : h / i ≤ η / (1 + η) / (S + 2) := by rw [div_le_iff₀ hi]; linarith
    rw [le_div_iff₀ (by linarith)] at a
    by_cases b : 0 ≤ h / i
    · linarith [mul_nonneg b hS0]
    · linarith [not_le.1 b]

include ax h9 t hS ho

/-- The bands of the sphere of radius x. -/
theorem sphere_band {A U N : P} (hAU : A ≠ U) {x : ℝ} (hx : 0 ≤ x) :
    IsBand G A U l o (fun φ X => AtPol G (ang ax Φ) l A U N x φ X) Real.pi
      (fun s t => 2 * Real.pi * i ^ 2 * Real.sinh (x / i) ^ 2 * (Real.cos s - Real.cos t)) := by
  obtain ⟨S, hSd⟩ : ∃ S, S = Real.sinh (x / i) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hSd]; exact sinh_nn (by positivity)
  refine ⟨fun _ _ _ _ => by ring, fun ε hε => ?_⟩
  obtain ⟨η, δ, η0, η1, η2, δ0, δ1, δ2, -⟩ := step_small hi (C := 10 * Real.pi * i ^ 2 * S ^ 2 + 1)
    (by positivity) S0 hε
  refine ⟨δ, δ0, fun {s u} h0 h1 h2 h3 {X Y H} pX pY f => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (u - s) / 2 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; linarith
  have eu : u = s + 2 * d := by rw [hd]; ring
  have c := pol_chord ax h9 Φ hi t hS hx h0 h1 h2 pX pY
  have a := pol_dist ax h9 Φ hi t hS hAU pX f
  rw [← hSd] at c a ⊢
  rw [← hd] at c
  have y0 : 0 ≤ l X Y / i / 2 := by have := tnn ax hi t X Y; positivity
  have z := zone_near (φ := s) η0 η1 S0 y0 d0 c (δ2 d d0 (by linarith)) (by linarith)
  rw [ho, a, eu, cos_diff]
  have e : 2 * Real.pi * i ^ 2 * S ^ 2 * (2 * (Real.sin (s + d) * Real.sin d)) -
      l X Y * (2 * Real.pi * i * (S * Real.sin s)) =
      4 * Real.pi * i ^ 2 * S * (S * (Real.sin (s + d) * Real.sin d) - l X Y / i / 2 * Real.sin s) := by
    field_simp; ring
  have k0 : 0 ≤ 4 * Real.pi * i ^ 2 * S := by positivity
  rw [e, abs_mul, abs_of_nonneg k0]
  have b := mul_le_mul_of_nonneg_left z k0
  have b2 := mul_le_mul_of_nonneg_right η2 (show 0 ≤ 2 * d by linarith)
  have b3 : 0 ≤ η * d := by positivity
  linarith

/-- The rings of the ball of radius x: between two spheres and two cones. -/
theorem sphere_ring {A U N : P} (hAU : A ≠ U) {x : ℝ} (hx : 0 ≤ x) :
    IsRing G A U l o (fun r φ X => AtPol G (ang ax Φ) l A U N r φ X) x Real.pi
      (fun r r' s t => 2 * Real.pi * i ^ 2 * (Real.cos s - Real.cos t) *
        (solidF i r' - r' - (solidF i r - r))) := by
  obtain ⟨Sa, hSa⟩ : ∃ S, S = Real.sinh (x / i) := ⟨_, rfl⟩
  have Sa0 : 0 ≤ Sa := by rw [hSa]; exact sinh_nn (by positivity)
  refine ⟨fun _ _ _ _ _ _ _ => by ring, fun _ _ _ _ _ _ _ => by ring, fun ε hε => ?_⟩
  obtain ⟨η, δ, η0, η1, η2, δ0, δ1, δ2, δ3⟩ := step_small hi
    (C := 12 * Real.pi * i ^ 2 * Real.cosh (x / i) ^ 2 + 1) (by positivity) Sa0 hε
  refine ⟨min δ (i * δ), by positivity,
    fun {r r' s u} g0 g1 g2 g3 h0 h1 h2 h3 {X X' Y H} pX pX' pY f => ?_⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = Real.sinh (r / i) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hSd]; exact sinh_nn (by positivity)
  have ri : r / i ≤ x / i := div_le_div_of_nonneg_right (by linarith) hi.le
  have r0 : 0 ≤ r / i := by positivity
  have SS : S ≤ Sa := by
    rw [hSd, hSa]
    have := Real.sinh_add (r / i) (x / i - r / i)
    rw [add_sub_cancel] at this
    have k1 := mul_le_mul_of_nonneg_left (cosh_ge (x / i - r / i)) (sinh_nn r0)
    have k2 := mul_nonneg (Real.cosh_pos (r / i)).le (sinh_nn (show 0 ≤ x / i - r / i by linarith))
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = Real.cosh (x / i) ^ 2 := ⟨_, rfl⟩
  have CM : Real.cosh (r / i) ^ 2 ≤ M := by
    rw [hM]; exact pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_mono r0 ri) 2
  have SM : S * S ≤ M := by
    have := Real.cosh_sq (r / i)
    rw [← hSd] at this
    linarith [pow_two S]
  obtain ⟨d, hd⟩ : ∃ d, d = (u - s) / 2 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; linarith
  have eu : u = s + 2 * d := by rw [hd]; ring
  obtain ⟨h3', -⟩ := lt_min_iff.1 h3
  obtain ⟨-, g3'⟩ := lt_min_iff.1 g3
  have w := pol_ray ax h9 Φ hi t hAU g0 g1 pX pX'
  have c := pol_chord ax h9 Φ hi t hS g0 h0 h1 h2 pX pY
  have a := pol_dist ax h9 Φ hi t hS hAU pX f
  rw [← hSd] at c a
  rw [← hd] at c
  have y0 : 0 ≤ l X Y / i / 2 := by have := tnn ax hi t X Y; positivity
  have sd : S * d ≤ η / (1 + η) :=
    _root_.le_trans (mul_le_mul_of_nonneg_right SS d0) (δ2 d d0 (by linarith))
  have z := zone_near (φ := s) η0 η1 S0 y0 d0 c sd (by linarith)
  have q := shell_near hi g0 g1.le η0 (δ3 _ g3'.le)
  rw [← hSd] at q
  obtain ⟨h, hh⟩ : ∃ h, h = r' - r := ⟨_, rfl⟩
  have hp : 0 < h := by rw [hh]; linarith
  obtain ⟨K, hK⟩ : ∃ K, K = solidF i r' - r' - (solidF i r - r) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Real.sin (s + d) * Real.sin d := ⟨_, rfl⟩
  have m1 : |m| ≤ d := by
    have dp : d ≤ Real.pi := by rw [hd]; linarith
    have e2 : |Real.sin d| ≤ d := by
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi d0 dp)]; exact sin_le_self d0
    rw [hm, abs_mul]
    have := mul_le_mul (Real.abs_sin_le_one (s + d)) e2 (abs_nonneg _) zero_le_one
    linarith
  rw [← hm] at z
  rw [← hK, ← hh] at q
  rw [ho, a, eu, cos_diff, w, ← hh, ← hK, ← hm]
  have e : 2 * Real.pi * i ^ 2 * (2 * m) * K - h * l X Y * (2 * Real.pi * i * (S * Real.sin s)) =
      4 * Real.pi * i ^ 2 * (m * (K - S ^ 2 * h) + h * S * (S * m - l X Y / i / 2 * Real.sin s)) := by
    field_simp; ring
  have k0 : 0 ≤ 4 * Real.pi * i ^ 2 := by positivity
  have b1 : |m * (K - S ^ 2 * h)| ≤ d * (η * (M * h)) := by
    rw [abs_mul]
    refine mul_le_mul m1 (_root_.le_trans q ?_) (abs_nonneg _) d0
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right CM hp.le) η0.le
  have b2 : |h * S * (S * m - l X Y / i / 2 * Real.sin s)| ≤ 5 * (d * (η * (M * h))) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ h * S by positivity)]
    have k1 := mul_le_mul_of_nonneg_left z (show 0 ≤ h * S by positivity)
    have k2 := mul_le_mul_of_nonneg_left SM (show 0 ≤ 5 * h * η * d by positivity)
    linarith
  have b3 := _root_.le_trans (abs_add_le _ _) (add_le_add b1 b2)
  rw [e, abs_mul, abs_of_nonneg k0]
  have b4 := mul_le_mul_of_nonneg_left b3 k0
  have b5 := mul_le_mul_of_nonneg_right η2 (show 0 ≤ h * (2 * d) by positivity)
  rw [← hM] at b5
  have b6 : 0 ≤ η * (h * (2 * d)) := by positivity
  rw [show s + 2 * d - s = 2 * d by ring]
  linarith

omit hS in
/-- The bands of the tube of radius q around ab. -/
theorem tube_band {A B N : P} (hAB : A ≠ B) {q p : ℝ} (hq : 0 ≤ q) :
    IsBand G A B l o (fun s X => AtTube G l A B N q s X) p
      (fun s t => 2 * Real.pi * i * Real.sinh (q / i) * Real.cosh (q / i) * (t - s)) := by
  obtain ⟨S, hSd⟩ : ∃ S, S = Real.sinh (q / i) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cosh (q / i) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hSd]; exact sinh_nn (by positivity)
  have C1 : 1 ≤ C := by rw [hC]; exact cosh_ge _
  refine ⟨fun _ _ _ _ => by ring, fun ε hε => ?_⟩
  obtain ⟨η, δ, η0, η1, η2, δ0, δ1, δ2, -⟩ := step_small hi (C := 2 * Real.pi * i * S * C + 1)
    (S := C) (by positivity) (by linarith) hε
  refine ⟨i * δ, by positivity, fun {s u} h0 h1 _ h3 {X Y H} pX pY f => ?_⟩
  have c := tube_along ax Φ hi t h9 hAB hq h0 h1 pX pY
  obtain ⟨-, -, eH, -⟩ := tube_foot ax pX f
  rw [← hC] at c
  rw [ho, eH, ← hSd, ← hC]
  have a0 : 0 ≤ (u - s) / i / 2 := by have : 0 < u - s := by linarith
                                      positivity
  have a1 : (u - s) / i ≤ δ := by rw [div_le_iff₀ hi]; linarith
  have y0 : 0 ≤ l X Y / i / 2 := by have := tnn ax hi t X Y; positivity
  have z := chord_near η0 η1 C1 le_rfl a0 y0 c (by
    have := δ2 ((u - s) / i) (by linarith) a1; linarith)
  have e : 2 * Real.pi * i * S * C * (u - s) - l X Y * (2 * Real.pi * i * S) =
      -(4 * Real.pi * i ^ 2 * S * (l X Y / i / 2 - C * ((u - s) / i / 2))) := by field_simp; ring
  have k0 : 0 ≤ 4 * Real.pi * i ^ 2 * S := by positivity
  rw [e, abs_neg, abs_mul, abs_of_nonneg k0]
  have b := mul_le_mul_of_nonneg_left z k0
  have e2 : 4 * Real.pi * i ^ 2 * S * (η * (C * ((u - s) / i / 2))) =
      2 * Real.pi * i * S * C * η * (u - s) := by field_simp; ring
  rw [e2] at b
  have b2 := mul_le_mul_of_nonneg_right η2 (show 0 ≤ u - s by linarith)
  have b3 : 0 ≤ η * (u - s) := mul_nonneg η0.le (by linarith)
  linarith

omit hS in
/-- The rings of the solid tube of radius q around ab. -/
theorem tube_ring {A B N : P} (hAB : A ≠ B) {q p : ℝ} :
    IsRing G A B l o (fun r s X => AtTube G l A B N r s X) q p
      (fun r r' s t => 2 * Real.pi * i * (t - s) *
        (i / 2 * (Real.sinh (r' / i) ^ 2 - Real.sinh (r / i) ^ 2))) := by
  have Cq := Real.cosh_pos (q / i)
  refine ⟨fun _ _ _ _ _ _ _ => by ring, fun _ _ _ _ _ _ _ => by ring, fun ε hε => ?_⟩
  obtain ⟨η, δ, η0, η1, η2, δ0, δ1, δ2, δ3⟩ := step_small hi
    (C := 4 * Real.pi * i * Real.cosh (q / i) ^ 2) (S := Real.cosh (q / i)) (by positivity) Cq.le hε
  refine ⟨i * δ, by positivity,
    fun {r r' s u} g0 g1 g2 g3 h0 h1 h2 h3 {X X' Y H} pX pX' pY f => ?_⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = Real.sinh (r / i) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cosh (r / i) := ⟨_, rfl⟩
  have r0 : 0 ≤ r / i := by positivity
  have S0 : 0 ≤ S := by rw [hSd]; exact sinh_nn r0
  have C1 : 1 ≤ C := by rw [hC]; exact cosh_ge _
  have CC : C ≤ Real.cosh (q / i) := by
    rw [hC]; exact cosh_mono r0 (div_le_div_of_nonneg_right (by linarith) hi.le)
  obtain ⟨M, hM⟩ : ∃ M, M = Real.cosh (q / i) ^ 2 := ⟨_, rfl⟩
  have CM : C ^ 2 ≤ M := by rw [hM]; exact pow_le_pow_left₀ (by linarith) CC 2
  have SM : S * C ≤ M := by
    have k1 : S ≤ C := by rw [hSd, hC]; exact (Real.sinh_lt_cosh _).le
    have := mul_le_mul_of_nonneg_right k1 (show 0 ≤ C by linarith)
    linarith [pow_two C]
  have w := tube_up ax Φ hi t h9 hAB g0 g1 pX pX'
  have c := tube_along ax Φ hi t h9 hAB g0 h0 h1 pX pY
  obtain ⟨-, -, eH, -⟩ := tube_foot ax pX f
  rw [← hC] at c
  have a0 : 0 ≤ (u - s) / i / 2 := by have : 0 < u - s := by linarith
                                      positivity
  have a1 : (u - s) / i ≤ δ := by rw [div_le_iff₀ hi]; linarith
  have y0 : 0 ≤ l X Y / i / 2 := by have := tnn ax hi t X Y; positivity
  have z := chord_near η0 η1 C1 CC a0 y0 c (by
    have := δ2 ((u - s) / i) (by linarith) a1; linarith)
  have v := coat_near hi g0 g1.le η0 (δ3 _ g3.le)
  rw [← hSd, ← hC] at v
  obtain ⟨h, hh⟩ : ∃ h, h = r' - r := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = u - s := ⟨_, rfl⟩
  have hp : 0 < h := by rw [hh]; linarith
  have kp : 0 < k := by rw [hk]; linarith
  obtain ⟨J, hJ⟩ : ∃ J, J = i / 2 * (Real.sinh (r' / i) ^ 2 - S ^ 2) := ⟨_, rfl⟩
  rw [← hJ, ← hh] at v
  rw [← hk] at z
  rw [ho, eH, ← hSd, w, ← hh, ← hk, ← hJ]
  have e : 2 * Real.pi * i * k * J - h * l X Y * (2 * Real.pi * i * S) =
      2 * Real.pi * i * (k * (J - S * C * h) - 2 * i * h * S * (l X Y / i / 2 - C * (k / i / 2))) := by
    field_simp; ring
  have k0 : 0 ≤ 2 * Real.pi * i := by positivity
  have b1 : |k * (J - S * C * h)| ≤ k * (η * (M * h)) := by
    rw [abs_mul, abs_of_pos kp]
    refine mul_le_mul_of_nonneg_left (_root_.le_trans v ?_) kp.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right CM hp.le) η0.le
  have b2 : |2 * i * h * S * (l X Y / i / 2 - C * (k / i / 2))| ≤ k * (η * (M * h)) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * i * h * S by positivity)]
    have k1 := mul_le_mul_of_nonneg_left z (show 0 ≤ 2 * i * h * S by positivity)
    have k2 := mul_le_mul_of_nonneg_left SM (show 0 ≤ h * η * k by positivity)
    have e2 : 2 * i * h * S * (η * (C * (k / i / 2))) = h * η * k * (S * C) := by field_simp
    rw [e2] at k1
    linarith
  have b3 := _root_.le_trans (abs_sub _ _) (add_le_add b1 b2)
  rw [e, abs_mul, abs_of_nonneg k0]
  have b4 := mul_le_mul_of_nonneg_left b3 k0
  have b5 := mul_le_mul_of_nonneg_right η2 (show 0 ≤ h * k by positivity)
  rw [← hM] at b5
  linarith

end Values

/-! ### The sphere, the ball and the tube -/

/-- B s t is the area of the zone of the sphere of radius x about a, between the angles s and t from
the axis au. -/
def SphereArea (T : Tarski P) (α : P → P → P → ℝ) (l o : P → P → ℝ) (A U N : P) (x : ℝ)
    (B : ℝ → ℝ → ℝ) : Prop :=
  IsBand T A U l o (fun φ X => AtPol T α l A U N x φ X) Real.pi B

/-- R r r' s t is the volume of the part of the ball of radius x about a, between the spheres of radius
r and r' and the angles s and t from the axis au. -/
def BallVol (T : Tarski P) (α : P → P → P → ℝ) (l o : P → P → ℝ) (A U N : P) (x : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsRing T A U l o (fun r φ X => AtPol T α l A U N r φ X) x Real.pi R

/-- B s t is the area that the line at the distance q from ab describes about ab, between the distances
s and t from a. -/
def TubeArea (T : Tarski P) (l o : P → P → ℝ) (A B N : P) (p q : ℝ) (Z : ℝ → ℝ → ℝ) : Prop :=
  IsBand T A B l o (fun s X => AtTube T l A B N q s X) p Z

/-- R r r' s t is the volume between the tubes of radius r and r' about ab, between the distances s and
t from a. -/
def TubeVol (T : Tarski P) (l o : P → P → ℝ) (A B N : P) (p q : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsRing T A B l o (fun r s X => AtTube T l A B N r s X) q p R

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax

/-- The circumference of the circle about h through x, as a number. -/
noncomputable def girth (F : G.Frame) (H X : P) : ℝ := (circ ax F H X).toReal

/-- **Bolyai, Appendix §32, VI and VII: the sphere and the solids of revolution**, "absque
integratione".  In S let i be the length of §30, and ○r the circumference of the circle of radius r,
the limit of the inscribed regular polygons.  Areas are taken by bands (`IsBand`), volumes by rings
(`IsRing`).
0. ○r = πi(e^{r/i} − e^{−r/i}).
1. The sphere of radius x about a, with the axis au (Fig. 10).  Let p = ○x.  The segment from the pole
   to the angle u has the area z = (1 − cos u) p² : 2π, which is π · fc², fc the arc of the L-line
   from the pole f to the edge ("z = ⊙fc in F"); the whole sphere has the area p² : π.
2. The ball of radius x has the volume ½πi³(e^{2x/i} − e^{−2x/i}) − 2πi²x.
3. The line cd at the distance q from ab = p (Fig. 12) describes about ab a surface of the area
   ½πip(e^{2q/i} − e^{−2q/i}),
4. and the figure cabdc a solid of the volume ¼πi²p(e^{q/i} − e^{−q/i})², the formula of the Errata.
In each case an area or a volume with the stated properties exists, and every one has this value. -/
theorem bolyai_32_round (hS : G.SPar) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      (∀ H X : P, girth ax (L.amFrame ax) H X = Real.pi * i *
        (Real.exp ((L.amFrame ax).len ax H X / i) - Real.exp (-((L.amFrame ax).len ax H X / i)))) ∧
      -- in every plane, with the lengths l and the circles o
      ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
        (Φ : (G.planeG P0 Q0).AFrame)
        {l o : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
        (_ : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1)
        (_ : o = fun X Y => girth ax (L.amFrame ax) X.1 Y.1)
        {A U N : {X : P // G.Cong X P0 X Q0}} (_ : ¬ (G.planeG P0 Q0).Col A U N),
        -- the sphere
        (∀ {x : ℝ}, 0 ≤ x → (∃ B, SphereArea (G.planeG P0 Q0) (ang axT Φ) l o A U N x B) ∧
          ∀ {B}, SphereArea (G.planeG P0 Q0) (ang axT Φ) l o A U N x B →
            (∀ {u : ℝ}, 0 < u → u ≤ Real.pi → ∀ {f k : {X : P // G.Cong X P0 X Q0}},
              AtPol (G.planeG P0 Q0) (ang axT Φ) l A U N x 0 f →
              AtPol (G.planeG P0 Q0) (ang axT Φ) l A U N x u k →
              B 0 u = (1 - Real.cos u) / (2 * Real.pi) * o A f ^ 2 ∧
              (f ≠ k → B 0 u = Real.pi * L.arcLen ax hup hn f.1 k.1 ^ 2)) ∧
            ∀ {f : {X : P // G.Cong X P0 X Q0}}, l A f = x → B 0 Real.pi = o A f ^ 2 / Real.pi) ∧
        -- the ball
        (∀ {x : ℝ}, 0 < x → (∃ R, BallVol (G.planeG P0 Q0) (ang axT Φ) l o A U N x R) ∧
          ∀ {R}, BallVol (G.planeG P0 Q0) (ang axT Φ) l o A U N x R →
            R 0 x 0 Real.pi = 1 / 2 * Real.pi * i ^ 3 *
              (Real.exp (2 * x / i) - Real.exp (-(2 * x / i))) - 2 * Real.pi * i ^ 2 * x) ∧
        -- the tube around au, from a to the distance p
        ∀ {p q : ℝ}, 0 < p → 0 < q →
          ((∃ B, TubeArea (G.planeG P0 Q0) l o A U N p q B) ∧
            ∀ {B}, TubeArea (G.planeG P0 Q0) l o A U N p q B →
              B 0 p = 1 / 2 * Real.pi * i * p * (Real.exp (2 * q / i) - Real.exp (-(2 * q / i)))) ∧
          (∃ R, TubeVol (G.planeG P0 Q0) l o A U N p q R) ∧
            ∀ {R}, TubeVol (G.planeG P0 Q0) l o A U N p q R →
              R 0 q 0 p = 1 / 4 * Real.pi * i ^ 2 * p * (Real.exp (q / i) - Real.exp (-(q / i))) ^ 2 := by
  obtain ⟨i, hi, hX, hR, -⟩ := L.bolyai_30_S ax hup hn hS
  obtain ⟨j, hj, hY, h31⟩ := L.bolyai_31_S ax hup hn hS
  -- both theorems speak of the same i
  have hij : i = j := by
    obtain ⟨C, mC⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A L.M
    have h1 : C ≠ L.A := fun e => L.hAM (by
      rw [e] at mC; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mC.2))
    have h2 : C ≠ L.M := fun e => L.hAM (by rw [e] at mC; exact ax.h3 _ _ _ mC.2)
    have e := Real.exp_injective ((hX L mC.1 h1 h2).symm.trans (hY L mC.1 h1 h2))
    have p := (L.amFrame ax).len_pos ax (Ne.symm h1)
    rw [div_eq_div_iff hi.ne' hj.ne'] at e
    exact (mul_left_cancel₀ p.ne' e).symm
  rw [← hij] at h31
  have pi0 := Real.pi_pos
  have T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) {u v w : {X : P // G.Cong X P0 X Q0}}
      (_ : ¬ (G.planeG P0 Q0).Col u v w), ∃ (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame),
      Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i) ∧
        (G.planeG P0 Q0).SPar ∧ ArcLaw (G.planeG P0 Q0) (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
          (fun X Y => L.arcLen ax hup hn X.1 Y.1) i := fun {_ _} hPQ {_ _ _} n => by
    obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ n
    obtain ⟨Φ⟩ := aframe_exists axT
    have t := L.plane_trig ax hup hn axT h9 Φ hi h31
    exact ⟨axT, h9, Φ, t, plane_S ax hup hn hS hPQ n, L.arcLaw ax hup hn hS hX hR hPQ axT h9 Φ t⟩
  have gv : ∀ H X : P, girth ax (L.amFrame ax) H X =
      2 * Real.pi * i * Real.sinh ((L.amFrame ax).len ax H X / i) := fun H X => by
    unfold girth
    rw [circ_value ax hup hn (L.amFrame ax) hi (fun {_ _} hPQ {_ _ _} n => by
      obtain ⟨a, b, d, e, f, -⟩ := T3 hPQ n; exact ⟨a, b, d, e, f⟩) H X]
    refine ENNReal.toReal_ofReal ?_
    have := sinh_nn (div_nonneg ((L.amFrame ax).len_nonneg ax H X) hi.le)
    positivity
  -- the arc of an L-line over any chord
  have arc : ∀ {X Y : P}, X ≠ Y → L.arcLen ax hup hn X Y =
      2 * i * Real.sinh ((L.amFrame ax).len ax X Y / i / 2) := fun {X Y} h => by
    obtain ⟨Z, sZ, eZ⟩ := L.side_at ax hup hn (C := X) (D := Y)
    have hAZ : L.A ≠ Z := fun e => h (by rw [← e] at eZ; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eZ))
    obtain ⟨X', uX⟩ := under_exists ax (L.amFrame ax) L.hAM ⟨L.A, Or.inl rfl⟩ le_rfl
    obtain ⟨Y', uY⟩ := under_exists ax (L.amFrame ax) L.hAM ⟨Z, sZ.1.1⟩ le_rfl
    have r := (under_chord ax hup hn (L.amFrame ax) hi T3 L.hAM hAZ le_rfl uX uY).1
    rw [(L.amFrame ax).len_cong ax eZ] at r
    unfold arcLen at r ⊢
    rw [← L.arc_congr ax hup hn (fun L' => L'.arcCont_S ax hup hn hS) eZ]; exact r
  refine ⟨i, hi, hX, fun H X => by rw [gv, Real.sinh_eq]; ring, fun {P0 Q0} hPQ axT h9 Φ {l o} hl hg {A U N} n => ?_⟩
  subst hl hg
  have t := L.plane_trig ax hup hn axT h9 Φ hi h31
  have hT := plane_S ax hup hn hS hPQ Φ.nE
  have hAU := (ncne axT n).1
  have ho : ∀ X Y : {X : P // G.Cong X P0 X Q0}, girth ax (L.amFrame ax) X.1 Y.1 =
      2 * Real.pi * i * Real.sinh ((L.amFrame ax).len ax X.1 Y.1 / i) := fun X Y => gv X.1 Y.1
  refine ⟨fun {x} hx => ⟨⟨_, sphere_band axT h9 Φ hi t hT ho (N := N) hAU hx⟩, fun {B} b => ?_⟩,
    fun {x} hx => ⟨⟨_, sphere_ring axT h9 Φ hi t hT ho (N := N) hAU hx.le⟩, fun {R} b => ?_⟩,
    fun {p q} hp hq => ⟨⟨⟨_, tube_band axT h9 Φ hi t ho (N := N) hAU hq.le⟩, fun {B} b => ?_⟩,
      ⟨_, tube_ring axT h9 Φ hi t ho (N := N) hAU⟩, fun {R} b => ?_⟩⟩
  · have v : ∀ {u : ℝ}, 0 < u → u ≤ Real.pi →
        B 0 u = 2 * Real.pi * i ^ 2 * Real.sinh (x / i) ^ 2 * (1 - Real.cos u) := fun h0 h1 => by
      rw [band_unique axT (fun h0 h1 => pol_exists axT h9 Φ hi t n hx h0 h1) b
        (sphere_band axT h9 Φ hi t hT ho (N := N) hAU hx) h0 h1, Real.cos_zero]
    refine ⟨fun {u} h0 h1 {f k} pf pk => ⟨?_, fun hfk => ?_⟩, fun {f} lf => ?_⟩
    · change _ = _ * girth ax (L.amFrame ax) A.1 f.1 ^ 2
      rw [v h0 h1, gv, show (L.amFrame ax).len ax A.1 f.1 = x from pf.1]; field_simp
    · have c := pol_chord axT h9 Φ hi t hT hx le_rfl h0 h1 pf pk
      rw [sub_zero] at c
      rw [v h0 h1, arc (fun e => hfk (Subtype.ext e)), c]
      have e := Real.cos_two_mul (u / 2)
      have e2 := Real.sin_sq_add_cos_sq (u / 2)
      rw [show 2 * (u / 2) = u by ring] at e
      rw [show 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 by linarith]; ring
    · change _ = girth ax (L.amFrame ax) A.1 f.1 ^ 2 / _
      rw [v pi0 le_rfl, gv, show (L.amFrame ax).len ax A.1 f.1 = x from lf, Real.cos_pi]
      field_simp; ring
  · rw [ring_unique axT (fun h0 _ h2 h3 => pol_exists axT h9 Φ hi t n h0 h2 h3) b
      (sphere_ring axT h9 Φ hi t hT ho (N := N) hAU hx.le) hx le_rfl pi0 le_rfl, Real.cos_zero,
      Real.cos_pi, solidF_zero, solidF_eq]
    ring
  · rw [band_unique axT (fun h0 _ => tube_exists axT Φ hi t n hq.le h0) b
      (tube_band axT h9 Φ hi t ho (N := N) hAU hq.le) hp le_rfl]
    have e := Real.sinh_two_mul (q / i)
    rw [show 2 * (q / i) = 2 * q / i by ring, Real.sinh_eq (2 * q / i)] at e
    linear_combination (-(Real.pi * i * p)) * e
  · rw [ring_unique axT (fun h0 _ h2 _ => tube_exists axT Φ hi t n h0 h2) b
      (tube_ring axT h9 Φ hi t ho (N := N) hAU) hq le_rfl hp le_rfl, zero_div, Real.sinh_zero,
      Real.sinh_eq (q / i)]
    ring

end LFrame

end Tarski
end Bolyai.Absolute
