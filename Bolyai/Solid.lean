import Bolyai.Curves

/-!
# The parallel surface and the solid (§32, III)

`LFrame.bolyai_32_solid`: in S, over a triangle of area p,
* the surface at the distance x has the area t with t : p = ¼(e^{x/i} + e^{−x/i})² : 1 (`surf_eq`);
* the solid between p and this surface at the distance q has the volume
  ⅛pi(e^{2q/i} − e^{−2q/i}) + ½pq (`vol_eq`).  The text of 1832 prints ½pi in place of ⅛pi.

Volume is taken by its properties, for columns only (`IsVol`): the solids that stand on a plane
figure.  Layers of equal height over congruent triangles are equal, volumes add over the base and
over the height, and a thin layer over a small right triangle is nearly a prism.  Such a volume
exists (`vol_exists`), and it has no other value than the one above.  The area of the surface is
taken in the same way (`IsSurf`, `surf_exists`).

* `summit_formula`, `stands_chord`: sinh ½a′c′ = cosh x · sinh ½ac (units of i), for a′, c′ at the
  height x over a, c.
* `area_factor`: any two areas are proportional (§42), so a layer is a number times p.
* `factor_near`: small right triangles give this number, nearly cosh² u · (v − u).
* `layers`: adding up thin layers gives the difference of `solidF`.  No integral is used.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Real estimates -/

theorem exp_near {ε x : ℝ} (hε : 0 < ε) (h : x ≤ ε / (1 + ε)) : Real.exp x ≤ 1 + ε := by
  have h1 : 0 < 1 + ε := by linarith
  have h2 : 1 / (1 + ε) ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    have e : 1 / (1 + ε) = 1 - ε / (1 + ε) := by field_simp; ring
    linarith
  rw [Real.exp_neg, one_div] at h2
  exact (inv_le_inv₀ h1 (Real.exp_pos x)).1 h2

theorem cosh_near {ε x : ℝ} (hε : 0 < ε) (h0 : 0 ≤ x) (h : x ≤ ε / (1 + ε)) : Real.cosh x ≤ 1 + ε := by
  have h1 := exp_near hε h
  have h2 : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
  rw [Real.cosh_eq]; linarith

theorem sinh_nn {x : ℝ} (h : 0 ≤ x) : 0 ≤ Real.sinh x := _root_.le_trans h (self_le_sinh h)

theorem cosh_ge (x : ℝ) : 1 ≤ Real.cosh x := by
  have h1 := Real.cosh_pos x
  have h2 := Real.cosh_sq x
  by_contra h
  have h3 := mul_lt_mul_of_pos_left (not_le.1 h) h1
  linarith [pow_two (Real.cosh x), sq_nonneg (Real.sinh x), not_le.1 h]

/-- The chord y over the chord a, sinh y = K sinh a: in the small, y is nearly Ka. -/
theorem chord_near {ε K M a y : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 ≤ K) (hKM : K ≤ M)
    (ha : 0 ≤ a) (hy : 0 ≤ y) (e : Real.sinh y = K * Real.sinh a) (h : a * (2 * M) ≤ ε / (1 + ε)) :
    |y - K * a| ≤ ε * (K * a) := by
  have K0 : 0 ≤ K := by linarith
  have ha1 : a ≤ ε / (1 + ε) := by
    have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2 * M by linarith) ha
    linarith
  have c1 := cosh_near hε ha ha1
  have s1 := mul_le_mul_of_nonneg_left c1 ha
  have s2 := sinh_le_mul_cosh ha
  have Ka : 0 ≤ K * a := mul_nonneg K0 ha
  have y1 : y ≤ (1 + ε) * (K * a) := by
    have h1 := self_le_sinh hy
    have h2 := mul_le_mul_of_nonneg_left (_root_.le_trans s2 s1) K0
    rw [e] at h1; linarith
  have y2 : y ≤ ε / (1 + ε) := by
    have h1 := mul_le_mul_of_nonneg_right hKM ha
    have h2 := mul_le_mul_of_nonneg_right (show 1 + ε ≤ 2 by linarith) Ka
    linarith
  have c2 := cosh_near hε hy y2
  have h3 : K * a ≤ y * (1 + ε) := by
    have h4 := mul_le_mul_of_nonneg_left (self_le_sinh ha) K0
    have h5 := sinh_le_mul_cosh hy
    have h6 := mul_le_mul_of_nonneg_left c2 hy
    linarith
  have h7 : K * a - y ≤ ε * (K * a) := by
    have h8 : y * ε ≤ (K * a) * ε ∨ K * a ≤ y := by
      rcases _root_.le_total y (K * a) with q | q
      · exact Or.inl (mul_le_mul_of_nonneg_right q hε.le)
      · exact Or.inr q
    rcases h8 with q | q
    · linarith
    · have := mul_nonneg hε.le Ka
      linarith
  rw [abs_le]; constructor <;> linarith

/-- The antiderivative of cosh²(x/i): the height of the solid of §32.III over the unit of area. -/
noncomputable def solidF (i x : ℝ) : ℝ := i / 4 * Real.sinh (2 * x / i) + x / 2

theorem solidF_zero (i : ℝ) : solidF i 0 = 0 := by simp [solidF]

/-- Bolyai's form: ⅛i(e^{2x/i} − e^{−2x/i}) + ½x. -/
theorem solidF_eq (i x : ℝ) :
    solidF i x = 1 / 8 * i * (Real.exp (2 * x / i) - Real.exp (-(2 * x / i))) + x / 2 := by
  rw [solidF, Real.sinh_eq]; ring

/-- A thin layer: its F is nearly cosh² of the height times the thickness. -/
theorem solidF_near {i u v ε : ℝ} (hi : 0 < i) (hu : 0 ≤ u) (huv : u ≤ v) (hε : 0 < ε)
    (h : 2 * ((v - u) / i) ≤ ε / (1 + ε)) :
    |solidF i v - solidF i u - Real.cosh (u / i) ^ 2 * (v - u)| ≤
      ε * (Real.cosh (u / i) ^ 2 * (v - u)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = u / i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (v - u) / i := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have w0 : 0 ≤ w := by rw [hw]; exact div_nonneg (by linarith) hi.le
  have eu : u = i * a := by rw [ha]; field_simp
  have ev : v = i * (a + w) := by rw [ha, hw]; field_simp; ring
  rw [← hw] at h
  have e1 : 2 * v / i = (2 * a + w) + w := by rw [ev]; field_simp; ring
  have e2 : 2 * u / i = (2 * a + w) - w := by rw [eu]; field_simp; ring
  have c2 : Real.cosh a ^ 2 = (Real.cosh (2 * a) + 1) / 2 := by
    rw [Real.cosh_two_mul, Real.sinh_sq]; ring
  have key : solidF i v - solidF i u - Real.cosh (u / i) ^ 2 * (v - u) =
      i / 2 * (Real.cosh (2 * a + w) * Real.sinh w - Real.cosh (2 * a) * w) := by
    unfold solidF
    rw [e1, e2, Real.sinh_add, Real.sinh_sub, ← ha, c2, ev, eu]; ring
  have cp0 := Real.cosh_pos (2 * a)
  have cl : Real.cosh (2 * a) ≤ Real.cosh (2 * a + w) := by
    rw [Real.cosh_add]
    have h1 := mul_le_mul_of_nonneg_left (cosh_ge w) cp0.le
    have h2 := mul_nonneg (sinh_nn (show 0 ≤ 2 * a by linarith)) (sinh_nn w0)
    linarith
  have cu : Real.cosh (2 * a + w) ≤ Real.cosh (2 * a) * Real.exp w := by
    rw [Real.cosh_add, ← Real.cosh_add_sinh]
    have := mul_le_mul_of_nonneg_right (Real.sinh_lt_cosh (2 * a)).le (sinh_nn w0)
    linarith
  have sl := self_le_sinh w0
  have su : Real.sinh w ≤ w * Real.exp w := by
    refine _root_.le_trans (sinh_le_mul_cosh w0) (mul_le_mul_of_nonneg_left ?_ w0)
    rw [← Real.cosh_add_sinh]; linarith [sinh_nn w0]
  have E := exp_near hε h
  have E2 : Real.exp (2 * w) = Real.exp w * Real.exp w := by rw [← Real.exp_add]; ring_nf
  have b1 : Real.cosh (2 * a) * w ≤ Real.cosh (2 * a + w) * Real.sinh w :=
    mul_le_mul cl sl w0 (Real.cosh_pos _).le
  have b2 : Real.cosh (2 * a + w) * Real.sinh w ≤ Real.cosh (2 * a) * w * (1 + ε) := by
    have h1 := mul_le_mul cu su (sinh_nn w0) (mul_pos cp0 (Real.exp_pos w)).le
    have h2 := mul_le_mul_of_nonneg_left E (mul_nonneg cp0.le w0)
    rw [E2] at h2
    linarith
  have i2 : 0 ≤ i / 2 := by linarith
  have g1 := mul_nonneg i2 (sub_nonneg.2 b1)
  have g2 := mul_le_mul_of_nonneg_left (sub_le_sub_right b2 (Real.cosh (2 * a) * w)) i2
  have g3 : i / 2 * (Real.cosh (2 * a) * w * (1 + ε) - Real.cosh (2 * a) * w) ≤
      ε * (Real.cosh (u / i) ^ 2 * (v - u)) := by
    rw [← ha, c2, ev, eu]
    have := mul_nonneg hε.le (mul_nonneg hi.le w0)
    linarith
  rw [key, abs_of_nonneg g1]
  linarith

/-- Products of nearly equal factors: from the parts to the prism. -/
theorem prism_near {ε m f d1 d2 m' f' c1 c2 : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm' : 0 ≤ m') (hf' : 0 ≤ f') (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hm : |m - m'| ≤ ε / 10 * m') (hf : |f - f'| ≤ ε / 10 * f')
    (h1 : |d1 - c1| ≤ ε / 10 * c1) (h2 : |d2 - c2| ≤ ε / 10 * c2) {k : ℝ} (hk : 0 ≤ k)
    (e : m' * f' = k * (c1 * c2)) :
    |m * f - k * (d1 * d2)| ≤ ε * (k * (d1 * d2)) := by
  obtain ⟨η, hη⟩ : ∃ η, η = ε / 10 := ⟨_, rfl⟩
  have η0 : 0 < η := by linarith
  have η1 : η ≤ 1 / 10 := by linarith
  rw [← hη] at hm hf h1 h2
  rw [abs_le] at hm hf h1 h2
  have l0 : 0 ≤ 1 - η := by linarith
  have m1 : m * f ≤ ((1 + η) * m') * ((1 + η) * f') :=
    mul_le_mul (by linarith [hm.2]) (by linarith [hf.2])
      (by linarith [hf.1, mul_nonneg l0 hf']) (by positivity)
  have m2 : ((1 - η) * m') * ((1 - η) * f') ≤ m * f :=
    mul_le_mul (by linarith [hm.1]) (by linarith [hf.1])
      (mul_nonneg l0 hf') (by linarith [hm.1, mul_nonneg l0 hm'])
  have n1 : d1 * d2 ≤ ((1 + η) * c1) * ((1 + η) * c2) :=
    mul_le_mul (by linarith [h1.2]) (by linarith [h2.2])
      (by linarith [h2.1, mul_nonneg l0 hc2]) (by positivity)
  have n2 : ((1 - η) * c1) * ((1 - η) * c2) ≤ d1 * d2 :=
    mul_le_mul (by linarith [h1.1]) (by linarith [h2.1])
      (mul_nonneg l0 hc2) (by linarith [h1.1, mul_nonneg l0 hc1])
  have Q0 : 0 ≤ k * (c1 * c2) := by positivity
  have n1' := mul_le_mul_of_nonneg_left n1 hk
  have n2' := mul_le_mul_of_nonneg_left n2 hk
  have m1' : m * f ≤ (1 + η) ^ 2 * (k * (c1 * c2)) := by rw [← e]; linarith
  have m2' : (1 - η) ^ 2 * (k * (c1 * c2)) ≤ m * f := by rw [← e]; linarith
  have r1 : (1 + η) ^ 2 ≤ (1 + ε) * (1 - η) ^ 2 := by
    have : ε = 10 * η := by linarith
    rw [this]
    have h3 := mul_le_mul_of_nonneg_left η1 η0.le
    have h4 : 0 ≤ η * η * η := by positivity
    linarith
  have r2 : (1 - ε) * (1 + η) ^ 2 ≤ (1 - η) ^ 2 := by
    have : ε = 10 * η := by linarith
    rw [this]
    have h3 : 0 ≤ η * η := by positivity
    have h4 : 0 ≤ η * η * η := by positivity
    linarith
  have r1' := mul_le_mul_of_nonneg_right r1 Q0
  have r2' := mul_le_mul_of_nonneg_right r2 Q0
  have n2'' := mul_le_mul_of_nonneg_left n2' (show 0 ≤ 1 + ε by linarith)
  have n1'' := mul_le_mul_of_nonneg_left n1' (show 0 ≤ 1 - ε by linarith)
  rw [abs_le]; constructor <;> linarith

/-- … and from the prism back to the factor. -/
theorem prism_back {ε k m m' d1 d2 c1 c2 w : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hm' : 0 < m') (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hw : 0 ≤ w)
    (hk : 0 ≤ k) (h : |k * m - d1 * d2 / 2 * w| ≤ ε * (d1 * d2 / 2 * w))
    (hm : |m - m'| ≤ ε * m') (h1 : |d1 - c1| ≤ ε * c1) (h2 : |d2 - c2| ≤ ε * c2) {K : ℝ}
    (hK : 0 ≤ K) (e : c1 * c2 / 2 = K * m') : |k - K * w| ≤ 10 * ε * (K * w) := by
  rw [abs_le] at h hm h1 h2
  have l0 : 0 ≤ 1 - ε := by linarith
  have n1 : d1 * d2 ≤ ((1 + ε) * c1) * ((1 + ε) * c2) :=
    mul_le_mul (by linarith [h1.2]) (by linarith [h2.2])
      (by linarith [h2.1, mul_nonneg l0 hc2]) (by positivity)
  have n2 : ((1 - ε) * c1) * ((1 - ε) * c2) ≤ d1 * d2 :=
    mul_le_mul (by linarith [h1.1]) (by linarith [h2.1])
      (mul_nonneg l0 hc2) (by linarith [h1.1, mul_nonneg l0 hc1])
  have w2 : 0 ≤ w / 2 := by linarith
  have n1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n1 w2) (show 0 ≤ 1 + ε by linarith)
  have n2' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n2 w2) l0
  have k1 := mul_le_mul_of_nonneg_left (show (1 - ε) * m' ≤ m by linarith [hm.1]) hk
  have k2 := mul_le_mul_of_nonneg_left (show m ≤ (1 + ε) * m' by linarith [hm.2]) hk
  have a1 : (k * (1 - ε)) * m' ≤ ((1 + ε) ^ 3 * (K * w)) * m' := by
    have : ((1 + ε) ^ 3 * (K * w)) * m' = (1 + ε) ^ 3 * w * (K * m') := by ring
    rw [this, ← e]; linarith [h.2]
  have a2 : ((1 - ε) ^ 3 * (K * w)) * m' ≤ (k * (1 + ε)) * m' := by
    have : ((1 - ε) ^ 3 * (K * w)) * m' = (1 - ε) ^ 3 * w * (K * m') := by ring
    rw [this, ← e]; linarith [h.1]
  have b1 := le_of_mul_le_mul_right a1 hm'
  have b2 := le_of_mul_le_mul_right a2 hm'
  have Q0 : 0 ≤ K * w := mul_nonneg hK hw
  have e2 : 0 ≤ ε * ε := by positivity
  have e4 := mul_le_mul_of_nonneg_left hε1 hε.le
  have e5 := mul_le_mul_of_nonneg_left hε1 e2
  have r1 := mul_le_mul_of_nonneg_right (show (1 + ε) ^ 3 ≤ (1 + 10 * ε) * (1 - ε) by linarith) Q0
  have r2 := mul_le_mul_of_nonneg_right (show (1 - 10 * ε) * (1 + ε) ≤ (1 - ε) ^ 3 by linarith) Q0
  have p1 : 0 < 1 - ε := by linarith
  have p2 : 0 < 1 + ε := by linarith
  have c1' : k ≤ (1 + 10 * ε) * (K * w) := le_of_mul_le_mul_right (by linarith) p1
  have c2' : (1 - 10 * ε) * (K * w) ≤ k := le_of_mul_le_mul_right (by linarith) p2
  rw [abs_le]; constructor <;> linarith

/-- **Adding up thin layers**: an additive function of the interval that agrees with F up to 2εM per
unit of height on thin layers agrees with F. -/
theorem layers {c : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (add : ∀ {u v w : ℝ}, 0 ≤ u → u < v → v < w → c u w = c u v + c v w)
    (thin : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ q → v - u < δ →
      |c u v - (F v - F u)| ≤ ε * (v - u)) : c 0 q = F q - F 0 := by
  have main : ∀ ε : ℝ, 0 < ε → |c 0 q - (F q - F 0)| ≤ ε * q := by
    intro ε hε
    obtain ⟨δ, d0, T⟩ := thin ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (q / δ)
    have n0 : (0 : ℝ) < n := _root_.lt_trans (div_pos hq d0) hn
    have s0 : 0 < q / n := div_pos hq n0
    have s1 : q / n < δ := by rw [div_lt_iff₀ n0]; rw [div_lt_iff₀ d0] at hn; linarith
    have en : (n : ℝ) * (q / n) = q := by field_simp
    have ind : ∀ k : ℕ, k + 1 ≤ n → |c 0 ((k + 1 : ℕ) * (q / n)) - (F ((k + 1 : ℕ) * (q / n)) - F 0)| ≤
        ε * ((k + 1 : ℕ) * (q / n)) := by
      intro k
      have le : ∀ j : ℕ, j ≤ n → (j : ℝ) * (q / n) ≤ q := fun j hj => by
        have : (j : ℝ) ≤ n := by exact_mod_cast hj
        have := mul_le_mul_of_nonneg_right this s0.le
        linarith
      induction k with
      | zero =>
        intro h
        have := T le_rfl (v := (0 + 1 : ℕ) * (q / n)) (by simpa using s0) (le _ h) (by simpa using s1)
        simpa using this
      | succ k ih =>
        intro h
        have I := ih (by omega)
        have k0 : (0 : ℝ) < (k + 1 : ℕ) * (q / n) := by positivity
        have st : ((k + 1 + 1 : ℕ) : ℝ) * (q / n) = (k + 1 : ℕ) * (q / n) + q / n := by push_cast; ring
        have lt : ((k + 1 : ℕ) : ℝ) * (q / n) < (k + 1 + 1 : ℕ) * (q / n) := by rw [st]; linarith
        have J := T k0.le lt (le _ h) (by rw [st]; linarith)
        rw [add le_rfl k0 lt]
        rw [abs_le] at I J ⊢
        constructor <;> linarith [I.1, I.2, J.1, J.2]
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by
      have : n ≠ 0 := fun h => by rw [h] at n0; simp at n0
      omega⟩
    have := ind k (by omega)
    rw [← hk, en] at this
    exact this
  by_contra hne
  have p := abs_pos.2 (sub_ne_zero.2 hne)
  have := main (|c 0 q - (F q - F 0)| / (2 * q)) (by positivity)
  have e : |c 0 q - (F q - F 0)| / (2 * q) * q = |c 0 q - (F q - F 0)| / 2 := by field_simp
  rw [e] at this
  linarith

theorem cosh_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : Real.cosh x ≤ Real.cosh y := by
  have e : Real.cosh y = Real.cosh x * Real.cosh (y - x) + Real.sinh x * Real.sinh (y - x) := by
    rw [← Real.cosh_add]; ring_nf
  have h1 := mul_le_mul_of_nonneg_left (cosh_ge (y - x)) (Real.cosh_pos x).le
  have h2 := mul_nonneg (sinh_nn hx) (sinh_nn (show 0 ≤ y - x by linarith))
  rw [e]; linarith

theorem solidF_lt {i u v : ℝ} (hi : 0 < i) (huv : u < v) : 0 < solidF i v - solidF i u := by
  have h1 : Real.sinh (2 * u / i) < Real.sinh (2 * v / i) := by
    have h : 2 * u / i < 2 * v / i := div_lt_div_of_pos_right (by linarith) hi
    have a := Real.exp_lt_exp.2 h
    have b := Real.exp_lt_exp.2 (neg_lt_neg h)
    rw [Real.sinh_eq, Real.sinh_eq]; linarith
  have h2 := mul_lt_mul_of_pos_left h1 (show 0 < i / 4 by linarith)
  unfold solidF; linarith

/-! ### Two perpendiculars of equal height -/

section Summit

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i))
include ax h9 t

/-- **The chord over a base**: in a quadrilateral with right angles at the ends of ab and the equal
heights q, the sinh of half the summit is cosh q times the sinh of half the base (units of i). -/
theorem summit_formula {A B C D : P} (s : G.Saccheri A B C D) :
    Real.sinh (l D C / i / 2) = Real.cosh (l A D / i) * Real.sinh (l A B / i / 2) := by
  obtain ⟨hAB, hDA, hCB, hCD, nC, nD⟩ := sacc_ne ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 s
  obtain ⟨M, mM⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A B
  obtain ⟨N, mN⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 D C
  obtain ⟨p1, p2⟩ := sacc_mid ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 s mM mN
  obtain ⟨pD, pC, e, os⟩ := s
  have hMA : M ≠ A := fun k => hAB (by rw [k] at mM; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mM.2))
  have hMB : M ≠ B := fun k => hAB (by rw [k] at mM; exact ax.h3 _ _ _ mM.2)
  have hNC : N ≠ C := fun k => hCD (by rw [k] at mN; exact (ax.h3 _ _ _ mN.2).symm)
  have cM : G.Col A B M := by cb ax mM.1
  have cN : G.Col N C D := by cb ax mN.1
  have hMN : M ≠ N := fun k => by
    refine l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨nD, nC, M, cM, ?_⟩ (os_symm os)
    rw [k]; exact mN.1
  have pM : ∀ X, G.Col A B X → G.Per X M N := fun X k =>
    per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1 hMA.symm (c3 ax hAB cM (cll ax _ _) k)
  have pN : ∀ X, G.Col N C X → G.Per X N M := fun X k =>
    per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2) (fun k => hCD (by rw [← k] at mN; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mN.2) |>.symm))
      (c3 ax hNC (cll ax _ _) cN k)
  have dis : ∀ X, G.Col A B X → ¬ G.Col N C X := fun X k1 k2 =>
    hMN (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pM X k1) (pN X k2))
  have nN : ¬ G.Col A B N := fun k => dis N k (cll ax _ _)
  have o1 := os_of_disjoint ax h9 dis nN nC
  have cc : G.Col A B B := crr ax _ _
  have o2 : G.OS B M C N := os_symm (os_sameline ax hAB hMB.symm cc cM o1)
  have pB : G.Per C B M := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC hAB (by cp ax cM))
  obtain ⟨nCBN, nNMC, -, sA, -⟩ := right_quad ax h9 Φ pB (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pM B cc) |> per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7) hMB.symm (crr ax _ _)) o2
  have n1 : ¬ G.Col M B C := fun k => by obtain ⟨_, u, -⟩ := o2; exact u.1 (by cp ax k)
  have n2 : ¬ G.Col M N C := fun k => nNMC (by cp ax k)
  have k := t.compl n1 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB) n2 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pN C (crr ax _ _)))
    (by linarith [sA, ang_comm ax Φ (X := B) (Y := M) (Z := C) (fun k => n1 (by cp ax k))])
  have d0 := LFrame.sinh_pos_of_pos (t.pos (ncne ax n1).2.1)
  rw [div_mul_cancel₀ _ d0.ne'] at k
  have h1 : l D C / i = l C N / i + l C N / i := by
    have a := t.add mN.1
    have b : l D N / i = l N C / i := t.cong mN.2
    have b' : l N C / i = l C N / i := t.cong (ax.h1 _ _)
    rw [a, b, b']
  have h2 : l A B / i = l M B / i + l M B / i := by
    have a := t.add mM.1
    have b : l A M / i = l M B / i := t.cong mM.2
    rw [a, b]
  have h3 : l A D / i = l C B / i := t.cong (cong_trans ax.h1 ax.h2 e (ax.h1 _ _))
  rw [h1, h2, h3, add_self_div_two, add_self_div_two]
  exact k

end Summit

/-! ### Points over a plane -/

/-- **a′ stands over a at the height x**, on the side of z: a′a is perpendicular to the plane of p₀, q₀
at a and has the length x (for x = 0, a′ is a). -/
structure Stands (G : Tarski P) (P0 Q0 Z : P) (l : P → P → ℝ) (x : ℝ) (A A' : P) : Prop where
  perp : ∀ W, G.Cong W P0 W Q0 → G.Per A' A W
  len : l A A' = x
  side : A' = A ∨ G.OSP P0 Q0 Z A'

section Space

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax

/-- A perpendicular leaves its plane. -/
theorem normal_off {P0 Q0 A A' : P} (n : ∀ W, G.Cong W P0 W Q0 → G.Per A' A W) (h : A' ≠ A) :
    ¬ G.Cong A' P0 A' Q0 := fun k => by
  rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (n A' k) (by cp ax (cll ax A' A)) with e | e
  · exact h e
  · exact h e

include hup hn

/-- **Perpendiculars can be erected everywhere**: from one at a, one at b, of any length, on the same
side of the plane; the two lie in one plane. -/
theorem erect {P0 Q0 A B W0 A' U V : P} (hPQ : P0 ≠ Q0) (hA : G.Cong A P0 A Q0)
    (hB : G.Cong B P0 B Q0) (hW : G.Cong W0 P0 W0 Q0) (nW : ¬ G.Col A B W0)
    (n : ∀ W, G.Cong W P0 W Q0 → G.Per A' A W) (hA' : A' ≠ A) (hUV : U ≠ V) :
    ∃ B', (∀ W, G.Cong W P0 W Q0 → G.Per B' B W) ∧ G.Cong B B' U V ∧ G.OS A B A' B' ∧
      G.OSP P0 Q0 A' B' := by
  have hAB := (ncne ax nW).1
  have off := normal_off ax n hA'
  have nA : ¬ G.Col B A A' := fun k => off (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hAB.symm hB hA)
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nA
  have hQB : Q ≠ B := fun e => by
    obtain ⟨_, -, t⟩ := oQ
    exact t.1 (by rw [e]; exact cll ax _ _)
  obtain ⟨B', oB, eB⟩ := LFrame.ray_pt ax hQB hUV
  have os : G.OS B A A' B' := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ (cll ax _ _) (out_symm oB)
  have os' := os_swap ax.h3 ax.h4 ax.h6 ax.h7 os
  have pB : G.Per B' B A := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ) hQB (by
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oB; cp ax this)
  obtain ⟨P1, Q1, h1, a1, b1, c1⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B A'
  have d1 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAB a1 b1 c1 (os_symm os')
  exact ⟨B', normal_transport ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ h1 hA hB hW a1 b1 c1 d1 hAB nW hA' n oB.1 pB, eB, os',
    LFrame.os_osp ax hup hn hAB hA hB off os'⟩

/-- Two points over a and b at one height, on one side of the plane, are the summit of a quadrilateral
with two right angles over ab. -/
theorem over_sacc {P0 Q0 Z A B W0 A' B' : P} {F : G.Frame} {x : ℝ} (hPQ : P0 ≠ Q0)
    (hA : G.Cong A P0 A Q0) (hB : G.Cong B P0 B Q0) (hW : G.Cong W0 P0 W0 Q0) (nW : ¬ G.Col A B W0)
    (hx : 0 < x) (oA : Stands G P0 Q0 Z (F.len ax) x A A') (oB : Stands G P0 Q0 Z (F.len ax) x B B') :
    G.Saccheri A B B' A' := by
  have ne : ∀ {C C' : P}, Stands G P0 Q0 Z (F.len ax) x C C' → C' ≠ C := fun o e => by
    have := o.len; rw [e, F.len_self ax] at this; linarith
  have sd : ∀ {C C' : P}, Stands G P0 Q0 Z (F.len ax) x C C' → G.OSP P0 Q0 Z C' := fun o =>
    o.side.resolve_left (ne o)
  obtain ⟨B2, n2, e2, os, osp⟩ := erect ax hup hn hPQ hA hB hW nW oA.perp (ne oA) (ne oA).symm
  have sy : ∀ {X Y : P}, G.OSP P0 Q0 X Y → G.OSP P0 Q0 Y X := fun ⟨T, a, b⟩ => ⟨T, b, a⟩
  have tr := fun {X Y Z' : P} (a : G.OSP P0 Q0 X Y) (b : G.OSP P0 Q0 Y Z') =>
    osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hA hB hW nW a b
  have s2 : G.OSP P0 Q0 B' B2 := tr (sy (sd oB)) (tr (sd oA) osp)
  have hB2 : B2 ≠ B := fun e => (ne oA) (by
    rw [e] at e2; exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 e2)).symm)
  have k := normal_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hA hW hB (fun k => nW (by cp ax k)) oB.perp n2 (ne oB) hB2
  have eq : B' = B2 := by
    rcases k with b | b | b
    · exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ⟨ne oB, hB2, Or.inl b⟩ (cong_trans ax.h1 ax.h2 ((F.cong_iff_len_eq ax).2 (oB.len.trans oA.len.symm)) (cong_symm ax.h1 ax.h2 e2))
    · exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ⟨ne oB, hB2, Or.inr (bs ax b)⟩ (cong_trans ax.h1 ax.h2 ((F.cong_iff_len_eq ax).2 (oB.len.trans oA.len.symm)) (cong_symm ax.h1 ax.h2 e2))
    · exact absurd ⟨normal_off ax oB.perp (ne oB), normal_off ax n2 hB2, B, hB, bs ax b⟩
        (osp_not_tsp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hA hB hW nW s2)
  rw [← eq] at e2 os
  exact ⟨oA.perp B hB, per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (oB.perp A hA), cong_symm ax.h1 ax.h2 e2, os_symm os⟩

/-- Over every point of the plane there is a point at every height. -/
theorem over_exists {P0 Q0 A B C : P} (F : G.Frame) (hPQ : P0 ≠ Q0)
    (hA : G.Cong A P0 A Q0) (hB : G.Cong B P0 B Q0) (hC : G.Cong C P0 C Q0) (n : ¬ G.Col A C B)
    {x : ℝ} (hx : 0 ≤ x) : ∃ Z A' B' C', Stands G P0 Q0 Z (F.len ax) x A A' ∧
      Stands G P0 Q0 Z (F.len ax) x B B' ∧ Stands G P0 Q0 Z (F.len ax) x C C' := by
  rcases eq_or_lt_of_le hx with e | hx
  · have o : ∀ D, Stands G P0 Q0 A (F.len ax) x D D := fun D =>
      ⟨fun W _ => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W D), by rw [F.len_self ax, e], Or.inl rfl⟩
    exact ⟨A, A, B, C, o A, o B, o C⟩
  · obtain ⟨X, hX, p1, p2⟩ := hn C A B
    have nX := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hC hA hB n hX (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2)
    obtain ⟨-, l0⟩ := LFrame.eqFoot_spec ax F hx.le
    have hUV : F.O ≠ LFrame.eqFoot ax F x := fun e => by rw [← e, F.len_self ax] at l0; linarith
    obtain ⟨A', a1, a2, -, a4⟩ := erect ax hup hn hPQ hC hA hB (fun k => n (by cp ax k)) nX hX hUV
    obtain ⟨B', b1, b2, -, b4⟩ := erect ax hup hn hPQ hC hB hA (fun k => n (by cp ax k)) nX hX hUV
    have hA'A : A' ≠ A := fun e => hUV (by rw [e] at a2; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 a2))
    obtain ⟨C', c1, c2, -, c4⟩ := erect ax hup hn hPQ hA hC hB n a1 hA'A hUV
    exact ⟨X, A', B', C', ⟨a1, (F.len_cong ax a2).trans l0, Or.inr a4⟩,
      ⟨b1, (F.len_cong ax b2).trans l0, Or.inr b4⟩,
      ⟨c1, (F.len_cong ax c2).trans l0, Or.inr (osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hA hC hB n a4 c4)⟩⟩

end Space

/-! ### The parallel surface and the solid -/

/-- **The area of the surface at the distance x from a plane** (§32.III), by its properties.  τ A B C
stands for the part of the surface over the triangle abc.  It is an area as a function of the base
(positive, equal over congruent triangles, additive), and flat in the small: over a small right
triangle it is nearly ½ · b′c′ · a′c′, where a′, b′, c′ are the points of the surface over a, b, c. -/
structure IsSurf (G : Tarski P) (P0 Q0 : P) (l : P → P → ℝ) (x : ℝ)
    (τ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
      {X : P // G.Cong X P0 X Q0} → ℝ) : Prop where
  area : IsArea (G.planeG P0 Q0) τ
  flat : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {A B C : {X : P // G.Cong X P0 X Q0}} {Z A' B' C' : P},
    ¬ (G.planeG P0 Q0).Col A C B → (G.planeG P0 Q0).Per A C B → l B.1 C.1 < δ → l A.1 C.1 < δ →
    Stands G P0 Q0 Z l x A.1 A' → Stands G P0 Q0 Z l x B.1 B' → Stands G P0 Q0 Z l x C.1 C' →
      |τ A C B - l B' C' * l A' C' / 2| ≤ ε * (l B' C' * l A' C' / 2)

/-- **The volume of columns**, by its properties.  V A B C u v stands for the part between the heights u
and v of the column over the triangle abc.
* `area`: every layer is, as a function of the base, positive, equal over congruent triangles, and
  additive;
* `add`: layers on top of each other add up;
* `flat`: in the small it is a prism: a thin layer from u to v over a small right triangle is nearly
  ½ · b′c′ · a′c′ · (v − u), where a′, b′, c′ stand over a, b, c at the height u — up to any relative
  error, for all layers below a given height q. -/
structure IsVol (G : Tarski P) (P0 Q0 : P) (l : P → P → ℝ)
    (V : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
      {X : P // G.Cong X P0 X Q0} → ℝ → ℝ → ℝ) : Prop where
  area : ∀ {u v : ℝ}, 0 ≤ u → u < v → IsArea (G.planeG P0 Q0) (fun A B C => V A B C u v)
  add : ∀ (A B C : {X : P // G.Cong X P0 X Q0}) {u v w : ℝ}, 0 ≤ u → u < v → v < w →
    V A B C u w = V A B C u v + V A B C v w
  flat : ∀ q : ℝ, 0 < q → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ q →
    v - u < δ → ∀ {A B C : {X : P // G.Cong X P0 X Q0}} {Z A' B' C' : P},
    ¬ (G.planeG P0 Q0).Col A C B → (G.planeG P0 Q0).Per A C B → l B.1 C.1 < δ → l A.1 C.1 < δ →
    Stands G P0 Q0 Z l u A.1 A' → Stands G P0 Q0 Z l u B.1 B' → Stands G P0 Q0 Z l u C.1 C' →
      |V A C B u v - l B' C' * l A' C' / 2 * (v - u)| ≤ ε * (l B' C' * l A' C' / 2 * (v - u))

theorem isArea_mul {T : Tarski P} {μ : P → P → P → ℝ} (m : IsArea T μ) {k : ℝ} (hk : 0 < k) :
    IsArea T (fun A B C => μ A B C * k) :=
  ⟨fun h => by simp only [m.zero h, zero_mul], fun n => mul_pos (m.pos n) hk,
    fun n a b d => by simp only [m.congr n a b d], fun n => by simp only [m.rot n],
    fun n => by simp only [m.swap n], fun n b h1 h2 => by simp only [m.add n b h1 h2, add_mul]⟩

section Factor

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame)
include ax h9

/-- In S any two areas are proportional (§42). -/
theorem area_factor (hS : G.SPar) {μ ν : P → P → P → ℝ} (m : IsArea G μ) (n : IsArea G ν) :
    ∃ k : ℝ, 0 < k ∧ ∀ A B C : P, ν A B C = k * μ A B C := by
  obtain ⟨Φ⟩ := aframe_exists ax
  obtain ⟨a, ha, e⟩ := bolyai_42 ax h9 Φ hS m
  obtain ⟨b, hb, e'⟩ := bolyai_42 ax h9 Φ hS n
  exact ⟨b / a, div_pos hb ha, fun A B C => by rw [e, e']; field_simp⟩

omit h9 in
/-- A right triangle with two equal legs of any length. -/
theorem small_right {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
    (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) {s : ℝ} (hs : 0 < s) :
    ∃ X Y O, ¬ G.Col X O Y ∧ G.Per X O Y ∧ l X O = s ∧ l Y O = s := by
  have n0 : ¬ G.Col Φ.A0 Φ.O Φ.E0 := fun k => Φ.nE (by cp ax k)
  obtain ⟨X, oX, lX⟩ := t.lay (ncne ax n0).1.symm (div_pos hs hi)
  obtain ⟨Y, oY, lY⟩ := t.lay (ncne ax n0).2.2 (div_pos hs hi)
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  have nX : ¬ G.Col X Φ.O Φ.E0 := fun k => n0 (c3 ax oX.1.symm cX (cll ax _ _) (by cp ax k))
  have n : ¬ G.Col X Φ.O Y := fun k => nX (c3 ax oY.1.symm (by cp ax k) (cll ax _ _) cY)
  have pX : G.Per X Φ.O Φ.E0 := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 Φ.per oX.2.1 (by cp ax cX)
  have p : G.Per X Φ.O Y := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX) oY.2.1 (by cp ax cY))
  have v : ∀ {U : P}, l Φ.O U / i = s / i → l U Φ.O = s := fun {U} e => by
    have h : l U Φ.O / i = l Φ.O U / i := t.cong (ax.h1 _ _)
    rw [e, div_left_inj₀ hi.ne'] at h; exact h
  exact ⟨X, Y, Φ.O, n, p, v lX, v lY⟩

end Factor

section Solid

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i))
include hup hn T3

/-- **The chord of the parallel surface**: sinh ½a′c′ = cosh x · sinh ½ac (units of i). -/
theorem stands_chord {P0 Q0 Z A C W0 A' C' : P} {x : ℝ} (hPQ : P0 ≠ Q0)
    (hA : G.Cong A P0 A Q0) (hC : G.Cong C P0 C Q0) (hW : G.Cong W0 P0 W0 Q0) (nW : ¬ G.Col A C W0)
    (hx : 0 ≤ x) (oA : Stands G P0 Q0 Z (F.len ax) x A A') (oC : Stands G P0 Q0 Z (F.len ax) x C C') :
    Real.sinh (F.len ax A' C' / i / 2) = Real.cosh (x / i) * Real.sinh (F.len ax A C / i / 2) := by
  rcases eq_or_lt_of_le hx with e | hx
  · have e1 := (F.len_eq_zero_iff ax).1 (oA.len.trans e.symm)
    have e2 := (F.len_eq_zero_iff ax).1 (oC.len.trans e.symm)
    rw [← e1, ← e2, ← e, zero_div, Real.cosh_zero, one_mul]
  · have s := over_sacc ax hup hn hPQ hA hC hW nW hx oA oC
    obtain ⟨p1, p2, e, os⟩ := s
    have hAC := (ncne ax nW).1
    obtain ⟨_, -, t2⟩ := id os
    obtain ⟨R, S, hRS, a1, c1, a2⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A C A'
    have c2 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAC a1 c1 a2 os
    have nT : ¬ (G.planeG R S).Col ⟨A, a1⟩ ⟨C, c1⟩ ⟨A', a2⟩ := t2.1
    obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hRS nT
    obtain ⟨Φ⟩ := aframe_exists axT
    have sT : (G.planeG R S).Saccheri ⟨A, a1⟩ ⟨C, c1⟩ ⟨C', c2⟩ ⟨A', a2⟩ :=
      ⟨per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨A', a2⟩) (b := ⟨A, a1⟩) (c := ⟨C, c1⟩) p1,
        per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨A, a1⟩) (b := ⟨C, c1⟩) (c := ⟨C', c2⟩) p2, e,
        os_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (u := ⟨A, a1⟩) (v := ⟨C, c1⟩) (x := ⟨C', c2⟩) (y := ⟨A', a2⟩) hAC os⟩
    have k := summit_formula axT h9 Φ (T3 hRS axT h9 Φ) sT
    rw [oA.len] at k
    exact k

include hi in
/-- The chord a′c′ is nearly cosh x · ac in the small. -/
theorem stands_near {P0 Q0 Z A C W0 A' C' : P} {x M ε : ℝ} (hPQ : P0 ≠ Q0)
    (hA : G.Cong A P0 A Q0) (hC : G.Cong C P0 C Q0) (hW : G.Cong W0 P0 W0 Q0) (nW : ¬ G.Col A C W0)
    (hx : 0 ≤ x) (oA : Stands G P0 Q0 Z (F.len ax) x A A') (oC : Stands G P0 Q0 Z (F.len ax) x C C')
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : Real.cosh (x / i) ≤ M)
    (h : F.len ax A C * M ≤ i * (ε / (1 + ε))) :
    |F.len ax A' C' - Real.cosh (x / i) * F.len ax A C| ≤ ε * (Real.cosh (x / i) * F.len ax A C) := by
  have k := stands_chord ax hup hn F T3 hPQ hA hC hW nW hx oA oC
  have l1 := F.len_nonneg ax A C
  have l2 := F.len_nonneg ax A' C'
  have r := chord_near hε hε1 (cosh_ge (x / i)) hM (by positivity) (by positivity) k (by
    have e : F.len ax A C / i / 2 * (2 * M) = F.len ax A C * M / i := by ring
    rw [e, div_le_iff₀ hi]; linarith)
  have i2 : 0 < 2 * i := by linarith
  have e1 : F.len ax A' C' - Real.cosh (x / i) * F.len ax A C =
      2 * i * (F.len ax A' C' / i / 2 - Real.cosh (x / i) * (F.len ax A C / i / 2)) := by field_simp
  have e2 : ε * (Real.cosh (x / i) * F.len ax A C) =
      2 * i * (ε * (Real.cosh (x / i) * (F.len ax A C / i / 2))) := by field_simp
  rw [e1, abs_mul, abs_of_pos i2, e2]
  exact mul_le_mul_of_nonneg_left r i2.le

variable {P0 Q0 : P} (hPQ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (h9 : (G.planeG P0 Q0).A9)
  {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
  (hf : FlatSmall (G.planeG P0 Q0) μ (fun X Y => F.len ax X.1 Y.1))
include hi hPQ axT h9 hf

/-- From the small right triangles to the factor: if k · μ is nearly ½ · b′c′ · a′c′ · w in the small,
for the points at the height u, then k is nearly cosh² u · w. -/
theorem factor_near {u w k ε : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (hk : 0 < k) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (H : ∃ δ : ℝ, 0 < δ ∧ ∀ {A B C : {X : P // G.Cong X P0 X Q0}} {Z A' B' C' : P},
      ¬ (G.planeG P0 Q0).Col A C B → (G.planeG P0 Q0).Per A C B →
      F.len ax B.1 C.1 < δ → F.len ax A.1 C.1 < δ →
      Stands G P0 Q0 Z (F.len ax) u A.1 A' → Stands G P0 Q0 Z (F.len ax) u B.1 B' →
      Stands G P0 Q0 Z (F.len ax) u C.1 C' →
        |k * μ A C B - F.len ax B' C' * F.len ax A' C' / 2 * w| ≤
          ε * (F.len ax B' C' * F.len ax A' C' / 2 * w)) :
    |k - Real.cosh (u / i) ^ 2 * w| ≤ 10 * ε * (Real.cosh (u / i) ^ 2 * w) := by
  obtain ⟨δ, d0, H⟩ := H
  obtain ⟨δ1, d1, H1⟩ := hf ε hε
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨K, hK⟩ : ∃ K, K = Real.cosh (u / i) := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; exact cosh_ge _
  have K0 : 0 < K := by linarith
  obtain ⟨s, s0, s1, s2, s3⟩ : ∃ s : ℝ, 0 < s ∧ s < δ ∧ s < δ1 ∧ s * K ≤ i * (ε / (1 + ε)) := by
    refine ⟨min (min (δ / 2) (δ1 / 2)) (i * (ε / (1 + ε)) / K), by positivity, ?_, ?_, ?_⟩
    · have a := min_le_left (min (δ / 2) (δ1 / 2)) (i * (ε / (1 + ε)) / K)
      have b := min_le_left (δ / 2) (δ1 / 2)
      linarith
    · have a := min_le_left (min (δ / 2) (δ1 / 2)) (i * (ε / (1 + ε)) / K)
      have b := min_le_right (δ / 2) (δ1 / 2)
      linarith
    · exact (le_div_iff₀ K0).1 (min_le_right _ _)
  obtain ⟨A, B, C, n, p, lA, lB⟩ := small_right axT Φ hi (T3 hPQ axT h9 Φ) s0
  have n' : ¬ G.Col A.1 C.1 B.1 := n
  have nB : ¬ G.Col B.1 C.1 A.1 := fun k => n' (by cp ax k)
  obtain ⟨Z, A', B', C', oA, oB, oC⟩ := over_exists ax hup hn F hPQ A.2 B.2 C.2 n' hu
  have E := H n p (by rw [lB]; exact s1) (by rw [lA]; exact s1) oA oB oC
  have E1 : |μ A C B - F.len ax B.1 C.1 * F.len ax A.1 C.1 / 2| ≤
      ε * (F.len ax B.1 C.1 * F.len ax A.1 C.1 / 2) := H1 n p (lB.trans_lt s2) (lA.trans_lt s2)
  have a1 := stands_near ax hup hn F hi T3 (M := K) hPQ A.2 C.2 B.2 n' hu oA oC hε (by linarith)
    hK.symm.le (by rw [lA]; exact s3)
  have b1 := stands_near ax hup hn F hi T3 (M := K) hPQ B.2 C.2 A.2 nB hu oB oC hε (by linarith)
    hK.symm.le (by rw [lB]; exact s3)
  rw [lA] at a1 E1
  rw [lB] at b1 E1
  rw [← hK] at a1 b1 ⊢
  exact prism_back hε hε1 (by positivity) (by positivity) (by positivity) hw hk.le E E1 b1 a1
    (by positivity) (by ring)

variable (hS : (G.planeG P0 Q0).SPar) (m : IsArea (G.planeG P0 Q0) μ)
include hS m

/-- **§32.III: t : p = ¼(e^{x/i} + e^{−x/i})² : 1** — the surface at the distance x from the plane. -/
theorem surf_eq {x : ℝ} (hx : 0 ≤ x)
    {τ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
    (s : IsSurf G P0 Q0 (F.len ax) x τ) (A B C : {X : P // G.Cong X P0 X Q0}) :
    τ A B C = Real.cosh (x / i) ^ 2 * μ A B C := by
  obtain ⟨k, hk, e⟩ := area_factor axT h9 hS m s.area
  suffices h : k = Real.cosh (x / i) ^ 2 by rw [e, h]
  have N : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 → |k - Real.cosh (x / i) ^ 2| ≤ 10 * ε * Real.cosh (x / i) ^ 2 := by
    intro ε hε hε1
    have := factor_near ax hup hn F hi T3 hPQ axT h9 hf hx (w := 1) zero_le_one hk hε hε1 (by
      obtain ⟨δ, d0, H⟩ := s.flat ε hε
      refine ⟨δ, d0, fun n p h1 h2 oA oB oC => ?_⟩
      have := H n p h1 h2 oA oB oC
      rw [e] at this
      simpa only [mul_one] using this)
    simpa only [mul_one] using this
  by_contra hne
  have p := abs_pos.2 (sub_ne_zero.2 hne)
  have h1 := N (min (1 / 10) (|k - Real.cosh (x / i) ^ 2| / (20 * Real.cosh (x / i) ^ 2)))
    (lt_min (by norm_num) (by positivity)) (min_le_left _ _)
  have h2 := min_le_right (1 / 10) (|k - Real.cosh (x / i) ^ 2| / (20 * Real.cosh (x / i) ^ 2))
  rw [le_div_iff₀ (by positivity)] at h2
  linarith

/-- **§32.III: the solid**, for the triangle abc of area p and the height q:
p · (⅛ i (e^{2q/i} − e^{−2q/i}) + ½ q). -/
theorem vol_eq
    {V : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
      ℝ → ℝ → ℝ} (s : IsVol G P0 Q0 (F.len ax) V) (A B C : {X : P // G.Cong X P0 X Q0}) {q : ℝ}
    (hq : 0 < q) : V A B C 0 q = μ A B C * solidF i q := by
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨A0, B0, C0, n0, -, -, -⟩ := small_right axT Φ hi (T3 hPQ axT h9 Φ) one_pos
  have m0 := m.pos n0
  -- the factor of the layer from u to v
  have K : ∀ {u v : ℝ}, 0 ≤ u → u < v → 0 < V A0 C0 B0 u v / μ A0 C0 B0 ∧
      ∀ X Y Z, V X Y Z u v = V A0 C0 B0 u v / μ A0 C0 B0 * μ X Y Z := fun {u v} hu huv => by
    obtain ⟨k, hk, e⟩ := area_factor axT h9 hS m (s.area hu huv)
    have ek : V A0 C0 B0 u v / μ A0 C0 B0 = k := by rw [e, mul_div_assoc, div_self m0.ne', mul_one]
    rw [ek]; exact ⟨hk, e⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Real.cosh (q / i) ^ 2 := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; have := Real.cosh_pos (q / i); positivity
  have L := layers (c := fun u v => V A0 C0 B0 u v / μ A0 C0 B0) (F := solidF i) hq
    (fun hu h1 h2 => by simp only [s.add _ _ _ hu h1 h2, add_div]) (fun ε hε => by
      obtain ⟨η, η0, η1, η2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ∧ 11 * η * M ≤ ε := by
        refine ⟨min (1 / 10) (ε / (11 * M)), by positivity, min_le_left _ _, ?_⟩
        have := min_le_right (1 / 10) (ε / (11 * M))
        rw [le_div_iff₀ (by positivity)] at this; linarith
      obtain ⟨δ, d0, H⟩ := s.flat q hq η η0
      refine ⟨min δ (i * (η / (1 + η)) / 2), by positivity, fun {u v} hu huv hv hd => ?_⟩
      obtain ⟨k0, e⟩ := K hu huv
      have w0 : 0 < v - u := by linarith
      have a := factor_near ax hup hn F hi T3 hPQ axT h9 hf hu (w := v - u) w0.le k0 η0 η1
        ⟨δ, d0, fun n p h1 h2 oA oB oC => by
          have := H hu huv hv (_root_.lt_of_lt_of_le hd (min_le_left _ _)) n p h1 h2 oA oB oC
          rw [e] at this; exact this⟩
      have b := solidF_near hi hu huv.le η0 (by
        have := _root_.lt_of_lt_of_le hd (min_le_right _ _)
        rw [← mul_div_assoc, div_le_iff₀ hi]; linarith)
      have cM : Real.cosh (u / i) ^ 2 ≤ M := by
        rw [hM]
        refine pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_mono (by positivity) ?_) 2
        exact div_le_div_of_nonneg_right (by linarith) hi.le
      have g1 := mul_le_mul_of_nonneg_right cM w0.le
      have g2 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 11 * η by linarith)
      have g3 := mul_le_mul_of_nonneg_right η2 w0.le
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1, a.2, b.1, b.2])
  rw [(K le_rfl hq).2 A B C]
  simp only [solidF_zero, sub_zero] at L
  rw [L]; ring

omit axT h9 hS in
/-- Such an area of the parallel surface exists. -/
theorem surf_exists {x : ℝ} (hx : 0 ≤ x) :
    IsSurf G P0 Q0 (F.len ax) x (fun A B C => μ A B C * Real.cosh (x / i) ^ 2) := by
  have c0 := Real.cosh_pos (x / i)
  refine ⟨isArea_mul m (by positivity), fun ε hε => ?_⟩
  obtain ⟨ε1, e0, e1, e2⟩ : ∃ ε1 : ℝ, 0 < ε1 ∧ ε1 ≤ 1 ∧ ε1 ≤ ε :=
    ⟨min 1 ε, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, d0, H⟩ := hf (ε1 / 10) (by positivity)
  refine ⟨min δ (i * (ε1 / 10 / (1 + ε1 / 10)) / Real.cosh (x / i)), by positivity,
    fun {A B C Z A' B' C'} n p h1 h2 oA oB oC => ?_⟩
  have n' : ¬ G.Col A.1 C.1 B.1 := n
  have nB : ¬ G.Col B.1 C.1 A.1 := fun k => n' (by cp ax k)
  have sm : ∀ {a : ℝ}, a < min δ (i * (ε1 / 10 / (1 + ε1 / 10)) / Real.cosh (x / i)) →
      a * Real.cosh (x / i) ≤ i * (ε1 / 10 / (1 + ε1 / 10)) := fun h =>
    (le_div_iff₀ c0).1 (_root_.le_trans h.le (min_le_right _ _))
  have a1 := stands_near ax hup hn F hi T3 hPQ A.2 C.2 B.2 n' hx oA oC
    (show 0 < ε1 / 10 by positivity) (by linarith) le_rfl (sm h2)
  have b1 := stands_near ax hup hn F hi T3 hPQ B.2 C.2 A.2 nB hx oB oC
    (show 0 < ε1 / 10 by positivity) (by linarith) le_rfl (sm h1)
  have g := H n p (_root_.lt_of_lt_of_le h1 (min_le_left _ _)) (_root_.lt_of_lt_of_le h2 (min_le_left _ _))
  have lA := F.len_nonneg ax A.1 C.1
  have lB := F.len_nonneg ax B.1 C.1
  have lA' := F.len_nonneg ax A' C'
  have lB' := F.len_nonneg ax B' C'
  have r := prism_near (f := Real.cosh (x / i) ^ 2) (f' := Real.cosh (x / i) ^ 2) e0 e1
    (by positivity) (by positivity) (by positivity) (by positivity) g
    (by rw [sub_self, abs_zero]; positivity) b1 a1 (k := 1 / 2) (by norm_num) (by ring)
  have r2 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ F.len ax B' C' * F.len ax A' C' / 2 by positivity)
  rw [show F.len ax B' C' * F.len ax A' C' / 2 = 1 / 2 * (F.len ax B' C' * F.len ax A' C') by ring] at r2 ⊢
  exact _root_.le_trans r r2

omit axT h9 hS in
/-- **Such a volume of columns exists.** -/
theorem vol_exists :
    IsVol G P0 Q0 (F.len ax) (fun A B C u v => μ A B C * (solidF i v - solidF i u)) := by
  refine ⟨fun {u v} hu huv => isArea_mul m (solidF_lt hi huv),
    fun A B C u v w _ _ _ => by ring, fun q hq ε hε => ?_⟩
  obtain ⟨ε1, e0, e1, e2⟩ : ∃ ε1 : ℝ, 0 < ε1 ∧ ε1 ≤ 1 ∧ ε1 ≤ ε :=
    ⟨min 1 ε, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, d0, H⟩ := hf (ε1 / 10) (by positivity)
  have M0 := Real.cosh_pos (q / i)
  obtain ⟨r, hr⟩ : ∃ r, r = i * (ε1 / 10 / (1 + ε1 / 10)) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  refine ⟨min δ (min (r / Real.cosh (q / i)) (r / 2)), by positivity,
    fun {u v} hu huv hv hd {A B C Z A' B' C'} n p h1 h2 oA oB oC => ?_⟩
  have n' : ¬ G.Col A.1 C.1 B.1 := n
  have nB : ¬ G.Col B.1 C.1 A.1 := fun k => n' (by cp ax k)
  have cM : Real.cosh (u / i) ≤ Real.cosh (q / i) :=
    cosh_mono (by positivity) (div_le_div_of_nonneg_right (by linarith) hi.le)
  have sm : ∀ {a : ℝ}, a < min δ (min (r / Real.cosh (q / i)) (r / 2)) →
      a < δ ∧ a * Real.cosh (q / i) ≤ i * (ε1 / 10 / (1 + ε1 / 10)) ∧ a < r / 2 := fun h => by
    obtain ⟨a1, a2⟩ := lt_min_iff.1 h
    obtain ⟨a3, a4⟩ := lt_min_iff.1 a2
    exact ⟨a1, by rw [← hr]; exact (le_div_iff₀ M0).1 a3.le, a4⟩
  have a1 := stands_near ax hup hn F hi T3 hPQ A.2 C.2 B.2 n' hu oA oC
    (show 0 < ε1 / 10 by positivity) (by linarith) cM (sm h2).2.1
  have b1 := stands_near ax hup hn F hi T3 hPQ B.2 C.2 A.2 nB hu oB oC
    (show 0 < ε1 / 10 by positivity) (by linarith) cM (sm h1).2.1
  have g := H n p (sm h1).1 (sm h2).1
  have f := solidF_near hi hu huv.le (show 0 < ε1 / 10 by positivity) (by
    have := (sm hd).2.2
    rw [hr] at this
    rw [← mul_div_assoc, div_le_iff₀ hi]; linarith)
  have lA := F.len_nonneg ax A.1 C.1
  have lB := F.len_nonneg ax B.1 C.1
  have lA' := F.len_nonneg ax A' C'
  have lB' := F.len_nonneg ax B' C'
  have R := prism_near e0 e1 (by positivity) (by positivity) (by positivity) (by positivity) g f b1 a1
    (k := (v - u) / 2) (by linarith) (by ring)
  have r2 := mul_le_mul_of_nonneg_right e2
    (show 0 ≤ F.len ax B' C' * F.len ax A' C' / 2 * (v - u) by positivity)
  rw [show F.len ax B' C' * F.len ax A' C' / 2 * (v - u) =
    (v - u) / 2 * (F.len ax B' C' * F.len ax A' C') by ring] at r2 ⊢
  exact _root_.le_trans R r2

end Solid

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax

/-- **Bolyai, Appendix §32, III: the parallel surface and the solid**, "sine integratione".  In S let i
be the length of §30, p the area of a triangle abc of a plane, for an area that is flat in the small.
1. The surface at the distance x over abc has the area t with t : p = ¼(e^{x/i} + e^{−x/i})² : 1.
2. The solid between p, the surface t at the distance q, and the perpendiculars from one to the
   other has the volume ⅛pi(e^{2q/i} − e^{−2q/i}) + ½pq.
3. The coefficient ½ printed in 1832 in place of ⅛ is wrong for every volume and every triangle.
In 1 and 2 an area of the surface and a volume of the columns with the stated properties exist, and
every one has this value. -/
theorem bolyai_32_solid (hS : G.SPar) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (_ : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
        {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
          {X : P // G.Cong X P0 X Q0} → ℝ}, IsArea (G.planeG P0 Q0) μ →
        FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
        (∀ {x : ℝ}, 0 ≤ x → (∃ τ, IsSurf G P0 Q0 ((L.amFrame ax).len ax) x τ) ∧
          ∀ {τ}, IsSurf G P0 Q0 ((L.amFrame ax).len ax) x τ → ∀ A B C,
            τ A B C = 1 / 4 * (Real.exp (x / i) + Real.exp (-(x / i))) ^ 2 * μ A B C) ∧
        (∃ V, IsVol G P0 Q0 ((L.amFrame ax).len ax) V) ∧
        ∀ {V}, IsVol G P0 Q0 ((L.amFrame ax).len ax) V → ∀ A B C {q : ℝ}, 0 < q →
          V A B C 0 q = 1 / 8 * μ A B C * i * (Real.exp (2 * q / i) - Real.exp (-(2 * q / i))) +
            1 / 2 * μ A B C * q ∧
          (¬ (G.planeG P0 Q0).Col A B C →
            V A B C 0 q ≠ 1 / 2 * μ A B C * i * (Real.exp (2 * q / i) - Real.exp (-(2 * q / i))) +
              1 / 2 * μ A B C * q) := by
  obtain ⟨i, hi, hX, h31⟩ := L.bolyai_31_S ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT h9 {μ} m hf => ?_⟩
  have T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame),
      Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i) :=
    fun _ axT h9 Φ => L.plane_trig ax hup hn axT h9 Φ hi h31
  obtain ⟨Φ⟩ := aframe_exists axT
  have hT := plane_S ax hup hn hS hPQ Φ.nE
  refine ⟨fun {x} hx => ⟨⟨_, surf_exists ax hup hn _ hi T3 hPQ hf m hx⟩, fun {τ} s A B C => ?_⟩,
    ⟨_, vol_exists ax hup hn _ hi T3 hPQ hf m⟩, fun {V} s A B C q hq => ?_⟩
  · rw [surf_eq ax hup hn _ hi T3 hPQ axT h9 hf hT m hx s, Real.cosh_eq]; ring
  · have e : V A B C 0 q = 1 / 8 * μ A B C * i * (Real.exp (2 * q / i) - Real.exp (-(2 * q / i))) +
        1 / 2 * μ A B C * q := by
      rw [vol_eq ax hup hn _ hi T3 hPQ axT h9 hf hT m s A B C hq, solidF_eq]; ring
    refine ⟨e, fun n h => ?_⟩
    have p := m.pos n
    have q0 : 0 < 2 * q / i := by positivity
    have d : Real.exp (-(2 * q / i)) < Real.exp (2 * q / i) := Real.exp_lt_exp.2 (by linarith)
    have := mul_pos (mul_pos p hi) (sub_pos.2 d)
    rw [e] at h
    linarith

end LFrame

end Tarski
end Bolyai.Absolute
