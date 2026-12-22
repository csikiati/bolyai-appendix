import Bolyai.Space
import Bolyai.Surface

/-!
# "Et quodnam S": all spaces S are the same

The last sentence of the Appendix speaks of the "impossibilitatem … decidendi, num Σ, aut aliquod
(et quodnam) S sit".  `Space.lean` proves the first half in space, and the second for planes.  Here
the second half is proved for whole spaces.

* `bet_back`: a one-to-one map that keeps "equally far", and "between" one way, keeps it both ways;
* `sheet_exists`: the coordinates x, y, z of `Surface.lean` map a space S onto the hyperboloid;
* `sheet_iso`, `LFrame.space_S_iso`: that map keeps "equally far" and "between";
* `spaces_S_same`: any two spaces S are the same.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Between, from equally far -/

/-- A one-to-one map that keeps "equally far", and keeps "between" in one direction, keeps it in both. -/
theorem bet_back {P Q : Type*} {G : Tarski P} {T : Tarski Q} (ax : G.Abs) (aT : T.Abs) {ψ : P → Q}
    (inj : Function.Injective ψ) (cong : ∀ {X Y Z W}, G.Cong X Y Z W → T.Cong (ψ X) (ψ Y) (ψ Z) (ψ W))
    (fwd : ∀ {X Y Z}, G.Bet X Y Z → T.Bet (ψ X) (ψ Y) (ψ Z)) {X Y Z : P} (b : T.Bet (ψ X) (ψ Y) (ψ Z)) : G.Bet X Y Z := by
  by_cases hXZ : X = Z
  · rw [← hXZ] at b ⊢
    rw [← inj (aT.h6 _ _ b)]; exact betl ax _ _
  by_cases hXY : X = Y
  · rw [← hXY]; exact betl ax _ _
  obtain ⟨Y', o, e⟩ := out_construct ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hXZ) hXY
  have ne : ∀ {A B}, A ≠ B → ψ A ≠ ψ B := fun h k => h (inj k)
  have oT : T.Out (ψ X) (ψ Y') (ψ Z) := ⟨ne o.1, ne o.2.1, o.2.2.imp fwd fwd⟩
  have oT' : T.Out (ψ X) (ψ Z) (ψ Y) := ⟨ne (Ne.symm hXZ), ne (Ne.symm hXY), Or.inr b⟩
  have k : Y' = Y := inj (out_cong_eq aT.h1 aT.h2 aT.h3 aT.h4 aT.h5 aT.h6 aT.h7
    (out_trans aT.h1 aT.h2 aT.h3 aT.h4 aT.h5 aT.h6 aT.h7 aT.h8 oT oT') (cong e))
  rw [k] at o
  rcases o.2.2 with h | h
  · exact h
  · have k' := bet_antisymm aT.h6 aT.h7 (bs aT b) (bs aT (fwd h))
    rw [inj k']; exact betr ax _ _

section SpaceIso

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar)
include hup hn hi T3

/-- **Four coordinates**: a map of space onto the sheet −t² + x² + y² + z² = −1, t > 0, that turns the distance into
the product. -/
theorem sheet_exists : ∃ ψ : P → HP3, Function.Surjective ψ ∧
    ∀ X Y, Real.cosh (F.len ax X Y / i) = -mq (ψ X).1 (ψ Y).1 := by
  -- a plane, an axis in it, and a point off it
  obtain ⟨A, B, N, n1, n2, n3⟩ := ax.h8
  obtain ⟨P0, Q0, hPQ, hA, hB, hN⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B N
  have n : ¬ (G.planeG P0 Q0).Col ⟨A, hA⟩ ⟨B, hB⟩ ⟨N, hN⟩ := fun k => by
    rcases k with k | k | k
    · exact n1 k
    · exact n2 k
    · exact n3 k
  have nN : ¬ G.Cong P0 P0 P0 Q0 := fun k => hPQ (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 k))
  obtain ⟨c1, c2⟩ := coord3_all ax hup hn F hi T3 hPQ n nN
  choose x y z hc using c1
  have one : ∀ a b c : ℝ, mq (Real.cosh c * (Real.cosh b * Real.cosh a), Real.cosh c * (Real.cosh b * Real.sinh a),
      Real.cosh c * Real.sinh b, Real.sinh c) (Real.cosh c * (Real.cosh b * Real.cosh a), Real.cosh c * (Real.cosh b * Real.sinh a),
      Real.cosh c * Real.sinh b, Real.sinh c) = -1 := fun a b c => by
    simp only [mq]
    linear_combination -(Real.cosh c ^ 2 * Real.cosh b ^ 2) * Real.cosh_sq a - Real.cosh c ^ 2 * Real.cosh_sq b - Real.cosh_sq c
  let w : ℝ → ℝ → ℝ → HP3 := fun a b c => ⟨_, one a b c, by
    have := Real.cosh_pos a; have := Real.cosh_pos b; have := Real.cosh_pos c; positivity⟩
  let ψ : P → HP3 := fun X => w (x X / i) (y X / i) (z X / i)
  have dist : ∀ X Y, Real.cosh (F.len ax X Y / i) = -mq (ψ X).1 (ψ Y).1 := fun X Y => by
    rw [coord3_dist ax hup hn F hi T3 hPQ n nN (hc X) (hc Y), Real.cosh_sub]
    simp only [ψ, w, mq]; ring
  refine ⟨ψ, fun p => ?_, dist⟩
  -- the coordinates of a point of the sheet
  obtain ⟨c, ec⟩ := sinh_onto p.1.2.2.2
  obtain ⟨b, eb⟩ := sinh_onto (p.1.2.2.1 / Real.cosh c)
  obtain ⟨a, ea⟩ := sinh_onto (p.1.2.1 / (Real.cosh c * Real.cosh b))
  have c0 := Real.cosh_pos c
  have b0 := Real.cosh_pos b
  rw [eq_div_iff c0.ne'] at eb
  rw [eq_div_iff (mul_pos c0 b0).ne'] at ea
  have ew : w a b c = p := by
    have k := p.2.1
    simp only [mq] at k
    have e : Real.cosh c * (Real.cosh b * Real.cosh a) = p.1.1 := by
      refine (sq_eq_sq₀ (by positivity) p.2.2.le).1 ?_
      have o := one a b c
      simp only [mq] at o
      rw [ec, show Real.cosh c * Real.sinh b = p.1.2.2.1 by linarith,
        show Real.cosh c * (Real.cosh b * Real.sinh a) = p.1.2.1 by linarith] at o
      linear_combination k - o
    refine Subtype.ext (Prod.ext e (Prod.ext ?_ (Prod.ext ?_ ec)))
    · change Real.cosh c * (Real.cosh b * Real.sinh a) = _; linarith
    · change Real.cosh c * Real.sinh b = _; linarith
  obtain ⟨X, hX, uniq⟩ := c2 (i * a) (i * b) (i * c)
  refine ⟨X, ?_⟩
  -- two systems of coordinates of one point give the same place on the sheet
  rw [← ew]
  have k := coord3_dist ax hup hn F hi T3 hPQ n nN (hc X) hX
  rw [F.len_self ax, zero_div, Real.cosh_zero, mul_div_cancel_left₀ _ hi.ne', mul_div_cancel_left₀ _ hi.ne',
    mul_div_cancel_left₀ _ hi.ne', Real.cosh_sub] at k
  refine (one_le_mq _ _).2 ?_
  simp only [ψ, w, mq]
  linear_combination k

/-- **A space S is the hyperboloid**, point by point. -/
theorem sheet_iso : ∃ φ : P ≃ HP3, (∀ X Y Z W, G.Cong X Y Z W ↔ hyper3.Cong (φ X) (φ Y) (φ Z) (φ W)) ∧
    (∀ X Y Z, G.Bet X Y Z ↔ hyper3.Bet (φ X) (φ Y) (φ Z)) ∧
    ∀ X Y, Real.cosh (F.len ax X Y / i) = -mq (φ X).1 (φ Y).1 := by
  obtain ⟨ψ, sur, dist⟩ := sheet_exists ax hup hn F hi T3
  have aT : hyper3.Abs := IsAbsolute3.abs hyper3_absolute3
  have inj : Function.Injective ψ := fun X Y h => by
    by_contra n
    have a := dist X Y
    rw [h, (ψ Y).2.1] at a
    linarith [one_lt_cosh (div_pos (F.len_pos ax n) hi)]
  have cong : ∀ X Y Z W, G.Cong X Y Z W ↔ hyper3.Cong (ψ X) (ψ Y) (ψ Z) (ψ W) := fun X Y Z W => by
    change _ ↔ mq (ψ X).1 (ψ Y).1 = mq (ψ Z).1 (ψ W).1
    rw [← neg_inj, ← dist, ← dist, F.cong_iff_len_eq ax]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    have a := div_nonneg (F.len_nonneg ax X Y) hi.le
    have b := div_nonneg (F.len_nonneg ax Z W) hi.le
    rcases lt_trichotomy (F.len ax X Y / i) (F.len ax Z W / i) with k | k | k
    · exact absurd h (Real.cosh_lt_cosh.2 (by rwa [abs_of_nonneg a, abs_of_nonneg b])).ne
    · exact (div_left_inj₀ hi.ne').1 k
    · exact absurd h (Real.cosh_lt_cosh.2 (by rwa [abs_of_nonneg a, abs_of_nonneg b])).ne'
  have fwd : ∀ {X Y Z}, G.Bet X Y Z → hyper3.Bet (ψ X) (ψ Y) (ψ Z) := by
    intro X Y Z b
    by_cases hXY : X = Y
    · rw [hXY]; exact betl aT _ _
    by_cases hYZ : Y = Z
    · rw [hYZ]; exact betr aT _ _
    have a : F.len ax X Z / i = F.len ax X Y / i + F.len ax Y Z / i := by rw [F.len_add ax b, add_div]
    have p := div_pos (F.len_pos ax hXY) hi
    have q := div_pos (F.len_pos ax hYZ) hi
    have c1 := dist X Y
    have c2 := dist Y Z
    have c3 := dist X Z
    rw [a] at c3
    generalize F.len ax X Y / i = m at *
    generalize F.len ax Y Z / i = k at *
    have r := LFrame.sinh_pos_of_pos (add_pos p q)
    have o1 := (ψ X).2.1
    have o2 := (ψ Y).2.1
    have o3 := (ψ Z).2.1
    have i1 := Real.sinh_add m k
    have i2 := Real.cosh_add m k
    have i3 := Real.cosh_sq m
    have i4 := Real.cosh_sq k
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sinh k / Real.sinh (m + k) := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = Real.sinh m / Real.sinh (m + k) := ⟨_, rfl⟩
    have es : s * Real.sinh (m + k) = Real.sinh k := by rw [hs]; field_simp
    have eu : u * Real.sinh (m + k) = Real.sinh m := by rw [hu]; field_simp
    have c1 : mq (ψ X).1 (ψ Y).1 = -Real.cosh m := by linarith
    have c2 : mq (ψ Y).1 (ψ Z).1 = -Real.cosh k := by linarith
    have c3 : mq (ψ X).1 (ψ Z).1 = -Real.cosh (m + k) := by linarith
    obtain ⟨w, hw⟩ : ∃ w, w = (ψ Y).1 - (s • (ψ X).1 + u • (ψ Z).1) := ⟨_, rfl⟩
    have x0 : mq (ψ X).1 w = 0 := by
      rw [hw, mq_sub, mq_add, mq_smul, mq_smul, o1, c1, c3]
      refine mul_left_cancel₀ r.ne' ?_
      linear_combination es + Real.cosh (m + k) * eu - Real.cosh m * i1 + Real.sinh m * i2 - Real.sinh k * i3
    have z0 : mq (ψ Z).1 w = 0 := by
      rw [hw, mq_sub, mq_add, mq_smul, mq_smul, o3, mq_comm _ (ψ Y).1, mq_comm _ (ψ X).1, c2, c3]
      refine mul_left_cancel₀ r.ne' ?_
      linear_combination eu + Real.cosh (m + k) * es - Real.cosh k * i1 + Real.sinh k * i2 - Real.sinh m * i4
    have y0 : mq (ψ Y).1 w = 0 := by
      rw [hw, mq_sub, mq_add, mq_smul, mq_smul, o2, mq_comm _ (ψ X).1, c1, c2]
      refine mul_left_cancel₀ r.ne' ?_
      linear_combination Real.cosh m * es + Real.cosh k * eu - i1
    have w0 : w = 0 := by
      by_contra n
      have k := mq_pos _ x0 n
      have : mq w w = 0 := by
        rw [show mq w w = mq ((ψ Y).1 - (s • (ψ X).1 + u • (ψ Z).1)) w by rw [← hw],
          mq_sub', mq_add', mq_smul', mq_smul', x0, y0, z0]; ring
      linarith
    rw [hw, sub_eq_zero] at w0
    exact ⟨s, u, by rw [hs]; positivity, by rw [hu]; positivity, w0⟩
  exact ⟨Equiv.ofBijective ψ ⟨inj, sur⟩, cong, fun _ _ _ => ⟨fwd, bet_back ax aT inj (fun h => (cong _ _ _ _).1 h) fwd⟩, dist⟩

end SpaceIso

/-- **"Et quodnam S", for the whole space.**  Let i be the length of §30.  A space S is, point by point, the hyperboloid
−t² + x² + y² + z² = −1, t > 0, in ℝ⁴: there is a one-to-one map onto it that keeps "equally far" and "between", and
the length d becomes −(the product) = cosh(d/i). -/
theorem LFrame.space_S_iso (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame) (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∃ φ : P ≃ HP3, (∀ X Y Z W, G.Cong X Y Z W ↔ hyper3.Cong (φ X) (φ Y) (φ Z) (φ W)) ∧
      (∀ X Y Z, G.Bet X Y Z ↔ hyper3.Bet (φ X) (φ Y) (φ Z)) ∧
      ∀ X Y, Real.cosh ((L.amFrame ax).len ax X Y / i) = -mq (φ X).1 (φ Y).1 := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  exact ⟨i, hi, hX, sheet_iso ax hup hn (L.amFrame ax) hi (fun h axT h9 Φ => ⟨(H h axT h9 Φ).1, (H h axT h9 Φ).2.1⟩)⟩

theorem space_S_model {P : Type*} {G : Tarski P} (h : G.IsAbsolute3) (hS : G.SPar) : ∃ φ : P ≃ HP3,
    (∀ X Y Z W, G.Cong X Y Z W ↔ hyper3.Cong (φ X) (φ Y) (φ Z) (φ W)) ∧
      ∀ X Y Z, G.Bet X Y Z ↔ hyper3.Bet (φ X) (φ Y) (φ Z) := by
  have ax : G.Abs := IsAbsolute3.abs h
  have hn := h.normal3
  have hup := h.upper3
  obtain ⟨A, B, N, n1, n2, n3⟩ := ax.h8
  obtain ⟨P0, Q0, hPQ, hA, hB, hN⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B N
  have n : ¬ (G.planeG P0 Q0).Col ⟨A, hA⟩ ⟨B, hB⟩ ⟨N, hN⟩ := fun k => by
    rcases k with k | k | k
    · exact n1 k
    · exact n2 k
    · exact n3 k
  obtain ⟨L⟩ := LFrame.lframe_exists ax hup hn hPQ n
  obtain ⟨-, -, -, φ, a, b, -⟩ := L.space_S_iso ax hup hn hS
  exact ⟨φ, a, b⟩

/-- **All spaces S are the same**: between any two of them there is a one-to-one map that keeps "equally far" and
"between".  So what holds in one of them, said in terms of "between" and "equally far", holds in all, and which S it is
("quodnam S") can only mean how long i is, compared with a thing that is given ("in concreto"). -/
theorem spaces_S_same {P Q : Type*} {G : Tarski P} {T : Tarski Q} (h : G.IsAbsolute3) (h' : T.IsAbsolute3) (hS : G.SPar)
    (hS' : T.SPar) : ∃ φ : P ≃ Q, (∀ X Y Z W, G.Cong X Y Z W ↔ T.Cong (φ X) (φ Y) (φ Z) (φ W)) ∧
      ∀ X Y Z, G.Bet X Y Z ↔ T.Bet (φ X) (φ Y) (φ Z) := by
  obtain ⟨φ, a, b⟩ := space_S_model h hS
  obtain ⟨χ, a', b'⟩ := space_S_model h' hS'
  refine ⟨φ.trans χ.symm, fun X Y Z W => ?_, fun X Y Z => ?_⟩
  · rw [a, a']; simp
  · rw [b, b']; simp

end Tarski
end Bolyai.Absolute
