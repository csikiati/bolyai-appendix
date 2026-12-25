import Bolyai.Hyperbolic

/-!
# Lines and curves of the hyperbolic plane

The second file of the layer.  What the *Appendix* says of parallels, circles, horocycles (L) and
lines at a constant distance, for a `HypPlane`.

`H.length γ s t` is the length of the curve γ from s to t: the supremum of the lengths of the
inscribed polygons (the variation of Mathlib, `eVariationOn`).

* `exists_parallel`, `angle_of_parallelism`: tan (Π(x)/2) = e^(−x);
* `circle`: a circle of radius r as a curve, with arcs of the length sinh r · θ; `circumference`;
* `disc_area`: the area 2π(cosh r − 1), the only number between the inscribed and the circumscribed
  polygons;
* `axis`: coordinates over a line; the line at the distance |η| has cosh η times the length;
* `horo`: coordinates by a horocycle and its axes; the arcs between the same two axes shrink as
  e^(−k);
* `sliding`: a curve that can slide along itself is on one of these.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai

open Absolute Absolute.Tarski

/-! ### The length of a curve in a metric space -/

section Arc

variable {P : Type*} [MetricSpace P]

/-- If short chords are nearly c times the difference of the parameters, the length is exactly that. -/
theorem arc_of_near {γ : ℝ → P} {c : ℝ} (c0 : 0 ≤ c)
    (near : ∀ ε : ℝ, 0 < ε → ∃ δ, 0 < δ ∧ ∀ u v, u ≤ v → v - u < δ →
      |dist (γ u) (γ v) - c * (v - u)| ≤ ε * (v - u)) {s t : ℝ} (st : s ≤ t) :
    eVariationOn γ (Set.Icc s t) = ENNReal.ofReal (c * (t - s)) := by
  -- not longer
  have up : ∀ ε : ℝ, 0 < ε → eVariationOn γ (Set.Icc s t) ≤ ENNReal.ofReal ((c + ε) * (t - s)) := fun ε hε => by
    obtain ⟨δ, d0, h⟩ := near ε hε
    have cε : 0 ≤ c + ε := by linarith
    have B : ∀ u v, u ≤ v → dist (γ u) (γ v) ≤ (c + ε) * (v - u) := fun u v uv => by
      refine creep (R := fun u v => dist (γ u) (γ v) ≤ (c + ε) * (v - u)) uv ?_ ?_
      · intro x y z _ _ _ _ h1 h2
        have k := dist_triangle (γ x) (γ y) (γ z)
        linarith
      · intro x _ _
        refine ⟨δ / 2, half_pos d0, fun p q _ _ h1 h2 h3 h4 => ?_⟩
        have k := (abs_le.1 (h p q (h2.trans h3) (by linarith))).2
        linarith
    have L : LipschitzOnWith (NNReal.mk (c + ε) cε) γ Set.univ := LipschitzOnWith.of_dist_le_mul fun u _ v _ => by
      change dist (γ u) (γ v) ≤ (c + ε) * dist u v
      rcases le_total u v with uv | vu
      · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 uv)]
        exact B u v uv
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 vu), dist_comm]
        exact B v u vu
    have k := L.comp_eVariationOn_le (g := id) (s := Set.Icc s t) (Set.mapsTo_univ _ _)
    rw [eVariationOn_id_Icc, Function.comp_id] at k
    refine k.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul cε, ENNReal.ofReal_eq_coe_nnreal cε]
  -- not shorter
  have low : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal ((c - ε) * (t - s)) ≤ eVariationOn γ (Set.Icc s t) := fun ε hε => by
    obtain ⟨δ, d0, h⟩ := near ε hε
    refine creep (R := fun u v => ENNReal.ofReal ((c - ε) * (v - u)) ≤ eVariationOn γ (Set.Icc u v)) st ?_ ?_
    · intro x y z _ xy yz _ h1 h2
      have k := eVariationOn.Icc_add_Icc γ xy yz (Set.mem_univ y)
      simp only [Set.univ_inter] at k
      rw [← k, show (c - ε) * (z - x) = (c - ε) * (y - x) + (c - ε) * (z - y) by ring]
      exact ENNReal.ofReal_add_le.trans (add_le_add h1 h2)
    · intro x _ _
      refine ⟨δ / 2, half_pos d0, fun p q _ _ h1 h2 h3 h4 => ?_⟩
      have pq := h2.trans h3
      have k := (abs_le.1 (h p q pq (by linarith))).1
      have e := eVariationOn.edist_le γ (Set.left_mem_Icc.2 pq) (Set.right_mem_Icc.2 pq)
      rw [edist_dist] at e
      refine (ENNReal.ofReal_le_ofReal ?_).trans e
      linarith
  have fin : eVariationOn γ (Set.Icc s t) ≠ ⊤ :=
    ((up 1 one_pos).trans_lt ENNReal.ofReal_lt_top).ne
  have small : ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧ κ * (t - s) ≤ η := fun η hη => by
    have p : 0 < t - s + 1 := by linarith
    refine ⟨η / (t - s + 1), div_pos hη p, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ p]
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le
  have T : (eVariationOn γ (Set.Icc s t)).toReal = c * (t - s) := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (le_of_forall_pos_le_add fun η hη => ?_)
    · obtain ⟨κ, k0, k1⟩ := small η hη
      have k := ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (show 0 ≤ c + κ by linarith) (sub_nonneg.2 st)) (up κ k0)
      linarith
    · obtain ⟨κ, k0, k1⟩ := small η hη
      have k := (ENNReal.ofReal_le_iff_le_toReal fin).1 (low κ k0)
      linarith
  rw [← T, ENNReal.ofReal_toReal fin]

/-- The same, when the chords are known: cosh of the chord = 1 + 2 (c φ)², with φ(h) nearly h/2. -/
theorem arc_of_chord {γ : ℝ → P} {c : ℝ} {φ : ℝ → ℝ} (c0 : 0 ≤ c) (φ0 : φ 0 = 0)
    (hφ : HasDerivAt φ (1 / 2) 0) (pos : ∀ h, 0 ≤ h → h < 1 → 0 ≤ φ h)
    (ch : ∀ u v, u ≤ v → v - u < 1 → Real.cosh (dist (γ u) (γ v)) = 1 + 2 * (c * φ (v - u)) ^ 2)
    {s t : ℝ} (st : s ≤ t) : eVariationOn γ (Set.Icc s t) = ENNReal.ofReal (c * (t - s)) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, ∀ h, D h = 2 * Real.arsinh (c * φ h) := ⟨_, fun _ => rfl⟩
  have D0 : D 0 = 0 := by rw [hD, φ0, mul_zero, Real.arsinh_zero, mul_zero]
  have dD : HasDerivAt D c 0 := by
    have e : D = fun h => 2 * Real.arsinh (c * φ h) := funext hD
    rw [e]
    refine (((hφ.const_mul c).arsinh).const_mul 2).congr_deriv ?_
    simp only [φ0, mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_one, inv_one, one_smul]
    ring
  have val : ∀ u v, u ≤ v → v - u < 1 → dist (γ u) (γ v) = D (v - u) := fun u v uv h1 => by
    have p := mul_nonneg c0 (pos (v - u) (sub_nonneg.2 uv) h1)
    rw [hD]
    refine HypPlane.cosh_inj_nonneg dist_nonneg ?_ ?_
    · have k : 0 ≤ Real.arsinh (c * φ (v - u)) := Real.sinh_nonneg_iff.1 (by rw [Real.sinh_arsinh]; exact p)
      linarith
    · rw [ch u v uv h1, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh]; ring
  refine arc_of_near c0 (fun ε hε => ?_) st
  obtain ⟨δ, d0, k⟩ := Metric.eventually_nhds_iff.1 ((hasDerivAt_iff_isLittleO.1 dD).def hε)
  refine ⟨min δ 1, lt_min d0 one_pos, fun u v uv h => ?_⟩
  have w := sub_nonneg.2 uv
  have a := @k (v - u) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg w]; exact lt_of_lt_of_le h (min_le_left _ _))
  simp only [D0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at a
  rw [abs_of_nonneg w] at a
  rw [val u v uv (lt_of_lt_of_le h (min_le_right _ _)), mul_comm c]
  exact a

end Arc

namespace HypPlane

variable {P : Type*} (H : HypPlane P)

/-! ### The length of a curve -/

/-- The length of the curve γ from s to t. -/
noncomputable def length (γ : ℝ → P) (s t : ℝ) : ENNReal :=
  letI := H.metric
  eVariationOn γ (Set.Icc s t)

/-- The length of a curve, when the chords are known: cosh of the chord = 1 + 2 (c φ)², with φ(h) nearly h/2. -/
theorem length_of_chord {γ : ℝ → P} {c : ℝ} {φ : ℝ → ℝ} (c0 : 0 ≤ c) (φ0 : φ 0 = 0)
    (hφ : HasDerivAt φ (1 / 2) 0) (pos : ∀ h, 0 ≤ h → h < 1 → 0 ≤ φ h)
    (ch : ∀ u v, u ≤ v → v - u < 1 → Real.cosh (H.d (γ u) (γ v)) = 1 + 2 * (c * φ (v - u)) ^ 2)
    {s t : ℝ} (st : s ≤ t) : H.length γ s t = ENNReal.ofReal (c * (t - s)) :=
  @arc_of_chord P H.metric γ c φ c0 φ0 hφ pos ch s t st

/-! ### Parallels -/

/-- Bolyai's parallels: the ray bn does not meet the ray am, but every ray from b between ba and bn
does.  (In today's words: limiting parallel rays.) -/
abbrev Parallel (B N A M : P) : Prop := H.G.BolyaiPar B N A M

/-- From every point off the line there is a parallel. -/
theorem exists_parallel {A M B : P} (n : H.Tri A M B) : ∃ N, H.Parallel B N A M :=
  bolyai_par_exists H.ax.h1 H.ax.h2 H.ax.h3 H.ax.h4 H.ax.h5 H.ax.h6 H.ax.h7 H.ax.h8 H.a9 H.ax.h11 n

/-- **The angle of parallelism**: db ⊥ bn and dm ∥ bn; the angle Π at d, for the distance x = db, is
acute, sin Π = 1 / cosh x and tan (Π/2) = e^(−x). -/
theorem angle_of_parallelism {D M B N : P} (h : H.Parallel D M B N) (p : H.G.Per D B N) :
    0 < H.angle M D B ∧ H.angle M D B < Real.pi / 2 ∧
      Real.cosh (H.d D B) * Real.sin (H.angle M D B) = 1 ∧
      Real.tan (H.angle M D B / 2) = Real.exp (-H.d D B) := by
  have pi0 := Real.pi_pos
  obtain ⟨lt, e⟩ := par_pi H.ax H.a9 H.Φ H.trig_one H.s h p
  simp only [div_one] at e
  have e' : Real.cosh (H.d D B) * Real.sin (H.angle M D B) = 1 := e
  have nM : H.Tri D M B := fun k =>
    (bolyai_par_os H.ax.h1 H.ax.h2 H.ax.h3 H.ax.h4 H.ax.h5 H.ax.h6 H.ax.h7 H.ax.h8 h).1 (col_rot (col_rot k))
  have a0 := H.angle_pos nM.swap
  have a1 : H.angle M D B < Real.pi / 2 := by
    have k := mul_lt_mul_of_pos_left lt (half_pos pi0)
    rw [mul_one] at k
    exact k
  refine ⟨a0, a1, e', ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = H.angle M D B / 2 := ⟨_, rfl⟩
  have du : H.angle M D B = 2 * u := by linarith
  have s0 := Real.sin_pos_of_pos_of_lt_pi (x := u) (by linarith) (by linarith)
  have c0 := Real.cos_pos_of_mem_Ioo (x := u) ⟨by linarith, by linarith⟩
  have c2 := Real.cos_pos_of_mem_Ioo (x := 2 * u) ⟨by linarith, by linarith⟩
  rw [Real.cos_two_mul'] at c2
  have sc : Real.sin u < Real.cos u := by
    by_contra k
    have k' := mul_self_le_mul_self c0.le (not_lt.1 k)
    linarith
  rw [du, Real.sin_two_mul, Real.cosh_eq] at e'
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-H.d D B) := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have E1 : E ≤ 1 := by rw [hE]; exact Real.exp_le_one_iff.2 (by linarith [H.d_nonneg D B])
  have EE : Real.exp (H.d D B) * E = 1 := by rw [hE, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← hE] at e'
  have o := Real.sin_sq_add_cos_sq u
  have z : (Real.sin u - E * Real.cos u) * (E * Real.sin u - Real.cos u) = 0 := by
    linear_combination E * o - E * e' + Real.sin u * Real.cos u * EE
  have ne : E * Real.sin u - Real.cos u ≠ 0 := by
    have k := mul_le_mul_of_nonneg_right E1 s0.le
    exact (by linarith : E * Real.sin u - Real.cos u < 0).ne
  have r := (mul_eq_zero.1 z).resolve_right ne
  rw [← hu, ← hE, Real.tan_eq_sin_div_cos, div_eq_iff c0.ne']
  linarith

/-! ### The circle -/

/-- **The circle** around O with the radius r, as a curve: the parameter is the angle at the centre,
and an arc over the angle θ has the length sinh r · θ. -/
theorem circle (O : P) {r : ℝ} (r0 : 0 < r) : ∃ c : ℝ → P,
    (∀ X, H.d O X = r ↔ ∃ θ, c θ = X) ∧
    (∀ θ θ', c θ = c θ' ↔ ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = θ - θ') ∧
    (∀ θ θ', 0 < θ' - θ → θ' - θ < Real.pi → H.angle (c θ) O (c θ') = θ' - θ) ∧
    ∀ s t, s ≤ t → H.length c s t = ENNReal.ofReal (Real.sinh r * (t - s)) := by
  obtain ⟨pt, hr, hd, hs⟩ := H.polar O
  have sr := Real.sinh_pos_iff.2 r0
  have qr := Real.cosh_sq r
  have dO : ∀ θ, H.d O (pt r θ) = r := fun θ => hr r θ r0.le
  refine ⟨pt r, fun X => ⟨fun e => ?_, ?_⟩, fun θ θ' => ⟨fun e => ?_, fun e => ?_⟩, fun θ θ' h0 h1 => ?_,
    fun s t st => ?_⟩
  · obtain ⟨θ, h⟩ := hs X
    rw [e] at h
    exact ⟨θ, h⟩
  · rintro ⟨θ, h⟩
    rw [← h]; exact dO θ
  · have k := hd r θ r θ'
    rw [e, H.d_self, Real.cosh_zero] at k
    exact (Real.cos_eq_one_iff _).1 (mul_left_cancel₀ (mul_pos sr sr).ne' (by linear_combination qr + k))
  · refine H.d_eq_zero.1 (cosh_inj_nonneg (H.d_nonneg _ _) le_rfl ?_)
    rw [hd, (Real.cos_eq_one_iff _).2 e, Real.cosh_zero]; linear_combination qr
  · refine (H.cos_law_conv h0 h1 (by rw [dO]; exact r0) (by rw [dO]; exact r0) ?_).2
    rw [dO, dO, hd, show θ - θ' = -(θ' - θ) by ring, Real.cos_neg]
  · refine H.length_of_chord (φ := fun h => Real.sin (h / 2)) sr.le (by simp)
      ((((hasDerivAt_id (0 : ℝ)).div_const 2).sin).congr_deriv (by simp)) (fun h h0 h1 => ?_) (fun u v _ _ => ?_) st
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    · have k := Real.cos_two_mul' ((v - u) / 2)
      rw [show 2 * ((v - u) / 2) = v - u by ring] at k
      have o := Real.sin_sq_add_cos_sq ((v - u) / 2)
      rw [hd, show u - v = -(v - u) by ring, Real.cos_neg, k]
      linear_combination qr - Real.sinh r ^ 2 * o

/-- **The circumference** of a circle: 2π sinh r. -/
theorem circumference (O : P) {r : ℝ} (r0 : 0 < r) : ∃ c : ℝ → P,
    (∀ X, H.d O X = r ↔ ∃ θ, c θ = X) ∧
    (∀ θ θ', c θ = c θ' ↔ ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = θ - θ') ∧
    H.length c 0 (2 * Real.pi) = ENNReal.ofReal (2 * Real.pi * Real.sinh r) := by
  obtain ⟨c, h1, h2, -, h4⟩ := H.circle O r0
  refine ⟨c, h1, h2, ?_⟩
  rw [h4 _ _ (by linarith [Real.pi_pos])]
  congr 1; ring

/-- a is the area of a polygon inscribed in a circle of radius r, cut from the centre into triangles with
two sides r, their angles at the centre together 2π.  (The triangles may be drawn anywhere.) -/
def Inscribed (r a : ℝ) : Prop :=
  ∃ (n : ℕ) (O A B : ℕ → P), (∀ k ∈ Finset.range n, H.Tri (A k) (O k) (B k) ∧
    H.d (O k) (A k) = r ∧ H.d (O k) (B k) = r) ∧
    ∑ k ∈ Finset.range n, H.angle (A k) (O k) (B k) = 2 * Real.pi ∧
    a = ∑ k ∈ Finset.range n, H.area (O k) (A k) (B k)

/-- a is the area of a polygon circumscribed about a circle of radius r, cut from the centre into triangles
with a right angle where the side touches. -/
def Circumscribed (r a : ℝ) : Prop :=
  ∃ (n : ℕ) (O A B : ℕ → P), (∀ k ∈ Finset.range n, H.Tri (O k) (A k) (B k) ∧
    H.G.Per (O k) (A k) (B k) ∧ H.d (O k) (A k) = r) ∧
    ∑ k ∈ Finset.range n, H.angle (A k) (O k) (B k) = 2 * Real.pi ∧
    a = ∑ k ∈ Finset.range n, H.area (O k) (A k) (B k)

theorem sum_angle {n : ℕ} {O A B : ℕ → P} : ∑ k ∈ Finset.range n, H.angle (A k) (O k) (B k) = 2 * Real.pi ↔
    ∑ k ∈ Finset.range n, ang H.ax H.Φ (A k) (O k) (B k) = 4 := by
  have p := Real.pi_pos
  have e : ∑ k ∈ Finset.range n, H.angle (A k) (O k) (B k) =
      Real.pi / 2 * ∑ k ∈ Finset.range n, ang H.ax H.Φ (A k) (O k) (B k) := by
    rw [Finset.mul_sum]; rfl
  rw [e]
  constructor
  · intro h
    exact mul_left_cancel₀ (half_pos p).ne' (by linarith)
  · intro h
    rw [h]; ring

/-- **The area of the circle**: 2π(cosh r − 1) is the only number not below the inscribed and not above the
circumscribed polygons. -/
theorem disc_area {r : ℝ} (r0 : 0 < r) (c : ℝ) :
    ((∀ a, H.Inscribed r a → a ≤ c) ∧ ∀ a, H.Circumscribed r a → c ≤ a) ↔
      c = 2 * Real.pi * (Real.cosh r - 1) := by
  have k := Absolute.Tarski.disc_area H.ax H.a9 H.Φ (one_pos : (0 : ℝ) < 1) H.trig_one (μ := H.area)
    (fun A B C => by simp only [area, one_pow, one_mul]) H.s r0 c
  have f : Real.pi * 1 ^ 2 * (Real.exp (r / 1) - 2 + Real.exp (-(r / 1))) = 2 * Real.pi * (Real.cosh r - 1) := by
    rw [Real.cosh_eq, div_one]; ring
  rw [f] at k
  refine Iff.trans ?_ k
  have i1 : ∀ a, H.Inscribed r a ↔ InPoly H.G (ang H.ax H.Φ) H.area H.d r a := fun a => by
    constructor
    · rintro ⟨n, O, A, B, h1, h2, h3⟩
      exact ⟨n, O, A, B, fun k hk => ⟨(h1 k hk).1, (h1 k hk).2.1,
        H.cong_iff.2 ((h1 k hk).2.1.trans (h1 k hk).2.2.symm)⟩, H.sum_angle.1 h2, h3⟩
    · rintro ⟨n, O, A, B, h1, h2, h3⟩
      exact ⟨n, O, A, B, fun k hk => ⟨(h1 k hk).1, (h1 k hk).2.1,
        (H.cong_iff.1 (h1 k hk).2.2).symm.trans (h1 k hk).2.1⟩, H.sum_angle.2 h2, h3⟩
  have i2 : ∀ a, H.Circumscribed r a ↔ OutPoly H.G (ang H.ax H.Φ) H.area H.d r a := fun a => by
    constructor
    · rintro ⟨n, O, A, B, h1, h2, h3⟩
      exact ⟨n, O, A, B, h1, H.sum_angle.1 h2, h3⟩
    · rintro ⟨n, O, A, B, h1, h2, h3⟩
      exact ⟨n, O, A, B, h1, H.sum_angle.2 h2, h3⟩
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a h => h1 a ((i1 a).2 h), fun a h => h2 a ((i2 a).2 h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a h => h1 a ((i1 a).1 h), fun a h => h2 a ((i2 a).1 h)⟩

/-! ### Coordinates over a line -/

/-- Off every line there is a point. -/
theorem exists_off {A B : P} (hAB : A ≠ B) : ∃ N, H.Tri A B N := by
  by_contra k
  obtain ⟨X, Y, Z, n⟩ := H.exists_tri
  have k1 : ∀ W, H.G.Col A B W := fun W => by
    by_contra m
    exact k ⟨W, m⟩
  exact n (c3 H.ax hAB (k1 X) (k1 Y) (k1 Z))

/-- A point between two others is given by its distances. -/
theorem between_unique {A B X Y : P} (hAB : A ≠ B) (b : H.G.Bet A X B) (h1 : H.d A Y = H.d A X)
    (h2 : H.d Y B = H.d X B) : Y = X := by
  have s0 := (Real.sinh_pos_iff.2 (H.d_pos hAB)).ne'
  have k := H.stewart Y b
  rw [H.d_comm Y A, h1, h2] at k
  refine H.d_eq_zero.1 (cosh_inj_nonneg (H.d_nonneg _ _) le_rfl (mul_right_cancel₀ s0 (k.trans ?_)))
  rw [Real.cosh_zero, H.d_add b, Real.sinh_add]; ring

/-- A point of a line beyond b is given by its distances. -/
theorem beyond_unique {A B X Y : P} (hAB : A ≠ B) (b : H.G.Bet A B X) (h1 : H.d A Y = H.d A X)
    (h2 : H.d B Y = H.d B X) : Y = X := by
  have s0 := (Real.sinh_pos_iff.2 (H.d_pos hAB)).ne'
  have k := H.stewart Y b
  rw [H.d_comm Y A, H.d_comm Y B, h1, h2, H.d_add b, Real.sinh_add, Real.cosh_add] at k
  refine H.d_eq_zero.1 (cosh_inj_nonneg (H.d_nonneg _ _) le_rfl (mul_right_cancel₀ s0 ?_))
  rw [Real.cosh_zero]
  linear_combination -k + Real.sinh (H.d A B) * Real.cosh_sq (H.d B X)

/-- **Coordinates over a line.**  `pt ξ η` is the point at the (signed) distance η from the line ab, over the
point at the (signed) distance ξ from a.  The line at the distance η is cosh η times as long as the straight
line under it. -/
theorem axis {A B : P} (hAB : A ≠ B) : ∃ pt : ℝ → ℝ → P,
    (∀ ξ η ξ' η', Real.cosh (H.d (pt ξ η) (pt ξ' η')) =
      Real.cosh η * Real.cosh η' * Real.cosh (ξ - ξ') - Real.sinh η * Real.sinh η') ∧
    (∀ X, ∃ ξ η, pt ξ η = X) ∧ pt 0 0 = A ∧ pt (H.d A B) 0 = B ∧
    (∀ X, H.G.Col A B X ↔ ∃ ξ, pt ξ 0 = X) ∧
    -- |η| is the distance from the line
    (∀ ξ η, H.d (pt ξ 0) (pt ξ η) = |η|) ∧ (∀ ξ η ζ, |η| ≤ H.d (pt ζ 0) (pt ξ η)) ∧
    ∀ η s t, s ≤ t → H.length (fun ξ => pt ξ η) s t = ENNReal.ofReal (Real.cosh η * (t - s)) := by
  obtain ⟨N, n⟩ := H.exists_off hAB
  obtain ⟨V, M⟩ := model_exists H.ax H.a9 H.Φ H.trig H.s n
  obtain ⟨vA, vB⟩ := model_axis H.ax H.Φ H.trig M hAB
  have inj : ∀ X Y, V X = V Y → X = Y := fun X Y h => H.d_eq_zero.1
    (cosh_inj_nonneg (H.d_nonneg X Y) le_rfl (by rw [M.dist, h, M.one, Real.cosh_zero]))
  have ex : ∀ ξ η : ℝ, ∃ X, V X = (Real.cosh η * Real.cosh ξ, Real.cosh η * Real.sinh ξ, Real.sinh η) :=
    fun ξ η => M.surj _ (by
      simp only [fm]
      linear_combination Real.cosh η ^ 2 * Real.cosh_sq ξ + Real.cosh_sq η)
      (mul_pos (Real.cosh_pos η) (Real.cosh_pos ξ))
  choose pt hpt using ex
  have hd : ∀ ξ η ξ' η', Real.cosh (H.d (pt ξ η) (pt ξ' η')) =
      Real.cosh η * Real.cosh η' * Real.cosh (ξ - ξ') - Real.sinh η * Real.sinh η' := fun ξ η ξ' η' => by
    rw [M.dist, hpt ξ η, hpt ξ' η', Real.cosh_sub]
    simp only [fm]; ring
  have sj : ∀ X, ∃ ξ η, pt ξ η = X := fun X => by
    obtain ⟨ξ, η, co⟩ := M.ex X
    exact ⟨ξ, η, inj _ _ (by rw [hpt, M.coord co])⟩
  have hA : pt 0 0 = A := inj _ _ (by rw [hpt, vA]; simp)
  obtain ⟨b, hb⟩ : ∃ b, b = H.d A B := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; exact H.d_pos hAB
  have hB : pt b 0 = B := inj _ _ (by rw [hpt, vB, hb]; simp)
  have dl : ∀ ξ ζ, H.d (pt ξ 0) (pt ζ 0) = |ξ - ζ| := fun ξ ζ =>
    cosh_inj_nonneg (H.d_nonneg _ _) (abs_nonneg _) (by
      rw [hd, Real.cosh_zero, Real.sinh_zero, Real.cosh_abs]; ring)
  have dA : ∀ ξ, H.d A (pt ξ 0) = |0 - ξ| := fun ξ => by
    have k := dl 0 ξ
    rwa [hA] at k
  have dB : ∀ ξ, H.d B (pt ξ 0) = |b - ξ| := fun ξ => by
    have k := dl b ξ
    rwa [hB] at k
  rw [← hb]
  refine ⟨pt, hd, sj, hA, hB, fun X => ⟨fun k => ?_, ?_⟩, fun ξ η => ?_, fun ξ η ζ => ?_, fun η s t st => ?_⟩
  · have x0 := H.d_nonneg A X
    have y0 := H.d_nonneg B X
    rcases k with k | k | k
    · have e := H.d_add k
      refine ⟨H.d A X, H.beyond_unique hAB k ?_ ?_⟩
      · rw [dA, zero_sub, abs_neg, abs_of_nonneg x0]
      · rw [dB, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have k' : H.G.Bet A X B := bs H.ax k
      have e := H.d_add k'
      rw [H.d_comm X B] at e
      refine ⟨H.d A X, H.between_unique hAB k' ?_ ?_⟩
      · rw [dA, zero_sub, abs_neg, abs_of_nonneg x0]
      · refine (H.d_comm _ _).trans ?_
        rw [dB, H.d_comm X B, abs_of_nonneg (by linarith)]; linarith
    · have k' : H.G.Bet B A X := bs H.ax k
      have e := H.d_add k'
      rw [H.d_comm B A] at e
      refine ⟨-H.d A X, H.beyond_unique hAB.symm k' ?_ ?_⟩
      · rw [dB, abs_of_nonneg (by linarith)]; linarith
      · rw [dA, zero_sub, neg_neg, abs_of_nonneg x0]
  · rintro ⟨ξ, h⟩
    rw [← h]
    have a := dA ξ
    have c := dB ξ
    rcases le_total ξ 0 with h0 | h0
    · rw [abs_of_nonneg (by linarith)] at a c
      exact Or.inr (Or.inr (H.bet_iff.2 (by
        rw [H.d_comm (pt ξ 0) B, H.d_comm (pt ξ 0) A, a, c, ← hb]; ring)))
    rw [zero_sub, abs_neg, abs_of_nonneg h0] at a
    rcases le_total ξ b with h1 | h1
    · rw [abs_of_nonneg (by linarith)] at c
      exact Or.inr (Or.inl (H.bet_iff.2 (by
        rw [H.d_comm B A, H.d_comm (pt ξ 0) A, a, c, ← hb]; ring)))
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)] at c
      exact Or.inl (H.bet_iff.2 (by rw [a, c, ← hb]; ring))
  · refine cosh_inj_nonneg (H.d_nonneg _ _) (abs_nonneg _) ?_
    rw [hd, sub_self, Real.cosh_zero, Real.sinh_zero, Real.cosh_abs]; ring
  · have k : Real.cosh η ≤ Real.cosh (H.d (pt ζ 0) (pt ξ η)) := by
      rw [hd, Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul, sub_zero]
      exact le_mul_of_one_le_right (Real.cosh_pos η).le (Real.one_le_cosh _)
    have k' := Real.cosh_le_cosh.1 k
    rwa [abs_of_nonneg (H.d_nonneg _ _)] at k'
  · refine H.length_of_chord (φ := fun h => Real.sinh (h / 2)) (Real.cosh_pos η).le (by simp)
      ((((hasDerivAt_id (0 : ℝ)).div_const 2).sinh).congr_deriv (by simp)) (fun h h0 _ => ?_) (fun u v _ _ => ?_) st
    · exact Real.sinh_nonneg_iff.2 (by linarith)
    · have k := Real.cosh_two_mul ((v - u) / 2)
      rw [show 2 * ((v - u) / 2) = v - u by ring] at k
      rw [hd, show u - v = -(v - u) by ring, Real.cosh_neg, k]
      linear_combination Real.cosh η ^ 2 * Real.cosh_sq ((v - u) / 2) + Real.cosh_sq η

/-! ### Horocycles -/

/-- The horocycle through a with the axis ab, Bolyai's L: the points x with a parallel xn to ab, so that
the angles nxa and bax are equal; and a itself. -/
abbrev Horocycle (A B X : P) : Prop := H.G.FSurf A B X

/-- **Coordinates by a horocycle.**  The curves k = const are horocycles, at the distance k from the first one;
the curves x = const are their axes.  An arc from x = s to x = t has the length e^(−k)(t − s): between the same
two axes the arcs shrink as e^(−k). -/
theorem horo {A B : P} (hAB : A ≠ B) : ∃ pt : ℝ → ℝ → P,
    (∀ x k x' k', Real.cosh (H.d (pt x k) (pt x' k')) =
      Real.cosh (k - k') + (x - x') ^ 2 * (Real.exp (-k) * Real.exp (-k')) / 2) ∧
    (∀ X, ∃ x k, pt x k = X) ∧ pt 0 0 = A ∧ pt 0 (H.d A B) = B ∧
    (∀ X, H.Horocycle A B X ↔ ∃ x, pt x 0 = X) ∧
    (∀ x k k', H.d (pt x k) (pt x k') = |k - k'|) ∧
    ∀ k s t, s ≤ t → H.length (fun x => pt x k) s t = ENNReal.ofReal (Real.exp (-k) * (t - s)) := by
  obtain ⟨N, n⟩ := H.exists_off hAB
  obtain ⟨V, M⟩ := model_exists H.ax H.a9 H.Φ H.trig H.s n
  obtain ⟨vA, vB⟩ := model_axis H.ax H.Φ H.trig M hAB
  have inj : ∀ X Y, V X = V Y → X = Y := fun X Y h => H.d_eq_zero.1
    (cosh_inj_nonneg (H.d_nonneg X Y) le_rfl (by rw [M.dist, h, M.one, Real.cosh_zero]))
  have ex : ∀ x k : ℝ, ∃ X, V X = (Real.cosh k + x ^ 2 * Real.exp (-k) / 2,
      Real.sinh k + x ^ 2 * Real.exp (-k) / 2, x * Real.exp (-k)) := fun x k => M.surj _ (by
    simp only [fm]
    rw [← Real.cosh_sub_sinh]
    linear_combination Real.cosh_sq k) (add_pos_of_pos_of_nonneg (Real.cosh_pos k)
      (div_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_pos _).le) two_pos.le))
  choose pt hpt using ex
  have hd : ∀ x k x' k', Real.cosh (H.d (pt x k) (pt x' k')) =
      Real.cosh (k - k') + (x - x') ^ 2 * (Real.exp (-k) * Real.exp (-k')) / 2 := fun x k x' k' => by
    rw [M.dist, hpt x k, hpt x' k', Real.cosh_sub, ← Real.cosh_sub_sinh, ← Real.cosh_sub_sinh]
    simp only [fm]; ring
  have one : ∀ X, (V X).1 * (V X).1 - (V X).2.1 * (V X).2.1 - (V X).2.2 * (V X).2.2 = 1 := M.one
  have sj : ∀ X, ∃ x k, pt x k = X := fun X => by
    have o := one X
    have u0 : 0 < (V X).1 - (V X).2.1 := by
      by_contra k
      have h := mul_self_le_mul_self (M.pos X).le (show (V X).1 ≤ (V X).2.1 by linarith)
      linarith [mul_self_nonneg (V X).2.2]
    obtain ⟨k, hk⟩ : ∃ k, Real.exp (-k) = (V X).1 - (V X).2.1 :=
      ⟨-Real.log ((V X).1 - (V X).2.1), by rw [neg_neg, Real.exp_log u0]⟩
    have g : Real.exp k * ((V X).1 - (V X).2.1) = 1 := by
      rw [← hk, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    refine ⟨(V X).2.2 * Real.exp k, k, inj _ _ ((hpt _ _).trans (Prod.ext ?_ (Prod.ext ?_ ?_)))⟩
    · change Real.cosh k + ((V X).2.2 * Real.exp k) ^ 2 * Real.exp (-k) / 2 = (V X).1
      rw [Real.cosh_eq, hk]
      linear_combination ((V X).2.2 ^ 2 * Real.exp k / 2 + ((V X).1 + (V X).2.1) / 2) * g - Real.exp k / 2 * o
    · change Real.sinh k + ((V X).2.2 * Real.exp k) ^ 2 * Real.exp (-k) / 2 = (V X).2.1
      rw [Real.sinh_eq, hk]
      linear_combination ((V X).2.2 ^ 2 * Real.exp k / 2 + ((V X).1 + (V X).2.1) / 2) * g - Real.exp k / 2 * o
    · change (V X).2.2 * Real.exp k * Real.exp (-k) = (V X).2.2
      rw [hk]
      linear_combination (V X).2.2 * g
  have df : ∀ x k, (V (pt x k)).1 - (V (pt x k)).2.1 = Real.exp (-k) := fun x k => by
    rw [hpt, ← Real.cosh_sub_sinh]; ring
  refine ⟨pt, hd, sj, inj _ _ (by rw [hpt, vA]; simp), inj _ _ (by rw [hpt, vB]; simp), fun X => ?_, fun x k k' => ?_,
    fun k s t st => ?_⟩
  · refine (model_L H.ax H.a9 H.Φ H.trig H.s M hAB X).trans ⟨fun e => ?_, ?_⟩
    · obtain ⟨x, k, h⟩ := sj X
      rw [← h, df, Real.exp_eq_one_iff, neg_eq_zero] at e
      rw [e] at h
      exact ⟨x, h⟩
    · rintro ⟨x, h⟩
      rw [← h, df, neg_zero, Real.exp_zero]
  · refine cosh_inj_nonneg (H.d_nonneg _ _) (abs_nonneg _) ?_
    rw [hd, Real.cosh_abs]; ring
  · refine H.length_of_chord (φ := fun h => h / 2) (Real.exp_pos _).le (by simp)
      ((hasDerivAt_id (0 : ℝ)).div_const 2) (fun h h0 _ => by linarith) (fun u v _ _ => ?_) st
    rw [hd, sub_self, Real.cosh_zero]; ring

/-! ### Curves that slide along themselves -/

/-- **A curve that can slide along itself** (and moves, and is continuous) is on a circle, on a line at a
constant distance q ≥ 0 from a straight line, or on a horocycle. -/
theorem sliding {γ : ℝ → P} (sl : ∀ s t h, H.d (γ (s + h)) (γ (t + h)) = H.d (γ s) (γ t))
    (co : ∀ ε : ℝ, 0 < ε → ∃ δ, 0 < δ ∧ ∀ s t, |s - t| < δ → H.d (γ s) (γ t) < ε) (mv : ∃ s t, γ s ≠ γ t) :
    (∃ O r, 0 < r ∧ ∀ s, H.d O (γ s) = r) ∨
    (∃ A B q, A ≠ B ∧ ∀ s, (∃ F, H.G.Col A B F ∧ H.d F (γ s) = q) ∧ ∀ W, H.G.Col A B W → q ≤ H.d W (γ s)) ∨
    ∃ A B, A ≠ B ∧ ∀ s, H.Horocycle A B (γ s) := by
  have u : Uniform H.G γ := ⟨fun s t h => H.cong_iff.2 (sl s t h), fun {U W} hUW => by
    obtain ⟨δ, d0, k⟩ := co _ (H.d_pos hUW)
    exact ⟨δ, d0, fun s t h => (le_iff_d H.ax H.Φ H.trig).2 (k s t h).le⟩, mv⟩
  obtain ⟨K, hK, mem⟩ := uniform_kind H.ax H.a9 H.Φ H.trig H.s H.d_triangle u
  rcases hK with ⟨O, R, hR, rfl⟩ | ⟨A, B, N, U, W, n, rfl⟩ | ⟨A, B, hAB, rfl⟩
  · exact Or.inl ⟨O, H.d O R, H.d_pos hR.symm, fun s => H.cong_iff.1 (mem s)⟩
  · refine Or.inr (Or.inl ⟨A, B, H.d U W, (ncne H.ax n).1, fun s => ?_⟩)
    obtain ⟨F, ⟨cF, p⟩, e, -⟩ := mem s
    have e' := H.cong_iff.1 e
    refine ⟨⟨F, cF, e'⟩, fun Z cZ => ?_⟩
    rw [← e']
    by_cases hF : γ s = F
    · rw [hF, H.d_self]; exact H.d_nonneg _ _
    by_cases hZ : Z = F
    · exact le_of_eq (by rw [hZ])
    have nZ : H.Tri Z F (γ s) := fun k =>
      (per_col_eq H.ax.h1 H.ax.h2 H.ax.h3 H.ax.h4 H.ax.h5 H.ax.h6 H.ax.h7 (p Z cZ) k).elim hZ hF
    have k := H.pyth nZ (p Z cZ)
    rw [H.d_comm (γ s) F] at k
    have l : Real.cosh (H.d F (γ s)) ≤ Real.cosh (H.d Z (γ s)) := by
      rw [k]
      exact le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _)
    have r := Real.cosh_le_cosh.1 l
    rwa [abs_of_nonneg (H.d_nonneg _ _), abs_of_nonneg (H.d_nonneg _ _)] at r
  · exact Or.inr (Or.inr ⟨A, B, hAB, mem⟩)

end HypPlane
end Bolyai
