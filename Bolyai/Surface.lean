import Bolyai.Uniform
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The surfaces of solids in general (§32, III)

"Superficies quoque corporum in S determinari possunt."  Bolyai gives no definition and no proof.
Here a surface is covered by two families of lines, like a survey grid, and a small cell
is nearly a flat parallelogram, base times height.

* `HasCoord3`, `coord3_all`, `coord3_dist`: three coordinates in space, and the distance by them;
* `primitive`, `two_int_exists`: a continuous function is a slope, and "duas integrationes";
* `cell_zero`: a function that adds up over the cells and vanishes in the small is 0;
* `parallelogram`: base times height, by the three distances;
* `gram_limit`, `cell_thin`: a small cell is √(EG − F²) du dv;
* `IsPatch`, `patch_unique`, `surface_area`: the area of a surface;
* `LFrame.bolyai_32_surface`: the theorem.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Three coordinates in space -/

/-- **The height z of a point x over the plane of p₀, q₀**, with its foot h: positive on the side of n′, negative on
the other side. -/
def HasHeight (G : Tarski P) (P0 Q0 N' : P) (l : P → P → ℝ) (H X : P) (z : ℝ) : Prop :=
  G.Cong H P0 H Q0 ∧ (∀ W, G.Cong W P0 W Q0 → G.Per X H W) ∧
    ((z = 0 ∧ X = H) ∨ (0 < z ∧ G.OSP P0 Q0 N' X ∧ l H X = z) ∨ (z < 0 ∧ G.TSP P0 Q0 N' X ∧ l H X = -z))

/-- **Coordinates of a point x of space** ("pro coordinatis ⊥ribus"): its foot in the plane of p₀, q₀ has the abscissa x
on the line ab and the ordinate y, on the side of n, and z is its height over the plane. -/
def HasCoord3 (G : Tarski P) (P0 Q0 N' : P) (l : P → P → ℝ) (A B N : {X : P // G.Cong X P0 X Q0}) (X : P)
    (x y z : ℝ) : Prop :=
  ∃ H : {X : P // G.Cong X P0 X Q0}, HasCoord (G.planeG P0 Q0) (fun X Y => l X.1 Y.1) A B N H x y ∧
    HasHeight G P0 Q0 N' l H.1 X z

section SpaceCoord

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar)
include ax

omit ax in
theorem coord_scale {T : Tarski P} {l : P → P → ℝ} (hi : 0 < i) {A B N X : P} {x y : ℝ} (h : HasCoord T l A B N X x y) :
    HasCoord T (fun X Y => l X Y / i) A B N X (x / i) (y / i) := by
  obtain ⟨H, c, p, a, b⟩ := h
  refine ⟨H, c, p, ?_, ?_⟩
  · rcases a with ⟨h0, o, e⟩ | ⟨h0, o, e⟩
    · exact Or.inl ⟨div_nonneg h0 hi.le, o, congrArg (· / i) e⟩
    · exact Or.inr ⟨div_neg_of_neg_of_pos h0 hi, o, (congrArg (· / i) e).trans (neg_div _ _)⟩
  · rcases b with ⟨h0, e⟩ | ⟨h0, o, e⟩ | ⟨h0, o, e⟩
    · exact Or.inl ⟨by rw [h0, zero_div], e⟩
    · exact Or.inr (Or.inl ⟨div_pos h0 hi, o, congrArg (· / i) e⟩)
    · exact Or.inr (Or.inr ⟨div_neg_of_neg_of_pos h0 hi, o, (congrArg (· / i) e).trans (neg_div _ _)⟩)

/-- A point of a plane off a line of it. -/
theorem off_line {P0 Q0 U V W H K : P} (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0) (hW : G.Cong W P0 W Q0)
    (n : ¬ G.Col U V W) (hHK : H ≠ K) : ∃ O, G.Cong O P0 O Q0 ∧ ¬ G.Col H K O := by
  by_contra h
  push Not at h
  exact n (c3 ax hHK (h U hU) (h V hV) (h W hW))

include hup hn

/-- A perpendicular to the plane at h, on the side of n′. -/
theorem normal_side {P0 Q0 U V W H N' : P} (hPQ : P0 ≠ Q0) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0)
    (hW : G.Cong W P0 W Q0) (n : ¬ G.Col U V W) (nN : ¬ G.Cong N' P0 N' Q0) (hH : G.Cong H P0 H Q0) :
    ∃ D, D ≠ H ∧ (∀ W, G.Cong W P0 W Q0 → G.Per D H W) ∧ G.OSP P0 Q0 N' D := by
  obtain ⟨K, hK, hHK⟩ : ∃ K, G.Cong K P0 K Q0 ∧ H ≠ K := by
    by_cases h : H = U
    · exact ⟨V, hV, by rw [h]; exact (ncne ax n).1⟩
    · exact ⟨U, hU, h⟩
  obtain ⟨O, hO, nO⟩ := off_line ax hU hV hW n hHK
  have ps : ∀ {X Y Z : P}, G.Per X Y Z → G.Per Z Y X := fun h => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h
  obtain ⟨X, hX, p1, p2⟩ := hn H K O
  have nX := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hH hK hO (fun k => nO (by cp ax k)) hX (ps p1) (ps p2)
  obtain ⟨X', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 H X
  have hX' : X' ≠ H := fun e => hX (by have := m.2; rw [e] at this; exact (ax.h3 _ _ _ (by cg ax this)).symm)
  have nX' : ∀ W, G.Cong W P0 W Q0 → G.Per X' H W := fun W hW =>
    per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (nX W hW) hX (by cb ax m.1)
  have s : G.TSP P0 Q0 X X' := ⟨normal_off ax nX hX, normal_off ax nX' hX', H, hH, m.1⟩
  have sy := fun {X Y : P} (h : G.TSP P0 Q0 X Y) => tsp_symm ax.h3 ax.h4 ax.h6 ax.h7 h
  by_cases h : G.TSP P0 Q0 X' N'
  · exact ⟨X, hX, nX, X', sy h, s⟩
  · have := (tsp_parity ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hU hV hW n nN s).2 h
    exact ⟨X', hX', nX', X, sy this, sy s⟩

/-- Every point of space has a foot and a height. -/
theorem height_exists {P0 Q0 U V W N' : P} (hPQ : P0 ≠ Q0) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0)
    (hW : G.Cong W P0 W Q0) (n : ¬ G.Col U V W) (nN : ¬ G.Cong N' P0 N' Q0) (X : P) :
    ∃ H z, HasHeight G P0 Q0 N' (F.len ax) H X z := by
  by_cases hX : G.Cong X P0 X Q0
  · exact ⟨X, 0, hX, fun W _ => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W X), Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨H, hH, p⟩ := plane_foot ax hup hn hPQ hU hV hW n hX
    have ne : H ≠ X := fun e => hX (by rw [← e]; exact hH)
    have p' : ∀ W, G.Cong W P0 W Q0 → G.Per X H W := fun W hW => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p W hW)
    have pos := F.len_pos ax ne
    by_cases s : G.TSP P0 Q0 N' X
    · exact ⟨H, -F.len ax H X, hH, p', Or.inr (Or.inr ⟨by linarith, s, by ring⟩)⟩
    · refine ⟨H, F.len ax H X, hH, p', Or.inr (Or.inl ⟨pos, ?_, rfl⟩)⟩
      obtain ⟨D, hD, nD, R, r1, r2⟩ := normal_side ax hup hn hPQ hU hV hW n nN hH
      have sy := fun {X Y : P} (h : G.TSP P0 Q0 X Y) => tsp_symm ax.h3 ax.h4 ax.h6 ax.h7 h
      have q : G.TSP P0 Q0 R X := by
        by_contra q
        exact s ((tsp_parity ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hU hV hW n hX r1).2 q)
      exact ⟨R, r1, sy q⟩

/-- Every foot and every height belong to a point. -/
theorem height_surj {P0 Q0 U V W N' H : P} (hPQ : P0 ≠ Q0) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0)
    (hW : G.Cong W P0 W Q0) (n : ¬ G.Col U V W) (nN : ¬ G.Cong N' P0 N' Q0) (hH : G.Cong H P0 H Q0) (z : ℝ) :
    ∃ X, HasHeight G P0 Q0 N' (F.len ax) H X z := by
  obtain ⟨D, hD, nD, os⟩ := normal_side ax hup hn hPQ hU hV hW n nN hH
  have ps : ∀ {X Y Z : P}, G.Per X Y Z → G.Per Z Y X := fun h => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h
  have key : ∀ {E : P} {w : ℝ}, E ≠ H → (∀ W, G.Cong W P0 W Q0 → G.Per E H W) → 0 < w →
      ∃ X, G.Out H X E ∧ (∀ W, G.Cong W P0 W Q0 → G.Per X H W) ∧ F.len ax H X = w := fun {E w} hE nE hw => by
    obtain ⟨-, l0⟩ := LFrame.eqFoot_spec ax F hw.le
    have hUV : F.O ≠ LFrame.eqFoot ax F w := fun e => by rw [← e, F.len_self ax] at l0; linarith
    obtain ⟨X, oX, eX⟩ := LFrame.ray_pt ax hE hUV
    refine ⟨X, oX, fun W hW => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (nE W hW) hE ?_, (F.len_cong ax eX).trans l0⟩
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
    cp ax this
  rcases lt_trichotomy z 0 with h | h | h
  · obtain ⟨D', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 H D
    have hD' : D' ≠ H := fun e => hD (by have := m.2; rw [e] at this; exact (ax.h3 _ _ _ (by cg ax this)).symm)
    have nD' : ∀ W, G.Cong W P0 W Q0 → G.Per D' H W := fun W hW =>
      per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (nD W hW) hD (by cb ax m.1)
    obtain ⟨X, oX, nX, eX⟩ := key hD' nD' (show 0 < -z by linarith)
    have b : G.Bet X H D := bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm oX) (bs ax m.1)
    have s : G.TSP P0 Q0 X D := ⟨normal_off ax nX oX.1, normal_off ax nD hD, H, hH, b⟩
    have os' : G.OSP P0 Q0 D N' := by obtain ⟨R, a, b⟩ := os; exact ⟨R, b, a⟩
    have := tsp_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hU hV hW n s os'
    exact ⟨X, hH, nX, Or.inr (Or.inr ⟨h, tsp_symm ax.h3 ax.h4 ax.h6 ax.h7 this, eX⟩)⟩
  · exact ⟨H, hH, fun W _ => ps (per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W H), Or.inl ⟨h, rfl⟩⟩
  · obtain ⟨X, oX, nX, eX⟩ := key hD nD h
    refine ⟨X, hH, nX, Or.inr (Or.inl ⟨h, ?_, eX⟩)⟩
    obtain ⟨D', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 H D
    have hD' : D' ≠ H := fun e => hD (by have := m.2; rw [e] at this; exact (ax.h3 _ _ _ (by cg ax this)).symm)
    have nD' : ∀ W, G.Cong W P0 W Q0 → G.Per D' H W := fun W hW =>
      per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (nD W hW) hD (by cb ax m.1)
    have b : G.Bet X H D' := bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm oX) m.1
    have o' : G.OSP P0 Q0 D X := ⟨D', ⟨normal_off ax nD hD, normal_off ax nD' hD', H, hH, m.1⟩,
      normal_off ax nX oX.1, normal_off ax nD' hD', H, hH, b⟩
    exact osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hU hV hW n os o'

/-- Over a point k of the line hw, in the plane of the perpendiculars: a height is an ordinate. -/
theorem height_coord {P0 Q0 R S H W O D₁ D K N' X : P} {z : ℝ} (hPQ : P0 ≠ Q0) (hH : G.Cong H P0 H Q0)
    (hW : G.Cong W P0 W Q0) (hO : G.Cong O P0 O Q0) (nO : ¬ G.Col H W O) (rH : G.Cong H R H S) (rW : G.Cong W R W S)
    (r1 : G.Cong D₁ R D₁ S) (hK : K = H ∨ K = W) (rK : G.Cong K R K S) (hD : D ≠ K)
    (nD : ∀ W, G.Cong W P0 W Q0 → G.Per D K W) (rD : G.Cong D R D S) (sD : G.OSP P0 Q0 N' D) (os : G.OS H W D₁ D)
    (h : HasHeight G P0 Q0 N' (F.len ax) K X z) :
    ∃ rX : G.Cong X R X S, HasCoord (G.planeG R S) (fun X Y => F.len ax X.1 Y.1) ⟨H, rH⟩ ⟨W, rW⟩ ⟨D₁, r1⟩ ⟨X, rX⟩
      (F.len ax H K) z := by
  obtain ⟨hK0, nX, side⟩ := h
  have hHW := (ncne ax nO).1
  have cK : G.Col H W K := by
    rcases hK with e | e
    · rw [e]; exact cll ax _ _
    · rw [e]; exact crr ax _ _
  have ray : G.OnRay H W K := by
    rcases hK with e | e
    · exact Or.inl e
    · exact Or.inr (by rw [e]; exact orefl ax hHW.symm)
  have ps : ∀ {X Y Z : P}, G.Per X Y Z → G.Per Z Y X := fun h => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h
  have nOK : ∃ U V, G.Cong U P0 U Q0 ∧ G.Cong V P0 V Q0 ∧ ¬ G.Col U K V := by
    rcases hK with e | e
    · exact ⟨W, O, hW, hO, fun k => nO (by rw [e] at k; cp ax k)⟩
    · exact ⟨H, O, hH, hO, fun k => nO (by rw [e] at k; exact k)⟩
  have line : X ≠ K → G.Col K D X := fun hX => by
    obtain ⟨U, V, hU, hV, nU⟩ := nOK
    exact normal_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hU hV hK0 nU nD nX hD hX
  have rX : G.Cong X R X S := by
    by_cases hX : X = K
    · rw [hX]; exact rK
    · exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (line hX) hD.symm rK rD
  have offD := normal_off ax nD hD
  have nDl : ¬ G.Col H W D := fun k => offD (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hHW hH hW)
  have ne : z ≠ 0 → X ≠ K := fun hz e => by
    rcases side with ⟨a, -⟩ | ⟨a, -, b⟩ | ⟨a, -, b⟩
    · exact hz a
    · rw [e, F.len_self ax] at b; linarith
    · rw [e, F.len_self ax] at b; linarith
  have sy : ∀ {X Y : P}, G.OSP P0 Q0 X Y → G.OSP P0 Q0 Y X := fun ⟨T, a, b⟩ => ⟨T, b, a⟩
  have key : G.OSP P0 Q0 D X → ¬ G.TSP P0 Q0 D X := fun h =>
    osp_not_tsp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hH hW hO nO h
  refine ⟨rX, ⟨K, rK⟩, cK, fun W' cW' => ?_, Or.inl ⟨F.len_nonneg ax _ _, onray_T.2 ray, rfl⟩, ?_⟩
  · exact per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := W') (b := ⟨K, rK⟩) (c := ⟨X, rX⟩)
      (ps (nX W'.1 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cW' hHW hH hW)))
  rcases side with ⟨a, b⟩ | ⟨a, s, b⟩ | ⟨a, s, b⟩
  · exact Or.inl ⟨a, Subtype.ext b⟩
  · have hX := ne a.ne'
    have o1 : G.OSP P0 Q0 D X := osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hH hW hO nO (sy sD) s
    have o : G.Out K D X := by
      rcases line hX with k | k | k
      · exact ⟨hD, hX, Or.inl k⟩
      · exact ⟨hD, hX, Or.inr (bs ax k)⟩
      · exact absurd ⟨offD, normal_off ax nX hX, K, hK0, bs ax k⟩ (key o1)
    have o2 : G.OS H W D₁ X := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os cK o
    exact Or.inr (Or.inl ⟨a, os_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (u := ⟨H, rH⟩) (v := ⟨W, rW⟩) (x := ⟨D₁, r1⟩) (y := ⟨X, rX⟩) hHW o2, b⟩)
  · have hX := ne a.ne
    have offX := normal_off ax nX hX
    have t1 : G.TSP P0 Q0 X D := tsp_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hH hW hO nO
      (tsp_symm ax.h3 ax.h4 ax.h6 ax.h7 s) sD
    have bt : G.Bet D K X := by
      by_contra k
      have o : G.Out K D X := by
        rcases line hX with k' | k' | k'
        · exact ⟨hD, hX, Or.inl k'⟩
        · exact ⟨hD, hX, Or.inr (bs ax k')⟩
        · exact absurd (bs ax k') k
      have o2 : G.OS H W D X := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm os) os) cK o
      exact key (LFrame.os_osp ax hup hn hHW hH hW offD o2) (tsp_symm ax.h3 ax.h4 ax.h6 ax.h7 t1)
    have nXl : ¬ G.Col H W X := fun k => offX (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hHW hH hW)
    have ts : G.TS H W D X := ⟨nDl, nXl, K, cK, bt⟩
    have ts' : G.TS H W D₁ X := by
      have := l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ts (os_symm os)
      exact this
    obtain ⟨n1, n2, T, cT, bT⟩ := ts'
    exact Or.inr (Or.inr ⟨a, ⟨n1, n2, ⟨T, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT hHW rH rW⟩, cT, bT⟩, b⟩)

include hi T3

/-- **The distance of two points over a plane**, by their feet and heights. -/
theorem height_dist {P0 Q0 U V W0 N' H K X Y : P} {z w : ℝ} (hPQ : P0 ≠ Q0) (hU : G.Cong U P0 U Q0)
    (hV : G.Cong V P0 V Q0) (hW0 : G.Cong W0 P0 W0 Q0) (n : ¬ G.Col U V W0) (nN : ¬ G.Cong N' P0 N' Q0)
    (hX : HasHeight G P0 Q0 N' (F.len ax) H X z) (hY : HasHeight G P0 Q0 N' (F.len ax) K Y w) :
    Real.cosh (F.len ax X Y / i) = Real.cosh (z / i) * Real.cosh (w / i) * Real.cosh (F.len ax H K / i) -
      Real.sinh (z / i) * Real.sinh (w / i) := by
  have hH := hX.1
  have hK := hY.1
  -- a line of the plane through both feet
  obtain ⟨W, hW, hHW, kW⟩ : ∃ W, G.Cong W P0 W Q0 ∧ H ≠ W ∧ (K = H ∨ K = W) := by
    by_cases h : K = H
    · by_cases h' : H = U
      · exact ⟨V, hV, by rw [h']; exact (ncne ax n).1, Or.inl h⟩
      · exact ⟨U, hU, h', Or.inl h⟩
    · exact ⟨K, hK, Ne.symm h, Or.inr rfl⟩
  obtain ⟨O, hO, nO⟩ := off_line ax hU hV hW0 n hHW
  obtain ⟨D, hD, nD, sD⟩ := normal_side ax hup hn hPQ hU hV hW0 n nN hH
  obtain ⟨E, nE, eE, os, sE⟩ := erect ax hup hn hPQ hH hW hO nO nD hD hD.symm
  have hE : E ≠ W := fun e => hD (by rw [e] at eE; exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eE)).symm)
  obtain ⟨R, S, hRS, rH, rW, rD⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn H W D
  have rE := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hHW rH rW rD (os_symm os)
  have od : G.OS H W D D := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os (os_symm os)
  obtain ⟨rX, cX⟩ := height_coord ax hup hn F hPQ hH hW hO nO rH rW rD (Or.inl rfl) rH hD nD rD sD od hX
  have sE' : G.OSP P0 Q0 N' E := osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hU hV hW0 n sD sE
  obtain ⟨rY, cY⟩ : ∃ rY : G.Cong Y R Y S, HasCoord (G.planeG R S) (fun X Y => F.len ax X.1 Y.1) ⟨H, rH⟩ ⟨W, rW⟩
      ⟨D, rD⟩ ⟨Y, rY⟩ (F.len ax H K) w := by
    by_cases h : K = H
    · rw [h] at hY ⊢
      exact height_coord ax hup hn F hPQ hH hW hO nO rH rW rD (Or.inl rfl) rH hD nD rD sD od hY
    · have h := kW.resolve_left h
      rw [h] at hY ⊢
      exact height_coord ax hup hn F hPQ hH hW hO nO rH rW rD (Or.inr rfl) rW hE nE rE sE' os hY
  have nT : ¬ (G.planeG R S).Col ⟨H, rH⟩ ⟨W, rW⟩ ⟨D, rD⟩ := by obtain ⟨_, a, -⟩ := od; exact a.1
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hRS nT
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨t, hT⟩ := T3 hRS axT h9 Φ
  have k := coord_dist axT h9 Φ t hT nT (coord_scale hi cX) (coord_scale hi cY)
  rw [F.len_self ax, zero_div, zero_sub, Real.cosh_neg] at k
  exact k

/-- **The distance of two points by their coordinates.** -/
theorem coord3_dist {P0 Q0 N' : P} (hPQ : P0 ≠ Q0) {A B N : {X : P // G.Cong X P0 X Q0}}
    (n : ¬ (G.planeG P0 Q0).Col A B N) (nN : ¬ G.Cong N' P0 N' Q0) {X Y : P} {x y z x' y' z' : ℝ}
    (hX : HasCoord3 G P0 Q0 N' (F.len ax) A B N X x y z) (hY : HasCoord3 G P0 Q0 N' (F.len ax) A B N Y x' y' z') :
    Real.cosh (F.len ax X Y / i) = Real.cosh (z / i) * Real.cosh (z' / i) *
      (Real.cosh (y / i) * Real.cosh (y' / i) * Real.cosh (x / i - x' / i) - Real.sinh (y / i) * Real.sinh (y' / i)) -
        Real.sinh (z / i) * Real.sinh (z' / i) := by
  obtain ⟨H, cH, pH⟩ := hX
  obtain ⟨K, cK, pK⟩ := hY
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ n
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨t, hT⟩ := T3 hPQ axT h9 Φ
  rw [height_dist ax hup hn F hi T3 hPQ A.2 B.2 N.2 n nN pH pK]
  have k := coord_dist axT h9 Φ t hT n (coord_scale hi cH) (coord_scale hi cK)
  rw [← k]

/-- Every point has coordinates, every three numbers are the coordinates of a point, and of one point only. -/
theorem coord3_all {P0 Q0 N' : P} (hPQ : P0 ≠ Q0) {A B N : {X : P // G.Cong X P0 X Q0}}
    (n : ¬ (G.planeG P0 Q0).Col A B N) (nN : ¬ G.Cong N' P0 N' Q0) :
    (∀ X, ∃ x y z, HasCoord3 G P0 Q0 N' (F.len ax) A B N X x y z) ∧
    ∀ x y z, ∃ X, HasCoord3 G P0 Q0 N' (F.len ax) A B N X x y z ∧
      ∀ Y, HasCoord3 G P0 Q0 N' (F.len ax) A B N Y x y z → Y = X := by
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ n
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨t, -⟩ := T3 hPQ axT h9 Φ
  have up : ∀ {X x y}, HasCoord (G.planeG P0 Q0) (fun X Y => F.len ax X.1 Y.1 / i) A B N X x y →
      HasCoord (G.planeG P0 Q0) (fun X Y => F.len ax X.1 Y.1) A B N X (i * x) (i * y) := fun {X x y} h => by
    have := coord_scale (T := G.planeG P0 Q0) (inv_pos.2 hi) h
    simp only [div_inv_eq_mul, div_mul_cancel₀ _ hi.ne'] at this
    rwa [mul_comm x, mul_comm y] at this
  refine ⟨fun X => ?_, fun x y z => ?_⟩
  · obtain ⟨H, z, h⟩ := height_exists ax hup hn F hPQ A.2 B.2 N.2 n nN X
    obtain ⟨x, y, c⟩ := coord_exists axT h9 Φ t n ⟨H, h.1⟩
    exact ⟨_, _, z, ⟨H, h.1⟩, up c, h⟩
  · obtain ⟨H, cH⟩ := coord_surj axT Φ t n (x / i) (y / i)
    have cH := up cH
    rw [mul_div_cancel₀ _ hi.ne', mul_div_cancel₀ _ hi.ne'] at cH
    obtain ⟨X, hX⟩ := height_surj ax hup hn F hPQ A.2 B.2 N.2 n nN H.2 z
    have c : HasCoord3 G P0 Q0 N' (F.len ax) A B N X x y z := ⟨H, cH, hX⟩
    refine ⟨X, c, fun Y hY => ?_⟩
    by_contra ne
    have k := coord3_dist ax hup hn F hi T3 hPQ n nN hY c
    have a := one_lt_cosh (div_pos (F.len_pos ax ne) hi)
    rw [k, sub_self, Real.cosh_zero] at a
    have b := Real.cosh_sq (y / i)
    have c := Real.cosh_sq (z / i)
    nlinarith

end SpaceCoord

/-! ### Two integrations -/

section TwoInt

open Filter Topology

theorem slope_of_deriv {f : ℝ → ℝ} {x D : ℝ} (h : HasDerivAt f D x) : Slope f x D := by
  have := hasDerivAt_iff_tendsto_slope_zero.1 h
  simpa only [Slope, smul_eq_mul, inv_mul_eq_div] using this

theorem deriv_of_slope {f : ℝ → ℝ} {x D : ℝ} (h : Slope f x D) : HasDerivAt f D x := by
  refine hasDerivAt_iff_tendsto_slope_zero.2 ?_
  simpa only [Slope, smul_eq_mul, inv_mul_eq_div] using h

/-- The mean value theorem, for s ≤ t. -/
theorem mean_value {f f' : ℝ → ℝ} {s t : ℝ} (h : s ≤ t) (d : ∀ x, s ≤ x → x ≤ t → HasDerivAt f (f' x) x) :
    ∃ x, s ≤ x ∧ x ≤ t ∧ f t - f s = f' x * (t - s) := by
  rcases eq_or_lt_of_le h with e | h
  · exact ⟨s, _root_.le_refl s, e.le, by rw [e]; ring⟩
  · obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun x hx => (d x hx.1 hx.2).continuousAt.continuousWithinAt) (fun x hx => d x hx.1.le hx.2.le)
    exact ⟨x, hx.1.le, hx.2.le, by rw [e, div_mul_cancel₀ _ (sub_pos.2 h).ne']⟩

theorem poly_primitive (p : Polynomial ℝ) : ∃ q : ℝ → ℝ, ∀ x, HasDerivAt q (p.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    exact ⟨fun x => f x + g x, fun x => by rw [Polynomial.eval_add]; exact (hf x).add (hg x)⟩
  | monomial n a =>
    refine ⟨fun x => a / (n + 1) * x ^ (n + 1), fun x => ?_⟩
    have := (hasDerivAt_pow (n + 1) x).const_mul (a / (n + 1))
    rw [Polynomial.eval_monomial]
    convert this using 1
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

/-- **A continuous function is a slope** ("integrando"). -/
theorem primitive {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    ∃ G : ℝ → ℝ, G a = 0 ∧ ∀ x, a ≤ x → x ≤ b → HasDerivAt G (g x) x := by
  -- polynomials near g on a greater interval
  have ex : ∀ n : ℕ, ∃ q p : ℝ → ℝ, q a = 0 ∧ (∀ x, HasDerivAt q (p x) x) ∧
      ∀ x, a - 1 ≤ x → x ≤ b + 1 → |p x - g x| ≤ 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (a - 1) (b + 1) g hg.continuousOn (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨q, hq⟩ := poly_primitive p
    exact ⟨fun x => q x - q a, fun x => p.eval x, sub_self _, fun x => (hq x).sub_const _, fun x h1 h2 => (hp x ⟨h1, h2⟩).le⟩
  choose q p q0 dq near using ex
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cau : ∀ x, a - 1 ≤ x → x ≤ b + 1 → ∃ y, Tendsto (fun n => q n x) atTop (𝓝 y) := fun x h1 h2 => by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (fun N : ℕ => 2 * (b - a + 1) * (1 / ((N : ℝ) + 1))) (fun n m N hn hm => ?_) (by simpa using lim.const_mul (2 * (b - a + 1))))
    have key : ∀ s t, s ≤ t → a - 1 ≤ s → t ≤ b + 1 → |(q n t - q m t) - (q n s - q m s)| ≤ 2 * (1 / ((N : ℝ) + 1)) * (t - s) := by
      intro s t st hs ht
      obtain ⟨y, y1, y2, e⟩ := mean_value st (f := fun x => q n x - q m x) (fun x _ _ => (dq n x).sub (dq m x))
      have r : ∀ {k : ℕ}, N ≤ k → |p k y - g y| ≤ 1 / ((N : ℝ) + 1) := fun {k} hk =>
        (near k y (hs.trans y1) (y2.trans ht)).trans (one_div_le_one_div_of_le (by positivity) (by
          have : (N : ℝ) ≤ k := by exact_mod_cast hk
          linarith))
      rw [e, abs_mul, abs_of_nonneg (sub_nonneg.2 st)]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 st)
      have a1 := abs_le.1 (r hn)
      have a2 := abs_le.1 (r hm)
      rw [abs_le]
      constructor <;> linarith
    have N0 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    rw [Real.dist_eq]
    rcases _root_.le_total a x with h | h
    · have := key a x h (by linarith) h2
      rw [q0, q0, sub_self, sub_zero] at this
      nlinarith
    · have := key x a h h1 (by linarith)
      rw [q0, q0, sub_self, zero_sub, abs_neg] at this
      nlinarith
  choose! G hG using cau
  have bound : ∀ {s t m M : ℝ}, a - 1 ≤ s → s ≤ t → t ≤ b + 1 → (∀ x, s ≤ x → x ≤ t → m ≤ g x ∧ g x ≤ M) →
      m * (t - s) ≤ G t - G s ∧ G t - G s ≤ M * (t - s) := fun {s t m M} h1 h2 h3 hm => by
    have l := (hG t (h1.trans h2) h3).sub (hG s h1 (h2.trans h3))
    have st := sub_nonneg.2 h2
    have mv : ∀ n : ℕ, (m - 1 / ((n : ℝ) + 1)) * (t - s) ≤ q n t - q n s ∧ q n t - q n s ≤ (M + 1 / ((n : ℝ) + 1)) * (t - s) := fun n => by
      obtain ⟨y, y1, y2, e⟩ := mean_value h2 (fun x _ _ => dq n x)
      have k := abs_le.1 (near n y (h1.trans y1) (y2.trans h3))
      have k' := hm y y1 y2
      rw [e]
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) st, mul_le_mul_of_nonneg_right (by linarith) st⟩
    constructor
    · refine le_of_tendsto_of_tendsto' ?_ l (fun n => (mv n).1)
      simpa using (lim.const_sub m).mul_const (t - s)
    · refine le_of_tendsto_of_tendsto' l ?_ (fun n => (mv n).2)
      simpa using (lim.const_add M).mul_const (t - s)
  refine ⟨G, tendsto_nhds_unique (hG a (by linarith) (by linarith)) (by simp only [q0]; exact tendsto_const_nhds), fun x hx1 hx2 => ?_⟩
  refine deriv_of_slope ?_
  rw [Slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, d0, hδ⟩ := Metric.continuousAt_iff.1 hg.continuousAt (ε / 2) (by linarith)
  refine ⟨min δ 1, lt_min d0 one_pos, fun {h} h0 hh => ?_⟩
  have h0 : h ≠ 0 := h0
  rw [Real.dist_eq, sub_zero] at hh
  have hh1 := abs_lt.1 (lt_of_lt_of_le hh (min_le_left _ _))
  have hh2 := abs_lt.1 (lt_of_lt_of_le hh (min_le_right _ _))
  have gx : ∀ y, |y - x| < δ → g x - ε / 2 ≤ g y ∧ g y ≤ g x + ε / 2 := fun y hy => by
    have := hδ (by rw [Real.dist_eq]; exact hy)
    rw [Real.dist_eq] at this
    have := abs_lt.1 this
    constructor <;> linarith
  have q : g x - ε / 2 ≤ (G (x + h) - G x) / h ∧ (G (x + h) - G x) / h ≤ g x + ε / 2 := by
    rcases lt_or_gt_of_ne h0 with k | k
    · obtain ⟨b1, b2⟩ := bound (s := x + h) (t := x) (by linarith) (by linarith) (by linarith)
        (fun y y1 y2 => gx y (abs_lt.2 ⟨by linarith, by linarith⟩))
      constructor
      · rw [le_div_iff_of_neg k]; linarith
      · rw [div_le_iff_of_neg k]; linarith
    · obtain ⟨b1, b2⟩ := bound (s := x) (t := x + h) (by linarith) (by linarith) (by linarith)
        (fun y y1 y2 => gx y (abs_lt.2 ⟨by linarith, by linarith⟩))
      constructor
      · rw [le_div_iff₀ k]; linarith
      · rw [div_le_iff₀ k]; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [q.1, q.2]

/-- **Two integrations**: w₁ has in u the slope J, and w has in v the slope w₁. -/
def TwoInt (J W1 W : ℝ → ℝ → ℝ) (a b c d : ℝ) : Prop :=
  ∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d → Slope (fun s => W1 s v) u (J u v) ∧ Slope (fun s => W u s) v (W1 u v)

theorem two_int_exists {J : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hJ : ContinuousOn (fun p : ℝ × ℝ => J p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) : ∃ W1 W, TwoInt J W1 W a b c d := by
  -- J is continued by constants
  let κ : ℝ → ℝ → ℝ → ℝ := fun a b x => max a (min x b)
  have κc : ∀ a b, Continuous (κ a b) := fun a b => continuous_const.max (continuous_id.min continuous_const)
  have κm : ∀ {a b}, a ≤ b → ∀ x, κ a b x ∈ Set.Icc a b := fun {a b} h x => ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩
  have κe : ∀ {a b x : ℝ}, a ≤ x → x ≤ b → κ a b x = x := fun {a b x} h1 h2 => by simp only [κ, min_eq_left h2, max_eq_right h1]
  let K : ℝ → ℝ → ℝ := fun u v => J (κ a b u) (κ c d v)
  have hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2) :=
    hJ.comp_continuous (((κc a b).comp continuous_fst).prodMk ((κc c d).comp continuous_snd))
      (fun p => ⟨κm hab _, κm hcd _⟩)
  have ex1 : ∀ v, ∃ G : ℝ → ℝ, G a = 0 ∧ ∀ x, a ≤ x → x ≤ b → HasDerivAt G (K x v) x := fun v =>
    primitive (g := fun x => K x v) (hK.comp (continuous_id.prodMk continuous_const)) hab
  choose G G0 dG using ex1
  have cG : ∀ u, a ≤ u → u ≤ b → Continuous (fun v => G v u) := fun u h1 h2 => by
    rw [continuous_iff_continuousAt]
    intro v
    rw [Metric.continuousAt_iff']
    intro ε hε
    have L : 0 < b - a + 1 := by linarith
    have ev : ∀ᶠ w in 𝓝 v, ∀ s ∈ Set.Icc a b, |K s w - K s v| < ε / (b - a + 1) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
      have c1 : Continuous (fun z : ℝ × ℝ => |K z.2 z.1 - K z.2 v|) :=
        ((hK.comp (continuous_snd.prodMk continuous_fst)).sub (hK.comp (continuous_snd.prodMk continuous_const))).abs
      have := c1.tendsto (v, s)
      simp only [sub_self, abs_zero] at this
      exact this.eventually (gt_mem_nhds (div_pos hε L))
    filter_upwards [ev] with w hw
    obtain ⟨y, y1, y2, e⟩ := mean_value h1 (f := fun x => G w x - G v x) (fun x x1 x2 => (dG w x x1 (x2.trans h2)).sub (dG v x x1 (x2.trans h2)))
    rw [G0, G0, sub_self, sub_zero] at e
    rw [Real.dist_eq, e, abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
    have k := hw y ⟨y1, y2.trans h2⟩
    rw [lt_div_iff₀ L] at k
    nlinarith
  have ex2 : ∀ u, ∃ H : ℝ → ℝ, a ≤ u → u ≤ b → ∀ v, c ≤ v → v ≤ d → HasDerivAt H (G v u) v := fun u => by
    by_cases h : a ≤ u ∧ u ≤ b
    · obtain ⟨H, -, dH⟩ := primitive (cG u h.1 h.2) hcd
      exact ⟨H, fun _ _ => dH⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose H dH using ex2
  refine ⟨fun u v => G v u, H, fun u v u1 u2 v1 v2 => ⟨?_, slope_of_deriv (dH u u1 u2 v v1 v2)⟩⟩
  have := slope_of_deriv (dG v u u1 u2)
  simpa only [K, κe u1 u2, κe v1 v2] using this

/-- What w adds over the cell from u to u′ and from v to v′. -/
def cell (W : ℝ → ℝ → ℝ) (u u' v v' : ℝ) : ℝ := W u' v' - W u v' - W u' v + W u v

theorem cell_mean {J W1 W : ℝ → ℝ → ℝ} {a b c d : ℝ} (h : TwoInt J W1 W a b c d) {u u' v v' : ℝ} (hu : a ≤ u) (huu : u ≤ u')
    (hu' : u' ≤ b) (hv : c ≤ v) (hvv : v ≤ v') (hv' : v' ≤ d) :
    ∃ x y, u ≤ x ∧ x ≤ u' ∧ v ≤ y ∧ y ≤ v' ∧ cell W u u' v v' = J x y * ((u' - u) * (v' - v)) := by
  obtain ⟨y, y1, y2, e⟩ := mean_value hvv (f := fun s => W u' s - W u s) (fun s s1 s2 =>
    (deriv_of_slope (h u' s (hu.trans huu) hu' (hv.trans s1) (s2.trans hv')).2).sub
      (deriv_of_slope (h u s hu (huu.trans hu') (hv.trans s1) (s2.trans hv')).2))
  obtain ⟨x, x1, x2, e'⟩ := mean_value huu (f := fun s => W1 s y) (fun s s1 s2 =>
    deriv_of_slope (h s y (hu.trans s1) (s2.trans hu') (hv.trans y1) (y2.trans hv')).1)
  refine ⟨x, y, x1, x2, y1, y2, ?_⟩
  simp only [cell]
  have e : (W u' v' - W u v') - (W u' v - W u v) = (W1 u' y - W1 u y) * (v' - v) := e
  rw [e'] at e
  linear_combination e

/-- Cells add up in both directions. -/
def CellAdd (S : ℝ → ℝ → ℝ → ℝ → ℝ) (a b c d : ℝ) : Prop :=
  (∀ {u u' u'' v v'}, a ≤ u → u ≤ u' → u' ≤ u'' → u'' ≤ b → c ≤ v → v ≤ v' → v' ≤ d →
    S u u'' v v' = S u u' v v' + S u' u'' v v') ∧
  ∀ {u u' v v' v''}, a ≤ u → u ≤ u' → u' ≤ b → c ≤ v → v ≤ v' → v' ≤ v'' → v'' ≤ d →
    S u u' v v'' = S u u' v v' + S u u' v' v''

/-- p holds for all cells near (u₀, v₀). -/
def NearCells (a b c d u₀ v₀ : ℝ) (p : ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ δ, 0 < δ ∧ ∀ u u' v v', a ≤ u → u < u' → u' ≤ b → c ≤ v → v < v' → v' ≤ d → |u - u₀| < δ → |u' - u₀| < δ →
    |v - v₀| < δ → |v' - v₀| < δ → p u u' v v'

/-- **A function that adds up over the cells, and vanishes in the small, is 0.** -/
theorem cell_zero {D : ℝ → ℝ → ℝ → ℝ → ℝ} {a b c d : ℝ} (add : CellAdd D a b c d)
    (thin : ∀ u₀ v₀, a ≤ u₀ → u₀ ≤ b → c ≤ v₀ → v₀ ≤ d → ∀ ε : ℝ, 0 < ε →
      NearCells a b c d u₀ v₀ fun u u' v v' => |D u u' v v'| ≤ ε * ((u' - u) * (v' - v)))
    {u u' v v' : ℝ} (hu : a ≤ u) (huu : u < u') (hu' : u' ≤ b) (hv : c ≤ v) (hvv : v < v') (hv' : v' ≤ d) :
    D u u' v v' = 0 := by
  refine zero_of_small (mul_pos (sub_pos.2 huu) (sub_pos.2 hvv)) fun ε hε => ?_
  -- one δ for all points
  obtain ⟨δ, d0, hδ⟩ : ∃ δ, 0 < δ ∧ ∀ u u' v v', a ≤ u → u < u' → u' ≤ b → c ≤ v → v < v' → v' ≤ d → u' - u < δ → v' - v < δ →
      |D u u' v v'| ≤ ε * ((u' - u) * (v' - v)) := by
    let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c d
    have loc : ∀ p : K, ∃ δ, 0 < δ ∧ ∀ u u' v v', a ≤ u → u < u' → u' ≤ b → c ≤ v → v < v' → v' ≤ d → |u - p.1.1| < δ →
        |u' - p.1.1| < δ → |v - p.1.2| < δ → |v' - p.1.2| < δ → |D u u' v v'| ≤ ε * ((u' - u) * (v' - v)) := fun p =>
      thin p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 ε hε
    choose r r0 hr using loc
    obtain ⟨δ, d0, h⟩ := lebesgue_number_lemma_of_metric (s := K) (c := fun p : K => Metric.ball p.1 (r p))
      (isCompact_Icc.prod isCompact_Icc) (fun _ => Metric.isOpen_ball)
      (fun p hp => Set.mem_iUnion.2 ⟨⟨p, hp⟩, Metric.mem_ball_self (r0 _)⟩)
    refine ⟨δ, d0, fun u u' v v' h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
    obtain ⟨p, hp⟩ := h (u, v) ⟨⟨h1, h2.le.trans h3⟩, h4, h5.le.trans h6⟩
    have m1 := hp (Metric.mem_ball_self d0)
    have m2 := hp (show (u', v') ∈ Metric.ball (u, v) δ by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨by rw [abs_of_pos (sub_pos.2 h2)]; exact h7, by rw [abs_of_pos (sub_pos.2 h5)]; exact h8⟩)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at m1 m2
    exact hr p u u' v v' h1 h2 h3 h4 h5 h6 m1.1 m2.1 m1.2 m2.2
  -- narrow strips
  have strip : ∀ {v v'}, c ≤ v → v < v' → v' ≤ d → v' - v < δ → |D u u' v v'| ≤ ε * (v' - v) * (u' - u) := fun {v v'} h1 h2 h3 h4 => by
    have := bound_add (D := fun s t => D (u + s) (u + t) v v') (b := u' - u) (K := ε * (v' - v)) d0
      (fun {x y z} x0 xy yz zb => add.1 (by linarith) (by linarith) (by linarith) (by linarith) h1 h2.le h3)
      (fun {x y} x0 xy yb sm => by
        have := hδ (u + x) (u + y) v v' (by linarith) (by linarith) (by linarith) h1 h2 h3 (by linarith) h4
        refine this.trans (_root_.le_of_eq (by ring))) (sub_pos.2 huu) le_rfl
    simpa using this
  have := bound_add (D := fun s t => D u u' (v + s) (v + t)) (b := v' - v) (K := ε * (u' - u)) d0
    (fun {x y z} x0 xy yz zb => add.2 hu huu.le hu' (by linarith) (by linarith) (by linarith) (by linarith))
    (fun {x y} x0 xy yb sm => by
      have := strip (v := v + x) (v' := v + y) (by linarith) (by linarith) (by linarith) (by linarith)
      refine this.trans (_root_.le_of_eq (by ring))) (sub_pos.2 hvv) le_rfl
  simp only [add_zero, add_sub_cancel] at this
  exact this.trans (_root_.le_of_eq (by ring))

theorem cell_add (W : ℝ → ℝ → ℝ) (a b c d : ℝ) : CellAdd (cell W) a b c d :=
  ⟨fun _ _ _ _ _ _ _ => by simp only [cell]; ring, fun _ _ _ _ _ _ _ => by simp only [cell]; ring⟩

/-- In the small, w adds J(u₀, v₀) du dv. -/
theorem cell_near {J W1 W : ℝ → ℝ → ℝ} {a b c d : ℝ} (h : TwoInt J W1 W a b c d)
    (hJ : ContinuousOn (fun p : ℝ × ℝ => J p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) {u₀ v₀ : ℝ} (h1 : a ≤ u₀) (h2 : u₀ ≤ b)
    (h3 : c ≤ v₀) (h4 : v₀ ≤ d) {ε : ℝ} (hε : 0 < ε) :
    NearCells a b c d u₀ v₀ fun u u' v v' => |cell W u u' v v' - J u₀ v₀ * ((u' - u) * (v' - v))| ≤ ε * ((u' - u) * (v' - v)) := by
  obtain ⟨δ, d0, hδ⟩ := Metric.continuousOn_iff.1 hJ (u₀, v₀) ⟨⟨h1, h2⟩, h3, h4⟩ ε hε
  refine ⟨δ, d0, fun u u' v v' a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 => ?_⟩
  obtain ⟨x, y, x1, x2, y1, y2, e⟩ := cell_mean h a1 a2.le a3 a4 a5.le a6
  have := hδ (x, y) ⟨⟨a1.trans x1, x2.trans a3⟩, a4.trans y1, y2.trans a6⟩ (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    rw [abs_lt] at b1 b2 b3 b4 ⊢
    rw [abs_lt]
    exact ⟨⟨by linarith [b1.1], by linarith [b2.2]⟩, by linarith [b3.1], by linarith [b4.2]⟩)
  rw [Real.dist_eq] at this
  have p := mul_pos (sub_pos.2 a2) (sub_pos.2 a5)
  rw [e, ← sub_mul, abs_mul, abs_of_pos p]
  exact mul_le_mul_of_nonneg_right this.le p.le

end TwoInt

/-! ### A small cell -/

section SmallCell

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar)
include ax hup hn hi T3

omit hi in
/-- cosh c = cosh a · cosh b in space. -/
theorem pyth3 {W H Y : P} (p : G.Per W H Y) :
    Real.cosh (F.len ax W Y / i) = Real.cosh (F.len ax H Y / i) * Real.cosh (F.len ax W H / i) := by
  by_cases h1 : W = H
  · rw [h1, F.len_self ax, zero_div, Real.cosh_zero, mul_one]
  by_cases h2 : H = Y
  · rw [← h2, F.len_self ax, zero_div, Real.cosh_zero, one_mul]
  have n : ¬ G.Col W H Y := fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p k with e | e
    · exact h1 e
    · exact h2 e.symm
  obtain ⟨R, S, hRS, r1, r2, r3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn W H Y
  have nT : ¬ (G.planeG R S).Col ⟨W, r1⟩ ⟨H, r2⟩ ⟨Y, r3⟩ := n
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hRS nT
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨t, -⟩ := T3 hRS axT h9 Φ
  have q := per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨W, r1⟩) (b := ⟨H, r2⟩) (c := ⟨Y, r3⟩) p
  have k := t.pyth (A := ⟨W, r1⟩) (B := ⟨Y, r3⟩) (C := ⟨H, r2⟩) nT q
  beta_reduce at k
  rw [F.len_comm ax H Y]
  exact k

omit ax hup hn hi T3 in
theorem sinh_mul_bounds {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) :
    b * h ≤ Real.sinh b * Real.sinh h ∧ Real.sinh b * Real.sinh h ≤ b * h * (Real.cosh b * Real.cosh h) := by
  have a1 := self_le_sinh hb
  have a2 := self_le_sinh hh
  have b1 := sinh_le_mul_cosh hb
  have b2 := sinh_le_mul_cosh hh
  refine ⟨mul_le_mul a1 a2 hh (sinh_nn hb), ?_⟩
  have := mul_le_mul b1 b2 (sinh_nn hh) (mul_nonneg hb (Real.cosh_pos b).le)
  linarith

/-- **Base times height**, by the three distances: with A = cosh xx′, B = cosh xy, C = cosh x′y, the square root of
(A² − 1)(B² − 1) − (AB − C)² is nearly the area of the parallelogram. -/
theorem parallelogram {X X' Y H : P} (f : IsFoot G X X' H Y) {A B C D : ℝ} (hA : A = Real.cosh (F.len ax X X' / i))
    (hB : B = Real.cosh (F.len ax X Y / i)) (hC : C = Real.cosh (F.len ax X' Y / i))
    (hD : D = (A ^ 2 - 1) * (B ^ 2 - 1) - (A * B - C) ^ 2) :
    √D / (A * B) ≤ F.len ax X X' / i * (F.len ax H Y / i) ∧ F.len ax X X' / i * (F.len ax H Y / i) ≤ √D := by
  obtain ⟨cH, p⟩ := f
  have k1 := pyth3 ax hup hn F T3 (p X (cll ax _ _))
  have k2 := pyth3 ax hup hn F T3 (p X' (crr ax _ _))
  have b0 : 0 ≤ F.len ax X X' / i := div_nonneg (F.len_nonneg ax _ _) hi.le
  have h0 : 0 ≤ F.len ax H Y / i := div_nonneg (F.len_nonneg ax _ _) hi.le
  -- the foot at the abscissa p
  obtain ⟨p, e1, e2⟩ : ∃ p, Real.cosh (F.len ax X H / i) = Real.cosh p ∧
      Real.cosh (F.len ax X' H / i) = Real.cosh (p - F.len ax X X' / i) := by
    have cm := F.len_comm ax
    rcases cH with k | k | k
    · have := F.len_add ax k
      exact ⟨F.len ax X H / i, rfl, by rw [this]; congr 1; ring⟩
    · have := F.len_add ax k
      refine ⟨F.len ax X H / i, rfl, ?_⟩
      rw [← Real.cosh_neg, cm X X', this, cm H X]; congr 1; ring
    · have := F.len_add ax k
      refine ⟨-(F.len ax X H / i), (Real.cosh_neg _).symm, ?_⟩
      rw [← Real.cosh_neg, cm X' H, this, cm H X]; congr 1; ring
  have eD : D = (Real.sinh (F.len ax X X' / i) * Real.sinh (F.len ax H Y / i)) ^ 2 := by
    rw [hD, hA, hB, hC, k1, k2, e1, e2, Real.cosh_sub]
    have s1 := Real.cosh_sq (F.len ax X X' / i)
    have s2 := Real.cosh_sq (F.len ax H Y / i)
    have s3 := Real.cosh_sq p
    generalize Real.cosh (F.len ax X X' / i) = a at *
    generalize Real.sinh (F.len ax X X' / i) = a' at *
    generalize Real.cosh (F.len ax H Y / i) = h at *
    generalize Real.sinh (F.len ax H Y / i) = h' at *
    generalize Real.cosh p = q at *
    generalize Real.sinh p = q' at *
    linear_combination (h ^ 2 * q ^ 2 - 1) * s1 + a' ^ 2 * h ^ 2 * s3 + a' ^ 2 * s2
  obtain ⟨lo, up⟩ := sinh_mul_bounds b0 h0
  have s0 := mul_nonneg (sinh_nn b0) (sinh_nn h0)
  have eq : √D = Real.sinh (F.len ax X X' / i) * Real.sinh (F.len ax H Y / i) := by rw [eD, Real.sqrt_sq s0]
  have a0 : 0 < A := by rw [hA]; exact Real.cosh_pos _
  have b1 : 0 < B := by rw [hB]; exact Real.cosh_pos _
  have hh : Real.cosh (F.len ax H Y / i) ≤ B := by
    rw [hB, k1]; exact le_mul_of_one_le_right (Real.cosh_pos _).le (cosh_ge _)
  refine ⟨?_, by rw [eq]; exact lo⟩
  rw [eq, div_le_iff₀ (mul_pos a0 b1)]
  refine up.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg b0 h0))
  rw [← hA]
  exact mul_le_mul_of_nonneg_left hh a0.le

end SmallCell

/-! ### Quotients of small steps -/

section Steps

open Filter Topology

/-- The cells near (u₀, v₀), as a filter. -/
def cells (a b c d u₀ v₀ : ℝ) : Filter (ℝ × ℝ × ℝ × ℝ) :=
  𝓝[{z | a ≤ z.1 ∧ z.1 < z.2.1 ∧ z.2.1 ≤ b ∧ c ≤ z.2.2.1 ∧ z.2.2.1 < z.2.2.2 ∧ z.2.2.2 ≤ d}] (u₀, u₀, v₀, v₀)

theorem near_iff {a b c d u₀ v₀ : ℝ} {p : ℝ → ℝ → ℝ → ℝ → Prop} :
    NearCells a b c d u₀ v₀ p ↔ ∀ᶠ z in cells a b c d u₀ v₀, p z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  rw [cells, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  constructor
  · rintro ⟨δ, d0, h⟩
    refine ⟨δ, d0, fun z hz ⟨h1, h2, h3, h4, h5, h6⟩ => ?_⟩
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hz
    exact h _ _ _ _ h1 h2 h3 h4 h5 h6 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  · rintro ⟨δ, d0, h⟩
    refine ⟨δ, d0, fun u u' v v' h1 h2 h3 h4 h5 h6 k1 k2 k3 k4 => ?_⟩
    refine h (y := (u, u', v, v')) ?_ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨k1, k2, k3, k4⟩

theorem cells_mem (a b c d u₀ v₀ : ℝ) : ∀ᶠ z in cells a b c d u₀ v₀,
    a ≤ z.1 ∧ z.1 < z.2.1 ∧ z.2.1 ≤ b ∧ c ≤ z.2.2.1 ∧ z.2.2.1 < z.2.2.2 ∧ z.2.2.2 ≤ d := self_mem_nhdsWithin

variable {a b c d u₀ v₀ : ℝ} (h1 : a ≤ u₀) (h2 : u₀ ≤ b) (h3 : c ≤ v₀) (h4 : v₀ ≤ d)
include h1 h2 h3 h4

/-- The increment of f along u, by the step, tends to the slope. -/
theorem quot_u {f f' : ℝ → ℝ → ℝ} (hf : ∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d → Slope (fun s => f s v) u (f' u v))
    (hc : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (f z.2.1 z.2.2.1 - f z.1 z.2.2.1) / (z.2.1 - z.1)) (cells a b c d u₀ v₀)
      (𝓝 (f' u₀ v₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, d0, hδ⟩ := Metric.continuousOn_iff.1 hc (u₀, v₀) ⟨⟨h1, h2⟩, h3, h4⟩ ε hε
  refine (near_iff (p := fun u u' v _ => dist ((f u' v - f u v) / (u' - u)) (f' u₀ v₀) < ε)).1 ⟨δ, d0, fun u u' v v' a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 => ?_⟩
  obtain ⟨x, x1, x2, e⟩ := mean_value a2.le (f := fun s => f s v) (fun s s1 s2 =>
    deriv_of_slope (hf s v (a1.trans s1) (s2.trans a3) a4 (a5.le.trans a6)))
  have e : f u' v - f u v = f' x v * (u' - u) := e
  rw [e, mul_div_cancel_right₀ _ (sub_pos.2 a2).ne']
  refine hδ (x, v) ⟨⟨a1.trans x1, x2.trans a3⟩, a4, a5.le.trans a6⟩ ?_
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  rw [abs_lt] at b1 b2
  exact ⟨abs_lt.2 ⟨by linarith [b1.1], by linarith [b2.2]⟩, b3⟩

/-- The increment of f along v, by the step, tends to the slope. -/
theorem quot_v {f f' : ℝ → ℝ → ℝ} (hf : ∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d → Slope (fun s => f u s) v (f' u v))
    (hc : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (f z.1 z.2.2.2 - f z.1 z.2.2.1) / (z.2.2.2 - z.2.2.1)) (cells a b c d u₀ v₀)
      (𝓝 (f' u₀ v₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, d0, hδ⟩ := Metric.continuousOn_iff.1 hc (u₀, v₀) ⟨⟨h1, h2⟩, h3, h4⟩ ε hε
  refine (near_iff (p := fun u _ v v' => dist ((f u v' - f u v) / (v' - v)) (f' u₀ v₀) < ε)).1 ⟨δ, d0, fun u u' v v' a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 => ?_⟩
  obtain ⟨x, x1, x2, e⟩ := mean_value a5.le (f := fun s => f u s) (fun s s1 s2 =>
    deriv_of_slope (hf u s a1 (a2.le.trans a3) (a4.trans s1) (s2.trans a6)))
  have e : f u v' - f u v = f' u x * (v' - v) := e
  rw [e, mul_div_cancel_right₀ _ (sub_pos.2 a5).ne']
  refine hδ (u, x) ⟨⟨a1, a2.le.trans a3⟩, a4.trans x1, x2.trans a6⟩ ?_
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  rw [abs_lt] at b3 b4
  exact ⟨b1, abs_lt.2 ⟨by linarith [b3.1], by linarith [b4.2]⟩⟩

omit h1 h2 h3 h4 in
theorem step_u : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => z.2.1 - z.1) (cells a b c d u₀ v₀) (𝓝 0) := by
  have : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => z.2.1 - z.1) := by fun_prop
  have := (this.tendsto (u₀, u₀, v₀, v₀)).mono_left (nhdsWithin_le_nhds (s := {z | a ≤ z.1 ∧ z.1 < z.2.1 ∧ z.2.1 ≤ b ∧ c ≤ z.2.2.1 ∧ z.2.2.1 < z.2.2.2 ∧ z.2.2.2 ≤ d}))
  rw [sub_self] at this
  exact this

omit h1 h2 h3 h4 in
theorem step_v : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2 - z.2.2.1) (cells a b c d u₀ v₀) (𝓝 0) := by
  have : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2 - z.2.2.1) := by fun_prop
  have := (this.tendsto (u₀, u₀, v₀, v₀)).mono_left (nhdsWithin_le_nhds (s := {z | a ≤ z.1 ∧ z.1 < z.2.1 ∧ z.2.1 ≤ b ∧ c ≤ z.2.2.1 ∧ z.2.2.1 < z.2.2.2 ∧ z.2.2.2 ≤ d}))
  rw [sub_self] at this
  exact this

end Steps

/-- **f has the slopes f₁ in u and f₂ in v**, all three continuous, for a ≤ u ≤ b, c ≤ v ≤ d. -/
structure Smooth (f f₁ f₂ : ℝ → ℝ → ℝ) (a b c d : ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)
  cont₁ : ContinuousOn (fun p : ℝ × ℝ => f₁ p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)
  cont₂ : ContinuousOn (fun p : ℝ × ℝ => f₂ p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)
  slope₁ : ∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d → Slope (fun s => f s v) u (f₁ u v)
  slope₂ : ∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d → Slope (fun s => f u s) v (f₂ u v)

section Gram

open Filter Topology

variable {a b c d : ℝ}

/-- The four coordinates of a surface in ℝ⁴ are smooth. -/
theorem smooth_map {X X₁ X₂ Y Y₁ Y₂ Z Z₁ Z₂ : ℝ → ℝ → ℝ} (hX : Smooth X X₁ X₂ a b c d) (hY : Smooth Y Y₁ Y₂ a b c d)
    (hZ : Smooth Z Z₁ Z₂ a b c d) {φ φx φy φz : ℝ → ℝ → ℝ → ℝ}
    (cφ : Continuous fun p : ℝ × ℝ × ℝ => φ p.1 p.2.1 p.2.2) (cx : Continuous fun p : ℝ × ℝ × ℝ => φx p.1 p.2.1 p.2.2)
    (cy : Continuous fun p : ℝ × ℝ × ℝ => φy p.1 p.2.1 p.2.2) (cz : Continuous fun p : ℝ × ℝ × ℝ => φz p.1 p.2.1 p.2.2)
    (dφ : ∀ {x y z : ℝ → ℝ} {x' y' z' s : ℝ}, HasDerivAt x x' s → HasDerivAt y y' s → HasDerivAt z z' s →
      HasDerivAt (fun s => φ (x s) (y s) (z s)) (φx (x s) (y s) (z s) * x' + φy (x s) (y s) (z s) * y' +
        φz (x s) (y s) (z s) * z') s) :
    Smooth (fun u v => φ (X u v) (Y u v) (Z u v))
      (fun u v => φx (X u v) (Y u v) (Z u v) * X₁ u v + φy (X u v) (Y u v) (Z u v) * Y₁ u v + φz (X u v) (Y u v) (Z u v) * Z₁ u v)
      (fun u v => φx (X u v) (Y u v) (Z u v) * X₂ u v + φy (X u v) (Y u v) (Z u v) * Y₂ u v + φz (X u v) (Y u v) (Z u v) * Z₂ u v)
      a b c d := by
  have P := hX.cont.prodMk (hY.cont.prodMk hZ.cont)
  have q0 := cφ.comp_continuousOn P
  have qx := cx.comp_continuousOn P
  have qy := cy.comp_continuousOn P
  have qz := cz.comp_continuousOn P
  exact ⟨q0, ((qx.mul hX.cont₁).add (qy.mul hY.cont₁)).add (qz.mul hZ.cont₁),
    ((qx.mul hX.cont₂).add (qy.mul hY.cont₂)).add (qz.mul hZ.cont₂),
    fun u v h1 h2 h3 h4 => slope_of_deriv (dφ (deriv_of_slope (hX.slope₁ u v h1 h2 h3 h4))
      (deriv_of_slope (hY.slope₁ u v h1 h2 h3 h4)) (deriv_of_slope (hZ.slope₁ u v h1 h2 h3 h4))),
    fun u v h1 h2 h3 h4 => slope_of_deriv (dφ (deriv_of_slope (hX.slope₂ u v h1 h2 h3 h4))
      (deriv_of_slope (hY.slope₂ u v h1 h2 h3 h4)) (deriv_of_slope (hZ.slope₂ u v h1 h2 h3 h4)))⟩

/-- The product of two points of ℝ⁴. -/
def pr4 (p q r s : ℝ → ℝ → ℝ) (u v u' v' : ℝ) : ℝ := p u v * p u' v' - q u v * q u' v' - r u v * r u' v' - s u v * s u' v'

/-- **The root of the determinant of a small cell**, by du dv, tends to √(EG − F²). -/
theorem gram_limit {p p₁ p₂ q q₁ q₂ r r₁ r₂ s s₁ s₂ : ℝ → ℝ → ℝ} (hp : Smooth p p₁ p₂ a b c d) (hq : Smooth q q₁ q₂ a b c d)
    (hr : Smooth r r₁ r₂ a b c d) (hs : Smooth s s₁ s₂ a b c d)
    (one : ∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d → pr4 p q r s u v u v = 1) {u₀ v₀ : ℝ} (h1 : a ≤ u₀) (h2 : u₀ ≤ b)
    (h3 : c ≤ v₀) (h4 : v₀ ≤ d) {A B C : ℝ × ℝ × ℝ × ℝ → ℝ} (hA : A = fun z => pr4 p q r s z.1 z.2.2.1 z.2.1 z.2.2.1)
    (hB : B = fun z => pr4 p q r s z.1 z.2.2.1 z.1 z.2.2.2) (hC : C = fun z => pr4 p q r s z.2.1 z.2.2.1 z.1 z.2.2.2) :
    Tendsto A (cells a b c d u₀ v₀) (𝓝 1) ∧ Tendsto B (cells a b c d u₀ v₀) (𝓝 1) ∧
    Tendsto (fun z => √((A z ^ 2 - 1) * (B z ^ 2 - 1) - (A z * B z - C z) ^ 2) / ((z.2.1 - z.1) * (z.2.2.2 - z.2.2.1)))
      (cells a b c d u₀ v₀) (𝓝 √((-p₁ u₀ v₀ ^ 2 + q₁ u₀ v₀ ^ 2 + r₁ u₀ v₀ ^ 2 + s₁ u₀ v₀ ^ 2) *
        (-p₂ u₀ v₀ ^ 2 + q₂ u₀ v₀ ^ 2 + r₂ u₀ v₀ ^ 2 + s₂ u₀ v₀ ^ 2) -
        (-(p₁ u₀ v₀ * p₂ u₀ v₀) + q₁ u₀ v₀ * q₂ u₀ v₀ + r₁ u₀ v₀ * r₂ u₀ v₀ + s₁ u₀ v₀ * s₂ u₀ v₀) ^ 2)) := by
  -- the quotients
  let U : (ℝ → ℝ → ℝ) → ℝ × ℝ × ℝ × ℝ → ℝ := fun f z => (f z.2.1 z.2.2.1 - f z.1 z.2.2.1) / (z.2.1 - z.1)
  let V : (ℝ → ℝ → ℝ) → ℝ × ℝ × ℝ × ℝ → ℝ := fun f z => (f z.1 z.2.2.2 - f z.1 z.2.2.1) / (z.2.2.2 - z.2.2.1)
  have lU : ∀ {f f₁ f₂}, Smooth f f₁ f₂ a b c d → Tendsto (U f) (cells a b c d u₀ v₀) (𝓝 (f₁ u₀ v₀)) := fun h =>
    quot_u h1 h2 h3 h4 h.slope₁ h.cont₁
  have lV : ∀ {f f₁ f₂}, Smooth f f₁ f₂ a b c d → Tendsto (V f) (cells a b c d u₀ v₀) (𝓝 (f₂ u₀ v₀)) := fun h =>
    quot_v h1 h2 h3 h4 h.slope₂ h.cont₂
  have du := step_u (a := a) (b := b) (c := c) (d := d) (u₀ := u₀) (v₀ := v₀)
  have dv := step_v (a := a) (b := b) (c := c) (d := d) (u₀ := u₀) (v₀ := v₀)
  obtain ⟨E, hE⟩ : ∃ E, E = fun z => -(U p z) ^ 2 + U q z ^ 2 + U r z ^ 2 + U s z ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = fun z => -(V p z) ^ 2 + V q z ^ 2 + V r z ^ 2 + V s z ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = fun z => -(U p z * V p z) + U q z * V q z + U r z * V r z + U s z * V s z := ⟨_, rfl⟩
  have lE : Tendsto E (cells a b c d u₀ v₀) (𝓝 (-p₁ u₀ v₀ ^ 2 + q₁ u₀ v₀ ^ 2 + r₁ u₀ v₀ ^ 2 + s₁ u₀ v₀ ^ 2)) := by
    rw [hE]; exact ((((lU hp).pow 2).neg.add ((lU hq).pow 2)).add ((lU hr).pow 2)).add ((lU hs).pow 2)
  have lK : Tendsto K (cells a b c d u₀ v₀) (𝓝 (-p₂ u₀ v₀ ^ 2 + q₂ u₀ v₀ ^ 2 + r₂ u₀ v₀ ^ 2 + s₂ u₀ v₀ ^ 2)) := by
    rw [hK]; exact ((((lV hp).pow 2).neg.add ((lV hq).pow 2)).add ((lV hr).pow 2)).add ((lV hs).pow 2)
  have lM : Tendsto M (cells a b c d u₀ v₀)
      (𝓝 (-(p₁ u₀ v₀ * p₂ u₀ v₀) + q₁ u₀ v₀ * q₂ u₀ v₀ + r₁ u₀ v₀ * r₂ u₀ v₀ + s₁ u₀ v₀ * s₂ u₀ v₀)) := by
    rw [hM]; exact ((((lU hp).mul (lV hp)).neg.add ((lU hq).mul (lV hq))).add ((lU hr).mul (lV hr))).add ((lU hs).mul (lV hs))
  -- A, B, C by the quotients
  have form : ∀ᶠ z in cells a b c d u₀ v₀, 0 < (z.2.1 - z.1) * (z.2.2.2 - z.2.2.1) ∧
      A z = 1 + (z.2.1 - z.1) ^ 2 * E z / 2 ∧ B z = 1 + (z.2.2.2 - z.2.2.1) ^ 2 * K z / 2 ∧
      C z = A z + B z - 1 - (z.2.1 - z.1) * (z.2.2.2 - z.2.2.1) * M z := by
    filter_upwards [cells_mem a b c d u₀ v₀] with z ⟨k1, k2, k3, k4, k5, k6⟩
    have p1 := sub_pos.2 k2
    have p2 := sub_pos.2 k5
    have eU : ∀ f : ℝ → ℝ → ℝ, f z.2.1 z.2.2.1 = f z.1 z.2.2.1 + (z.2.1 - z.1) * U f z := fun f => by
      simp only [U]; field_simp; ring
    have eV : ∀ f : ℝ → ℝ → ℝ, f z.1 z.2.2.2 = f z.1 z.2.2.1 + (z.2.2.2 - z.2.2.1) * V f z := fun f => by
      simp only [V]; field_simp; ring
    have o0 := one z.1 z.2.2.1 k1 (k2.le.trans k3) k4 (k5.le.trans k6)
    have o1 := one z.2.1 z.2.2.1 (k1.trans k2.le) k3 k4 (k5.le.trans k6)
    have o2 := one z.1 z.2.2.2 k1 (k2.le.trans k3) (k4.trans k5.le) k6
    simp only [pr4] at o0 o1 o2
    rw [eU p, eU q, eU r, eU s] at o1
    rw [eV p, eV q, eV r, eV s] at o2
    refine ⟨mul_pos p1 p2, ?_, ?_, ?_⟩
    · simp only [hA, hE, pr4]
      rw [eU p, eU q, eU r, eU s]
      linear_combination o0 / 2 + o1 / 2
    · simp only [hB, hK, pr4]
      rw [eV p, eV q, eV r, eV s]
      linear_combination o0 / 2 + o2 / 2
    · simp only [hA, hB, hC, hM, pr4]
      rw [eU p, eU q, eU r, eU s, eV p, eV q, eV r, eV s]
      linear_combination -o0
  have lA : Tendsto A (cells a b c d u₀ v₀) (𝓝 1) := by
    have k := (((du.pow 2).mul lE).div_const 2).const_add 1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, add_zero] at k
    exact k.congr' (form.mono fun z hz => hz.2.1.symm)
  have lB : Tendsto B (cells a b c d u₀ v₀) (𝓝 1) := by
    have k := (((dv.pow 2).mul lK).div_const 2).const_add 1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, add_zero] at k
    exact k.congr' (form.mono fun z hz => hz.2.2.1.symm)
  refine ⟨lA, lB, ?_⟩
  have k := (((((lA.add_const 1).mul (lB.add_const 1)).mul (lE.mul lK)).div_const 4).sub
    ((((du.mul dv).mul (lE.mul lK)).div_const 4).add lM |>.pow 2)).sqrt
  have k' := k.congr' (f₂ := fun z => √((A z ^ 2 - 1) * (B z ^ 2 - 1) - (A z * B z - C z) ^ 2) / ((z.2.1 - z.1) * (z.2.2.2 - z.2.2.1))) (by
    filter_upwards [form] with z ⟨h0, f1, f2, f3⟩
    rw [eq_div_iff h0.ne']
    nth_rewrite 2 [← Real.sqrt_sq h0.le]
    rw [← Real.sqrt_mul' _ (sq_nonneg _)]
    congr 1
    rw [f3]
    have g1 : (z.2.1 - z.1) ^ 2 * E z = 2 * (A z - 1) := by rw [f1]; ring
    have g2 : (z.2.2.2 - z.2.2.1) ^ 2 * K z = 2 * (B z - 1) := by rw [f2]; ring
    generalize A z = A' at *
    generalize B z = B' at *
    generalize E z = E' at *
    generalize K z = K' at *
    generalize M z = M' at *
    generalize z.2.1 - z.1 = m at *
    generalize z.2.2.2 - z.2.2.1 = n at *
    have g3 : m ^ 2 * E' * (n ^ 2 * K') = 4 * ((A' - 1) * (B' - 1)) := by rw [g1, g2]; ring
    linear_combination ((A' + 1) * (B' + 1) / 4 - (m ^ 2 * E' * (n ^ 2 * K') / 16 + (A' - 1) * (B' - 1) / 4) - m * n * M' / 2) * g3)
  convert k' using 3
  ring

end Gram

/-! ### The area of a surface -/

/-- **The area of a surface, by cells** ("mensura agri"): the surface is covered by two families of lines, σ(u, v) is the
point where the lines u and v meet, and S u u′ v v′ is the area of the cell between u and u′, v and v′.
* `add`: cells add up in both directions;
* `thin`: a small cell is nearly a flat parallelogram, with the area base times height: if x, x′, y are the corners at
  (u, v), (u′, v), (u, v′), and h is the foot of y on the line xx′, the error of xx′ · hy is as small as we please
  compared with du dv. -/
structure IsPatch (T : Tarski P) (l : P → P → ℝ) (σ : ℝ → ℝ → P) (a b c d : ℝ) (S : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  add : CellAdd S a b c d
  thin : ∀ u₀ v₀, a ≤ u₀ → u₀ ≤ b → c ≤ v₀ → v₀ ≤ d → ∀ ε : ℝ, 0 < ε → NearCells a b c d u₀ v₀ fun u u' v v' =>
    ∀ H, IsFoot T (σ u v) (σ u' v) H (σ u v') →
      |S u u' v v' - l (σ u v) (σ u' v) * l H (σ u v')| ≤ ε * ((u' - u) * (v' - v))

/-- The area of a surface is determined by its properties, up to the feet, which always exist. -/
theorem patch_unique (ax : G.Abs) {l : P → P → ℝ} {σ : ℝ → ℝ → P} {a b c d : ℝ} {S S' : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : IsPatch G l σ a b c d S) (h' : IsPatch G l σ a b c d S') {u u' v v' : ℝ} (hu : a ≤ u) (huu : u < u') (hu' : u' ≤ b)
    (hv : c ≤ v) (hvv : v < v') (hv' : v' ≤ d) : S u u' v v' = S' u u' v v' := by
  refine sub_eq_zero.1 (cell_zero (D := fun u u' v v' => S u u' v v' - S' u u' v v') ⟨?_, ?_⟩ ?_ hu huu hu' hv hvv hv')
  · intro u u' u'' v v' h1 h2 h3 h4 h5 h6 h7
    beta_reduce
    rw [h.add.1 h1 h2 h3 h4 h5 h6 h7, h'.add.1 h1 h2 h3 h4 h5 h6 h7]; ring
  · intro u u' v v' v'' h1 h2 h3 h4 h5 h6 h7
    beta_reduce
    rw [h.add.2 h1 h2 h3 h4 h5 h6 h7, h'.add.2 h1 h2 h3 h4 h5 h6 h7]; ring
  · intro u₀ v₀ h1 h2 h3 h4 ε hε
    refine near_iff.2 ?_
    filter_upwards [near_iff.1 (h.thin u₀ v₀ h1 h2 h3 h4 (ε / 2) (by linarith)),
      near_iff.1 (h'.thin u₀ v₀ h1 h2 h3 h4 (ε / 2) (by linarith))] with z k k'
    obtain ⟨H, f⟩ := foot_ex ax (σ z.1 z.2.2.2) (σ z.1 z.2.2.1) (σ z.2.1 z.2.2.1)
    have a1 := abs_le.1 (k H f)
    have a2 := abs_le.1 (k' H f)
    exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩

section Surface

open Filter Topology

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar)

theorem smooth_div {f f₁ f₂ : ℝ → ℝ → ℝ} {a b c d : ℝ} (h : Smooth f f₁ f₂ a b c d) (i : ℝ) :
    Smooth (fun u v => f u v / i) (fun u v => f₁ u v / i) (fun u v => f₂ u v / i) a b c d :=
  ⟨h.cont.div_const i, h.cont₁.div_const i, h.cont₂.div_const i,
    fun u v h1 h2 h3 h4 => slope_of_deriv ((deriv_of_slope (h.slope₁ u v h1 h2 h3 h4)).div_const i),
    fun u v h1 h2 h3 h4 => slope_of_deriv ((deriv_of_slope (h.slope₂ u v h1 h2 h3 h4)).div_const i)⟩

/-- √(EG − F²) for the surface with the coordinates x, y, z (functions of u and v) and their slopes. -/
noncomputable def elem (i : ℝ) (y z x₁ x₂ y₁ y₂ z₁ z₂ : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  √((z₁ u v ^ 2 + Real.cosh (z u v / i) ^ 2 * (y₁ u v ^ 2 + Real.cosh (y u v / i) ^ 2 * x₁ u v ^ 2)) *
    (z₂ u v ^ 2 + Real.cosh (z u v / i) ^ 2 * (y₂ u v ^ 2 + Real.cosh (y u v / i) ^ 2 * x₂ u v ^ 2)) -
    (z₁ u v * z₂ u v + Real.cosh (z u v / i) ^ 2 * (y₁ u v * y₂ u v + Real.cosh (y u v / i) ^ 2 * (x₁ u v * x₂ u v))) ^ 2)

theorem elem_cont {i : ℝ} {x x₁ x₂ y y₁ y₂ z z₁ z₂ : ℝ → ℝ → ℝ} {a b c d : ℝ} (hx : Smooth x x₁ x₂ a b c d)
    (hy : Smooth y y₁ y₂ a b c d) (hz : Smooth z z₁ z₂ a b c d) :
    ContinuousOn (fun p : ℝ × ℝ => elem i y z x₁ x₂ y₁ y₂ z₁ z₂ p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) := by
  have cz := (Real.continuous_cosh.comp_continuousOn (hz.cont.div_const i)).pow 2
  have cy := (Real.continuous_cosh.comp_continuousOn (hy.cont.div_const i)).pow 2
  have e := fun {f f' g g' h h' : ℝ × ℝ → ℝ} (a1 : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc c d))
    (a2 : ContinuousOn f' (Set.Icc a b ×ˢ Set.Icc c d)) (a3 : ContinuousOn g (Set.Icc a b ×ˢ Set.Icc c d))
    (a4 : ContinuousOn g' (Set.Icc a b ×ˢ Set.Icc c d)) (a5 : ContinuousOn h (Set.Icc a b ×ˢ Set.Icc c d))
    (a6 : ContinuousOn h' (Set.Icc a b ×ˢ Set.Icc c d)) => (a1.mul a2).add (cz.mul ((a3.mul a4).add (cy.mul (a5.mul a6))))
  have k := (((e hz.cont₁ hz.cont₁ hy.cont₁ hy.cont₁ hx.cont₁ hx.cont₁).mul
    (e hz.cont₂ hz.cont₂ hy.cont₂ hy.cont₂ hx.cont₂ hx.cont₂)).sub
      ((e hz.cont₁ hz.cont₂ hy.cont₁ hy.cont₂ hx.cont₁ hx.cont₂).pow 2)).sqrt
  refine k.congr fun p _ => ?_
  simp only [elem, pow_two, Function.comp, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]

theorem quad_form (X Y Z α β γ α' β' γ' : ℝ) :
    -((Real.cosh Z * (Real.cosh Y * Real.sinh X) * α + Real.cosh Z * (Real.sinh Y * Real.cosh X) * β +
        Real.sinh Z * (Real.cosh Y * Real.cosh X) * γ) *
      (Real.cosh Z * (Real.cosh Y * Real.sinh X) * α' + Real.cosh Z * (Real.sinh Y * Real.cosh X) * β' +
        Real.sinh Z * (Real.cosh Y * Real.cosh X) * γ')) +
    (Real.cosh Z * (Real.cosh Y * Real.cosh X) * α + Real.cosh Z * (Real.sinh Y * Real.sinh X) * β +
        Real.sinh Z * (Real.cosh Y * Real.sinh X) * γ) *
      (Real.cosh Z * (Real.cosh Y * Real.cosh X) * α' + Real.cosh Z * (Real.sinh Y * Real.sinh X) * β' +
        Real.sinh Z * (Real.cosh Y * Real.sinh X) * γ') +
    (0 * α + Real.cosh Z * Real.cosh Y * β + Real.sinh Z * Real.sinh Y * γ) *
      (0 * α' + Real.cosh Z * Real.cosh Y * β' + Real.sinh Z * Real.sinh Y * γ') +
    (0 * α + 0 * β + Real.cosh Z * γ) * (0 * α' + 0 * β' + Real.cosh Z * γ') =
    γ * γ' + Real.cosh Z ^ 2 * (β * β' + Real.cosh Y ^ 2 * (α * α')) := by
  have a1 := Real.cosh_sq X
  have a2 := Real.cosh_sq Y
  have a3 := Real.cosh_sq Z
  linear_combination (α * α' * Real.cosh Z ^ 2 * Real.cosh Y ^ 2 - β * β' * Real.cosh Z ^ 2 * Real.sinh Y ^ 2 -
    γ * γ' * Real.sinh Z ^ 2 * Real.cosh Y ^ 2 - (β * γ' + γ * β') * (Real.cosh Z * Real.sinh Z * Real.sinh Y * Real.cosh Y)) * a1 +
    (β * β' * Real.cosh Z ^ 2 - γ * γ' * Real.sinh Z ^ 2) * a2 + γ * γ' * a3

theorem elem_form (i X Y Z α β γ α' β' γ' : ℝ) :
    ((i * γ) ^ 2 + Real.cosh Z ^ 2 * ((i * β) ^ 2 + Real.cosh Y ^ 2 * (i * α) ^ 2)) *
      ((i * γ') ^ 2 + Real.cosh Z ^ 2 * ((i * β') ^ 2 + Real.cosh Y ^ 2 * (i * α') ^ 2)) -
      (i * γ * (i * γ') + Real.cosh Z ^ 2 * (i * β * (i * β') + Real.cosh Y ^ 2 * (i * α * (i * α')))) ^ 2 =
    (i ^ 2) ^ 2 * ((-(Real.cosh Z * (Real.cosh Y * Real.sinh X) * α + Real.cosh Z * (Real.sinh Y * Real.cosh X) * β +
        Real.sinh Z * (Real.cosh Y * Real.cosh X) * γ) ^ 2 +
      (Real.cosh Z * (Real.cosh Y * Real.cosh X) * α + Real.cosh Z * (Real.sinh Y * Real.sinh X) * β +
        Real.sinh Z * (Real.cosh Y * Real.sinh X) * γ) ^ 2 +
      (0 * α + Real.cosh Z * Real.cosh Y * β + Real.sinh Z * Real.sinh Y * γ) ^ 2 +
      (0 * α + 0 * β + Real.cosh Z * γ) ^ 2) *
      (-(Real.cosh Z * (Real.cosh Y * Real.sinh X) * α' + Real.cosh Z * (Real.sinh Y * Real.cosh X) * β' +
        Real.sinh Z * (Real.cosh Y * Real.cosh X) * γ') ^ 2 +
      (Real.cosh Z * (Real.cosh Y * Real.cosh X) * α' + Real.cosh Z * (Real.sinh Y * Real.sinh X) * β' +
        Real.sinh Z * (Real.cosh Y * Real.sinh X) * γ') ^ 2 +
      (0 * α' + Real.cosh Z * Real.cosh Y * β' + Real.sinh Z * Real.sinh Y * γ') ^ 2 +
      (0 * α' + 0 * β' + Real.cosh Z * γ') ^ 2) -
      (-((Real.cosh Z * (Real.cosh Y * Real.sinh X) * α + Real.cosh Z * (Real.sinh Y * Real.cosh X) * β +
        Real.sinh Z * (Real.cosh Y * Real.cosh X) * γ) *
      (Real.cosh Z * (Real.cosh Y * Real.sinh X) * α' + Real.cosh Z * (Real.sinh Y * Real.cosh X) * β' +
        Real.sinh Z * (Real.cosh Y * Real.cosh X) * γ')) +
    (Real.cosh Z * (Real.cosh Y * Real.cosh X) * α + Real.cosh Z * (Real.sinh Y * Real.sinh X) * β +
        Real.sinh Z * (Real.cosh Y * Real.sinh X) * γ) *
      (Real.cosh Z * (Real.cosh Y * Real.cosh X) * α' + Real.cosh Z * (Real.sinh Y * Real.sinh X) * β' +
        Real.sinh Z * (Real.cosh Y * Real.sinh X) * γ') +
    (0 * α + Real.cosh Z * Real.cosh Y * β + Real.sinh Z * Real.sinh Y * γ) *
      (0 * α' + Real.cosh Z * Real.cosh Y * β' + Real.sinh Z * Real.sinh Y * γ') +
    (0 * α + 0 * β + Real.cosh Z * γ) * (0 * α' + 0 * β' + Real.cosh Z * γ')) ^ 2) := by
  have q1 := quad_form X Y Z α β γ α β γ
  have q2 := quad_form X Y Z α' β' γ' α' β' γ'
  have q3 := quad_form X Y Z α β γ α' β' γ'
  simp only [← pow_two] at q1 q2
  rw [q1, q2, q3]
  ring

include ax hup hn hi T3

/-- If the root of the determinant by du dv tends to √Δ, then base times height by du dv tends to i²√Δ. -/
theorem cell_finish {σ : ℝ → ℝ → P} {a b c d u₀ v₀ J Δ : ℝ} {A B C : ℝ × ℝ × ℝ × ℝ → ℝ}
    (lim : Tendsto A (cells a b c d u₀ v₀) (𝓝 1) ∧ Tendsto B (cells a b c d u₀ v₀) (𝓝 1) ∧
      Tendsto (fun z => √((A z ^ 2 - 1) * (B z ^ 2 - 1) - (A z * B z - C z) ^ 2) / ((z.2.1 - z.1) * (z.2.2.2 - z.2.2.1)))
        (cells a b c d u₀ v₀) (𝓝 √Δ))
    (ev : ∀ᶠ z in cells a b c d u₀ v₀, A z = Real.cosh (F.len ax (σ z.1 z.2.2.1) (σ z.2.1 z.2.2.1) / i) ∧
      B z = Real.cosh (F.len ax (σ z.1 z.2.2.1) (σ z.1 z.2.2.2) / i) ∧
      C z = Real.cosh (F.len ax (σ z.2.1 z.2.2.1) (σ z.1 z.2.2.2) / i)) (hJ : J = i ^ 2 * √Δ) {ε : ℝ} (hε : 0 < ε) :
    NearCells a b c d u₀ v₀ fun u u' v v' => ∀ H, IsFoot G (σ u v) (σ u' v) H (σ u v') →
      |F.len ax (σ u v) (σ u' v) * F.len ax H (σ u v') - J * ((u' - u) * (v' - v))| ≤ ε * ((u' - u) * (v' - v)) := by
  obtain ⟨lA, lB, lD⟩ := lim
  have i2 : 0 < i ^ 2 := by positivity
  have lo := lD.div (lA.mul lB) (by norm_num)
  rw [mul_one, div_one] at lo
  have e0 : 0 < ε / i ^ 2 := div_pos hε i2
  refine near_iff.2 ?_
  filter_upwards [cells_mem a b c d u₀ v₀, ev, lD.eventually (gt_mem_nhds (lt_add_of_pos_right _ e0)),
    lo.eventually (lt_mem_nhds (sub_lt_self _ e0))] with z ⟨_, k2, _, _, k5, _⟩ ⟨eA, eB, eC⟩ up low H f
  obtain ⟨p1, p2⟩ := parallelogram ax hup hn F hi T3 f eA eB eC rfl
  have m0 := mul_pos (sub_pos.2 k2) (sub_pos.2 k5)
  obtain ⟨m, hm⟩ : ∃ m, m = (z.2.1 - z.1) * (z.2.2.2 - z.2.2.1) := ⟨_, rfl⟩
  rw [← hm] at m0 up ⊢
  obtain ⟨R, hR⟩ : ∃ R, R = √((A z ^ 2 - 1) * (B z ^ 2 - 1) - (A z * B z - C z) ^ 2) := ⟨_, rfl⟩
  rw [← hR] at p1 p2 up
  have low : √Δ - ε / i ^ 2 < R / m / (A z * B z) := by rw [hR, hm]; exact low
  rw [div_lt_iff₀ m0] at up
  rw [div_right_comm, lt_div_iff₀ m0] at low
  have q1 := mul_le_mul_of_nonneg_left (low.le.trans p1) i2.le
  have q2 := mul_le_mul_of_nonneg_left (p2.trans up.le) i2.le
  have e1 : i ^ 2 * (F.len ax (σ z.1 z.2.2.1) (σ z.2.1 z.2.2.1) / i * (F.len ax H (σ z.1 z.2.2.2) / i)) =
      F.len ax (σ z.1 z.2.2.1) (σ z.2.1 z.2.2.1) * F.len ax H (σ z.1 z.2.2.2) := by field_simp
  have e2 : i ^ 2 * (ε / i ^ 2) = ε := mul_div_cancel₀ _ i2.ne'
  rw [e1] at q1 q2
  have e3 : i ^ 2 * ((√Δ - ε / i ^ 2) * m) = J * m - ε * m := by rw [hJ]; linear_combination -m * e2
  have e4 : i ^ 2 * ((√Δ + ε / i ^ 2) * m) = J * m + ε * m := by rw [hJ]; linear_combination m * e2
  rw [e3] at q1
  rw [e4] at q2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A small cell is √(EG − F²) du dv.** -/
theorem cell_thin {P0 Q0 N' : P} (hPQ : P0 ≠ Q0) {A B N : {X : P // G.Cong X P0 X Q0}}
    (n : ¬ (G.planeG P0 Q0).Col A B N) (nN : ¬ G.Cong N' P0 N' Q0) {x x₁ x₂ y y₁ y₂ z z₁ z₂ : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hx : Smooth x x₁ x₂ a b c d) (hy : Smooth y y₁ y₂ a b c d) (hz : Smooth z z₁ z₂ a b c d) {σ : ℝ → ℝ → P}
    (hσ : ∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d → HasCoord3 G P0 Q0 N' (F.len ax) A B N (σ u v) (x u v) (y u v) (z u v))
    {u₀ v₀ : ℝ} (h1 : a ≤ u₀) (h2 : u₀ ≤ b) (h3 : c ≤ v₀) (h4 : v₀ ≤ d) {ε : ℝ} (hε : 0 < ε) :
    NearCells a b c d u₀ v₀ fun u u' v v' => ∀ H, IsFoot G (σ u v) (σ u' v) H (σ u v') →
      |F.len ax (σ u v) (σ u' v) * F.len ax H (σ u v') - elem i y z x₁ x₂ y₁ y₂ z₁ z₂ u₀ v₀ * ((u' - u) * (v' - v))| ≤
        ε * ((u' - u) * (v' - v)) := by
  have sX := smooth_div hx i
  have sY := smooth_div hy i
  have sZ := smooth_div hz i
  have ch := fun {f : ℝ → ℝ} {f' s : ℝ} (h : HasDerivAt f f' s) => h.cosh
  have sh := fun {f : ℝ → ℝ} {f' s : ℝ} (h : HasDerivAt f f' s) => h.sinh
  have p0 := smooth_map sX sY sZ (φ := fun x y z => Real.cosh z * (Real.cosh y * Real.cosh x))
    (φx := fun x y z => Real.cosh z * (Real.cosh y * Real.sinh x)) (φy := fun x y z => Real.cosh z * (Real.sinh y * Real.cosh x))
    (φz := fun x y z => Real.sinh z * (Real.cosh y * Real.cosh x)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun hx hy hz => by convert (ch hz).mul ((ch hy).mul (ch hx)) using 1; simp only [Pi.mul_apply]; ring)
  have p1 := smooth_map sX sY sZ (φ := fun x y z => Real.cosh z * (Real.cosh y * Real.sinh x))
    (φx := fun x y z => Real.cosh z * (Real.cosh y * Real.cosh x)) (φy := fun x y z => Real.cosh z * (Real.sinh y * Real.sinh x))
    (φz := fun x y z => Real.sinh z * (Real.cosh y * Real.sinh x)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun hx hy hz => by convert (ch hz).mul ((ch hy).mul (sh hx)) using 1; simp only [Pi.mul_apply]; ring)
  have p2 := smooth_map sX sY sZ (φ := fun _ y z => Real.cosh z * Real.sinh y)
    (φx := fun _ _ _ => 0) (φy := fun _ y z => Real.cosh z * Real.cosh y)
    (φz := fun _ y z => Real.sinh z * Real.sinh y) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ hy hz => by convert (ch hz).mul (sh hy) using 1; ring)
  have p3 := smooth_map sX sY sZ (φ := fun _ _ z => Real.sinh z)
    (φx := fun _ _ _ => 0) (φy := fun _ _ _ => 0)
    (φz := fun _ _ z => Real.cosh z) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ _ hz => by convert sh hz using 1; ring)
  have lim := gram_limit p0 p1 p2 p3 (fun u v _ _ _ _ => by
    simp only [pr4]
    have a1 := Real.cosh_sq (x u v / i)
    have a2 := Real.cosh_sq (y u v / i)
    have a3 := Real.cosh_sq (z u v / i)
    linear_combination Real.cosh (z u v / i) ^ 2 * Real.cosh (y u v / i) ^ 2 * a1 + Real.cosh (z u v / i) ^ 2 * a2 + a3)
    h1 h2 h3 h4 rfl rfl rfl
  have dist : ∀ {u v u' v'}, a ≤ u → u ≤ b → c ≤ v → v ≤ d → a ≤ u' → u' ≤ b → c ≤ v' → v' ≤ d →
      pr4 (fun u v => Real.cosh (z u v / i) * (Real.cosh (y u v / i) * Real.cosh (x u v / i)))
        (fun u v => Real.cosh (z u v / i) * (Real.cosh (y u v / i) * Real.sinh (x u v / i)))
        (fun u v => Real.cosh (z u v / i) * Real.sinh (y u v / i)) (fun u v => Real.sinh (z u v / i)) u v u' v' =
      Real.cosh (F.len ax (σ u v) (σ u' v') / i) := fun {u v u' v'} a1 a2 a3 a4 b1 b2 b3 b4 => by
    rw [coord3_dist ax hup hn F hi T3 hPQ n nN (hσ u v a1 a2 a3 a4) (hσ u' v' b1 b2 b3 b4), Real.cosh_sub]
    simp only [pr4]
    ring
  refine cell_finish ax hup hn F hi T3 lim ?_ ?_ hε
  · filter_upwards [cells_mem a b c d u₀ v₀] with w ⟨k1, k2, k3, k4, k5, k6⟩
    exact ⟨dist k1 (k2.le.trans k3) k4 (k5.le.trans k6) (k1.trans k2.le) k3 k4 (k5.le.trans k6),
      dist k1 (k2.le.trans k3) k4 (k5.le.trans k6) k1 (k2.le.trans k3) (k4.trans k5.le) k6,
      dist (k1.trans k2.le) k3 k4 (k5.le.trans k6) k1 (k2.le.trans k3) (k4.trans k5.le) k6⟩
  · rw [elem]
    nth_rewrite 1 [← Real.sqrt_sq (show 0 ≤ i ^ 2 by positivity)]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    obtain ⟨α, hα⟩ : ∃ α, x₁ u₀ v₀ = i * α := ⟨x₁ u₀ v₀ / i, by field_simp⟩
    obtain ⟨β, hβ⟩ : ∃ β, y₁ u₀ v₀ = i * β := ⟨y₁ u₀ v₀ / i, by field_simp⟩
    obtain ⟨γ, hγ⟩ : ∃ γ, z₁ u₀ v₀ = i * γ := ⟨z₁ u₀ v₀ / i, by field_simp⟩
    obtain ⟨α', hα'⟩ : ∃ α, x₂ u₀ v₀ = i * α := ⟨x₂ u₀ v₀ / i, by field_simp⟩
    obtain ⟨β', hβ'⟩ : ∃ β, y₂ u₀ v₀ = i * β := ⟨y₂ u₀ v₀ / i, by field_simp⟩
    obtain ⟨γ', hγ'⟩ : ∃ γ, z₂ u₀ v₀ = i * γ := ⟨z₂ u₀ v₀ / i, by field_simp⟩
    rw [hα, hβ, hγ, hα', hβ', hγ']
    simp only [mul_div_cancel_left₀ _ hi.ne']
    exact elem_form _ _ _ _ _ _ _ _ _ _

/-- **The area of a surface**, by two integrations. -/
theorem surface_area {P0 Q0 N' : P} (hPQ : P0 ≠ Q0) {A B N : {X : P // G.Cong X P0 X Q0}}
    (n : ¬ (G.planeG P0 Q0).Col A B N) (nN : ¬ G.Cong N' P0 N' Q0) {x x₁ x₂ y y₁ y₂ z z₁ z₂ : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hx : Smooth x x₁ x₂ a b c d) (hy : Smooth y y₁ y₂ a b c d) (hz : Smooth z z₁ z₂ a b c d) {σ : ℝ → ℝ → P}
    (hσ : ∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d → HasCoord3 G P0 Q0 N' (F.len ax) A B N (σ u v) (x u v) (y u v) (z u v))
    {J : ℝ → ℝ → ℝ} (hJ : ∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d → J u v = elem i y z x₁ x₂ y₁ y₂ z₁ z₂ u v) :
    (∃ W1 W, TwoInt J W1 W a b c d) ∧ ∀ {W1 W}, TwoInt J W1 W a b c d → IsPatch G (F.len ax) σ a b c d (cell W) ∧
      ∀ {S}, IsPatch G (F.len ax) σ a b c d S → ∀ {u u' v v'}, a ≤ u → u < u' → u' ≤ b → c ≤ v → v < v' → v' ≤ d →
        S u u' v v' = cell W u u' v v' := by
  have cJ : ContinuousOn (fun p : ℝ × ℝ => J p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (elem_cont (i := i) hx hy hz).congr fun p hp => hJ p.1 p.2 hp.1.1 hp.1.2 hp.2.1 hp.2.2
  refine ⟨two_int_exists hab hcd cJ, fun {W1 W} h => ?_⟩
  have pt : IsPatch G (F.len ax) σ a b c d (cell W) := by
    refine ⟨cell_add W a b c d, fun u₀ v₀ h1 h2 h3 h4 ε hε => near_iff.2 ?_⟩
    filter_upwards [near_iff.1 (cell_near h cJ h1 h2 h3 h4 (half_pos hε)),
      near_iff.1 (cell_thin ax hup hn F hi T3 hPQ n nN hx hy hz hσ h1 h2 h3 h4 (half_pos hε))] with w k1 k2 H f
    have a1 := abs_le.1 k1
    have a2 := abs_le.1 (k2 H f)
    rw [hJ u₀ v₀ h1 h2 h3 h4] at a1
    exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
  exact ⟨pt, fun {S} hS {u u' v v'} h1 h2 h3 h4 h5 h6 => patch_unique ax hS pt h1 h2 h3 h4 h5 h6⟩

end Surface

theorem smooth_const (k a b c d : ℝ) : Smooth (fun _ _ => k) (fun _ _ => 0) (fun _ _ => 0) a b c d :=
  ⟨continuousOn_const, continuousOn_const, continuousOn_const, fun u _ _ _ _ _ => slope_const k u, fun _ v _ _ _ _ => slope_const k v⟩

theorem smooth_u (a b c d : ℝ) : Smooth (fun u _ => u) (fun _ _ => 1) (fun _ _ => 0) a b c d :=
  ⟨continuous_fst.continuousOn, continuousOn_const, continuousOn_const, fun u _ _ _ _ _ => slope_id u, fun u v _ _ _ _ => slope_const u v⟩

theorem smooth_v (a b c d : ℝ) : Smooth (fun _ v => v) (fun _ _ => 0) (fun _ _ => 1) a b c d :=
  ⟨continuous_snd.continuousOn, continuousOn_const, continuousOn_const, fun u v _ _ _ _ => slope_const v u, fun _ v _ _ _ _ => slope_id v⟩

theorem elem_graph (i : ℝ) (f f₁ f₂ : ℝ → ℝ → ℝ) (u v : ℝ) :
    Real.cosh (f u v / i) * √(f₁ u v ^ 2 + Real.cosh (v / i) ^ 2 * (f₂ u v ^ 2 + Real.cosh (f u v / i) ^ 2)) =
      elem i (fun _ v => v) f (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) f₁ f₂ u v := by
  rw [elem]
  nth_rewrite 1 [← Real.sqrt_sq (Real.cosh_pos (f u v / i)).le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  ring

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Bolyai, Appendix §32, III: the surfaces of solids** ("Superficies quoque corporum in S determinari possunt").
Let i be the length of §30.  A plane of S with an axis ab in it, and one side of the plane, give each point of space
three coordinates x, y, z ("pro coordinatis ⊥ribus"): z is the height over the plane, x and y are the abscissa and the
ordinate of the foot.
1. Every point has coordinates; to every x, y, z belongs one point; the distance of two points is
   cosh(d/i) = cosh(z/i) cosh(z′/i) (cosh(y/i) cosh(y′/i) cosh((x − x′)/i) − sinh(y/i) sinh(y′/i)) − sinh(z/i) sinh(z′/i).
2. **Any surface.**  Let the surface be covered by two families of lines, σ(u, v), a ≤ u ≤ b, c ≤ v ≤ d, and let the
   coordinates of σ(u, v) have continuous slopes in u and v.  With C = cosh(z/i), D = cosh(y/i) and the slopes x₁, x₂, …
   put E = z₁² + C²(y₁² + D²x₁²), G = z₂² + C²(y₂² + D²x₂²), F = z₁z₂ + C²(y₁y₂ + D²x₁x₂), and J = √(EG − F²) (`elem`).
   Then the area is found by two integrations ("duas integrationes requirere"): there are w₁ with the slope J in u and w
   with the slope w₁ in v; w(u′, v′) − w(u, v′) − w(u′, v) + w(u, v) is the area of the cell between u and u′, v and v′;
   and no other number is.  The area is defined by its properties (`IsPatch`): cells add up, and a small cell is nearly
   a flat parallelogram, base times height.
3. **A surface over the plane, z = f(x, y)**: J = C √(f₁² + D²(f₂² + C²)).
4. **The surface at the distance q from the plane**: over the cell from x to x′ and from y to y′ it has the area
   (½(e^{q/i} + e^{−q/i}))² · i (sinh(y′/i) − sinh(y/i)) (x′ − x); for q = 0 this is the plane itself, so the two areas
   are in the ratio of §32, III. -/
theorem bolyai_32_surface (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 N' : P} (_ : P0 ≠ Q0) (_ : ¬ G.Cong N' P0 N' Q0) {A B N : {X : P // G.Cong X P0 X Q0}}
      (_ : ¬ (G.planeG P0 Q0).Col A B N) {l : P → P → ℝ} (_ : l = (L.amFrame ax).len ax),
      -- 1. the coordinates
      (∀ X, ∃ x y z, HasCoord3 G P0 Q0 N' l A B N X x y z) ∧
      (∀ x y z, ∃ X, HasCoord3 G P0 Q0 N' l A B N X x y z ∧ ∀ Y, HasCoord3 G P0 Q0 N' l A B N Y x y z → Y = X) ∧
      (∀ {X Y x y z x' y' z'}, HasCoord3 G P0 Q0 N' l A B N X x y z → HasCoord3 G P0 Q0 N' l A B N Y x' y' z' →
        Real.cosh (l X Y / i) = Real.cosh (z / i) * Real.cosh (z' / i) *
          (Real.cosh (y / i) * Real.cosh (y' / i) * Real.cosh (x / i - x' / i) - Real.sinh (y / i) * Real.sinh (y' / i)) -
            Real.sinh (z / i) * Real.sinh (z' / i)) ∧
      ∀ {a b c d : ℝ}, a ≤ b → c ≤ d → ∀ {σ : ℝ → ℝ → P},
        -- 2. any surface
        (∀ {x x₁ x₂ y y₁ y₂ z z₁ z₂ J : ℝ → ℝ → ℝ}, Smooth x x₁ x₂ a b c d → Smooth y y₁ y₂ a b c d →
          Smooth z z₁ z₂ a b c d → (∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d →
            HasCoord3 G P0 Q0 N' l A B N (σ u v) (x u v) (y u v) (z u v)) → J = elem i y z x₁ x₂ y₁ y₂ z₁ z₂ →
          (∃ W1 W, TwoInt J W1 W a b c d) ∧ ∀ {W1 W}, TwoInt J W1 W a b c d → IsPatch G l σ a b c d (cell W) ∧
            ∀ {S}, IsPatch G l σ a b c d S → ∀ {u u' v v'}, a ≤ u → u < u' → u' ≤ b → c ≤ v → v < v' → v' ≤ d →
              S u u' v v' = W u' v' - W u v' - W u' v + W u v) ∧
        -- 3. a surface over the plane
        (∀ {f f₁ f₂ J : ℝ → ℝ → ℝ}, Smooth f f₁ f₂ a b c d →
          (∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasCoord3 G P0 Q0 N' l A B N (σ x y) x y (f x y)) →
          J = (fun x y => Real.cosh (f x y / i) *
            √(f₁ x y ^ 2 + Real.cosh (y / i) ^ 2 * (f₂ x y ^ 2 + Real.cosh (f x y / i) ^ 2))) →
          (∃ W1 W, TwoInt J W1 W a b c d) ∧ ∀ {W1 W}, TwoInt J W1 W a b c d → IsPatch G l σ a b c d (cell W) ∧
            ∀ {S}, IsPatch G l σ a b c d S → ∀ {x x' y y'}, a ≤ x → x < x' → x' ≤ b → c ≤ y → y < y' → y' ≤ d →
              S x x' y y' = W x' y' - W x y' - W x' y + W x y) ∧
        -- 4. the surface at the distance q
        ∀ {q : ℝ}, (∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → HasCoord3 G P0 Q0 N' l A B N (σ x y) x y q) →
          (∃ S, IsPatch G l σ a b c d S) ∧ ∀ {S}, IsPatch G l σ a b c d S → ∀ {x x' y y'}, a ≤ x → x < x' → x' ≤ b →
            c ≤ y → y < y' → y' ≤ d → S x x' y y' = (1 / 2 * (Real.exp (q / i) + Real.exp (-(q / i)))) ^ 2 *
              (i * (Real.sinh (y' / i) - Real.sinh (y / i)) * (x' - x)) := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0 N'} hPQ nN {A B N} n {l} hl => ?_⟩
  subst hl
  have T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame), Trig (G.planeG P0 Q0) (ang axT Φ)
        (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar := fun h axT h9 Φ =>
    ⟨(H h axT h9 Φ).1, (H h axT h9 Φ).2.1⟩
  obtain ⟨c1, c2⟩ := coord3_all ax hup hn (L.amFrame ax) hi T3 hPQ n nN
  refine ⟨c1, c2, fun hX hY => coord3_dist ax hup hn (L.amFrame ax) hi T3 hPQ n nN hX hY,
    fun {a b c d} hab hcd {σ} => ⟨?_, ?_, ?_⟩⟩
  · intro x x₁ x₂ y y₁ y₂ z z₁ z₂ J hx hy hz hσ hJ
    exact surface_area ax hup hn (L.amFrame ax) hi T3 hPQ n nN hab hcd hx hy hz hσ (fun u v _ _ _ _ => by rw [hJ])
  · intro f f₁ f₂ J hf hσ hJ
    exact surface_area ax hup hn (L.amFrame ax) hi T3 hPQ n nN hab hcd (smooth_u a b c d) (smooth_v a b c d) hf hσ
      (fun u v _ _ _ _ => by rw [hJ]; exact elem_graph i f f₁ f₂ u v)
  · intro q hσ
    obtain ⟨-, k⟩ := surface_area ax hup hn (L.amFrame ax) hi T3 hPQ n nN hab hcd (smooth_u a b c d) (smooth_v a b c d)
      (smooth_const q a b c d) hσ (J := fun _ v => Real.cosh (q / i) ^ 2 * Real.cosh (v / i)) (fun u v _ _ _ _ => by
        rw [← elem_graph]
        have e : (0 : ℝ) ^ 2 + Real.cosh (v / i) ^ 2 * (0 ^ 2 + Real.cosh (q / i) ^ 2) = (Real.cosh (v / i) * Real.cosh (q / i)) ^ 2 := by ring
        rw [e, Real.sqrt_sq (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)).le]
        ring)
    have two : TwoInt (fun _ v => Real.cosh (q / i) ^ 2 * Real.cosh (v / i))
        (fun u v => Real.cosh (q / i) ^ 2 * Real.cosh (v / i) * u)
        (fun u v => Real.cosh (q / i) ^ 2 * u * (i * Real.sinh (v / i))) a b c d := fun u v _ _ _ _ => by
      constructor
      · refine slope_of_deriv ?_
        have := (hasDerivAt_id u).const_mul (Real.cosh (q / i) ^ 2 * Real.cosh (v / i))
        simpa using this
      · refine slope_of_deriv ?_
        have h : HasDerivAt (fun s => Real.cosh (q / i) ^ 2 * u * (i * Real.sinh (s / i)))
            (Real.cosh (q / i) ^ 2 * u * (i * (Real.cosh (v / i) * (1 / i)))) v :=
          (((hasDerivAt_id v).div_const i).sinh.const_mul i).const_mul (Real.cosh (q / i) ^ 2 * u)
        convert h using 1
        field_simp
    obtain ⟨p, uniq⟩ := k two
    refine ⟨⟨_, p⟩, fun {S} hS {x x' y y'} h1 h2 h3 h4 h5 h6 => ?_⟩
    rw [uniq hS h1 h2 h3 h4 h5 h6, show 1 / 2 * (Real.exp (q / i) + Real.exp (-(q / i))) = Real.cosh (q / i) by
      rw [Real.cosh_eq]; ring]
    simp only [cell]
    ring

end LFrame

end Tarski
end Bolyai.Absolute
