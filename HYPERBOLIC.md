# Hyperbolic geometry, ready for use

Four Lean files on top of the *Appendix* files. They give one object, a hyperbolic plane, and a second one, a
hyperbolic space, and state the usual theorems about them in the usual language, so that nobody needs to know
Tarski's axioms, the frames or the sections of the *Appendix* to use them.

**The object.** `HypPlane P`: a plane geometry of the kind S with the points P, a distance `d` in the unit i
(curvature −1), and angles in radians.

"Taken over" means: proved in the *Appendix* files, only restated. "New" means: proved in the layer.

## The object and the triangle (`Hyperbolic.lean`)

| statement | name | from |
|---|---|---|
| the distance is 0 only for equal points, symmetric, adds up on a line | `d_eq_zero`, `d_comm`, `d_add` | taken over (Area, Uniform) |
| "equally far" is equal distance | `cong_iff` | taken over (Area) |
| the triangle inequality | `d_triangle` | new, from the law of cosines |
| the points are a Mathlib `MetricSpace` | `metric` | new |
| the law of cosines | `cos_law` | taken over (Tangent, `law_cos`) |
| the law of sines | `sin_law` | taken over (Sine, `sine_law`) |
| the second law of cosines (for the angles) | `cos_law_angles` | new |
| a side from the three angles | `side_of_angles` | new |
| right triangles: cosh c = cosh a cosh b; sinh a = sin α sinh c; cos α = cosh a sin β; cosh c = cot α cot β | `pyth`, `right_sin`, `right_cos`, `right_cot` | the first two taken over (Area), the others new |
| equal angles: congruent, also across two planes | `aaa` | new |
| the angle sum is less than π | `angle_sum_lt` | taken over (Area) |
| area = π − angle sum; it adds up; it is less than π | `area_eq`, `area_add`, `area_lt_pi` | taken over (Area) |
| there is no other area that is flat in the small | `area_unique` | taken over (Area, §42–§43) |
| the plane is isometric to Mathlib's upper half-plane | `upperHalfPlane` | new, over the coordinates of Uniform |
| any two hyperbolic planes are isometric | `isometric` | new |
| every plane of a space S is one, with one distance for the whole space | `planes_of_space` | taken over (Tangent, `s_plane`) |
| there is one | `exists_hypPlane` | taken over (Space, `hyper3`) |

## The test (`Tiling.lean`)

Three things that are not in the *Appendix*, proved from the layer alone, without opening the older files:

| statement | name |
|---|---|
| for α, β, γ > 0 with α + β + γ < π there is a triangle with these angles | `exists_triangle` |
| for 1/p + 1/q < 1/2 there is a regular p-gon with all angles 2π/q, the tile {p, q}; cosh R = cot (π/p) cot (π/q), cosh (s/2) = cos (π/p) / sin (π/q), area (p − 2)π − p · 2π/q | `exists_tile` |
| every triangle has an inscribed circle; tanh² r · sinh s = sinh (s − a) sinh (s − b) sinh (s − c), s half the sum of the sides | `incircle` |

If a step needed something that was not in the layer, it went into the layer (all new):

| statement | name |
|---|---|
| the triangle inequality is strict in a proper triangle; "between" by the distance | `d_triangle_lt`, `bet_iff` |
| polar coordinates around any point | `polar` |
| the converse of the law of cosines | `cos_law_conv` |
| a point on a side at a given distance | `exists_on_side` |
| Stewart's theorem | `stewart` |

## Lines and curves (`HyperbolicCurves.lean`)

The length of a curve is the supremum of its inscribed polygons (Mathlib's `eVariationOn`), so it is not a
definition of our own.

| statement | name | from |
|---|---|---|
| a parallel from every point; the angle of parallelism: tan(Π(x)/2) = e^(−x) | `exists_parallel`, `angle_of_parallelism` | taken over (§1, §29), the tangent form new |
| the circle as a curve; an arc over the angle θ is sinh r · θ; circumference 2π sinh r | `circle`, `circumference` | new |
| the area of the circle: 2π(cosh r − 1) | `disc_area` | taken over (§32) |
| coordinates over a line; the line at the distance q is cosh q times as long | `axis` | coordinates taken over (Uniform), length new |
| coordinates by a horocycle and its axes; the arcs shrink as e^(−k) | `horo` | L taken over (Uniform), the rest new |
| a curve that can slide along itself is a circle, a line at a constant distance or a horocycle | `sliding` | taken over (§32) |

## Space (`HyperbolicSpace.lean`)

`HypSpace P`: a space of the kind S with a frame for the lengths and with i; `S.d` is the distance in the unit i.

| statement | name | from |
|---|---|---|
| every space S is one, and there is one | `exists_of`, `exists_hypSpace` | taken over (Tangent, Space) |
| the points are a Mathlib `MetricSpace` | `metric` | taken over (Measure) |
| every plane is a `HypPlane` with the same distance; a triangle lies in one, with its angles | `plane`, `in_plane` | taken over (Tangent), the angles new |
| the triangle in space: both laws of cosines, the law of sines, the angle sum | `cos_law`, `sin_law`, `cos_law_angles`, `angle_sum_lt` | from the plane |
| space is the hyperboloid in ℝ⁴; any two hyperbolic spaces are isometric | `sheet`, `isometric` | the first taken over (Quodnam), the second new |
| the points of a horosphere, by two distances | `horosphere_iff` | new |
| the geometry of the horosphere is Euclid's | `horosphere_euclid` | taken over (§21) |
| coordinates by a horosphere and its axes; straight lines on it are as long as in Euclid | `horo` | new |
| the sphere: 4π sinh² r; the ball: π sinh 2r − 2πr | `sphere_area`, `ball_volume` | taken over (§32) |
| the tube: π p sinh 2q and π p sinh² q | `tube_area`, `tube_volume` | taken over (§32) |

## Not here

Groups of isometries, tilings of the whole plane, dimensions above 3, and the areas and volumes as measures of
Mathlib. They can be built on these files, but the *Appendix* files have nothing to give for them.
