"""
Bolyai János: Appendix (1832) — structural data, read from the facsimile
in the 1977 Hungarian edition (photos in E:\\Claude\\Bolyai).

Each section:  num, figure, page, printed_class, errata_class, title, refs
  printed_class: what Bolyai's text itself says. Per §15, a statement not
                 explicitly marked "in Σ" or "in S" is meant ABSOLUTELY.
                 absolute | S | branch (states separate Σ and S results)
                 | definition | meta
  errata_class:  class after applying the Errata (None = unchanged)
  refs: list of (target_section, kind, note)
        kind: explicit          — printed "§ n" citation
              errata_corrected  — citation as corrected by the Errata
              errata_added      — dependency introduced by an Errata note
              uncertain         — printed citation whose target is doubtful
"""

SECTIONS = [
 (1, "1", 3, "absolute", None, "Definition of asymptotic parallel bn|||am; existence and uniqueness from any point", []),
 (2, "2", 3, "absolute", None, "Parallelism is independent of the starting point on the line", [(1,"explicit","")]),
 (3, "2", 3, "absolute", None, "Two lines parallel to a third (from different points) do not meet", [(2,"explicit",""),(1,"explicit","")]),
 (4, "3", 3, "absolute", None, "If man > mab, for every b on ab there is c on am with bcm = nam", [(1,"explicit","Errata: §4 l.3 read '(per §. 1.)'")]),
 (5, "1", 4, "absolute", None, "If bn|||am, there is f on am with fm ≏ bn (corresponding points)", [(1,"explicit",""),(4,"explicit","")]),
 (6, None, 4, "absolute", None, "Parallelism is symmetric: gn|||em and em|||gn", [(1,"explicit",""),(2,"explicit",""),(5,"explicit","")]),
 (7, "4", 4, "absolute", None, "Parallelism is transitive (in plane and in space)", [(3,"explicit",""),(6,"explicit",""),(10,"errata_added","Errata: cases 1–2 can be done 'adinstar casus 2di §10' — forward reference")]),
 (8, "5", 5, "absolute", None, "Symmetric configuration bn|||≏cp implies bn|||am (perpendicular bisector)", []),
 (9, "6", 5, "absolute", None, "Lines with interior angle sum < 2R (and parallel configuration) intersect", []),
 (10, "7", 6, "absolute", None, "|||≏ is transitive: bn|||≏am and cp|||≏am imply bn|||≏cp", [(8,"explicit",""),(7,"explicit",""),(9,"explicit",""),(1,"explicit","")]),
 (11, None, 6, "definition", None, "DEFINES F (paraspheres / horosphere), L (paracycle / horocycle) and their axes", []),
 (12, None, 7, "absolute", None, "L (and F) is the same for every axis: any axis determines it", [(11,"explicit",""),(10,"explicit","")]),
 (13, "8", 7, "absolute", None, "If one parallel pair has angle sum 2R, every parallel pair does", [(4,"explicit",""),(6,"explicit",""),(7,"explicit",""),(1,"explicit","")]),
 (14, None, 7, "absolute", None, "If one parallel pair has angle sum < 2R, every parallel pair does", [(1,"explicit",""),(13,"explicit","")]),
 (15, None, 7, "definition", None, "DEFINES Σ (Axiom XI true) and S (Axiom XI false); unmarked statements are absolute", [(13,"explicit",""),(14,"explicit","")]),
 (16, "5", 8, "branch", None, "In Σ, L is a straight line ⊥ to its axis; in S no 3 points of L or F are collinear", [(13,"explicit",""),(11,"explicit",""),(14,"explicit","")]),
 (17, None, 8, "S", "absolute", "L is a line and F a surface, both uniform (Errata: valid absolutely, not only in S)", [(11,"explicit",""),(14,"explicit",""),(12,"explicit","")]),
 (18, "7", 8, "S", None, "Section of F by a plane oblique to the axis is a circle (in S)", [(16,"explicit",""),(10,"explicit","")]),
 (19, "5", 9, "S", None, "The perpendicular to an axis at a point of L is tangent to L (in S)", [(14,"explicit",""),(18,"explicit","")]),
 (20, None, 9, "absolute", None, "Any 2 points of F determine an L-line; angles of L-lines equal plane angles", [(11,"explicit",""),(18,"explicit",""),(16,"explicit",""),(19,"explicit","")]),
 (21, "6", 9, "absolute", None, "KEY: Axiom XI and all of Euclidean plane geometry & trigonometry hold on F, with L-lines as lines", [(9,"explicit",""),(7,"explicit",""),(11,"explicit","")]),
 (22, "9", 9, "absolute", None, "Path of a point moved along parallels is an L-line; DEFINES concentric L-lines l||L", []),
 (23, "9", 10, "absolute", None, "DEFINES X = ab:cd, the ratio of concentric L-arcs, depending only on the distance x", [(22,"explicit","")]),
 (24, None, 10, "branch", None, "Exponential law Y = X^(y/x); in Σ X = 1, in S X > 1", [(23,"explicit","")]),
 (25, "10", 11, "absolute", None, "ABSOLUTE sine law: circumferences with the sides as radii are as the sines of opposite angles", [(20,"explicit",""),(21,"explicit",""),(18,"explicit","")]),
 (26, "11", 11, "absolute", None, "Spherical trigonometry is independent of Axiom XI", [(25,"explicit","")]),
 (27, "12", 11, "absolute", None, "Equidistant path cd||ab of a perpendicular moved along ab: cd:ab = sin u : sin v", [(25,"explicit",""),(23,"explicit","'ad instar §23'"),(1,"explicit","")]),
 (28, "13", 12, "absolute", None, "X = sin u : sin v for parallel configuration at distance x", [(23,"explicit",""),(27,"explicit","'ad instar §27'"),(21,"explicit","")]),
 (29, "14", 12, "S", None, "Angle of parallelism: Y = cot(u/2) (in S)", [(19,"explicit",""),(1,"explicit",""),(7,"explicit",""),(6,"explicit",""),(22,"explicit",""),(24,"explicit",""),(28,"explicit","")]),
 (30, "15", 13, "S", None, "Rectification of L; constant i, base e appears; ○y = πi(Y − Y⁻¹)", [(25,"explicit",""),(27,"explicit",""),(21,"explicit",""),(29,"explicit",""),(24,"explicit","")]),
 (31, "16", 13, "S", None, "Trigonometry of right triangles in S (equations I–III); includes the misnumbered 'first §32' (deleted by Errata)", [(25,"explicit",""),(30,"explicit",""),(27,"explicit",""),(29,"explicit","")]),
 (32, "17", 15, "S", None, "Solving problems in S: tangents, arc length, areas, sphere surface & volume; Σ as the limit i→∞", [(31,"explicit",""),(19,"explicit",""),(28,"explicit",""),(29,"explicit",""),(30,"explicit",""),(24,"explicit",""),(25,"explicit",""),(20,"explicit",""),(21,"explicit",""),(30,"errata_corrected","Errata p.18 l.12: printed (§29), read (§30)"),(30,"errata_corrected","Errata p.19 l.16: printed §29, read §30")]),
 (33, None, 19, "meta", None, "What the theory means: Σ vs S undecided; trigonometry a priori; i a natural unit of length", [(32,"explicit",""),(26,"explicit",""),(31,"explicit","")]),
 (34, "12", 20, "absolute", None, "Construction of the parallel dm|||bn from a point", [(27,"explicit",""),(25,"errata_corrected","Errata p.20, 3rd line from bottom: printed '§.2', read §25")]),
 (35, "18", 21, "S", None, "In S: construct a line ⊥ to one side of an acute angle and parallel to the other", [(19,"explicit",""),(34,"explicit",""),(14,"explicit","")]),
 (36, "10", 21, "absolute", None, "Constructing intersections line∩plane and plane∩plane", [(34,"explicit","")]),
 (37, "7", 21, "absolute", None, "Every Σ plane construction can be carried out on F without Axiom XI", [(34,"explicit",""),(36,"explicit",""),(21,"explicit","")]),
 (38, "14", 22, "S", None, "Constructing the distance x with X = 2 (approximating i)", [(37,"explicit",""),(35,"explicit",""),(28,"explicit","")]),
 (39, "19", 22, "absolute", None, "Quadrilaterals between equidistants; equal triangles on a common base", [(27,"explicit","printed '(. 27)'"),(32,"uncertain","p.23 '(§.32.)' cited for an angle sum; not in the Errata")]),
 (40, "20", 23, "absolute", None, "Equal triangles with one equal side have equal angle sums", [(39,"explicit",""),(4,"explicit","'modo simili … ut §4'")]),
 (41, "21", 23, "branch", None, "Equal triangles have equal angle sums; in S the converse also holds", [(39,"explicit",""),(40,"explicit",""),(31,"explicit","")]),
 (42, "22", 24, "absolute", None, "Triangle areas are proportional to angle defects (on the sphere: to excesses)", [(32,"explicit","§32.VI")]),
 (43, "15", 24, "S", None, "Area of a triangle = defect × i²; squaring the circle in S; Gauss-polygon condition", [(42,"explicit",""),(32,"explicit",""),(1,"explicit",""),(30,"explicit",""),(21,"explicit",""),(34,"explicit",""),(37,"explicit",""),(31,"explicit",""),(38,"explicit",""),(29,"explicit",""),(35,"explicit","")]),
]

# Concepts: primitives from "Explicatio signorum" (section 0) and notions defined in the text.
CONCEPTS = [
 # id, symbol, latin, hu, en, defined_in (0 = Explicatio signorum)
 ("C01","ab~","recta","egyenes","straight line",0),
 ("C02","ab","dimidium rectae","félegyenes","ray / half-line",0),
 ("C03","abc~","planum","sík","plane",0),
 ("C04","abc~(half)","dimidium plani","félsík","half-plane",0),
 ("C05","abc","angulus","szög","angle",0),
 ("C06","abcd","portio plani","síktartomány","strip region between lines",0),
 ("C07","⊥","perpendiculare","merőleges","perpendicular",0),
 ("C08","R","angulus rectus","derékszög","right angle",0),
 ("C09","ab≏cd","cab = acd","megfelelő pontpár","corresponding (equal-angle) pair",0),
 ("C10","≡","congruens","egybevágó","congruent",0),
 ("C11","x→a","limes","határérték","limit",0),
 ("C12","○r","peripheria circuli","kör kerülete","circumference of radius r",0),
 ("C13","⊙r","area circuli","kör területe","area of circle of radius r",0),
 ("C14","|||","parallela (asymptotica)","(aszimptotikus) párhuzamos","asymptotic parallel",1),
 ("C15","|||≏","parallela et correspondens","párhuzamos és megfelelő","parallel and corresponding",8),
 ("C16","F","superficies F (paraspheria)","paraszféra (F-felület)","parasphere / horosphere",11),
 ("C17","L","linea L (paracyclus)","paraciklus (L-vonal)","paracycle / horocycle",11),
 ("C18","axis","axis ipsius L / F","tengely","axis of L or F",11),
 ("C19","Σ","systema Σ","Σ rendszer (euklideszi)","Euclidean system",15),
 ("C20","S","systema S","S rendszer (hiperbolikus)","hyperbolic system",15),
 ("C21","l||L","lineae L concentricae","koncentrikus L-vonalak","concentric L-lines",22),
 ("C22","X","quotus ab:cd","X arányfüggvény","ratio function X(x)",23),
 ("C23","cd||ab","via (aequidistans)","távolságvonal","equidistant curve",27),
 ("C24","i","constans i","i állandó (természetes hosszegység)","constant i (natural unit of length)",30),
 ("C25","□","limes areae triangulorum","háromszögterület határértéke","limit of triangle areas (= πi²)",43),
]

# Which concepts each section explicitly uses (beyond defining). Kept small & conservative.
USES = {
 2:["C14"],3:["C14"],5:["C14","C09"],6:["C14","C09"],7:["C14"],8:["C15","C07"],9:["C14","C08"],
 10:["C15"],12:["C17","C16","C18","C15"],13:["C14","C08"],14:["C14","C08"],16:["C17","C16","C19","C20"],
 17:["C17","C16"],18:["C16","C12","C20"],19:["C17","C20"],20:["C16","C17"],21:["C16","C17","C12","C13"],
 23:["C21"],24:["C22","C19","C20"],25:["C12","C16","C17"],26:["C12"],27:["C12"],28:["C22","C15"],
 29:["C22","C20","C14"],30:["C17","C22","C11"],31:["C24","C22"],32:["C24","C11","C13","C19"],
 34:["C14"],35:["C14","C20"],37:["C16","C17"],38:["C22","C24"],39:["C23"],40:["C23"],41:["C20"],
 42:["C13"],43:["C24","C13","C20"],
}
