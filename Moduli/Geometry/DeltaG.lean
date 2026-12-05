module

public import Moduli.Geometry.BoundaryComplex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Quot
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.LocallyConstant.Basic
public import StacksFrontier.AlgebraicGeometry.Quot.ModuliSmoothCurvesOfGenus
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeRealization
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackProjection
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.Criterion
public import StacksFrontier.CategoryTheory.TwoFibreProductOver

/-!
# The stable-graph complex Δ_g

`DeltaG g` is the augmented symmetric Δ-complex of Chan–Galatius–Payne (CGP),
*Tropical curves, graph complexes, and top weight cohomology of* ℳ_g, §§2.1–2.2
and 3.5. We implement their colimit presentation as an explicit quotient.
A graph with exactly `n` edges gives an `(n - 1)`-simplex after numbering its
edges. A representative may also have extra, unnumbered edges. Contracting
these gives the usual fully labelled picture. Restriction along an injection
selects the indicated labels. The quotient implements the ensuing contractions.

The last section states CGP Corollary 5.7 for the actual stable-curve stack
over ℂ using an étale presentation of the pair. It proves the descent step
from a classification of the chart strata. Constructing this classification
for stable curves remains a geometric input.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped BigOperators

@[expose] public noncomputable section

namespace Moduli.CGP

/-- Finite multigraph with a genus at each vertex. An edge has two ends even
when they meet the same vertex. The order of the ends is auxiliary. -/
structure WeightedGraph where
  vertexCount : ℕ
  edgeCount : ℕ
  src : Fin edgeCount → Fin vertexCount
  dst : Fin edgeCount → Fin vertexCount
  weight : Fin vertexCount → ℕ

namespace WeightedGraph

abbrev Vertex (G : WeightedGraph) := Fin G.vertexCount
abbrev Edge (G : WeightedGraph) := Fin G.edgeCount

/-- Count incident flags. A loop contributes two. -/
def valence (G : WeightedGraph) (v : G.Vertex) : ℕ :=
  (Finset.univ.filter (fun e => G.src e = v)).card +
    (Finset.univ.filter (fun e => G.dst e = v)).card

/-- Vertices joined by a path of edges satisfying `P`, in either direction.
The reflexive case includes isolated vertices. -/
def JoinedBy (G : WeightedGraph) (P : G.Edge → Prop) : G.Vertex → G.Vertex → Prop :=
  Relation.EqvGen (fun v w => ∃ e, P e ∧ G.src e = v ∧ G.dst e = w)

/-- The genus equation for a connected graph, written without subtraction in ℕ. -/
def HasGenus (G : WeightedGraph) (g : ℕ) : Prop :=
  g + G.vertexCount = (∑ v, G.weight v) + G.edgeCount + 1

/-- Vertices over a specified vertex of the contracted graph. -/
def vertexFiber {H : WeightedGraph} (G : WeightedGraph) (p : G.Vertex → H.Vertex)
    (y : H.Vertex) : Finset G.Vertex :=
  Finset.univ.filter (fun x => p x = y)

/-- Edges collapsed onto `y`. The component condition below ensures either
end of a collapsed edge gives the same answer. -/
def collapsedEdgesAt {H : WeightedGraph} (G : WeightedGraph) (p : G.Vertex → H.Vertex)
    (keep : H.Edge ↪ G.Edge) (y : H.Vertex) : Finset G.Edge := by
  classical
  exact Finset.univ.filter (fun e => e ∉ Set.range keep ∧ p (G.src e) = y)

end WeightedGraph

/-- A finite, nonempty, connected, unmarked stable weighted graph of genus `g`. -/
structure StableGraph (g : ℕ) where
  graph : WeightedGraph
  nonempty_vertices : 0 < graph.vertexCount
  connected : ∀ v w, graph.JoinedBy (fun _ => True) v w
  genus_eq : graph.HasGenus g
  stable : ∀ v, 3 ≤ 2 * graph.weight v + graph.valence v

/-- A weighted edge contraction. The target vertices are the connected
components of the subgraph of collapsed edges, with all source vertices
included. The weight of each target vertex is the sum of the weights over it
plus the first Betti number of that connected subgraph. -/
structure GraphContraction (G H : WeightedGraph) where
  vertex : G.Vertex → H.Vertex
  onto : Function.Surjective vertex
  keep : H.Edge ↪ G.Edge
  ends : ∀ e,
    (vertex (G.src (keep e)) = H.src e ∧ vertex (G.dst (keep e)) = H.dst e) ∨
    (vertex (G.src (keep e)) = H.dst e ∧ vertex (G.dst (keep e)) = H.src e)
  components : ∀ x y, vertex x = vertex y ↔ G.JoinedBy (fun e => e ∉ Set.range keep) x y
  weights : ∀ y, H.weight y + (G.vertexFiber (H := H) vertex y).card =
    (∑ v ∈ G.vertexFiber (H := H) vertex y, G.weight v) +
      (G.collapsedEdgesAt (H := H) vertex keep y).card + 1

namespace DeltaG

/-- A stable graph and an injection from the current set of labels to its edges. -/
structure Marked (g n : ℕ) where
  graph : StableGraph g
  label : Fin n ↪ graph.graph.Edge

/-- A generating identification in the colimit. Every labelled edge survives.
Taking the quotient allows zigzags of contractions and all graph isomorphisms,
including vertex permutations and reversals of loops. -/
def Contracts {g n : ℕ} (A B : Marked g n) : Prop :=
  ∃ c : GraphContraction A.graph.graph B.graph.graph, ∀ i, c.keep (B.label i) = A.label i

/-- The level with `n` labels. Level zero is the augmentation. -/
abbrev Cell (g n : ℕ) := Quot (@Contracts g n)

def Marked.restrict {g m n : ℕ} (ι : Fin m ↪ Fin n) (A : Marked g n) : Marked g m :=
  ⟨A.graph, ι.trans A.label⟩

/-- Forget the other labels. A contraction preserving the old labels also
preserves the selected ones. -/
def restrict {g m n : ℕ} (ι : Fin m ↪ Fin n) : Cell g n → Cell g m :=
  Quot.map (Marked.restrict ι) (by
    intro A B h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, fun i => hc (ι i)⟩)

@[simp] theorem restrict_id {g n : ℕ} (x : Cell g n) :
    restrict (Function.Embedding.refl (Fin n)) x = x := by
  induction x using Quot.inductionOn with
  | _ A => rfl

theorem restrict_comp {g l m n : ℕ} (ι : Fin l ↪ Fin m) (κ : Fin m ↪ Fin n)
    (x : Cell g n) : restrict (ι.trans κ) x = restrict ι (restrict κ x) := by
  induction x using Quot.inductionOn with
  | _ A => rfl

end DeltaG

/-- The graph-theoretic symmetric Δ-complex of genus `g`, in CGP's augmented
convention. The geometric application has `2 ≤ g`. -/
def DeltaG (g : ℕ) : SymmetricDeltaComplex.{0} where
  obj I := DeltaG.Cell g I.unop.card
  map f := ↾(DeltaG.restrict f.unop)
  map_id _ := by ext x; exact DeltaG.restrict_id x
  map_comp f h := by ext x; exact DeltaG.restrict_comp h.unop f.unop x

namespace DeltaG

/-- The simplex represented by a graph with its given numbering of all edges. -/
def ofGraph {g : ℕ} (G : StableGraph g) : (DeltaG g).level G.graph.edgeCount :=
  Quot.mk _ (⟨G, Function.Embedding.refl _⟩ : Marked g G.graph.edgeCount)

/-- Restricting to the surviving edges gives the simplex of the contracted
graph. In particular, this computes the ordinary face maps and permutations. -/
theorem restrict_of_contraction {g : ℕ} (G H : StableGraph g)
    (c : GraphContraction G.graph H.graph) :
    (DeltaG g).restrict c.keep (ofGraph G) = ofGraph H := by
  apply Quot.sound
  exact ⟨c, fun _ => rfl⟩

/-- The unique labelling by the empty edge set. -/
def noEdges (n : ℕ) : Fin 0 ↪ Fin n :=
  ⟨Fin.elim0, by intro i; exact i.elim0⟩

/-- The smooth dual graph, with a single vertex of genus `g` and no nodes. -/
abbrev corollaGraph (g : ℕ) : WeightedGraph :=
  ⟨1, 0, Fin.elim0, Fin.elim0, fun _ => g⟩

/-- Stability of the smooth graph is exactly the familiar condition in the
unmarked case. -/
def corolla (g : ℕ) (hg : 2 ≤ g) : StableGraph g where
  graph := corollaGraph g
  nonempty_vertices := Nat.zero_lt_succ 0
  connected v w := by
    have he : v = w := Subsingleton.elim _ _
    subst w
    exact Relation.EqvGen.refl _
  genus_eq := by simp [WeightedGraph.HasGenus, corollaGraph]
  stable v := by
    have h : 3 ≤ 2 * g := by omega
    simpa [WeightedGraph.valence, corollaGraph] using h

/-- Collapse every edge. Connectedness gives one vertex and the genus
equation gives its weight, including the contribution from every cycle. -/
def contractAll {g : ℕ} (G : StableGraph g) : GraphContraction G.graph (corollaGraph g) where
  vertex _ := 0
  onto y := ⟨⟨0, G.nonempty_vertices⟩, Subsingleton.elim _ _⟩
  keep := noEdges _
  ends e := e.elim0
  components x y := by
    constructor
    · intro _
      refine Relation.EqvGen.mono ?_ x y (G.connected x y)
      rintro a b ⟨e, _, ha, hb⟩
      exact ⟨e, fun ⟨i, _⟩ => i.elim0, ha, hb⟩
    · intro _
      rfl
  weights y := by
    have hy : y = (0 : Fin 1) := Subsingleton.elim _ _
    subst y
    have dropped (e : G.graph.Edge) : e ∉ Set.range (noEdges G.graph.edgeCount) :=
      fun ⟨i, _⟩ => i.elim0
    simpa [corollaGraph, WeightedGraph.vertexFiber, WeightedGraph.collapsedEdgesAt,
      WeightedGraph.HasGenus, dropped] using G.genus_eq

/-- There is just one augmented simplex in genus at least two. -/
theorem augmentation_eq {g : ℕ} (hg : 2 ≤ g) (x : (DeltaG g).level 0) :
    x = ofGraph (corolla g hg) := by
  induction x using Quot.inductionOn with
  | _ A =>
    apply Quot.sound
    exact ⟨contractAll A.graph, fun i => i.elim0⟩

/-- The graph of an irreducible one-nodal curve with normalization of genus
`h + 1`. Its two flags meet the same vertex. -/
def loopGraph (h : ℕ) : StableGraph (h + 2) where
  graph := ⟨1, 1, fun _ => 0, fun _ => 0, fun _ => h + 1⟩
  nonempty_vertices := Nat.zero_lt_succ 0
  connected v w := by
    have e : v = w := Subsingleton.elim _ _
    subst w
    exact Relation.EqvGen.refl _
  genus_eq := by simp [WeightedGraph.HasGenus, Nat.add_assoc]
  stable v := by
    have e : v = (0 : Fin 1) := Subsingleton.elim _ _
    subst v
    simp [WeightedGraph.valence]
    omega

/-- Two vertices of weights `a + 1` and `b + 1` joined by a single edge. -/
abbrev bridgeShape (a b : ℕ) : WeightedGraph :=
  ⟨2, 1, fun _ => 0, fun _ => 1, fun v => if v = 0 then a + 1 else b + 1⟩

/-- The graph of two smooth components of genera `a + 1` and `b + 1`
meeting at one node. The unique edge is a bridge. -/
def bridgeGraph (a b : ℕ) : StableGraph ((a + 1) + (b + 1)) where
  graph := bridgeShape a b
  nonempty_vertices := Nat.zero_lt_succ 1
  connected v w := by
    have edge : (bridgeShape a b).JoinedBy (fun _ => True) 0 1 :=
      Relation.EqvGen.rel _ _ ⟨0, trivial, rfl, rfl⟩
    change Fin 2 at v w
    fin_cases v <;> fin_cases w <;>
      first | exact Relation.EqvGen.refl _ | exact edge | exact Relation.EqvGen.symm _ _ edge
  genus_eq := by simp [WeightedGraph.HasGenus, bridgeShape, Fin.sum_univ_two]
  stable v := by
    change Fin 2 at v
    fin_cases v <;> simp [WeightedGraph.valence, bridgeShape]

/-- The nonseparating boundary vertex in every genus at least two. -/
def nonseparatingVertex (h : ℕ) : (DeltaG (h + 2)).simplex 0 := ofGraph (loopGraph h)

/-- A separating boundary vertex, indexed by the two positive component genera. -/
def separatingVertex (a b : ℕ) : (DeltaG ((a + 1) + (b + 1))).simplex 0 :=
  ofGraph (bridgeGraph a b)

/-! ## Descent of the graph classification from an atlas -/

/-- The graph class assigned to a point of an ordered-branch space, together
with the two geometric properties needed to pass to its complex. At a curve
with extra nodes the value is the class with just the chosen nodes labelled. -/
structure ChartGraphs {B X : Scheme.{0}} (ν : B ⟶ X) (g : ℕ) where
  atPoint : ∀ I : Labelsᵒᵖ,
    LocallyConstant ((BoundaryComplex.branchSpaces ν).obj I) ((DeltaG g).obj I)
  restriction : ∀ {I J : Labelsᵒᵖ} (f : I ⟶ J) (x : (BoundaryComplex.branchSpaces ν).obj I),
    atPoint J (((BoundaryComplex.branchSpaces ν).map f) x) = (DeltaG g).map f (atPoint I x)

/-- Descend a locally constant function to the connected components of its domain. -/
def onComponents {X Y : Type*} [TopologicalSpace X] (f : LocallyConstant X Y) :
    ConnectedComponents X → Y := by
  letI : TopologicalSpace Y := ⊥
  letI : DiscreteTopology Y := ⟨rfl⟩
  exact f.continuous.connectedComponentsLift

/-- A locally constant graph assignment on points induces a morphism from the
boundary complex of the chart. -/
def ChartGraphs.chartMap {B X : Scheme.{0}} {ν : B ⟶ X} {g : ℕ} (d : ChartGraphs ν g) :
    BoundaryComplex.ofNormalization ν ⟶ DeltaG g where
  app I := ↾(onComponents (d.atPoint I))
  naturality {I J} f := by
    ext z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    exact d.restriction f x

@[simp] theorem ChartGraphs.chartMap_mk {B X : Scheme.{0}} {ν : B ⟶ X} {g : ℕ}
    (d : ChartGraphs ν g) (I : Labelsᵒᵖ) (x : (BoundaryComplex.branchSpaces ν).obj I) :
    d.chartMap.app I (ConnectedComponents.mk x) = d.atPoint I x := rfl

/-- Data to be proved about the ordered branches on an atlas. The two maps
`s` and `t` come from its overlap. The last condition says that any two
components with the same graph can be joined by a zigzag across the overlap. -/
structure StrataClassification {R U : SymmetricDeltaComplex.{0}} (s t : R ⟶ U) (g : ℕ) where
  graphOf : U ⟶ DeltaG g
  agrees : s ≫ graphOf = t ≫ graphOf
  realizes : ∀ I, Function.Surjective (graphOf.app I)
  connects : ∀ I (x y : U.obj I), graphOf.app I x = graphOf.app I y →
    Relation.EqvGen (Function.Coequalizer.Rel (s.app I) (t.app I)) x y

/-- To construct the classification it suffices to realize graphs by points
of the chart and connect points with the same graph through its overlap. -/
def ChartGraphs.classification {B X : Scheme.{0}} {ν : B ⟶ X} {g : ℕ}
    {R : SymmetricDeltaComplex.{0}} (s t : R ⟶ BoundaryComplex.ofNormalization ν)
    (d : ChartGraphs ν g) (agrees : s ≫ d.chartMap = t ≫ d.chartMap)
    (realizes : ∀ I, Function.Surjective (d.atPoint I))
    (connects : ∀ I (x y : (BoundaryComplex.branchSpaces ν).obj I),
      d.atPoint I x = d.atPoint I y →
      Relation.EqvGen (Function.Coequalizer.Rel (s.app I) (t.app I))
        (ConnectedComponents.mk x) (ConnectedComponents.mk y)) :
    StrataClassification s t g where
  graphOf := d.chartMap
  agrees := agrees
  realizes I z := by
    obtain ⟨x, hx⟩ := realizes I z
    exact ⟨ConnectedComponents.mk x, hx⟩
  connects I x y h := by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe y
    exact connects I a b h

/-- A function agreeing on each overlap is constant along every overlap zigzag. -/
theorem eq_of_overlap_zigzag {A B C : Type*} (s t : A → B) (p : B → C)
    (w : ∀ a, p (s a) = p (t a)) {x y : B}
    (h : Relation.EqvGen (Function.Coequalizer.Rel s t) x y) : p x = p y := by
  have e : Function.Coequalizer.mk s t x = Function.Coequalizer.mk s t y := Quot.eqvGen_sound h
  exact congrArg (Function.Coequalizer.desc s t p (funext w)) e

/-- A graph classification on a chart descends to a natural isomorphism on
the coequalizer. Surjectivity realizes each simplex; the overlap zigzags
prove injectivity independently at each label set. -/
def StrataClassification.iso {R U : SymmetricDeltaComplex.{0}} {s t : R ⟶ U} {g : ℕ}
    (h : StrataClassification s t g) : coequalizer s t ≅ DeltaG g := by
  let π := coequalizer.π s t
  let q : coequalizer s t ⟶ DeltaG g := coequalizer.desc h.graphOf h.agrees
  have lift_eq (I : Labelsᵒᵖ) (x : U.obj I) :
      q.app I (π.app I x) = h.graphOf.app I x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coequalizer.π_desc h.graphOf h.agrees) I) x
  have covered (I : Labelsᵒᵖ) : Function.Surjective (π.app I) := by
    let E := (evaluation Labelsᵒᵖ (Type 0)).obj I
    change Function.Surjective (E.map (coequalizer.π s t))
    exact (epi_iff_surjective _).mp (by infer_instance)
  have pointwise : ∀ I, IsIso (q.app I) := by
    intro I
    apply (isIso_iff_bijective _).2
    constructor
    · intro x y e
      obtain ⟨a, rfl⟩ := covered I x
      obtain ⟨b, rfl⟩ := covered I y
      have same := (lift_eq I a).symm.trans (e.trans (lift_eq I b))
      refine eq_of_overlap_zigzag (s.app I) (t.app I) (π.app I) ?_ (h.connects I a b same)
      exact fun r => ConcreteCategory.congr_hom (NatTrans.congr_app (coequalizer.condition s t) I) r
    · intro z
      obtain ⟨a, ha⟩ := h.realizes I z
      exact ⟨π.app I a, (lift_eq I a).trans ha⟩
  letI : IsIso q := (NatTrans.isIso_iff_isIso_app q).2 pointwise
  exact asIso q

/-! ## The stable-curve pair and CGP Corollary 5.7 -/

/-- Restrict the upstream stack of stable curves to the big site over the
chosen base `S`. The first projection remembers the test scheme over `S`. -/
abbrev stableCurvesOver (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (S : BigFppfOver B integerBase hZ) (g : ℕ) :=
  let p := (moduliStableCurvesOfGenus B hZ g).val.p
  TwoFibreProductOver.fst (Over.map S.hom) p (𝟭 (BigFppfOver B integerBase hZ))
    (Over.map S.hom) p

/-- An étale scheme presentation of the *pair* of stable and smooth curves.
The quotient represents the actual moduli stack after restriction to `S`.
The support of the divisor is characterized on every test scheme by the
smooth-family locus of the chart's classifying morphism. -/
structure StableCurveBoundaryAtlas (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (S : BigFppfOver B integerBase hZ) (g : ℕ) where
  groupoid : Stacks.Groupoids.GroupoidScheme S.left.1
  objects_in_site : B.Contains groupoid.objects.left
  arrows_in_site : B.Contains groupoid.arrows.left
  pairs_in_site : B.Contains (pullback groupoid.source groupoid.target).left
  locallyNoetherian : IsLocallyNoetherian groupoid.objects.left
  etaleSource : Etale groupoid.source.left
  etaleTarget : Etale groupoid.target.left
  divisor : groupoid.objects.left.IdealSheafData
  normalCrossings : @Stacks.Divisors.IsNormalCrossingsDivisor _ locallyNoetherian divisor
  invariant : Stacks.Groupoids.IsInvariantClosedSubscheme groupoid divisor
  presents : StacksRepresentableCFG.EquivalenceOver
    (Stack.quotientStack (groupoid.realization B S.left.2 objects_in_site arrows_in_site
      pairs_in_site)).p (stableCurvesOver B hZ S g)
  smoothComplement : ∀ (T : BigFppfOver B S.left.1 S.left.2)
      (a : T ⟶ Space.schemeSiteObject B S.left.2 (X := groupoid.objects) objects_in_site),
    (∀ x : T.left.1, ((BigFppfOver.toScheme B S.left.1 S.left.2).map a) x ∉ divisor.support) ↔
      IsSmoothH0FamilyOfFibreGenus B hZ g
        ((CatFiberedInGroupoids.homFunctor (moduliStableCurvesOfGenusInclusion B hZ g)).obj
          (presents.hom.functor.obj
            ((Stack.quotientStackProjection (groupoid.realization B S.left.2 objects_in_site
              arrows_in_site pairs_in_site)).obj ⟨T, ⟨a⟩⟩)).y)

namespace StableCurveBoundaryAtlas

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g : ℕ}

/-- The geometric side, using the original file's normalizations and
coequalizer on the chosen presentation. -/
def boundary (A : StableCurveBoundaryAtlas B hZ S g) : SymmetricDeltaComplex.{0} :=
  letI := A.locallyNoetherian
  letI := A.etaleSource
  letI := A.etaleTarget
  BoundaryComplex.ofEtaleGroupoid A.groupoid A.divisor A.normalCrossings A.invariant

/-- The geometric input to Corollary 5.7 on this atlas. A point with `n`
chosen nodes gives its dual graph with those edges labelled, with all other
nodes allowed to smooth. This must descend to connected components, be
natural under forgetting labels, realize all graph classes, and have the
overlap fibres specified in `StrataClassification`. -/
abbrev Strata (A : StableCurveBoundaryAtlas B hZ S g) : Type _ :=
  letI := A.locallyNoetherian
  letI := A.etaleSource
  letI := A.etaleTarget
  letI : IsLocallyNoetherian A.groupoid.arrows.left :=
    LocallyOfFiniteType.isLocallyNoetherian A.groupoid.source.left
  let e := congrArg (fun D : A.groupoid.arrows.left.IdealSheafData =>
    BoundaryComplex.ofNormalization (BoundaryComplex.normalizationToAmbient D)) A.invariant.symm
  StrataClassification (BoundaryComplex.etaleChartMap A.groupoid.source.left A.divisor)
    (eqToHom e ≫ BoundaryComplex.etaleChartMap A.groupoid.target.left A.divisor) g

/-- Descent gives the comparison once the geometric strata theorem is supplied. -/
def comparisonOfStrata (A : StableCurveBoundaryAtlas B hZ S g) (h : A.Strata) :
    A.boundary ≅ DeltaG g := StrataClassification.iso h

end StableCurveBoundaryAtlas

/-- The complex base as an object over `Spec ℤ` in a site containing both. -/
abbrev complexBaseObject (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) : BigFppfOver B integerBase hZ :=
  Over.mk (⟨specULiftZIsTerminal.from (Spec (CommRingCat.of ℂ))⟩ : B.obj hC ⟶ B.obj hZ)

/-- The geometric comparison of CGP Corollary 5.7, stated for any chosen
étale presentation of the actual pair over ℂ. This proposition is the target
for the geometric proof. -/
def CGP57 (g : ℕ) : Prop :=
  2 ≤ g → ∀ (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ)))
    (A : StableCurveBoundaryAtlas B hZ (complexBaseObject B hZ hC) g),
    Nonempty (A.boundary ≅ DeltaG g)

/-- Reduction of the geometric comparison to the stable-curve strata theorem. -/
theorem cgp57_of_strata {g : ℕ}
    (classify : 2 ≤ g → ∀ (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
      (hC : B.Contains (Spec (CommRingCat.of ℂ)))
      (A : StableCurveBoundaryAtlas B hZ (complexBaseObject B hZ hC) g), Nonempty A.Strata) :
    CGP57 g := by
  intro hg B hZ hC A
  obtain ⟨h⟩ := classify hg B hZ hC A
  exact ⟨A.comparisonOfStrata h⟩

end DeltaG

end Moduli.CGP

end
