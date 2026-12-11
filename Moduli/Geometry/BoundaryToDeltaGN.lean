module

import Moduli.Geometry.PointedGraphStability
import Moduli.Geometry.NodalGraphGenus
import Moduli.Geometry.PointedComponentAutomorphisms
import StacksFrontier.AlgebraicGeometry.Chow.ClopenDecomposition.Coproduct
import StacksFrontier.AlgebraicGeometry.Curves.NodalVectorFieldsVanishing
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.DegreeOneFromPoints
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveEmbedding
import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.GlobalSections
import StacksFrontier.AlgebraicGeometry.Variety.ClosedPointFinrank
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.UnionStructureSquare
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFieldPoint
import StacksFrontier.AlgebraicGeometry.Quot.StableCurveFamilyOverFieldConditions
public import Moduli.Curves.PointedPresentation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.RegularGerm


/-!
# From the boundary complex of the pointed stable-curve pair to Δ_{g,n}

On an ordered tuple of boundary branches, take the geometric fibre of the
chart family, attach its n markings to normalization components, and label
the nodes selected by the tuple. The graph quotient allows the other edges to
contract. The final construction descends through connected components and
the étale overlap. The remaining geometric inputs are named lemmas below.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open scoped BigOperators

namespace Moduli.Curves.PointedBoundary

/-- The reduced relative nonsmooth locus in the total curve. -/
def nodalIdeal {X U : Scheme.{0}} (π : X ⟶ U) [LocallyOfFinitePresentation π] :
    X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨(π.smoothLocus : Set X)ᶜ, π.smoothLocus.isOpen.isClosed_compl⟩

/-- Over a versal chart, a sheet of the normalized boundary specifies one node. -/
structure NodeNormalization {X U D : Scheme.{0}} (π : X ⟶ U) (ν : D ⟶ U) where
  [lfp : LocallyOfFinitePresentation π]
  identifies : D ≅ (nodalIdeal π).subscheme
  over_chart : identifies.hom ≫ (nodalIdeal π).subschemeι ≫ π = ν

namespace NodeNormalization

variable {X U D : Scheme.{0}} {π : X ⟶ U} {ν : D ⟶ U} (N : NodeNormalization π ν)

def node : D ⟶ X := N.identifies.hom ≫ (@nodalIdeal _ _ π N.lfp).subschemeι

@[reassoc (attr := simp)] theorem node_over : N.node ≫ π = ν :=
  (Category.assoc _ _ _).trans N.over_chart

end NodeNormalization

namespace Atlas

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g n : ℕ} {A : Atlas B hZ S g n}

abbrev Tuple (A : Atlas B hZ S g n) (I : Labelsᵒᵖ) :=
  BoundaryComplex.OrderedBranches A.branchMap I.unop.card

/-- Algebraic closure of the residue field of the tuple, including tuples over nonclosed points. -/
abbrev TupleField {I : Labelsᵒᵖ} (x : A.Tuple I) :=
  AlgebraicClosure ((BoundaryComplex.Power A.branchMap I.unop.card).residueField x.val)

def tuplePoint {I : Labelsᵒᵖ} (x : A.Tuple I) :
    Spec (.of (TupleField x)) ⟶ BoundaryComplex.Power A.branchMap I.unop.card :=
  Spec.map (CommRingCat.ofHom (algebraMap
    ((BoundaryComplex.Power A.branchMap I.unop.card).residueField x.val) (TupleField x))) ≫
    (BoundaryComplex.Power A.branchMap I.unop.card).fromSpecResidueField x.val

abbrev basePoint {I : Labelsᵒᵖ} (x : A.Tuple I) :=
  tuplePoint x ≫ BoundaryComplex.base A.branchMap I.unop.card

namespace CurveModel

variable (C : A.CurveModel)

abbrev fibre {I : Labelsᵒᵖ} (x : A.Tuple I) := pullback (basePoint x) C.π
abbrev fibreMap {I : Labelsᵒᵖ} (x : A.Tuple I) : C.fibre x ⟶ Spec (.of (TupleField x)) :=
  pullback.fst _ _

/-- The i-th section of the chart family pulled back to the very same geometric fibre. -/
def fibreMark {I : Labelsᵒᵖ} (x : A.Tuple I) (i : Fin n) :
    Spec (.of (TupleField x)) ⟶ C.fibre x :=
  pullback.lift (𝟙 _) (basePoint x ≫ C.mark i) (by
    simp only [Category.id_comp, Category.assoc, C.mark_over, Category.comp_id])

/-- Read a chosen branch from its coordinate and send it to its node in the fibre. -/
def fibreNode {I : Labelsᵒᵖ} (N : NodeNormalization C.π A.branchMap)
    (x : A.Tuple I) (i : Fin I.unop.card) : Spec (.of (TupleField x)) ⟶ C.fibre x :=
  pullback.lift (𝟙 _) ((tuplePoint x ≫ BoundaryComplex.coord A.branchMap i) ≫ N.node) (by
    simp only [Category.id_comp, Category.assoc, N.node_over, basePoint,
      BoundaryComplex.base, BoundaryComplex.coord, WidePullback.π_arrow])

@[reassoc (attr := simp)] theorem fibreMark_over {I : Labelsᵒᵖ} (x : A.Tuple I) (i : Fin n) :
    C.fibreMark x i ≫ C.fibreMap x = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem fibreNode_over {I : Labelsᵒᵖ} (N : NodeNormalization C.π A.branchMap)
    (x : A.Tuple I) (i : Fin I.unop.card) :
    C.fibreNode N x i ≫ C.fibreMap x = 𝟙 _ := pullback.lift_fst _ _ _

/-- The ordered branches give distinct node sections, even when two nodes join the same
pair of components. The residue-field extension is faithfully flat. -/
theorem fibreNode_injective {I : Labelsᵒᵖ} (N : NodeNormalization C.π A.branchMap)
    (x : A.Tuple I) : Function.Injective (C.fibreNode N x) := by
  let e := Spec.map (CommRingCat.ofHom (algebraMap
    ((BoundaryComplex.Power A.branchMap I.unop.card).residueField x.val) (TupleField x)))
  have : Flat e := Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
  have : Surjective e := ⟨fun y => ⟨default, Subsingleton.elim _ y⟩⟩
  have : Epi e := Flat.epi_of_flat_of_surjective _
  have : Mono N.node := by unfold NodeNormalization.node; infer_instance
  intro i j hij
  have he := congrArg (fun z : Spec (.of (TupleField x)) ⟶ C.fibre x =>
    z ≫ pullback.snd (basePoint x) C.π) hij
  simp only [fibreNode, pullback.lift_snd] at he
  have hcoord := (cancel_mono N.node).1 he
  apply x.property
  apply (cancel_epi e).1
  simpa only [e, tuplePoint, Category.assoc] using hcoord

end CurveModel
end Atlas

/-- Number the irreducible components of the normalization, the nodes, and the two
preimages of each node. Each marking lifts above its own smooth point. The distinguished
edges record the selected branch points of this tuple. -/
structure FibreNumbering {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K))
    {n k : ℕ} (marks : Fin n → X) (selected : Fin k → X) where
  locallyNoetherian : IsLocallyNoetherian X
  vertexCount : ℕ
  edgeCount : ℕ
  vertices : Fin vertexCount ≃ ↥(irreducibleComponents
    (X.normalizationScheme (@finite_irreducibleComponents_of_isCompact X locallyNoetherian)))
  nodes : Fin edgeCount ≃ {q : X // ¬ (f.stalkMap q).hom.FormallySmooth}
  flags : ∀ e : Fin edgeCount, Fin 2 ≃
    {z : X.normalizationScheme (@finite_irreducibleComponents_of_isCompact X locallyNoetherian)
      // X.normalization (@finite_irreducibleComponents_of_isCompact X locallyNoetherian) z =
        (nodes e).val}
  liftedMark : Fin n →
    X.normalizationScheme (@finite_irreducibleComponents_of_isCompact X locallyNoetherian)
  mark_over : ∀ i, X.normalization (@finite_irreducibleComponents_of_isCompact X locallyNoetherian)
    (liftedMark i) = marks i
  unique_mark_lift : ∀ i z, X.normalization (@finite_irreducibleComponents_of_isCompact X
    locallyNoetherian) z = marks i → z = liftedMark i
  label : Fin k ↪ Fin edgeCount
  selected_eq : ∀ i, (nodes (label i)).val = selected i

namespace FibreNumbering

variable {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ Spec (.of K)}
  {n k : ℕ} {marks : Fin n → X} {selected : Fin k → X} (F : FibreNumbering f marks selected)

/-- On the normal curve each point lies on one irreducible component. -/
def vertexOf (z : X.normalizationScheme
    (@finite_irreducibleComponents_of_isCompact X F.locallyNoetherian)) : Fin F.vertexCount :=
  F.vertices.symm ⟨_root_.irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩

/-- The genus of the component of the normalization, with its reduced scheme structure. -/
def weight (v : Fin F.vertexCount) : ℕ :=
  let Z := F.vertices v
  let D := Scheme.IdealSheafData.vanishingIdeal
    (X := X.normalizationScheme (@finite_irreducibleComponents_of_isCompact X F.locallyNoetherian))
    ⟨Z.val, isClosed_of_mem_irreducibleComponents _ Z.property⟩
  genus (D.subschemeι ≫ X.normalization (@finite_irreducibleComponents_of_isCompact X F.locallyNoetherian) ≫ f)

def graph : WeightedGraph where
  vertexCount := F.vertexCount
  edgeCount := F.edgeCount
  src e := F.vertexOf (F.flags e 0).val
  dst e := F.vertexOf (F.flags e 1).val
  weight := F.weight

def leg (i : Fin n) : F.graph.Vertex := F.vertexOf (F.liftedMark i)

/-- The numerical and connectivity consequences of pointed stability for this fibre. -/
structure StableOfGenus (g : ℕ) : Prop where
  nonempty_vertices : 0 < F.graph.vertexCount
  connected : ∀ v w, F.graph.JoinedBy (fun _ => True) v w
  genus_eq : F.graph.HasGenus g
  stable : ∀ v, 3 ≤ 2 * F.graph.weight v + F.graph.valence v + DeltaGN.legCount F.leg v

def marked {g : ℕ} (hs : F.StableOfGenus g) : DeltaGN.Marked g n k :=
  ⟨⟨F.graph, F.leg, hs.nonempty_vertices, hs.connected, hs.genus_eq, hs.stable⟩, F.label⟩

/-- On a single geometric fibre, restricting a tuple changes only the list of selected nodes. -/
def restrict {j : ℕ} (ι : Fin j ↪ Fin k) : FibreNumbering f marks (fun i => selected (ι i)) :=
  { F with label := ι.trans F.label, selected_eq := fun i => F.selected_eq (ι i) }

theorem marked_restrict {g j : ℕ} (hs : F.StableOfGenus g) (ι : Fin j ↪ Fin k) :
    DeltaGN.Marked.restrict ι (F.marked hs) = (F.restrict ι).marked
      ⟨hs.nonempty_vertices, hs.connected, hs.genus_eq, hs.stable⟩ := rfl

end FibreNumbering

namespace Atlas.CurveModel

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)


section NodeComparison

open LocalBranches PointedFamilyBoundary Stacks.Divisors

private theorem pullback_of_horizontal_isos {D : Type*} [Category* D] {T X V U : D}
(e : T ≅ X) (b : V ≅ U) (p : T ⟶ V) (q : X ⟶ U)
(w : e.hom ≫ q = p ≫ b.hom) : IsPullback e.hom p q b.hom :=
IsPullback.of_horiz_isIso ⟨w⟩

/-- Use the represented total curve as a model over the entire chart. -/
private def globalNodeModel : Model A.presentation.chartObject where
  base := A.absoluteChart
  curve := C.total
  toBase := eqToHom A.family_base.symm
  projection := C.projection
  toCurve := C.represents.hom
  square := by
    let F := schemeSpaceFunctor B integerBase hZ
    exact pullback_of_horizontal_isos C.represents
      (F.mapIso (eqToIso A.family_base.symm))
      (F.map C.projection) A.family.curve.toBase C.over_base
  etaleBase := by
    change Etale ((BigFppfOver.toScheme B integerBase hZ).map
      (eqToHom A.family_base.symm))
    infer_instance

private theorem support_eq_of_geometric_tests (B : BigFppfSite.{0}) {U : Scheme.{0}}
(hU : B.Contains U) (D E : U.IdealSheafData)
(test : ∀ {k : Type} [Field k] [IsAlgClosed k], B.Contains (Spec (.of k)) →
∀ p : Spec (.of k) ⟶ U, (∀ z, p z ∉ D.support) ↔ (∀ z, p z ∉ E.support)) :
(D.support : Set U) = (E.support : Set U) := by
  classical
  apply Set.ext
  intro u
  let K := AlgebraicClosure (U.residueField u)
  let p : Spec (.of K) ⟶ U :=
  Spec.map (CommRingCat.ofHom (algebraMap (U.residueField u) K)) ≫ U.fromSpecResidueField u
  have ht := test (chartPointField_in_site B hU (𝟙 U) u) p
  have hp (z : Spec (.of K)) : p z = u :=
  Scheme.fromSpecResidueField_apply (X := U) u _
  change u ∈ D.support ↔ u ∈ E.support
  simpa only [hp, forall_const, not_not] using (not_congr ht)

/-- Test both smooth-complement criteria on the same geometric points of the chart. -/
private theorem presentation_support_eq (h : DeltaGN.StableRange g n) :
(A.presentation.divisor.support : Set A.presentation.U.left.1) =
(A.divisor.support : Set A.groupoid.objects.left) := by
  let P := A.presentation
  apply support_eq_of_geometric_tests B (U := P.U.left.1) A.objects_in_site P.divisor A.divisor
  intro k _ _ hk p
  let T : BigFppfOver B (DeltaG.complexBaseObject B hZ hC).left.1
    (DeltaG.complexBaseObject B hZ hC).left.2 :=
    Over.mk (ObjectProperty.homMk (p ≫ P.U.hom.hom) :
    B.obj hk ⟶ (DeltaG.complexBaseObject B hZ hC).left)
  let a : T ⟶ P.U := Over.homMk (ObjectProperty.homMk p) rfl
  exact (P.smoothComplement h a).trans (A.smoothComplement T a).symm

private theorem nodeImage_eq_support (h : DeltaGN.StableRange g n) :
    Set.range (singularMap C.π) = A.divisor.support := by
  let P := A.presentation
  let Q := globalNodeModel C
  let _ : IsLocallyNoetherian P.U.left.1 := A.locallyNoetherian
  have base_id : Q.toBase.left.hom ≫
      (P.testBaseIso (Over.mk (𝟙 P.U))).hom =
      𝟙 P.U.left.1 := by
    let L := BigFppfOver.toScheme B integerBase hZ
    change L.map (eqToHom A.family_base.symm) ≫
      L.map (eqToHom A.family_base) = 𝟙 _
    rw [← L.map_comp, eqToHom_trans, eqToHom_refl, L.map_id]
  have hid := (congrArg
    (fun f : P.U.left.1 ⟶ P.U.left.1 => P.divisor.comap f)
    base_id).trans P.divisor.comap_id
  exact (P.node_image Q).symm.trans
    ((congrArg
      (fun D : P.U.left.1.IdealSheafData =>
        (D.support : Set P.U.left.1)) hid).trans
      (presentation_support_eq (A := A) h))

/-- Regularity is needed only at points on the divisor. It descends from the
strict normal-crossings neighbourhood supplied by the atlas. -/
private theorem regularAtBoundary {U : Scheme.{0}} [IsLocallyNoetherian U]
    {D : U.IdealSheafData} (hD : IsNormalCrossingsDivisor D) (u : U)
    (hu : u ∈ D.support) : IsRegularLocalRing (U.presheaf.stalk u) := by
  change u ∈ (D.support : Set U) at hu
  rw [← Scheme.IdealSheafData.range_subschemeι] at hu
  obtain ⟨y, rfl⟩ := hu
  obtain ⟨V, p, hV, he, ⟨v, hv⟩, hstrict⟩ := hD.2 y
  let _ : Etale p := he
  have hvD : v ∈ (D.comap p).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change p v ∈ (D.support : Set U)
    rw [hv, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨y, rfl⟩
  change v ∈ ((D.comap p).support : Set V) at hvD
  rw [← Scheme.IdealSheafData.range_subschemeι] at hvD
  obtain ⟨w, rfl⟩ := hvD
  rw [← hv]
  exact (isRegularLocalRing_stalk_iff_of_etale p _).mp (hstrict.2 w).1

private theorem transverseNodeCharts (h : DeltaGN.StableRange g n) :
HasTransverseNodeCharts (singularMap C.π) := by
  let P := A.presentation
  let Q := globalNodeModel C
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : IsProper C.π := Q.proper
  let _ : LocallyOfFinitePresentation C.π := Q.locallyFP
  have hn : IsAtWorstNodalOfRelativeDimensionOne C.π := Q.nodal
  intro u
  obtain ⟨V, r, W, cov, dis, closed⟩ := separate_nodes C.π hn u
  let _ : Etale V.toBase := V.etale_toBase
  let _ : IsLocallyNoetherian V.scheme := LocallyOfFiniteType.isLocallyNoetherian V.toBase
  refine ⟨V, r, W, cov, dis, closed, markedSheetTests_of_arcs _ W closed ?_ ?_ ?_⟩
  · intro z hz
    obtain ⟨⟨j, hj⟩⟩ := hz
    have him : z ∈ V.toBase ⁻¹' Set.range (singularMap C.π) := by
      rw [range_on_separated_chart _ _ W cov]
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    rw [nodeImage_eq_support C h] at him
    exact (isRegularLocalRing_stalk_iff_of_etale V.toBase z).mpr
      (regularAtBoundary A.normalCrossings (V.toBase z) him)
  · intro j z
    let _ := closed j
    exact principal_on_separated_node_sheet C.π V.toBase (W j)
      (equationChart _ (IsAtWorstNodalOfRelativeDimensionOne.of_isPullback
      (IsPullback.of_hasPullback C.π V.toBase) hn)) z
  · exact separateNodeArcs_of_curveArcs C.π (equationChart _ hn) V.toBase
      (fun z => P.chart_arcs Q (chartPointField_in_site B A.objects_in_site V.toBase z) _)
      W dis closed

/-- The Fitting incidence of a transverse family is normal, hence already
has the reduced scheme structure used in NodeNormalization. -/
private theorem nodeNormalization_of_transverse {X U : Scheme.{0}}
    [IsLocallyNoetherian U]
    (f : X ⟶ U) [IsProper f] [LocallyOfFinitePresentation f]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) (D : U.IdealSheafData)
    [IsReduced D.subscheme] (hs : Set.range (singularMap f) = D.support)
    (ht : HasTransverseNodeCharts (singularMap f)) :
    Nonempty (NodeNormalization f (BoundaryComplex.normalizationToAmbient D)) := by
  let n := singularMap f
  let _ : IsFinite n := finite_singularMap f hf
  let _ : Unramified n := hf.2
  let _ : IsLocallyNoetherian (relativeSingularIdeal f).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian n
  let _ : IsNormal (relativeSingularIdeal f).subscheme :=
    normal_of_smoothable_sheets (smoothableSheets_of_transverse n ht)
  have hgen := genericSingle_of_unique_over_generic D n hs (by
    intro x hx
    apply (mem_atMostOneNodeOpen_iff n _).mpr
    intro k _ _ a b hab ha
    exact unique_geometric_lifts_at_generic n ht x hx a b hab ha)
  obtain ⟨e, he⟩ := incidence_is_normalization D n hs
    (birational_incidenceToDivisor D n hs hgen)
  have w : e.hom ≫ BoundaryComplex.normalizationToAmbient D = n := by
    change e.hom ≫ divisorNormalization D ≫ D.subschemeι = n
    rw [← Category.assoc, he, incidenceToDivisor_comp]
  have ideals : relativeSingularIdeal f = nodalIdeal f := by
    apply Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme
    ext x
    change x ∈ ((relativeSingularIdeal f).support : Set X) ↔
      x ∉ f.smoothLocus
    rw [← Scheme.IdealSheafData.range_subschemeι]
    let _ : Flat f := flat hf.1.1
    have hd := (relativeDimension_iff_forall_topologicalKrullDimAt f 1).mpr hf.1.2
    exact (mem_fittingIdeal_relativeDifferentials_iff_not_smoothAt f 1 hd x).trans
      (not_congr ⟨fun hx => Scheme.Hom.mem_smoothLocus.mpr
        (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f x hx),
        fun hx => InfinitesimalLifting.formallySmooth_stalkMap_smoothAt f x
          (Scheme.Hom.mem_smoothLocus.mp hx)⟩)
  suffices hex : ∃ i : divisorNormalizationScheme D ≅ (nodalIdeal f).subscheme,
      i.hom ≫ (nodalIdeal f).subschemeι ≫ f =
        BoundaryComplex.normalizationToAmbient D by
    obtain ⟨i, hi⟩ := hex
    exact ⟨{ identifies := i, over_chart := hi }⟩
  rw [← ideals]
  exact ⟨e.symm, (Iso.inv_comp_eq e).mpr w.symm⟩

/-- The normalized boundary identifies over the atlas with the nodal locus of its curve. -/
theorem exists_nodeNormalization (h : DeltaGN.StableRange g n) :
Nonempty (NodeNormalization C.π A.branchMap) := by
  let Q := globalNodeModel C
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : IsReduced A.divisor.subscheme := A.reduced
  let _ : IsProper C.π := Q.proper
  let _ : LocallyOfFinitePresentation C.π := Q.locallyFP
  exact nodeNormalization_of_transverse C.π Q.nodal A.divisor
    (nodeImage_eq_support C h) (transverseNodeCharts C h)

end NodeComparison


def nodeNormalization (h : DeltaGN.StableRange g n) :=
  Classical.choice (C.exists_nodeNormalization h)

section FibreConstruction

open LocalBranches PointedFamilyBoundary DeltaG
open Moduli.Curves.StablePair

attribute [local instance] Space.pointTopology

private structure NumberingFibreFacts {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) (g : ℕ) : Prop where
  proper : IsProper f
  relNodal : IsAtWorstNodalOfRelativeDimensionOne f
  constants : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop)
  dimension : topologicalKrullDim X = 1
  nodal : letI : X.Over (Spec (.of K)) := ⟨f⟩
          Stacks.Curves.HasAtWorstNodalSingularities K X
  genus_eq : genus f = g

private theorem tupleFibreFacts {I : Labelsᵒᵖ} (x : A.Tuple I) :
    NumberingFibreFacts (C.fibreMap x) g := by
  let Q := globalNodeModel C
  let : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let : IsProper C.π := Q.proper
  let hf := Q.nodal
  let hk := tupleField_in_site B A.objects_in_site A.divisor I.unop.card x.val
  let z := Q.fieldPointAt hk (basePoint x)
  let hV := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (C.fibreMap x) hk
  let V : BigFppfOver B integerBase hZ := Over.mk (ObjectProperty.homMk
    (C.fibreMap x ≫ z.siteObject.hom.hom) : B.obj hV ⟶ B.obj hZ)
  let v : V ⟶ z.siteObject := integerOverMap (C.fibreMap x)
  let q : V ⟶ Q.curve := integerOverMap (pullback.snd (basePoint x) C.π)
  let a : z.siteObject ⟶ Q.base := integerOverMap (basePoint x)
  have ha : a ≫ Q.toBase = z.value := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    rfl
  have lifted : IsPullback q v Q.projection a := by
    apply IsPullback.of_map_of_faithful (BigFppfOver.toScheme B integerBase hZ)
    exact (IsPullback.of_hasPullback (basePoint x) C.π).flip
  have sq := (isPullback_schemeSpaceMap_iff.mpr lifted).paste_horiz Q.square
  have comp : schemeSpaceMap a ≫ schemeSpaceMap Q.toBase = schemeSpaceMap z.value :=
    ((schemeSpaceFunctor B integerBase hZ).map_comp a Q.toBase).symm.trans
      (congrArg (fun m => schemeSpaceMap m) ha)
  rw [comp] at sq
  have raw : IsPullback (schemeSpaceMap q ≫ Q.toCurve).hom (yoneda.map v)
      (PointedFamilyBoundary.family A.presentation.chartObject).curve.toBase.hom (yonedaEquiv.symm z.value) := by
    rw [show yonedaEquiv.symm z.value = yoneda.map z.value from
      yonedaEquiv.symm_apply_eq.mpr (yonedaEquiv_yoneda_map _).symm]
    exact AlgebraicSpaces.isPullback_hom B integerBase hZ sq
  have stand := CurveFamily.fibre_standing_of_isPrestableCurveFamily
    (p := z) (prestable A.presentation.chartObject) raw
  obtain ⟨W, w, m, hw, hgen⟩ := fibreGenus A.presentation.chartObject z
  exact ⟨stand.1, IsAtWorstNodalOfRelativeDimensionOne.of_isPullback
      (IsPullback.of_hasPullback (basePoint x) C.π).flip hf, stand.2.1, stand.2.2.1, stand.2.2.2,
    ((PointedFamilyBoundary.family A.presentation.chartObject).curve.genus_eq_of_isPullback_of_isPullback
      (B := B) (hZ := hZ) w m hw v _ raw).trans hgen⟩

private def numberedSplitFibre {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} {f : X ⟶ Spec (.of K)} {g : ℕ} (H : NumberingFibreFacts f g) :
    SplitFibre f := by
  letI : IsProper f := H.proper
  letI : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let ν := X.normalization (finite_irreducibleComponents_of_isCompact X)
  letI : IsFinite ν := isFinite_normalizationOverField K f
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : CompactSpace (X.normalizationScheme (finite_irreducibleComponents_of_isCompact X)) :=
    QuasiCompact.compactSpace_of_compactSpace ν
  letI : IsLocallyNoetherian (X.normalizationScheme (finite_irreducibleComponents_of_isCompact X)) :=
    LocallyOfFiniteType.isLocallyNoetherian ν
  letI : AlgebraicGeometry.IsNoetherian (X.normalizationScheme
      (finite_irreducibleComponents_of_isCompact X)) := {}
  refine SplitFibre.ofFinite (f := f) (inferInstanceAs (IsLocallyNoetherian X))
    (AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian
      (X := X.normalizationScheme (finite_irreducibleComponents_of_isCompact X))).to_subtype
    (finite_nodes f H.relNodal) ?_
  intro q
  let : X.Over (Spec (.of K)) := ⟨f⟩
  let : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType f)
  have hn := (H.nodal q.val (closed_node f H.relNodal q)).resolve_left
    (fun hs => q.property (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f q.val hs))
  exact encard_normalizationFiber_eq_two_of_isNode H.dimension
    (finite_irreducibleComponents_of_isCompact X) q.val hn

private theorem chartMark_smooth (i : Fin n) (u : A.groupoid.objects.left) :
    letI : LocallyOfFinitePresentation C.π := (globalNodeModel C).locallyFP
    C.mark i u ∈ C.π.smoothLocus := by
  let Q := globalNodeModel C
  let : LocallyOfFinitePresentation C.π := Q.locallyFP
  let : LocallyOfFinitePresentation ((BigFppfOver.toScheme B integerBase hZ).map C.projection) :=
    Q.locallyFP
  let eu := Space.schemePointsHomeomorph B integerBase hZ A.absoluteChart
  let ev := Space.schemePointsHomeomorph B integerBase hZ C.total
  let p := eu.symm u
  let y := Space.pointsMap B integerBase hZ _ (yoneda.map (C.sectionMap i)) p
  have hmark := (A.presentation.chartObject.property.1
    (Space.pointsMap B integerBase hZ _ (schemeSpaceMap Q.toBase).hom p)).2 i
  have comm := Space.pointsMap_apply_comm B integerBase hZ
    (congrArg (fun t : schemeSpace A.absoluteChart ⟶ A.family.curve.total => t.hom)
      (C.marks_agree i)) p
  have hy := (Space.isSmoothAt_iff_isSmoothAt_of_isPullback B integerBase hZ Q.square
    A.family.curve.flat A.family.curve.finitePresentation.1 y).mpr (comm ▸ hmark)
  have hs := (Space.isSmoothAt_yoneda_map_iff B integerBase hZ C.projection y).mp hy
  have how : y = ev.symm (C.mark i u) :=
    Space.schemePointsHomeomorph_symm_naturality B integerBase hZ (C.sectionMap i) u
  change ev y ∈ C.π.smoothLocus at hs
  rwa [how, Homeomorph.apply_symm_apply] at hs

private theorem tupleMark_smooth {I : Labelsᵒᵖ} (x : A.Tuple I) (i : Fin n) :
    letI : LocallyOfFinitePresentation (C.fibreMap x) :=
      locallyOfFinitePresentation (tupleFibreFacts C x).relNodal.1.1
    C.fibreMark x i default ∈ (C.fibreMap x).smoothLocus := by
  let Q := globalNodeModel C
  let : LocallyOfFinitePresentation C.π := Q.locallyFP
  let : Flat C.π := flat Q.nodal.1.1
  let : LocallyOfFinitePresentation (C.fibreMap x) :=
    locallyOfFinitePresentation (tupleFibreFacts C x).relNodal.1.1
  rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
    (IsPullback.of_hasPullback (basePoint x) C.π).flip (Or.inl ‹Flat C.π›)]
  change pullback.snd (basePoint x) C.π (C.fibreMark x i default) ∈ C.π.smoothLocus
  rw [← Scheme.Hom.comp_apply, fibreMark, pullback.lift_snd, Scheme.Hom.comp_apply]
  exact chartMark_smooth C i _

private def tupleSelectedNodes {I : Labelsᵒᵖ} (x : A.Tuple I) :
    Fin I.unop.card ↪ FibreNodes (C.fibreMap x) := by
  let N := C.nodeNormalization h
  let Q := globalNodeModel C
  letI : LocallyOfFinitePresentation C.π := Q.locallyFP
  letI : Flat C.π := flat Q.nodal.1.1
  letI : LocallyOfFinitePresentation (C.fibreMap x) :=
    locallyOfFinitePresentation (tupleFibreFacts C x).relNodal.1.1
  refine ⟨fun i => ⟨C.fibreNode N x i default, ?_⟩, ?_⟩
  · intro hs
    have hm := Scheme.Hom.mem_smoothLocus.mpr hs
    rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_hasPullback (basePoint x) C.π).flip (Or.inl ‹Flat C.π›)] at hm
    change pullback.snd (basePoint x) C.π (C.fibreNode N x i default) ∈ C.π.smoothLocus at hm
    rw [← Scheme.Hom.comp_apply, fibreNode, pullback.lift_snd, Scheme.Hom.comp_apply] at hm
    let b := (tuplePoint x ≫ BoundaryComplex.coord A.branchMap i) default
    have hn : N.node b ∈ ((@nodalIdeal _ _ C.π N.lfp).support : Set C.total.left.1) :=
      (N.identifies.hom b).property
    rw [nodalIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hn
    exact hn hm
  · intro i j hij
    exact C.fibreNode_injective N x
      (field_sections_ext (C.fibreMap x) (C.fibreNode_over N x i)
        (C.fibreNode_over N x j) (congrArg Subtype.val hij))

private def numberMarkedSplitFibre {K : Type} [Field K] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of K)} [LocallyOfFinitePresentation f] (S : SplitFibre f)
    {n k : ℕ} (m : Fin n → X) (hm : ∀ i, m i ∈ f.smoothLocus)
    (a : Fin k ↪ FibreNodes f) : FibreNumbering f m (fun i => (a i).val) := by
  classical
  letI := S.locallyNoetherian
  let ν := X.normalization (finite_irreducibleComponents_of_isCompact X)
  letI : Surjective ν := X.surjective_normalization _
  let t (i : Fin n) := (ν.surjective (m i)).choose
  have ht (i : Fin n) : ν (t i) = m i := (ν.surjective (m i)).choose_spec
  exact { locallyNoetherian := S.locallyNoetherian
          vertexCount := S.vertexCount
          edgeCount := S.edgeCount
          vertices := S.vertices
          nodes := S.nodes
          flags := S.flags
          liftedMark := t
          mark_over := ht
          unique_mark_lift := fun i z hz => normalization_injective_over_smooth f
            (hz.trans (ht i).symm) (by rw [hz]; exact hm i)
          label := a.trans S.nodes.symm.toEmbedding
          selected_eq := fun i => congrArg Subtype.val (S.nodes.apply_symm_apply (a i)) }

private def tupleNumbering {I : Labelsᵒᵖ} (x : A.Tuple I) :
    FibreNumbering (C.fibreMap x) (fun i => C.fibreMark x i default)
      (fun i => C.fibreNode (C.nodeNormalization h) x i default) := by
  let H := tupleFibreFacts C x
  letI : LocallyOfFinitePresentation (C.fibreMap x) := locallyOfFinitePresentation H.relNodal.1.1
  exact numberMarkedSplitFibre (numberedSplitFibre H) _ (tupleMark_smooth C x)
    (tupleSelectedNodes C h x)

private theorem tupleNumbering_graph {I : Labelsᵒᵖ} (x : A.Tuple I) :
    (tupleNumbering C h x).graph = (numberedSplitFibre (tupleFibreFacts C x)).graph := rfl

private theorem tupleNumbering_vertexCount_pos {I : Labelsᵒᵖ} (x : A.Tuple I) :
    0 < (tupleNumbering C h x).graph.vertexCount := by
  let H := tupleFibreFacts C x
  let f := C.fibreMap x
  let X := C.fibre x
  let : IsIso ((Scheme.ΓSpecIso (.of (TupleField x))).inv ≫ f.appTop) := H.constants
  let : ConnectedSpace X := connectedSpace_of_isIso_globalSections (TupleField x) f
  let S := numberedSplitFibre H
  let := S.locallyNoetherian
  let := X.surjective_normalization (finite_irreducibleComponents_of_isCompact X)
  obtain ⟨z, _⟩ := (X.normalization (finite_irreducibleComponents_of_isCompact X)).surjective
    (Classical.choice (ConnectedSpace.toNonempty (α := X)))
  exact (S.vertices.symm ⟨_root_.irreducibleComponent z,
    irreducibleComponent_mem_irreducibleComponents z⟩).isLt |> Nat.zero_lt_of_lt

private theorem tupleNumbering_connected {I : Labelsᵒᵖ} (x : A.Tuple I) :
    ∀ v w, (tupleNumbering C h x).graph.JoinedBy (fun _ => True) v w := by
  let H := tupleFibreFacts C x
  let f := C.fibreMap x
  let : IsProper f := H.proper
  let : IsIso ((Scheme.ΓSpecIso (.of (TupleField x))).inv ≫ f.appTop) := H.constants
  let : ConnectedSpace (C.fibre x) := connectedSpace_of_isIso_globalSections (TupleField x) f
  let : LocallyOfFinitePresentation f := locallyOfFinitePresentation H.relNodal.1.1
  rw [tupleNumbering_graph]
  exact joined_split_fibre (numberedSplitFibre H)

end FibreConstruction

section ComponentPoints

/-- The flags at a vertex and the labels on it cover all special points of that
normalization component. A loop contributes both of its flags. -/
private theorem component_specialPoints {k : Type} [Field k] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of k)} {n j : ℕ} {marks : Fin n → X} {selected : Fin j → X}
    (F : FibreNumbering f marks selected) (v : F.graph.Vertex) :
    let hX := @finite_irreducibleComponents_of_isCompact X F.locallyNoetherian
    ∃ T : Finset (X.normalizationScheme hX), T.card ≤ F.graph.valence v + DeltaGN.legCount F.leg v ∧
      ∀ z, F.vertexOf z = v →
        (¬ (f.stalkMap (X.normalization hX z)).hom.FormallySmooth) ∨
          (∃ r, F.liftedMark r = z) → z ∈ T := by
  classical
  let := F.locallyNoetherian
  let hX := finite_irreducibleComponents_of_isCompact X
  let ν := X.normalization hX
  let src := Finset.univ.filter (fun e => F.graph.src e = v)
  let dst := Finset.univ.filter (fun e => F.graph.dst e = v)
  let legs := Finset.univ.filter (fun r => F.leg r = v)
  have inSrc (e) (h : F.graph.src e = v) : e ∈ src := by simpa [src] using h
  have inDst (e) (h : F.graph.dst e = v) : e ∈ dst := by simpa [dst] using h
  have inLegs (r) (h : F.leg r = v) : r ∈ legs := by simpa [legs] using h
  let left := src.image (fun e => (F.flags e 0).val)
  let right := dst.image (fun e => (F.flags e 1).val)
  let marked := legs.image F.liftedMark
  refine ⟨(left ∪ right) ∪ marked, ?_, ?_⟩
  · have h₁ : left.card ≤ src.card := Finset.card_image_le
    have h₂ : right.card ≤ dst.card := Finset.card_image_le
    have h₃ : marked.card ≤ legs.card := Finset.card_image_le
    have h₄ := Finset.card_union_le left right
    have h₅ := Finset.card_union_le (left ∪ right) marked
    change _ ≤ (src.card + dst.card) + legs.card
    omega
  · intro z hz h
    rcases h with node | ⟨r, rfl⟩
    · let q : {q : X // ¬ (f.stalkMap q).hom.FormallySmooth} := ⟨ν z, node⟩
      let e := F.nodes.symm q
      have he : ν z = (F.nodes e).val :=
        (congrArg Subtype.val (F.nodes.apply_symm_apply q)).symm
      obtain ⟨t, ht⟩ := (F.flags e).surjective ⟨z, he⟩
      have ht' : (F.flags e t).val = z := congrArg Subtype.val ht
      apply Finset.mem_union_left
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨e, inSrc e ?_, ht'⟩
        exact (congrArg F.vertexOf ht').trans hz
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨e, inDst e ?_, ht'⟩
        exact (congrArg F.vertexOf ht').trans hz
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨r, inLegs r hz, rfl⟩

end ComponentPoints

open ComponentAutomorphisms

section FibreAutomorphisms

open LocalBranches PointedFamilyBoundary
open Moduli.Curves.StablePair

private def mapFixedAut {D E : Type*} [Category D] [Category E]
    (L : D ⥤ E) [L.Faithful] {X S : D} {ι : Type*} (p : X ⟶ S) (m : ι → (S ⟶ X)) :
    FixedAut p m ↪ FixedAut (L.map p) (fun i => L.map (m i)) where
  toFun a := ⟨L.mapIso a.val, by
    change L.map a.val.hom ≫ L.map p = L.map p
    rw [← L.map_comp, a.property.1], by
    intro i
    change L.map (m i) ≫ L.map a.val.hom = L.map (m i)
    rw [← L.map_comp, a.property.2 i]⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    apply Iso.ext
    exact L.map_injective (congrArg
      (fun d : FixedAut (L.map p) (fun i => L.map (m i)) => d.val.hom) h)

private def siteFixedAut {V U : BigFppfOver B integerBase hZ} {ι : Type*}
    (p : V ⟶ U) (m : ι → (U ⟶ V)) :
    FixedAut p.left.hom (fun i => (m i).left.hom) ↪ FixedAut p m where
  toFun a := by
    let L := BigFppfOver.toScheme B integerBase hZ
    let e : V ≅ V :=
      { hom := integerOverMap a.val.hom
        inv := integerOverMap a.val.inv
        hom_inv_id := L.map_injective a.val.hom_inv_id
        inv_hom_id := L.map_injective a.val.inv_hom_id }
    exact ⟨e, L.map_injective a.property.1, fun i => L.map_injective (a.property.2 i)⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    apply Iso.ext
    exact congrArg (fun d : FixedAut p m => d.val.hom.left.hom) h

private def fixedAutToVertical (Y : Pointed.Family B hZ n)
    (a : FixedAut Y.curve.toBase Y.mark) : Y.VerticalAut := by
  let L := schemeSpaceFunctor B integerBase hZ
  have hid : schemeSpaceMap (𝟙 Y.curve.base) = 𝟙 _ := L.map_id _
  let lift (e : Y.curve.total ≅ Y.curve.total)
      (hp : e.hom ≫ Y.curve.toBase = Y.curve.toBase)
      (hm : ∀ i, Y.mark i ≫ e.hom = Y.mark i) : Y ⟶ Y :=
    ⟨{ baseMap := 𝟙 _
       totalMap := e.hom
       cartesian := by
         rw [hid]
         exact IsPullback.of_horiz_isIso ⟨by simpa using hp⟩ }, by
      intro i
      change Y.mark i ≫ e.hom = schemeSpaceMap (𝟙 Y.curve.base) ≫ Y.mark i
      rw [hid, Category.id_comp, hm i]⟩
  have hp : a.val.inv ≫ Y.curve.toBase = Y.curve.toBase := by
    simpa using (congrArg (fun q => a.val.inv ≫ q) a.property.1).symm
  have hm (i) : Y.mark i ≫ a.val.inv = Y.mark i := by
    simpa [Category.assoc] using (congrArg (fun q => q ≫ a.val.inv) (a.property.2 i)).symm
  let e : Y ≅ Y :=
    { hom := lift a.val a.property.1 a.property.2
      inv := lift a.val.symm hp hm
      hom_inv_id := by
        apply Subtype.ext
        apply CurveFamily.Hom.ext
        · exact Category.id_comp _
        · exact a.val.hom_inv_id
      inv_hom_id := by
        apply Subtype.ext
        apply CurveFamily.Hom.ext
        · exact Category.id_comp _
        · exact a.val.inv_hom_id }
  exact ⟨e, rfl⟩

private theorem finite_fixedAut_of_vertical (Y : Pointed.Family B hZ n)
    (hf : Finite Y.VerticalAut) : Finite (FixedAut Y.curve.toBase Y.mark) := by
  let := hf
  apply Finite.of_injective (fixedAutToVertical Y)
  intro a b h
  apply Subtype.ext
  apply Iso.ext
  exact congrArg (fun e : Y.VerticalAut => e.val.hom.val.totalMap) h

private theorem stableGeom_of_pos {m : ℕ} {Y : Pointed.Family B hZ m}
    (hs : Pointed.IsStable g Y) (hm : 0 < m) : Y.StableGeometricFibres g := by
  cases m with
  | zero => omega
  | succ m => exact hs.2.2.2

private theorem underlyingStable_of_zero {m : ℕ} {Y : Pointed.Family B hZ m}
    (hm : m = 0) (hs : Pointed.IsStable g Y) : IsStableCurveFamily B hZ Y.curve := by
  subst m
  exact ((Pointed.isStable_zero Y).mp hs).1

/-- Read the unmarked stability condition or finiteness of pointed automorphisms
on this specific geometric fibre, using its cartesian map to the chart family. -/
private theorem tuple_stability_conditions {I : Labelsᵒᵖ} (x : A.Tuple I)
    (hns : ¬ Smooth (C.fibreMap x)) :
    (n = 0 → HasGenusTwoNoRationalTailNoRationalBridge (TupleField x) (C.fibreMap x)) ∧
    (0 < n → Finite (FixedAut (C.fibreMap x) (C.fibreMark x))) := by
  let Q := globalNodeModel C
  let H := tupleFibreFacts C x
  let : IsProper (C.fibreMap x) := H.proper
  let : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let hk := tupleField_in_site B A.objects_in_site A.divisor I.unop.card x.val
  let K := TupleField x
  let hV := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (C.fibreMap x) hk
  let U := integerSiteObject B hZ hk
  let V := integerSiteObject B hZ hV
  let v : V ⟶ U := integerSiteMap B hZ hV hk (C.fibreMap x)
  let q : V ⟶ Q.curve := integerOverMap (pullback.snd (basePoint x) C.π)
  let a : U ⟶ Q.base := integerOverMap (basePoint x)
  let L := BigFppfOver.toScheme B integerBase hZ
  let Yₛ := schemeSpaceFunctor B integerBase hZ
  have square : IsPullback q v Q.projection a := IsPullback.of_map_of_faithful L
    (IsPullback.of_hasPullback (basePoint x) C.π).flip
  let XX : Over (Spec (.of (TupleField x))) := Over.mk (C.fibreMap x)
  let : IsProper XX.hom := H.proper
  let D := curveFamilyOfScheme XX B hZ hk H.dimension.le
  let m (i : Fin n) : U ⟶ V := integerOverMap (C.fibreMark x i)
  have mv (i : Fin n) : m i ≫ v = 𝟙 _ := L.map_injective (C.fibreMark_over x i)
  let c (i : Fin n) : Q.base ⟶ Q.curve := C.sectionMap i
  have mq (i : Fin n) : m i ≫ q = a ≫ c i :=
    L.map_injective (pullback.lift_snd _ _ _)
  let Y : Pointed.Family B hZ n :=
    ⟨D, fun i => schemeSpaceMap (m i), fun i => by
      change Yₛ.map (m i) ≫ Yₛ.map v = 𝟙 _
      rw [← Yₛ.map_comp, mv, Yₛ.map_id]⟩
  let u : Y.curve ⟶ (PointedFamilyBoundary.family A.presentation.chartObject).curve :=
    { baseMap := a ≫ Q.toBase
      totalMap := schemeSpaceMap q ≫ Q.toCurve
      cartesian := by
        change IsPullback _ (schemeSpaceMap v) _ (schemeSpaceMap (a ≫ Q.toBase))
        rw [schemeSpaceMap_comp]
        exact (isPullback_schemeSpaceMap_iff.mpr square).paste_horiz Q.square }
  have compMark (i : Fin n) : Yₛ.map (c i) ≫ Q.toCurve =
      schemeSpaceMap Q.toBase ≫ (PointedFamilyBoundary.family A.presentation.chartObject).mark i := C.marks_agree i
  let u' : Y ⟶ PointedFamilyBoundary.family A.presentation.chartObject :=
    ⟨u, fun i => by
      change schemeSpaceMap (m i) ≫ schemeSpaceMap q ≫ Q.toCurve =
        schemeSpaceMap (a ≫ Q.toBase) ≫ (PointedFamilyBoundary.family A.presentation.chartObject).mark i
      have eq := (Yₛ.map_comp (m i) q).symm.trans
        ((congrArg (fun t : U ⟶ Q.curve => Yₛ.map t) (mq i)).trans (Yₛ.map_comp a (c i)))
      change Yₛ.map (m i) ≫ Yₛ.map q ≫ Q.toCurve =
        Yₛ.map (a ≫ Q.toBase) ≫ (PointedFamilyBoundary.family A.presentation.chartObject).mark i
      calc
        _ = (Yₛ.map a ≫ Yₛ.map (c i)) ≫ Q.toCurve :=
          (Category.assoc _ _ _).symm.trans (congrArg (fun l => l ≫ Q.toCurve) eq)
        _ = Yₛ.map a ≫ schemeSpaceMap Q.toBase ≫
            (PointedFamilyBoundary.family A.presentation.chartObject).mark i :=
          (Category.assoc _ _ _).trans (congrArg (fun l => Yₛ.map a ≫ l) (compMark i))
        _ = _ := (Category.assoc (Yₛ.map a) (Yₛ.map Q.toBase)
          ((PointedFamilyBoundary.family A.presentation.chartObject).mark i)).symm.trans
            (congrArg (fun φ => φ ≫ (PointedFamilyBoundary.family A.presentation.chartObject).mark i)
              (Yₛ.map_comp a Q.toBase).symm)⟩
  constructor
  · intro hn
    have st := underlyingStable_of_zero hn A.presentation.chartObject.property
    have stD := CurveFamily.isStableCurveFamily_of_hom u st
    exact (stableConditions_of_isStableCurveFamily_curveFamilyOfScheme
      (k := TupleField x) hk XX H.dimension.le stD).2.2.2
  · intro hn
    have hs := stableGeom_of_pos A.presentation.chartObject.property hn
    have hv := (hs (TupleField x) Y (Iso.refl _) u').2 (fun hsm =>
      hns ((Space.isSmooth_yoneda_map_iff B integerBase hZ v).mp hsm))
    let : Finite (FixedAut (Yₛ.map v) (fun i => Yₛ.map (m i))) :=
      finite_fixedAut_of_vertical Y hv
    let : Yₛ.Faithful := ⟨fun e => yoneda.map_injective
      (congrArg (fun φ => φ.hom) e)⟩
    let e := mapFixedAut Yₛ v m
    let : Finite (FixedAut v m) := Finite.of_injective e e.injective
    let e' := siteFixedAut v m
    exact Finite.of_injective e' e'.injective


/-- A positive valence supplies a node of the fibre, so the singular half of
the geometric stability predicate applies. -/
private theorem fibre_not_smooth_of_pos_valence {k : Type} [Field k] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of k)} {n j : ℕ} {marks : Fin n → X} {selected : Fin j → X}
    (F : FibreNumbering f marks selected) (v : F.graph.Vertex) (hv : 0 < F.graph.valence v) :
    ¬ Smooth f := by
  intro hs
  let : Smooth f := hs
  have noEdge (i : Fin F.edgeCount) : False :=
    (F.nodes i).property (Scheme.Hom.mem_smoothLocus.mp
      (f.smoothLocus_eq_top.ge (Set.mem_univ _)))
  let : IsEmpty F.graph.Edge := ⟨noEdge⟩
  have hz : F.graph.valence v = 0 := by
    classical
    simp [WeightedGraph.valence]
  omega

end FibreAutomorphisms

section NumberedComponents

open LocalBranches Stacks.Curves TopologicalSpace

/-- The component indexed by a graph vertex is the normalization of a reduced
irreducible component of the fibre, with the same morphism to the fibre. -/
private theorem numberedComponent {k : Type} [Field k] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of k)} [IsProper f] {n d : ℕ} {m : Fin n → X} {a : Fin d → X}
    (F : FibreNumbering f m a) (v : F.graph.Vertex) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    let hX := @finite_irreducibleComponents_of_isCompact X F.locallyNoetherian
    ∃ (Z : irreducibleComponents X) (j : normalizationSchemeOverField k
        (X.reducedComponentι Z ≫ f) ⟶ X.normalizationScheme hX),
      IsOpenImmersion j ∧ Set.range j = (F.vertices v).val ∧
      j ≫ X.normalization hX = normalizationOverField k (X.reducedComponentι Z ≫ f) ≫
        X.reducedComponentι Z ∧
      genus (normalizationOverField k (X.reducedComponentι Z ≫ f) ≫
        X.reducedComponentι Z ≫ f) = F.graph.weight v := by
  classical
  let := F.locallyNoetherian
  let hX := finite_irreducibleComponents_of_isCompact X
  let Y := X.normalizationScheme hX
  let ν := X.normalization hX
  let W (Z : irreducibleComponents X) :=
    (X.reducedComponent Z).normalizationScheme (X.finite_irreducibleComponents_reducedComponent Z)
  obtain ⟨e, he⟩ := X.exists_iso_normalizationScheme_sigma_reducedComponent hX
  obtain ⟨z, hz⟩ := (F.vertices v).property.1.nonempty
  let U := (sigmaOpenCover W).pushforwardIso e.hom
  let Z : irreducibleComponents X := U.idx z
  let j := Limits.Sigma.ι W Z ≫ e.hom
  let : IsOpenImmersion (Limits.Sigma.ι W Z) := (sigmaOpenCover W).map_prop Z
  let : IsClosedImmersion (Limits.Sigma.ι W Z) := Stacks.Chow.isClosedImmersion_sigmaι W Z
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (Limits.Sigma.ι W Z ≫ e.hom))
  let : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (Limits.Sigma.ι W Z ≫ e.hom))
  have hj : z ∈ Set.range j := U.covers z
  have hcl : IsClopen (Set.range j) :=
    ⟨j.isClosedEmbedding.isClosed_range, IsOpenImmersion.isOpen_range j⟩
  have hir : IsIrreducible (Set.range j) := by
    let : IsIntegral (W Z) := (X.reducedComponent Z).isIntegral_normalizationScheme _
    simpa only [Set.image_univ] using (IrreducibleSpace.isIrreducible_univ (W Z)).image j
      j.continuous.continuousOn
  have hh : (F.vertices v).val ⊆ Set.range j := (F.vertices v).property.1.isPreirreducible.isPreconnected.subset_isClopen hcl ⟨z, hz, hj⟩
  have ran : Set.range j = (F.vertices v).val :=
    Set.Subset.antisymm ((F.vertices v).property.2 hir hh) hh
  have hproj : j ≫ ν = normalizationOverField k (X.reducedComponentι Z ≫ f) ≫ X.reducedComponentι Z := by
    change (Limits.Sigma.ι W Z ≫ e.hom) ≫ X.normalization hX = _
    exact (Category.assoc _ _ _).trans ((congrArg (fun h => Sigma.ι W Z ≫ h) he).trans
      (Sigma.ι_comp_desc (fun Z : irreducibleComponents X =>
        (X.reducedComponent Z).normalization (X.finite_irreducibleComponents_reducedComponent Z) ≫
          X.reducedComponentι Z) Z))
  refine ⟨Z, j, inferInstance, ran, hproj, ?_⟩
  let i := Y.reducedComponentι (F.vertices v)
  have ri : Set.range i = (F.vertices v).val :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IsNormal Y := X.isNormal_normalizationScheme hX
  have : IsOpenImmersion i := StacksTag09NE.isOpenImmersion_of_closedImmersion_of_open_range i
    ((ri.trans ran.symm).symm ▸ hcl.isOpen)
  let b := IsOpenImmersion.isoOfRangeEq j i (ran.trans ri.symm)
  have bi : b.hom ≫ i = j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let : IsFinite ν := isFinite_normalizationOverField k f
  have : IsProper (i ≫ ν ≫ f) := inferInstance
  calc
    _ = genus ((j ≫ ν) ≫ f) := by rw [hproj, Category.assoc]
    _ = genus (b.hom ≫ i ≫ ν ≫ f) := by rw [← Category.assoc b.hom, bi, Category.assoc]
    _ = _ := genus_comp_iso_eq k (i ≫ ν ≫ f) b

/-- Counting preimages of nodes on a component can only decrease the number
of special points counted by flags and legs on its graph vertex. -/
private theorem numberedNodeBoundOn {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of k)} [IsProper f] {n d : ℕ} {m : Fin n → X} {a : Fin d → X}
    (F : FibreNumbering f m a) (v : F.graph.Vertex) (dimX : topologicalKrullDim X = 1) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    letI : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType f)
    ∀ (Z : irreducibleComponents X) (j : normalizationSchemeOverField k
      (X.reducedComponentι Z ≫ f) ⟶ X.normalizationScheme
        (@finite_irreducibleComponents_of_isCompact X F.locallyNoetherian)),
      IsOpenImmersion j → Set.range j = (F.vertices v).val →
      j ≫ X.normalization (@finite_irreducibleComponents_of_isCompact X F.locallyNoetherian) =
        normalizationOverField k (X.reducedComponentι Z ≫ f) ≫ X.reducedComponentι Z →
      (nodePoints (k := k) Z).encard ≤ (F.graph.valence v + DeltaGN.legCount F.leg v : ℕ) := by
  classical
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType f)
  let := F.locallyNoetherian
  let hX := finite_irreducibleComponents_of_isCompact X
  let ν := X.normalization hX
  intro Z j hj ran hproj
  let := hj
  obtain ⟨T, hT, covers⟩ := component_specialPoints F v
  have sub : j '' nodePoints (k := k) Z ⊆ (T : Set _) := by
    rintro y ⟨t, ht, rfl⟩
    have mem : j t ∈ (F.vertices v).val := ran ▸ Set.mem_range_self t
    have vert : F.vertexOf (j t) = v := by
      apply F.vertices.injective
      change F.vertices (F.vertices.symm _) = _
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (normalization_component_at X hX _ mem).symm
    apply covers (j t) vert
    left
    intro hs
    have ht' : IsNode k X (ν (j t)) := by
      have eq := congrArg (fun b => (b : _ ⟶ X) t) hproj
      change ν (j t) = X.reducedComponentι Z (normalizationOverField k _ t) at eq
      rw [eq]
      exact ht
    have two := encard_normalizationFiber_eq_two_of_isNode (k := k) dimX hX (ν (j t)) ht'
    have one : ({z : X.normalizationScheme hX | ν z = ν (j t)} : Set _).Subsingleton := by
      intro y hy z hz
      exact normalization_injective_over_smooth f (hy.trans hz.symm)
        (by rw [hy]; exact Scheme.Hom.mem_smoothLocus.mpr hs)
    have small := Set.encard_le_one_iff_subsingleton.mpr one
    change ({z : X.normalizationScheme hX | ν z = ν (j t)} : Set _).encard = 2 at two
    rw [two] at small
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) small
  calc
    _ = (j '' nodePoints (k := k) Z).encard :=
      (j.isOpenEmbedding.injective.encard_image (nodePoints (k := k) Z)).symm
    _ ≤ (T : Set _).encard := Set.encard_le_encard sub
    _ = (T.card : ℕ∞) := by simp
    _ ≤ _ := by exact_mod_cast hT

private theorem component_bound_of_unmarked_stability {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} {n d g : ℕ} {m : Fin n → X} {a : Fin d → X}
    (F : FibreNumbering f m a) (H : NumberingFibreFacts f g)
    (hs : HasGenusTwoNoRationalTailNoRationalBridge k f) (v : F.graph.Vertex) :
    3 ≤ 2 * F.graph.weight v + F.graph.valence v + DeltaGN.legCount F.leg v := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : IsProper f := H.proper
  let : IsProper (X ↘ Spec (.of k)) := H.proper
  let : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := H.constants
  let : ConnectedSpace X := connectedSpace_of_isIso_globalSections k f
  obtain ⟨Z, j, hj, ran, hproj, hweight⟩ := numberedComponent F v
  have hnodes := numberedNodeBoundOn F v H.dimension Z j hj ran hproj
  obtain ⟨hg, ht, _, hb⟩ := hs
  have h := three_le_two_mul_genus_add_encard_nodePoints H.dimension H.nodal hg ht hb Z
  have hw : genus (normalizationOverField k (componentStructure (k := k) Z) ≫
      componentStructure (k := k) Z) = F.graph.weight v := hweight
  rw [hw] at h
  have h' := h.trans (add_le_add_right hnodes _)
  exact_mod_cast (show (3 : ℕ∞) ≤ 2 * (F.graph.weight v : ℕ∞) + F.graph.valence v +
      DeltaGN.legCount F.leg v by simpa only [Nat.cast_add, add_assoc] using h')

end NumberedComponents

section UnstableComponent

open Stacks.Curves
open TopologicalSpace

/-- If a component meets its complement and has at most two flags over nodes,
it is smooth. An internal node would use two flags before the external attachment is counted. -/
private theorem smooth_component_of_atMostTwo {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [ConnectedSpace X] [IsReduced X] (hdim : topologicalKrullDim X = 1)
    (hnodal : HasAtWorstNodalSingularities k X) (Z : irreducibleComponents X)
    (hZ : (Z : Set X) ≠ Set.univ) (hT : (nodePoints (k := k) Z).encard ≤ 2) :
    singularLocus (X.reducedComponent Z) = ∅ := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  let : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  let C := Scheme.IdealSheafData.vanishingIdeal (X.componentCloseds Z)
  let ι := X.reducedComponentι Z
  let ν := normalizationOverField k (componentStructure (k := k) Z)
  have hs : (C.support : Set X) = (Z : Set X) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have eqdim : Equidimensional X := equidimensional_of_connectedSpace_of_topologicalKrullDim_eq_one hdim
  have eqC : Equidimensional C.subscheme := Equidimensional.of_preirreducibleSpace _
  have dimC := topologicalKrullDim_reducedComponent_eq_one k eqdim hdim Z
  obtain ⟨w⟩ := nonempty_intersectionWithComplementaryCurve_of_connectedSpace C
    (hs ▸ Z.property.1.nonempty) (hs ▸ hZ)
  let b := (intersectionWithComplementaryCurveIdeal C).subschemeι w
  have hb : b ∈ (C.support : Set X) ∩ ((complementaryCurveIdeal C).support : Set X) := by
    have hb' : b ∈ ((intersectionWithComplementaryCurveIdeal C).support : Set X) := w.property
    change b ∈ ((C ⊔ complementaryCurveIdeal C).support : Set X) at hb'
    rwa [Scheme.IdealSheafData.support_sup] at hb'
  have bn := isNode_of_mem_support_of_mem_support_complementaryCurveIdeal eqdim hdim hnodal C
    eqC dimC hb.1 hb.2
  obtain ⟨t, ht⟩ := exists_normalizationOverField_eq_of_mem (k := k) Z (hs ▸ hb.1)
  have bt : t ∈ nodePoints (k := k) Z := by
    change IsNode k X (ι (ν t))
    rw [ht]
    exact bn
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hyNode, hyOff⟩ :=
    isNode_and_notMem_of_mem_singularLocus_reducedComponent eqdim hdim hnodal Z y hy
  obtain ⟨u, hu, v, hv, huv, eu, ev⟩ := exists_ne_mem_nodePoints_of_notMem eqdim hdim Z
    (X.reducedComponentι_mem Z y) hyNode hyOff
  have ne : X.reducedComponentι Z y ≠ b := fun heq => hyOff (heq ▸ hb.2)
  have ut : u ≠ t := fun heq => ne (eu.symm.trans ((congrArg (fun z => ι (ν z)) heq).trans ht))
  have vt : v ≠ t := fun heq => ne (ev.symm.trans ((congrArg (fun z => ι (ν z)) heq).trans ht))
  have three := three_le_encard_of_mem hu hv bt huv ut vt
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (three.trans hT)

end UnstableComponent

section AttachingPoints

open Stacks.Curves TopologicalSpace

/-- Morphisms on the attaching scheme can be tested at its rational sections.
Its residue fields are finite extensions of the algebraically closed base field. -/
private theorem intersection_sections_detect {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (Xdim : Equidimensional X) (dimX : topologicalKrullDim X = 1)
    (nodal : HasAtWorstNodalSingularities k X) (C : X.IdealSheafData) [IsReduced C.subscheme]
    (Cdim : Equidimensional C.subscheme) (dimC : topologicalKrullDim C.subscheme = 1)
    {L : Scheme.{0}} (a b : intersectionWithComplementaryCurve C ⟶ L)
    (h : ∀ σ : SectionsOver ((intersectionWithComplementaryCurveIdeal C).subschemeι ≫
      (X ↘ Spec (.of k))), σ.val ≫ a = σ.val ≫ b) : a = b := by
  obtain ⟨ι, K, hK, hA, hfin, e, hproj⟩ :=
    exists_iso_sigma_spec_intersectionWithComplementaryCurve Xdim dimX nodal C Cdim dimC
  let (i : ι) : Field (K i) := hK i
  let (i : ι) : Algebra k (K i) := hA i
  apply (cancel_epi e.hom).mp
  apply Sigma.hom_ext
  intro i
  let : Module.Finite k (K i) := (hfin i).1
  let φ := CommRingCat.ofHom (algebraMap k (K i))
  let : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let t := Spec.map φ
  let j := Sigma.ι (fun i => Spec (.of (K i))) i
  have hσ : (inv t ≫ j ≫ e.hom) ≫
      (intersectionWithComplementaryCurveIdeal C).subschemeι ≫ (X ↘ Spec (.of k)) = 𝟙 _ := by
    exact (Category.assoc _ _ _).trans ((congrArg (fun z => inv t ≫ z)
      ((Category.assoc _ _ _).trans (hproj i))).trans (IsIso.inv_hom_id t))
  have eq := congrArg (fun f => t ≫ f) (h ⟨inv t ≫ j ≫ e.hom, hσ⟩)
  simpa only [Category.assoc, IsIso.hom_inv_id_assoc] using eq

private theorem component_not_univ {k : Type} [Field k] {X : Scheme.{0}} [IsReduced X]
    {f : X ⟶ Spec (.of k)} {n d : ℕ} {m : Fin n → X} {a : Fin d → X}
    (F : FibreNumbering f m a) (v : F.graph.Vertex) (ho : ∃ w : F.graph.Vertex, w ≠ v)
    (Z : irreducibleComponents X) : (Z : Set X) ≠ Set.univ := by
  intro h
  let : IrreducibleSpace X := (irreducibleSpace_def X).mpr (by
    change IsIrreducible (Set.univ : Set X)
    exact (congrArg IsIrreducible h).mp Z.property.1)
  let : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  let hX := @finite_irreducibleComponents_of_isCompact X F.locallyNoetherian
  let Y := X.normalizationScheme hX
  let : IsIntegral Y := X.isIntegral_normalizationScheme hX
  obtain ⟨w, hw⟩ := ho
  apply hw
  apply F.vertices.injective
  apply Subtype.ext
  have one (t : irreducibleComponents Y) : t.val = Set.univ := by
    exact Set.mem_singleton_iff.mp ((congrArg (fun T : Set (Set Y) => t.val ∈ T)
      (irreducibleComponents_eq_singleton (X := Y))).mp t.property)
  exact (one _).trans (one _).symm

end AttachingPoints

section RationalVertex

open LocalBranches Stacks.Curves TopologicalSpace

section GenusZeroComponent
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A closed smooth point has degree one over the algebraically closed field.
Its line bundle realizes a genus-zero component as the projective line. -/
private theorem componentProjectiveLine {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [IsCurve k f] [IsProper f] [IsNormal X] (hg : genus f = 0) :
    ∃ e : X ⟶ projectiveSpaceOver 1 (Spec (.of k)), IsIso e ∧
      e ≫ (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) = f := by
  classical
  have hd : topologicalKrullDim X = 1 := IsCurve.topologicalKrullDim_eq_one (f := f)
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hx⟩ : (closedPoints X).Nonempty := by
    rw [<- Set.ne_empty_iff_nonempty]
    intro h
    have hc := closure_closedPoints (X := X)
    rw [h, closure_empty] at hc
    exact Set.empty_ne_univ hc
  have hxc : IsClosed ({x} : Set X) := hx
  obtain ⟨L, hL, hdeg⟩ := exists_invertibleCurveDegree_eq_one_of_gcd f hd.le (n := 1)
    (fun _ => x) (fun _ => hxc) (fun _ => IsNormal.stalk_normal x)
    (by simpa using finrank_residueField_of_isClosed f x hxc)
  let := hL
  let : IsProperVariety k f := {}
  let : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (Stacks.AlgebraicGeometry.UnitsNormalProper.bijective_structMap k f)
  obtain ⟨e, he⟩ := exists_iso_projectiveLine_of_invertibleCurveDegree_eq_one f hd hg L hdeg
  let cmp := Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k 1
  refine ⟨e.hom ≫ cmp.iso.inv, inferInstance, ?_⟩
  have hbase := cmp.toBase
  rw [← Iso.eq_inv_comp] at hbase
  exact (Category.assoc _ _ _).trans ((congrArg (fun p => e.hom ≫ p) hbase.symm).trans he)

end GenusZeroComponent

/-- A node cannot be in the smooth locus: normalization has two points over a
geometric node and is injective over a smooth point. -/
private theorem not_formallySmooth_of_node {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation f]
    (dimX : topologicalKrullDim X = 1) (x : X)
    (hn : letI : X.Over (Spec (.of k)) := ⟨f⟩; IsNode k X x) :
    ¬ (f.stalkMap x).hom.FormallySmooth := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType f)
  let hX := finite_irreducibleComponents_of_isCompact X
  let ν := X.normalization hX
  intro hs
  have one : ({z : X.normalizationScheme hX | ν z = x} : Set _).Subsingleton := by
    intro a ha b hb
    exact normalization_injective_over_smooth f (ha.trans hb.symm)
      (by rw [show ν a = x from ha]; exact Scheme.Hom.mem_smoothLocus.mpr hs)
  have small := Set.encard_le_one_iff_subsingleton.mpr one
  rw [show ({z : X.normalizationScheme hX | ν z = x} : Set _).encard = 2 from
    encard_normalizationFiber_eq_two_of_isNode (k := k) dimX hX x hn] at small
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) small

private theorem rational_vertex_bound {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} {n d g : ℕ}
    (m : Fin n → (Spec (.of k) ⟶ X)) (hm : ∀ r, m r ≫ f = 𝟙 _)
    {a : Fin d → X} (F : FibreNumbering f (fun r => m r default) a)
    (H : NumberingFibreFacts f g) (finite : Finite (FixedAut f m))
    (v : F.graph.Vertex) (hv : F.graph.weight v = 0) (ho : ∃ w : F.graph.Vertex, w ≠ v) :
    3 ≤ F.graph.valence v + DeltaGN.legCount F.leg v := by
  classical
  by_contra! bad
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : IsProper f := H.proper
  let : IsProper (X ↘ Spec (.of k)) := H.proper
  let : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := H.constants
  let : IsLocallyNoetherian X := F.locallyNoetherian
  let : ConnectedSpace X := connectedSpace_of_isIso_globalSections k f
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  let : IsReduced X := isReduced_of_hasAtWorstNodalSingularities k X H.nodal
  let : LocallyOfFinitePresentation f := locallyOfFinitePresentation H.relNodal.1.1
  let hX := finite_irreducibleComponents_of_isCompact X
  let ν := X.normalization hX
  obtain ⟨Z, j, hj, ran, hproj, wgt⟩ := numberedComponent F v
  let := hj
  let C := Scheme.IdealSheafData.vanishingIdeal (X.componentCloseds Z)
  let i := C.subschemeι
  let p := i ≫ f
  let νC := normalizationOverField k p
  have hh := numberedNodeBoundOn F v H.dimension Z j hj ran hproj
  have hh' : (nodePoints (k := k) Z).encard ≤ 2 :=
    hh.trans (by exact_mod_cast (show F.graph.valence v + DeltaGN.legCount F.leg v ≤ 2 by omega))
  have sing := smooth_component_of_atMostTwo H.dimension H.nodal Z (component_not_univ F v ho Z) hh'
  have reg (z : C.subscheme) : IsRegularLocalRing (C.subscheme.presheaf.stalk z) := by
    by_contra hn
    have mem : z ∈ singularLocus (X.reducedComponent Z) := hn
    rw [sing] at mem
    exact mem
  let : Smooth p := (InfinitesimalLifting.smooth_iff_forall_smoothAt p).mpr fun z =>
    (Set.ext_iff.mp (smoothAt_locus_eq_regular_locus k p) z).mpr (reg z)
  have nor : IsNormal C.subscheme := by
    rw [isNormal_iff_stalk_normal]
    intro z
    let := reg z
    let : IsDomain (C.subscheme.presheaf.stalk z) := IsRegularLocalRing.isDomain _
    let : UniqueFactorizationMonoid (C.subscheme.presheaf.stalk z) :=
      IsRegularLocalRing.uniqueFactorizationMonoid _
    exact ⟨inferInstance, inferInstance⟩
  let : IsIso νC := (C.subscheme.isIso_normalization_iff_isNormal
    (finite_irreducibleComponents_of_locallyOfFiniteType k p)).mpr nor
  have eqdim := equidimensional_of_connectedSpace_of_topologicalKrullDim_eq_one H.dimension
  let : IsCurve k p := isCurve_componentStructure eqdim H.dimension Z
  have hg : genus p = 0 := (genus_comp_iso_eq k p (asIso νC)).symm.trans (wgt.trans hv)
  let : IsNormal C.subscheme := nor
  obtain ⟨e, he, heOver⟩ := componentProjectiveLine p hg
  let := he
  let J := complementaryCurveIdeal C
  let D := intersectionWithComplementaryCurveIdeal C
  let u := Scheme.IdealSheafData.inclusion (I := C) (J := D) le_sup_left
  let w := Scheme.IdealSheafData.inclusion (I := J) (J := D) le_sup_right
  have Hpo : IsPushout u w i J.subschemeι :=
    (isPushout_subscheme_of_inf_eq_bot C J (inf_complementaryCurveIdeal_eq_bot C)).flip
  have hu : u ≫ i = D.subschemeι := Scheme.IdealSheafData.inclusion_subschemeι _
  let P := SectionsOver p
  let lift (s : P) := j ((inv νC) (s.val default))
  have liftInj : Function.Injective lift := by
    intro s t eq
    apply Subtype.ext
    apply DeltaG.field_sections_ext p s.property t.property
    exact (inv νC).isOpenEmbedding.injective (j.isOpenEmbedding.injective eq)
  have atVertex (s : P) : F.vertexOf (lift s) = v := by
    apply F.vertices.injective
    change F.vertices (F.vertices.symm _) = _
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (normalization_component_at X hX _ (ran ▸ Set.mem_range_self _)).symm
  have liftOver (s : P) : ν (lift s) = i (s.val default) := by
    have heq := congrArg (fun l => (l : _ ⟶ X) ((inv νC) (s.val default))) hproj
    change ν (lift s) = i (νC ((inv νC) (s.val default))) at heq
    have hi := congrArg (fun g : C.subscheme ⟶ C.subscheme => g (s.val default)) (IsIso.inv_hom_id νC)
    exact heq.trans (congrArg i hi)
  obtain ⟨flags, hflags, covers⟩ := component_specialPoints F v
  let T : Set P := lift ⁻¹' (flags : Set _)
  have hT : T.encard ≤ 2 := calc
    _ = (lift '' T).encard := (liftInj.encard_image T).symm
    _ ≤ (flags : Set _).encard := Set.encard_le_encard (Set.image_preimage_subset ..)
    _ = (flags.card : ℕ∞) := by simp
    _ ≤ 2 := by exact_mod_cast (show flags.card ≤ 2 by omega)
  have Cdim : Equidimensional C.subscheme := Equidimensional.of_preirreducibleSpace _
  have dimC := topologicalKrullDim_reducedComponent_eq_one k eqdim H.dimension Z
  refine infinite_aut_of_two_special_sections Hpo f (asIso e) heOver T hT m (fun a b h => ?_)
    (fun σ => ?_) (fun r => ?_) finite
  · apply intersection_sections_detect eqdim H.dimension H.nodal C Cdim dimC
    intro s
    exact h ⟨s.val, by rw [← Category.assoc u, hu]; exact s.property⟩
  · let s : P := ⟨σ.val ≫ u, by rw [Category.assoc, σ.property]⟩
    change lift s ∈ flags
    apply covers _ (atVertex s)
    left
    rw [liftOver]
    apply not_formallySmooth_of_node f H.dimension
    have hx : D.subschemeι (σ.val default) ∈ (D.support : Set X) := (σ.val default).property
    change D.subschemeι (σ.val default) ∈ ((C ⊔ J).support : Set X) at hx
    rw [Scheme.IdealSheafData.support_sup] at hx
    have hn := isNode_of_mem_support_of_mem_support_complementaryCurveIdeal
      eqdim H.dimension H.nodal C Cdim dimC hx.1 hx.2
    have epoint := congrArg (fun φ => (φ : D.subscheme ⟶ X) (σ.val default)) hu
    change i (u (σ.val default)) = D.subschemeι (σ.val default) at epoint
    change IsNode k X (i (u (σ.val default)))
    rwa [epoint]
  · by_cases hmem : m r (IsLocalRing.closedPoint k) ∈ C.support
    · obtain ⟨a, ha⟩ := (C.exists_lift_subschemeι_iff_mem_support _).mpr hmem
      let s : P := ⟨a, by change a ≫ i ≫ f = _; rw [← Category.assoc, ha, hm r]⟩
      left
      refine ⟨s, ?_, ha⟩
      change lift s ∈ flags
      apply covers _ (atVertex s)
      right
      refine ⟨r, (F.unique_mark_lift r _ ?_).symm⟩
      exact (liftOver s).trans (congrArg (fun q => (q : _ ⟶ X) default) ha)
    · right
      apply (J.exists_lift_subschemeι_iff_mem_support _).mpr
      have contains : ((C.support.compl : X.Opens) : Set X) ⊆ (J.support : Set X) := by
        rw [← Scheme.Opens.range_ι]
        exact Scheme.Hom.range_subset_ker_support _
      exact contains hmem

end RationalVertex

private theorem tupleNumbering_genus {I : Labelsᵒᵖ} (x : A.Tuple I) :
    (tupleNumbering C h x).graph.HasGenus g := by
  let H := tupleFibreFacts C x
  let : IsProper (C.fibreMap x) := H.proper
  let : IsIso ((Scheme.ΓSpecIso (.of (TupleField x))).inv ≫ (C.fibreMap x).appTop) :=
    H.constants
  rw [tupleNumbering_graph]
  have hg := (numberedSplitFibre H).graph_hasGenus_of_nodal H.dimension H.relNodal H.nodal
  rw [H.genus_eq] at hg
  exact hg

/-- Number all components and nodes of the fibre. Closed branches specify
distinguished edges, and each smooth section gives a leg on its unique component. -/
theorem exists_stableNumbering (I : Labelsᵒᵖ) (x : A.Tuple I) :
    ∃ F : FibreNumbering (C.fibreMap x) (fun i => C.fibreMark x i default)
      (fun i => C.fibreNode (C.nodeNormalization h) x i default), F.StableOfGenus g := by
  let F := tupleNumbering C h x
  let H := tupleFibreFacts C x
  have hc := tupleNumbering_connected C h x
  have hg := tupleNumbering_genus C h x
  refine ⟨F, tupleNumbering_vertexCount_pos C h x, hc, hg, ?_⟩
  apply F.graph.stable_of_rational_vertices F.leg h hc hg
  intro v hv ho hval
  have ns := fibre_not_smooth_of_pos_valence F v (by omega)
  have st := tuple_stability_conditions C x ns
  by_cases hn : n = 0
  · have hh := component_bound_of_unmarked_stability F H (st.1 hn) v
    simpa only [hv, Nat.mul_zero, Nat.zero_add] using hh
  · exact rational_vertex_bound (C.fibreMark x) (C.fibreMark_over x) F H
      (st.2 (Nat.pos_of_ne_zero hn)) v hv ho

def markedGraph (I : Labelsᵒᵖ) (x : A.Tuple I) : DeltaGN.Marked g n I.unop.card :=
  (Classical.choose (C.exists_stableNumbering h I x)).marked
    (Classical.choose_spec (C.exists_stableNumbering h I x))

/-- Near a tuple only unselected nodes can smooth. All marking labels survive.
The finite enumerations can change, which is allowed by `Contracts`. -/
theorem local_contractions (I : Labelsᵒᵖ) (x : A.Tuple I) :
    ∃ V : Set (A.Tuple I), IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, DeltaGN.Contracts (C.markedGraph h I x) (C.markedGraph h I y) := by
  sorry

section

open LocalBranches PointedFamilyBoundary Stacks.Divisors

private theorem finiteNormalization_of_transverse {X U : Scheme.{0}}
    [IsLocallyNoetherian U]
    (f : X ⟶ U) [IsProper f] [LocallyOfFinitePresentation f]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) (D : U.IdealSheafData)
    [IsReduced D.subscheme] (hs : Set.range (singularMap f) = D.support)
    (ht : HasTransverseNodeCharts (singularMap f)) :
    IsFinite (BoundaryComplex.normalizationToAmbient D) := by
  let n := singularMap f
  let _ : IsFinite n := finite_singularMap f hf
  let _ : Unramified n := hf.2
  let _ : IsLocallyNoetherian (relativeSingularIdeal f).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian n
  let _ : IsNormal (relativeSingularIdeal f).subscheme :=
    normal_of_smoothable_sheets (smoothableSheets_of_transverse n ht)
  have hgen := genericSingle_of_unique_over_generic D n hs (by
    intro x hx
    apply (mem_atMostOneNodeOpen_iff n _).mpr
    intro k _ _ a b hab ha
    exact unique_geometric_lifts_at_generic n ht x hx a b hab ha)
  obtain ⟨e, he⟩ := incidence_is_normalization D n hs
    (birational_incidenceToDivisor D n hs hgen)
  have w : e.hom ≫ BoundaryComplex.normalizationToAmbient D = n := by
    change e.hom ≫ divisorNormalization D ≫ D.subschemeι = n
    rw [← Category.assoc, he, incidenceToDivisor_comp]
  have fac : e.inv ≫ n = BoundaryComplex.normalizationToAmbient D :=
    (Iso.inv_comp_eq e).mpr w.symm
  exact fac ▸ inferInstanceAs (IsFinite (e.inv ≫ n))

private theorem finiteBranchMap_for_restriction (C : A.CurveModel) (h : DeltaGN.StableRange g n) :
    IsFinite A.branchMap := by
  let Q := globalNodeModel C
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : IsReduced A.divisor.subscheme := A.reduced
  let _ : IsProper C.π := Q.proper
  let _ : LocallyOfFinitePresentation C.π := Q.locallyFP
  exact finiteNormalization_of_transverse C.π Q.nodal A.divisor
    (nodeImage_eq_support C h) (transverseNodeCharts C h)

end

/-- A change of numbering and orientations is a contraction keeping every edge. -/
private theorem contracts_of_graph_iso {g n k : ℕ} {M N : DeltaGN.Marked g n k}
    (v : M.graph.graph.Vertex ≃ N.graph.graph.Vertex)
    (e : M.graph.graph.Edge ≃ N.graph.graph.Edge)
    (ends : ∀ i,
      (v (M.graph.graph.src i) = N.graph.graph.src (e i) ∧
        v (M.graph.graph.dst i) = N.graph.graph.dst (e i)) ∨
      (v (M.graph.graph.src i) = N.graph.graph.dst (e i) ∧
        v (M.graph.graph.dst i) = N.graph.graph.src (e i)))
    (weights : ∀ i, M.graph.graph.weight i = N.graph.graph.weight (v i))
    (legs : ∀ i, v (M.graph.leg i) = N.graph.leg i)
    (labels : ∀ i, e (M.label i) = N.label i) : DeltaGN.Contracts M N := by
  classical
  have kept (i : M.graph.graph.Edge) : i ∈ Set.range e.symm.toEmbedding :=
    ⟨e i, e.symm_apply_apply i⟩
  refine ⟨{ vertex := v, onto := v.surjective, keep := e.symm.toEmbedding,
            ends := ?_, components := ?_, weights := ?_, map_leg := legs }, ?_⟩
  · intro i
    simpa using ends (e.symm i)
  · intro x y
    constructor
    · intro h
      obtain rfl := v.injective h
      exact Relation.EqvGen.refl x
    · intro h
      have hxy : x = y := Relation.EqvGen.rec
        (motive := fun a b _ => a = b)
        (fun _ _ ⟨i, hi, _, _⟩ => (hi (kept i)).elim)
        (fun _ => rfl) (fun _ _ _ ih => ih.symm)
        (fun _ _ _ _ _ ih ij => ih.trans ij) h
      exact congrArg v hxy
  · intro y
    have hv : M.graph.graph.vertexFiber (H := N.graph.graph) v y = {v.symm y} := by
      ext i
      simp [WeightedGraph.vertexFiber, Equiv.eq_symm_apply]
    have he : M.graph.graph.collapsedEdgesAt (H := N.graph.graph) v e.symm.toEmbedding y = ∅ := by
      ext i
      simp [WeightedGraph.collapsedEdgesAt]
    simpa [hv, he] using (weights (v.symm y)).symm
  · intro i
    exact e.symm_apply_eq.mpr (labels i).symm

private def componentImage {X Y : Scheme.{0}} (e : X ≅ Y) :
    irreducibleComponents X ≃ irreducibleComponents Y :=
  let t := Scheme.homeoOfIso e
  (irreducibleComponentsEquivOfIsPreirreducibleFiber t t.continuous t.isOpenMap
    (fun _ => (Set.subsingleton_singleton.preimage t.injective).isPreirreducible)
    t.surjective).toEquiv.symm

/-- A scheme isomorphism identifies the reduced closed component subschemes. -/
private theorem reducedComponentsOverIso {X Y : Scheme.{0}} (e : X ≅ Y)
    (Z : irreducibleComponents X) (W : irreducibleComponents Y)
    (hw : e.hom '' Z.val = W.val) :
    let D := Scheme.IdealSheafData.vanishingIdeal
      (X := X) ⟨Z.val, isClosed_of_mem_irreducibleComponents _ Z.property⟩
    let E := Scheme.IdealSheafData.vanishingIdeal
      (X := Y) ⟨W.val, isClosed_of_mem_irreducibleComponents _ W.property⟩
    ∃ i : D.subscheme ≅ E.subscheme, i.hom ≫ E.subschemeι = D.subschemeι ≫ e.hom := by
  intro D E
  have hD : E.comap e.hom = D := by
    apply Scheme.IdealSheafData.comap_vanishingIdeal_of_etale
    change Z.val = e.hom ⁻¹' W.val
    rw [← hw]
    exact (Set.preimage_image_eq _ (f := fun x => e.hom x) (Scheme.homeoOfIso e).injective).symm
  rw [← hD]
  let j := (E.comapIso e.hom).hom ≫ pullback.snd e.hom E.subschemeι
  exact ⟨asIso j, by
    change ((E.comapIso e.hom).hom ≫ pullback.snd _ _) ≫ E.subschemeι = _
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, E.comapIso_hom_fst]⟩

/-- Compare two independently numbered pointed curves over isomorphic ground fields. -/
private theorem numberedContractsOfIso {K L : Type} [Field K] [Field L]
    {X Y : Scheme.{0}} {f : X ⟶ Spec (.of K)} {p : Y ⟶ Spec (.of L)}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation p] [IsProper p]
    {g n k : ℕ} {m : Fin n → X} {a : Fin k → X} {m' : Fin n → Y} {b : Fin k → Y}
    (F : FibreNumbering f m a) (G : FibreNumbering p m' b)
    (hF : F.StableOfGenus g) (hG : G.StableOfGenus g)
    (hfin : IsFinite (Y.normalization (@finite_irreducibleComponents_of_isCompact Y G.locallyNoetherian)))
    (φ : L ≃+* K) (d : X ≅ Y)
    (sq : d.hom ≫ p = f ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    (marks : ∀ i, d.hom (m i) = m' i) (nodes : ∀ i, d.hom (a i) = b i) :
    DeltaGN.Contracts (F.marked hF) (G.marked hG) := by
  classical
  let _ := F.locallyNoetherian
  let _ := G.locallyNoetherian
  let hX := finite_irreducibleComponents_of_isCompact X
  let hY := finite_irreducibleComponents_of_isCompact Y
  let ν := X.normalization hX
  let μ := Y.normalization hY
  let l := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let _ : IsIso l := inferInstanceAs (IsIso (Spec.map (φ.toCommRingCatIso.hom)))
  have cart : IsPullback d.hom f p l := IsPullback.of_horiz_isIso ⟨sq⟩
  let z := normalizationSchemeMap d.hom hX hY
  have nz : IsPullback z ν μ d.hom := isPullback_normalizationSchemeMap_of_etale d.hom hY
  let _ : IsIso z := nz.isIso_fst_of_isIso
  let ez := asIso z
  let v := F.vertices.trans ((componentImage ez).trans G.vertices.symm)
  have vw (i) : z '' (F.vertices i).val = (G.vertices (v i)).val := by
    change ((componentImage ez) (F.vertices i)).val = _
    simp only [v, Equiv.trans_apply, Equiv.apply_symm_apply]
  have vz (t : X.normalizationScheme hX) : v (F.vertexOf t) = G.vertexOf (z t) := by
    apply G.vertices.injective
    apply Subtype.ext
    rw [show G.vertices (G.vertexOf (z t)) =
      ⟨_root_.irreducibleComponent (z t), irreducibleComponent_mem_irreducibleComponents _⟩ from
      G.vertices.apply_symm_apply _]
    apply LocalBranches.normalization_component_at Y hY
    rw [← vw]
    refine ⟨t, ?_, rfl⟩
    change t ∈ (F.vertices (F.vertices.symm _)).val
    simpa only [Equiv.apply_symm_apply] using mem_irreducibleComponent (x := t)
  have locus := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback cart (Or.inr (inferInstanceAs (Flat l)))
  have atNode (q : X) : (¬ (f.stalkMap q).hom.FormallySmooth) ↔
      ¬ (p.stalkMap (d.hom q)).hom.FormallySmooth := by
    apply not_congr
    rw [← Scheme.Hom.mem_smoothLocus, ← Scheme.Hom.mem_smoothLocus]
    rw [locus]
    rfl
  let de := (Scheme.homeoOfIso d).toEquiv.subtypeEquiv
    (p := fun q => ¬ (f.stalkMap q).hom.FormallySmooth)
    (q := fun r => ¬ (p.stalkMap r).hom.FormallySmooth) atNode
  let e := F.nodes.trans (de.trans G.nodes.symm)
  have nodeEq (i) : (G.nodes (e i)).val = d.hom (F.nodes i).val := by
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have comm (t : X.normalizationScheme hX) : μ (z t) = d.hom (ν t) :=
    congrArg (fun j : X.normalizationScheme hX ⟶ Y => j t) nz.w
  apply contracts_of_graph_iso (M := F.marked hF) (N := G.marked hG) v e
  · change ∀ i : Fin F.edgeCount,
      (v (F.vertexOf (F.flags i 0).val) = G.vertexOf (G.flags (e i) 0).val ∧
        v (F.vertexOf (F.flags i 1).val) = G.vertexOf (G.flags (e i) 1).val) ∨
      (v (F.vertexOf (F.flags i 0).val) = G.vertexOf (G.flags (e i) 1).val ∧
        v (F.vertexOf (F.flags i 1).val) = G.vertexOf (G.flags (e i) 0).val)
    intro i
    let ze := (Scheme.homeoOfIso ez).toEquiv.subtypeEquiv
      (p := fun t => ν t = (F.nodes i).val) (q := fun s => μ s = (G.nodes (e i)).val)
      (fun t => by
        change ν t = _ ↔ μ (z t) = _
        exact ⟨fun h => (comm t).trans ((congrArg d.hom h).trans (nodeEq i).symm),
          fun h => (Scheme.homeoOfIso d).injective ((comm t).symm.trans (h.trans (nodeEq i)))⟩)
    let σ := (F.flags i).trans (ze.trans (G.flags (e i)).symm)
    have side (j : Fin 2) :
        v (F.vertexOf (F.flags i j).val) = G.vertexOf (G.flags (e i) (σ j)).val := by
      rw [vz]
      simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]
      rfl
    have distinct := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    have choices : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by omega
    rcases choices with ⟨s,t⟩ | ⟨s,t⟩
    · exact Or.inl ⟨by simpa only [s] using side 0, by simpa only [t] using side 1⟩
    · exact Or.inr ⟨by simpa only [s] using side 0, by simpa only [t] using side 1⟩
  · change ∀ i : Fin F.vertexCount, F.weight i = G.weight (v i)
    intro i
    obtain ⟨j, hj⟩ := reducedComponentsOverIso ez (F.vertices i) (G.vertices (v i)) (vw i)
    let _ : IsFinite μ := hfin
    let : Algebra L K := φ.toRingHom.toAlgebra
    apply genus_baseChange L K j.hom _ _
    apply IsPullback.of_horiz_isIso
    constructor
    change j.hom ≫ _ ≫ μ ≫ p = (_ ≫ ν ≫ f) ≫ l
    rw [← Category.assoc j.hom, hj, Category.assoc]
    change _ ≫ z ≫ μ ≫ p = (_ ≫ ν ≫ f) ≫ l
    rw [← Category.assoc z, nz.w, Category.assoc, sq, Category.assoc, Category.assoc]
  · intro i
    change v (F.vertexOf _) = G.vertexOf _
    rw [vz]
    exact congrArg G.vertexOf (G.unique_mark_lift i _ ((comm _).trans
      ((congrArg d.hom (F.mark_over i)).trans (marks i))))
  · intro i
    apply G.nodes.injective
    apply Subtype.ext
    exact (nodeEq _).trans ((congrArg d.hom (F.selected_eq i)).trans
      ((nodes i).trans (G.selected_eq i).symm))

/-- Every finite power of a finite branch map is finite over the chart. -/
private theorem branchPower_finite {D U : Scheme.{0}} (ν : D ⟶ U)
    [IsFinite ν] (k : ℕ) : IsFinite (BoundaryComplex.base ν k) := by
  induction k with
  | zero =>
    let F := fun _ : Fin 0 => ν
    let back := WidePullback.lift (arrows := F) (𝟙 U) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    let e : BoundaryComplex.Power ν 0 ≅ U :=
      { hom := WidePullback.base F
        inv := back
        hom_inv_id := WidePullback.hom_ext F _ _ (fun i => i.elim0) (by simp [back])
        inv_hom_id := WidePullback.lift_base F _ _ _ }
    let _ : IsIso e.hom := e.isIso_hom
    exact inferInstanceAs (IsFinite e.hom)
  | succ k ih =>
    let F := fun _ : Fin k => ν
    let G := fun _ : Fin (k + 1) => ν
    let b := WidePullback.base F
    let rest := WidePullback.lift (arrows := F) (WidePullback.base G)
      (fun i : Fin k => WidePullback.π G i.succ) (fun _ => WidePullback.π_arrow _ _)
    let splitMap : BoundaryComplex.Power ν (k + 1) ⟶ pullback ν b :=
      pullback.lift (WidePullback.π G 0) rest (by
        simpa only [rest, b, WidePullback.lift_base] using WidePullback.π_arrow G 0)
    let parts : Fin (k+1) → (pullback ν b ⟶ D) := Fin.cases (pullback.fst ν b)
      (fun i => pullback.snd ν b ≫ WidePullback.π F i)
    have hparts (i : Fin (k+1)) : parts i ≫ ν = pullback.snd ν b ≫ b := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact pullback.condition
      · exact (Category.assoc _ _ _).trans (congrArg (pullback.snd ν b ≫ ·) (WidePullback.π_arrow F j))
    let back := WidePullback.lift (arrows := G) (pullback.snd ν b ≫ b) parts hparts
    let e : BoundaryComplex.Power ν (k+1) ≅ pullback ν b :=
      { hom := splitMap
        inv := back
        hom_inv_id := by
          apply WidePullback.hom_ext
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [splitMap, back, parts, b, F, G]
            · simp [splitMap, back, parts, rest, b, F, G]
          · simp [splitMap, back, rest, b, F, G]
        inv_hom_id := by
          apply pullback.hom_ext
          · simp [splitMap, back, parts, b, F, G]
          · apply WidePullback.hom_ext
            · intro j
              simp [splitMap, rest, back, parts, b, F, G]
            · simp [splitMap, rest, back, b, F, G] }
    let _ : IsFinite b := ih
    have w : e.hom ≫ pullback.snd ν b ≫ b = BoundaryComplex.base ν (k+1) := by
      simp [e, splitMap, rest, b, F, G, BoundaryComplex.base]
    let _ : IsIso e.hom := e.isIso_hom
    let _ : IsFinite e.hom := inferInstance
    exact w ▸ inferInstanceAs (IsFinite (e.hom ≫ pullback.snd ν b ≫ b))

/-- Extend a finite residue-field inclusion to an isomorphism of its two algebraic closures. -/
private theorem finiteClosureEquiv {K L : Type} [Field K] [Field L]
    (p : K →+* L) (hp : letI := p.toAlgebra; Module.Finite K L) :
    ∃ e : AlgebraicClosure K ≃+* AlgebraicClosure L,
      e.toRingHom.comp (algebraMap K _) = (algebraMap L _).comp p := by
  let : Algebra K L := p.toAlgebra
  let _ : Module.Finite K L := hp
  let e := (IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) (AlgebraicClosure K)).symm
  exact ⟨e.toRingEquiv, RingHom.ext fun r =>
    (e.commutes r).trans (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) r)⟩

private theorem tupleFaceField {I J : Labelsᵒᵖ} (u : I ⟶ J) (x : A.Tuple I)
    (hν : IsFinite A.branchMap) :
    let y : A.Tuple J := ((BoundaryComplex.branchSpaces A.branchMap).map u) x
    let p := BoundaryComplex.powerMap (BoundaryComplex.idSquare A.branchMap) u.unop
    ∃ e : TupleField y ≃+* TupleField x,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ tuplePoint y = tuplePoint x ≫ p := by
  let ν := A.branchMap
  let p := BoundaryComplex.powerMap (BoundaryComplex.idSquare ν) u.unop
  let y : A.Tuple J := ((BoundaryComplex.branchSpaces ν).map u) x
  let _ : IsFinite ν := hν
  have fac : p ≫ BoundaryComplex.base ν J.unop.card = BoundaryComplex.base ν I.unop.card := by
    simp [p, BoundaryComplex.powerMap, BoundaryComplex.base]
  let _ : IsFinite (p ≫ BoundaryComplex.base ν J.unop.card) := by
    rw [fac]
    exact branchPower_finite ν I.unop.card
  let _ : LocallyQuasiFinite (p ≫ BoundaryComplex.base ν J.unop.card) :=
    AlgebraicGeometry.instLocallyQuasiFiniteOfIsFinite _
  let _ : LocallyQuasiFinite p := LocallyQuasiFinite.of_comp p (BoundaryComplex.base ν J.unop.card)
  obtain ⟨e, he⟩ := finiteClosureEquiv (p.residueFieldMap x.val).hom
    (residueField_finite_of_locallyQuasiFinite p x.val)
  refine ⟨e, ?_⟩
  let a := CommRingCat.ofHom
    (algebraMap ((BoundaryComplex.Power ν I.unop.card).residueField x.val) (TupleField x))
  let b := CommRingCat.ofHom
    (algebraMap ((BoundaryComplex.Power ν J.unop.card).residueField y.val) (TupleField y))
  let m := CommRingCat.ofHom e.toRingHom
  have w : b ≫ m = p.residueFieldMap x.val ≫ a := CommRingCat.hom_ext he
  let t := (BoundaryComplex.Power ν J.unop.card).fromSpecResidueField (p x.val)
  calc
    _ = (Spec.map m ≫ Spec.map b) ≫ t := (Category.assoc _ _ t).symm
    _ = Spec.map (b ≫ m) ≫ t := congrArg (· ≫ t) (Spec.map_comp b m).symm
    _ = Spec.map (p.residueFieldMap x.val ≫ a) ≫ t := congrArg (fun k => Spec.map k ≫ t) w
    _ = _ := (congrArg (· ≫ t) (Spec.map_comp (p.residueFieldMap x.val) a)).trans
      ((Category.assoc _ _ t).trans ((congrArg (Spec.map a ≫ ·)
        (p.SpecMap_residueFieldMap_fromSpecResidueField x.val)).trans (Category.assoc _ _ _).symm))

/-- An isomorphism of geometric base points induces an isomorphism of the two fibres. -/
private def faceFibreIso {T S U V : Scheme.{0}} {a : T ⟶ U} {b : S ⟶ U}
    (π : V ⟶ U) (e : T ≅ S) (w : e.hom ≫ b = a) :
    pullback a π ≅ pullback b π where
  hom := pullback.lift (pullback.fst a π ≫ e.hom) (pullback.snd a π)
    (by rw [Category.assoc, w, pullback.condition])
  inv := pullback.lift (pullback.fst b π ≫ e.inv) (pullback.snd b π)
    (by rw [Category.assoc, ← w, e.inv_hom_id_assoc, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

/-- Forgetting or permuting selected branches preserves the pointed dual graph up to
renumbering. The comparison of the geometric fibres is over the residue-field inclusion. -/
theorem restrict_contraction {I J : Labelsᵒᵖ} (u : I ⟶ J) (x : A.Tuple I) :
    DeltaGN.Contracts (DeltaGN.Marked.restrict u.unop (C.markedGraph h I x))
      (C.markedGraph h J (((BoundaryComplex.branchSpaces A.branchMap).map u) x)) := by
  let ν := A.branchMap
  let y : A.Tuple J := ((BoundaryComplex.branchSpaces ν).map u) x
  let ι : Fin J.unop.card ↪ Fin I.unop.card := u.unop
  let p := BoundaryComplex.powerMap (BoundaryComplex.idSquare ν) ι
  let _ : IsFinite ν := finiteBranchMap_for_restriction C h
  obtain ⟨φ, hφ⟩ := tupleFaceField u x (inferInstanceAs (IsFinite ν))
  let l := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let _ : IsIso l := inferInstanceAs (IsIso (Spec.map φ.toCommRingCatIso.hom))
  have hb : l ≫ basePoint y = basePoint x := by
    change l ≫ tuplePoint y ≫ _ = _
    rw [← Category.assoc, hφ, Category.assoc]
    simp [BoundaryComplex.powerMap, BoundaryComplex.base, basePoint]
  have hc (i : Fin J.unop.card) :
      l ≫ tuplePoint y ≫ BoundaryComplex.coord ν i =
        tuplePoint x ≫ BoundaryComplex.coord ν (ι i) := by
    let c := BoundaryComplex.coord ν i
    have hw : p ≫ c = BoundaryComplex.coord ν (ι i) := by
      simp [p, c, BoundaryComplex.powerMap, BoundaryComplex.coord]
    exact (Category.assoc l (tuplePoint y) c).symm.trans
      ((congrArg (· ≫ c) hφ).trans ((Category.assoc _ _ c).trans (congrArg (tuplePoint x ≫ ·) hw)))
  let d := faceFibreIso C.π (asIso l) hb
  have df : d.hom ≫ C.fibreMap y = C.fibreMap x ≫ l := pullback.lift_fst _ _ _
  have ds : d.hom ≫ pullback.snd (basePoint y) C.π = pullback.snd (basePoint x) C.π :=
    pullback.lift_snd _ _ _
  let N := C.nodeNormalization h
  have marks (i : Fin n) : C.fibreMark x i ≫ d.hom = l ≫ C.fibreMark y i := by
    apply pullback.hom_ext
    · simp only [Category.assoc, df, fibreMark_over_assoc, fibreMark_over]
      exact (Category.comp_id l).symm
    · simp only [Category.assoc, ds, fibreMark, pullback.lift_snd, reassoc_of% hb]
  have selected (i : Fin J.unop.card) :
      C.fibreNode N x (ι i) ≫ d.hom = l ≫ C.fibreNode N y i := by
    apply pullback.hom_ext
    · simp only [Category.assoc, df, fibreNode_over_assoc, fibreNode_over]
      exact (Category.comp_id l).symm
    · simp only [Category.assoc, ds, fibreNode, pullback.lift_snd]
      simpa only [Category.assoc] using (congrArg (· ≫ N.node) (hc i)).symm
  let F := Classical.choose (C.exists_stableNumbering h I x)
  let G := Classical.choose (C.exists_stableNumbering h J y)
  let hF := Classical.choose_spec (C.exists_stableNumbering h I x)
  let hG := Classical.choose_spec (C.exists_stableNumbering h J y)
  change DeltaGN.Contracts (DeltaGN.Marked.restrict u.unop (F.marked hF)) (G.marked hG)
  rw [F.marked_restrict]
  let _ : IsProper (C.fibreMap x) := (tupleFibreFacts C x).proper
  let _ : IsProper (C.fibreMap y) := (tupleFibreFacts C y).proper
  let _ : LocallyOfFinitePresentation (C.fibreMap x) :=
    locallyOfFinitePresentation (tupleFibreFacts C x).relNodal.1.1
  let _ : LocallyOfFinitePresentation (C.fibreMap y) :=
    locallyOfFinitePresentation (tupleFibreFacts C y).relNodal.1.1
  let : LocallyOfFiniteType (C.fibreMap y) := IsProper.toLocallyOfFiniteType
  apply numberedContractsOfIso (F.restrict u.unop) G _ hG
    (isFinite_normalizationOverField (TupleField y) (C.fibreMap y)) φ d df
  · intro i
    simpa only [Scheme.Hom.comp_apply, Subsingleton.elim (l default) default] using
      congrArg (fun t : Spec (.of (TupleField x)) ⟶ C.fibre y => t default) (marks i)
  · intro i
    simpa only [Scheme.Hom.comp_apply, Subsingleton.elim (l default) default] using
      congrArg (fun t : Spec (.of (TupleField x)) ⟶ C.fibre y => t default) (selected i)



section OverlapFamily

open Moduli.Curves.StablePair

private theorem overlapMapOfIdentityLift
    {D V W : Type*} [Category* D] [Category* V] [Category* W]
    {G : D ⥤ W} {p : D ⥤ V} (F : V ⥤ W) (e : G = p ⋙ F)
    {x y : D} {R : V} (m : x ⟶ y) (hm : p.IsHomLift (𝟙 R) m)
    (hs : G.obj x = F.obj R) (ht : G.obj y = F.obj R) :
    eqToHom hs.symm ≫ G.map m = eqToHom ht.symm := by
  subst G
  let _ := hm
  change eqToHom hs.symm ≫ F.map (p.map m) = eqToHom ht.symm
  rw [IsHomLift.fac' p (𝟙 R) m]
  simp [eqToHom_map]

private theorem overlapBaseNaturality
    {D V : Type*} [Category* D] [Category* V] {F G : D ⥤ V}
    (e : F = G) {x y : D} (k : x ⟶ y) :
    eqToHom (Functor.congr_obj e x).symm ≫ F.map k =
      G.map k ≫ eqToHom (Functor.congr_obj e y).symm := by
  subst G
  simp

private theorem overlapClassifiedArrows {S : BigFppfOver B integerBase hZ}
    (P : EtalePresentation B hZ S g n) :
    ∃ (X : Pointed.Family B hZ n) (b : (Over.map S.hom).obj P.R ≅ X.curve.base)
      (asrc atgt : X ⟶ P.marked (Over.mk (𝟙 P.U))),
      b.hom ≫ asrc.val.baseMap = (Over.map S.hom).map P.source ≫
        eqToHom (Functor.congr_obj P.family_over (Over.mk (𝟙 P.U))).symm ∧
      b.hom ≫ atgt.val.baseMap = (Over.map S.hom).map P.target ≫
        eqToHom (Functor.congr_obj P.family_over (Over.mk (𝟙 P.U))).symm := by
  let Q := Stack.quotientStack P.realization
  let p := (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p
  let z : (Stack.fibredCategory B S.left.1 S.left.2 P.realization.arrows.obj).val.obj :=
    ⟨P.R, ⟨𝟙 P.R⟩⟩
  let α := Stack.quotientStackTwoArrow P.realization
  let arrow (s t : P.R ⟶ P.U) : Prop :=
    ∃ m : P.toStable.toFunctor.obj (Over.mk s) ⟶ P.toStable.toFunctor.obj (Over.mk t),
      p.IsHomLift (𝟙 P.R) m
  have hh : arrow ((𝟙 P.R) ≫ P.source) ((𝟙 P.R) ≫ P.target) := by
    refine ⟨P.presents.hom.functor.map (α.app z), ?_⟩
    exact (Functor.isHomLift_map_iff_of_comp_eq Q.p p P.presents.hom.functor P.presents.hom.w
      (𝟙 P.R) (α.app z)).2 (α.isHomLift' z)
  have hh' : arrow P.source P.target := by simpa only [Category.id_comp] using hh
  obtain ⟨m, hm⟩ := hh'
  let K := Pointed.markedFamilyOver S g n
  let H := P.toStable.toFunctor ⋙ K
  let c (a : P.R ⟶ P.U) : Over.mk a ⟶ Over.mk (𝟙 P.U) := Over.homMk a (Category.comp_id _)
  let b (a : P.R ⟶ P.U) := eqToIso (Functor.congr_obj P.family_over (Over.mk a)).symm
  let β := K.map m
  have vert : (b P.source).hom ≫ β.val.baseMap = (b P.target).hom :=
    overlapMapOfIdentityLift (p := p) (Over.map S.hom)
      (EtalePresentation.official_family_over S g n) m hm
      (Functor.congr_obj P.family_over (Over.mk P.source))
      (Functor.congr_obj P.family_over (Over.mk P.target))
  have baseCompat (a : P.R ⟶ P.U) : (b a).hom ≫ (H.map (c a)).val.baseMap =
      (Over.map S.hom).map a ≫ eqToHom (Functor.congr_obj P.family_over (Over.mk (𝟙 P.U))).symm :=
    overlapBaseNaturality P.family_over (c a)
  refine ⟨P.marked (Over.mk P.source), b P.source, H.map (c P.source), β ≫ H.map (c P.target),
    baseCompat P.source, ?_⟩
  let k := (H.map (c P.target)).val.baseMap
  exact (Category.assoc (b P.source).hom β.val.baseMap k).symm.trans
    ((congrArg (fun f => f ≫ k) vert).trans (baseCompat P.target))

private theorem overlapTransferSquare {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) [F.Full] [F.Faithful] {P T R U : D} {n : ℕ}
    (a : P ⟶ T) (b : P ⟶ R) (π : T ⟶ U) (s t : R ⟶ U) (m : Fin n → (U ⟶ T))
    (rep : IsPullback (F.map a) (F.map b) (F.map π) (F.map s))
    {X : E} (asrc atgt : X ⟶ F.obj T) (r : X ⟶ F.obj R)
    (hs : IsPullback asrc r (F.map π) (F.map s)) (ht : IsPullback atgt r (F.map π) (F.map t))
    (μ : Fin n → (F.obj R ⟶ X)) (hμ : ∀ i, μ i ≫ r = 𝟙 _)
    (ms : ∀ i, μ i ≫ asrc = F.map s ≫ F.map (m i))
    (mt : ∀ i, μ i ≫ atgt = F.map t ≫ F.map (m i)) :
    ∃ (q : P ⟶ T) (l : Fin n → (R ⟶ P)), IsPullback q b π t ∧
      (∀ i, l i ≫ b = 𝟙 _) ∧ (∀ i, l i ≫ a = s ≫ m i) ∧ (∀ i, l i ≫ q = t ≫ m i) := by
  let e := rep.isoIsPullback _ _ hs
  have ea : e.hom ≫ asrc = F.map a := rep.isoIsPullback_hom_fst _ _ hs
  have eb : e.hom ≫ r = F.map b := rep.isoIsPullback_hom_snd _ _ hs
  let q := F.preimage (e.hom ≫ atgt)
  let l (i : Fin n) := F.preimage (μ i ≫ e.inv)
  have eq₁ : F.map q = e.hom ≫ atgt := F.map_preimage _
  have eq₂ (i : Fin n) : F.map (l i) = μ i ≫ e.inv := F.map_preimage _
  have cart : IsPullback (F.map q) (F.map b) (F.map π) (F.map t) := by
    apply ht.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simpa only [Iso.refl_hom, Category.comp_id] using eq₁.symm
    · simpa only [Iso.refl_hom, Category.comp_id] using eb
    · simp
    · simp
  refine ⟨q, l, IsPullback.of_map_of_faithful F cart, ?_, ?_, ?_⟩
  · intro i
    apply F.map_injective
    simpa only [Functor.map_comp, F.map_id, eq₂, ← eb, Category.assoc,
      Iso.inv_hom_id_assoc] using hμ i
  · intro i
    apply F.map_injective
    simpa only [Functor.map_comp, eq₂, ← ea, Category.assoc, Iso.inv_hom_id_assoc] using ms i
  · intro i
    apply F.map_injective
    simpa only [Functor.map_comp, eq₂, eq₁, Category.assoc, Iso.inv_hom_id_assoc] using mt i

private theorem overlapCurveSquare {S : BigFppfOver B integerBase hZ}
    {A : Atlas B hZ S g n} (C : A.CurveModel) :
    ∃ (Z : Scheme.{0}) (ρ : Z ⟶ A.groupoid.arrows.left) (qs qt : Z ⟶ C.total.left.1)
      (m : Fin n → (A.groupoid.arrows.left ⟶ Z)),
      IsPullback qs ρ C.π A.groupoid.source.left ∧ IsPullback qt ρ C.π A.groupoid.target.left ∧
      (∀ i, m i ≫ ρ = 𝟙 _) ∧ (∀ i, m i ≫ qs = A.groupoid.source.left ≫ C.mark i) ∧
      (∀ i, m i ≫ qt = A.groupoid.target.left ≫ C.mark i) := by
  let P := A.presentation
  let R := (Over.map S.hom).obj P.R
  let s : R ⟶ A.absoluteChart := (Over.map S.hom).map P.source
  let t : R ⟶ A.absoluteChart := (Over.map S.hom).map P.target
  let F := schemeSpaceFunctor B integerBase hZ
  obtain ⟨X, b, fs, ft, hs, ht⟩ := overlapClassifiedArrows P
  let bu : A.absoluteChart ≅ A.family.curve.base := eqToIso A.family_base.symm
  let e := F.mapIso b
  let r : X.curve.total ⟶ F.obj R := X.curve.toBase ≫ e.inv
  let q (a : X ⟶ A.family) := a.val.totalMap ≫ C.represents.inv
  let μ (i : Fin n) := e.hom ≫ X.mark i
  have mapped (a : X ⟶ A.family) (j : R ⟶ A.absoluteChart)
      (w : b.hom ≫ a.val.baseMap = j ≫ bu.hom) :
      F.map b.hom ≫ F.map a.val.baseMap = F.map j ≫ F.map bu.hom :=
    (F.map_comp _ _).symm.trans ((congrArg F.map w).trans (F.map_comp _ _))
  have square (a : X ⟶ A.family) (j : R ⟶ A.absoluteChart)
      (w : b.hom ≫ a.val.baseMap = j ≫ bu.hom) :
      IsPullback (q a) r (F.map C.projection) (F.map j) := by
    apply a.val.cartesian.of_iso' (Iso.refl _) C.represents e (F.mapIso bu)
    · exact (Category.id_comp a.val.totalMap).trans (C.represents.comp_inv_eq.mp rfl)
    · exact (Category.id_comp X.curve.toBase).trans (e.comp_inv_eq.mp rfl)
    · exact C.over_base
    · exact mapped a j w
  have mOver (i : Fin n) : μ i ≫ r = 𝟙 _ := by
    have hsec : X.mark i ≫ r = e.inv :=
      (Category.assoc (X.mark i) X.curve.toBase e.inv).symm.trans
        ((eq_whisker (X.section_comp i) e.inv).trans (Category.id_comp e.inv))
    exact (Category.assoc e.hom (X.mark i) r).trans
      ((whisker_eq e.hom hsec).trans e.hom_inv_id)
  have mProj (a : X ⟶ A.family) (j : R ⟶ A.absoluteChart)
      (w : b.hom ≫ a.val.baseMap = j ≫ bu.hom) (i : Fin n) :
      μ i ≫ q a = F.map j ≫ F.map (C.sectionMap i) := by
    have hmark : μ i ≫ a.val.totalMap = F.map j ≫ F.map bu.hom ≫ A.family.mark i := by
      calc
        _ = e.hom ≫ X.mark i ≫ a.val.totalMap := Category.assoc _ _ _
        _ = e.hom ≫ F.map a.val.baseMap ≫ A.family.mark i :=
          whisker_eq e.hom (a.property i)
        _ = (F.map b.hom ≫ F.map a.val.baseMap) ≫ A.family.mark i :=
          (Category.assoc _ _ _).symm
        _ = (F.map j ≫ F.map bu.hom) ≫ A.family.mark i :=
          eq_whisker (mapped a j w) (A.family.mark i)
        _ = _ := Category.assoc _ _ _
    have hsection : F.map (C.sectionMap i) ≫ C.represents.hom =
        F.map bu.hom ≫ A.family.mark i := C.marks_agree i
    have hcomp : μ i ≫ a.val.totalMap =
        (F.map j ≫ F.map (C.sectionMap i)) ≫ C.represents.hom :=
      hmark.trans ((whisker_eq (F.map j) hsection.symm).trans
        (Category.assoc (F.map j) (F.map (C.sectionMap i)) C.represents.hom).symm)
    exact (Category.assoc (μ i) a.val.totalMap C.represents.inv).symm.trans
      (C.represents.comp_inv_eq.mpr hcomp)
  let a := pullback.fst C.projection s
  let b' := pullback.snd C.projection s
  have rep : IsPullback (F.map a) (F.map b') (F.map C.projection) (F.map s) :=
    isPullback_schemeSpaceMap_iff.mpr (IsPullback.of_hasPullback C.projection s)
  obtain ⟨qt, μ', cart, ov, ms, mt⟩ := overlapTransferSquare F a b' C.projection s t
    C.sectionMap rep (q fs) (q ft) r (square fs s hs) (square ft t ht) μ mOver
    (mProj fs s hs) (mProj ft t ht)
  let L := BigFppfOver.toScheme B integerBase hZ
  let _ := Space.preservesLimitsOfShape_walkingCospan_toScheme B integerBase hZ
  refine ⟨L.obj (pullback C.projection s), L.map b', L.map a, L.map qt, fun i => L.map (μ' i),
    (IsPullback.of_hasPullback C.projection s).map L, cart.map L, ?_, ?_, ?_⟩
  · intro i
    exact (L.map_comp _ _).symm.trans ((congrArg L.map (ov i)).trans (L.map_id _))
  · intro i
    exact (L.map_comp _ _).symm.trans ((congrArg L.map (ms i)).trans (L.map_comp _ _))
  · intro i
    exact (L.map_comp _ _).symm.trans ((congrArg L.map (mt i)).trans (L.map_comp _ _))

end OverlapFamily

section OverlapComparison

open Stacks.Divisors

/-- Present either of the two overlap maps by an actual map of ordered tuples.
The equality of divisors also covers the transport in the target projection. -/
private theorem overlapChartSquare {R U : Scheme.{0}} [IsLocallyNoetherian R]
    [IsLocallyNoetherian U] (a : R ⟶ U) [Etale a] (D : U.IdealSheafData)
    (E : R.IdealSheafData) (he : E = D.comap a) :
    ∃ (b : divisorNormalizationScheme E ⟶ divisorNormalizationScheme D)
      (sq : IsPullback (BoundaryComplex.normalizationToAmbient E) b a
        (BoundaryComplex.normalizationToAmbient D)),
      eqToHom (congrArg (fun H : R.IdealSheafData =>
        BoundaryComplex.ofNormalization (BoundaryComplex.normalizationToAmbient H)) he) ≫
        BoundaryComplex.etaleChartMap a D = BoundaryComplex.mapOfPullback sq := by
  subst E
  let sq := (isPullback_comapNormalizationMap a D).flip.paste_horiz
    (isPullback_comapSubschemeMap a D)
  exact ⟨comapNormalizationMap a D, sq, Category.id_comp _⟩

/-- Local quasi-finiteness passes to the map on equal-length tuples. -/
private theorem overlapPowerQuasiFinite {W R D U : Scheme.{0}}
    {δ : W ⟶ R} {ν : D ⟶ U} {a : R ⟶ U} {b : W ⟶ D}
    (sq : IsPullback δ b a ν) [IsFinite ν] [Etale a] (k : ℕ) :
    LocallyQuasiFinite (BoundaryComplex.powerMap sq (Function.Embedding.refl (Fin k))) := by
  let _ : IsFinite δ := MorphismProperty.of_isPullback (P := @IsFinite) sq.flip
    (inferInstanceAs (IsFinite ν))
  let q := BoundaryComplex.powerMap sq (Function.Embedding.refl (Fin k))
  let _ : IsFinite (BoundaryComplex.base δ k) := branchPower_finite δ k
  let _ : LocallyQuasiFinite (BoundaryComplex.base δ k) :=
    AlgebraicGeometry.instLocallyQuasiFiniteOfIsFinite _
  let _ : LocallyQuasiFinite a := (locallyQuasiFinite_of_etale a).2
  have w : q ≫ BoundaryComplex.base ν k = BoundaryComplex.base δ k ≫ a :=
    WidePullback.lift_base ..
  let _ : LocallyQuasiFinite (q ≫ BoundaryComplex.base ν k) := by
    rw [w]
    exact MorphismProperty.comp_mem (@LocallyQuasiFinite) _ _ ‹_› ‹_›
  exact LocallyQuasiFinite.of_comp q (BoundaryComplex.base ν k)

private abbrev overlapField {T : Scheme.{0}} (r : T) := AlgebraicClosure (T.residueField r)

private def overlapPoint {T : Scheme.{0}} (r : T) : Spec (.of (overlapField r)) ⟶ T :=
  Spec.map (CommRingCat.ofHom (algebraMap (T.residueField r) (overlapField r))) ≫
    T.fromSpecResidueField r

/-- Compare the chosen geometric points, including at nonclosed points. -/
private theorem overlapPoint_map {T V : Scheme.{0}} (q : T ⟶ V) [LocallyQuasiFinite q]
    (r : T) :
    ∃ e : overlapField (q r) ≃+* overlapField r,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ overlapPoint (q r) =
        overlapPoint r ≫ q := by
  obtain ⟨e, he⟩ := finiteClosureEquiv (q.residueFieldMap r).hom
    (residueField_finite_of_locallyQuasiFinite q r)
  refine ⟨e, ?_⟩
  let a := CommRingCat.ofHom (algebraMap (T.residueField r) (overlapField r))
  let b := CommRingCat.ofHom (algebraMap (V.residueField (q r)) (overlapField (q r)))
  let m := CommRingCat.ofHom e.toRingHom
  let t := V.fromSpecResidueField (q r)
  have w : b ≫ m = q.residueFieldMap r ≫ a := CommRingCat.hom_ext he
  calc
    _ = (Spec.map m ≫ Spec.map b) ≫ t := (Category.assoc _ _ t).symm
    _ = Spec.map (b ≫ m) ≫ t := congrArg (· ≫ t) (Spec.map_comp b m).symm
    _ = Spec.map (q.residueFieldMap r ≫ a) ≫ t := congrArg (fun k => Spec.map k ≫ t) w
    _ = _ := (congrArg (· ≫ t) (Spec.map_comp (q.residueFieldMap r) a)).trans
      ((Category.assoc _ _ t).trans ((congrArg (Spec.map a ≫ ·)
        (q.SpecMap_residueFieldMap_fromSpecResidueField r)).trans (Category.assoc _ _ _).symm))

/-- The reduced nodal locus commutes with étale base change. -/
private theorem overlapNodalSquare {Z X R U : Scheme.{0}}
    {q : Z ⟶ X} {ρ : Z ⟶ R} {π : X ⟶ U} {a : R ⟶ U}
    [LocallyOfFinitePresentation π] [LocallyOfFinitePresentation ρ] [Etale a]
    (sq : IsPullback q ρ π a) :
    ∃ j, IsPullback j (nodalIdeal ρ).subschemeι (nodalIdeal π).subschemeι q := by
  let _ : Etale q := MorphismProperty.of_isPullback (P := @Etale) sq.flip
    (inferInstanceAs (Etale a))
  have eqIdeal : (nodalIdeal π).comap q = nodalIdeal ρ := by
    apply Scheme.IdealSheafData.comap_vanishingIdeal_of_etale
    change (ρ.smoothLocus : Set Z)ᶜ = q ⁻¹' (π.smoothLocus : Set X)ᶜ
    rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq
      (Or.inr (inferInstanceAs (Flat a)))] ; rfl
  rw [← eqIdeal]
  exact ⟨_, (isPullback_comapSubschemeMap q (nodalIdeal π)).flip⟩

/-- A branch determines the same section of the relative node locus for the
two descriptions of the overlap family. Uniqueness of the normalization lift
is used before passing to individual geometric fibres. -/
private theorem overlapNodeMap {W R Z X U : Scheme.{0}} [IsLocallyNoetherian U] [IsNormal W]
    (D : U.IdealSheafData) {π : X ⟶ U} {ρ : Z ⟶ R} {δ : W ⟶ R}
    {s t : R ⟶ U} [Etale s] [Etale t] {qs qt : Z ⟶ X}
    (ss : IsPullback qs ρ π s) (st : IsPullback qt ρ π t)
    (N : NodeNormalization π (BoundaryComplex.normalizationToAmbient D))
    {bs bt : W ⟶ divisorNormalizationScheme D}
    (hs : IsPullback δ bs s (BoundaryComplex.normalizationToAmbient D))
    (ht : IsPullback δ bt t (BoundaryComplex.normalizationToAmbient D)) :
    ∃ j : W ⟶ Z, j ≫ ρ = δ ∧ j ≫ qs = bs ≫ N.node ∧ j ≫ qt = bt ≫ N.node := by
  let _ : LocallyOfFinitePresentation π := N.lfp
  let _ : LocallyOfFinitePresentation ρ := MorphismProperty.of_isPullback
    (P := @LocallyOfFinitePresentation) ss N.lfp
  obtain ⟨us, hus⟩ := overlapNodalSquare ss
  obtain ⟨ut, hut⟩ := overlapNodalSquare st
  let ix := (nodalIdeal π).subschemeι
  let iz := (nodalIdeal ρ).subschemeι
  have ps := hus.paste_vert ss
  have pt := hut.paste_vert st
  have ws : (bs ≫ N.identifies.hom) ≫ (ix ≫ π) = δ ≫ s := by
    rw [Category.assoc, N.over_chart]
    exact hs.w.symm
  let k := ps.lift (bs ≫ N.identifies.hom) δ ws
  have ks : k ≫ us = bs ≫ N.identifies.hom := ps.lift_fst ..
  have kr : k ≫ (iz ≫ ρ) = δ := ps.lift_snd ..
  let c := k ≫ ut
  have wc : c ≫ (ix ≫ π) = δ ≫ t := by
    change (k ≫ ut) ≫ (ix ≫ π) = _
    rw [Category.assoc, pt.w, ← Category.assoc k, kr]
  have back : N.identifies.inv ≫ BoundaryComplex.normalizationToAmbient D = ix ≫ π :=
    (Iso.inv_comp_eq N.identifies).mpr N.over_chart.symm
  have unique : c ≫ N.identifies.inv = bt := by
    apply LocalBranches.normalizedBranchMap_unique D t δ ht.flip
    exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) back).trans wc)
  have kt : k ≫ ut = bt ≫ N.identifies.hom := by
    rw [← unique]
    simp [c, Category.assoc]
  refine ⟨k ≫ iz, (Category.assoc _ _ _).trans kr, ?_, ?_⟩
  · change (k ≫ iz) ≫ qs = bs ≫ N.identifies.hom ≫ ix
    rw [Category.assoc, ← hus.w, ← Category.assoc k, ks, Category.assoc]
  · change (k ≫ iz) ≫ qt = bt ≫ N.identifies.hom ≫ ix
    rw [Category.assoc, ← hut.w, ← Category.assoc k, kt, Category.assoc]

/-- Read an overlap tuple in one chart, recording its base and each normalized
branch after extending the residue-field map to algebraic closures. -/
private theorem overlapTupleImage {W R D U : Scheme.{0}}
    {δ : W ⟶ R} {ν : D ⟶ U} {a : R ⟶ U} {b : W ⟶ D}
    [IsFinite ν] [Etale a] (sq : IsPullback δ b a ν) (I : Labelsᵒᵖ)
    (r : BoundaryComplex.OrderedBranches δ I.unop.card) :
    ∃ (x : BoundaryComplex.OrderedBranches ν I.unop.card)
      (φ : overlapField x.val ≃+* overlapField r.val),
      (BoundaryComplex.mapOfPullback sq).app I (ConnectedComponents.mk r) =
        ConnectedComponents.mk x ∧
      let l := Spec.map (CommRingCat.ofHom φ.toRingHom)
      (l ≫ overlapPoint x.val ≫ BoundaryComplex.base ν I.unop.card =
        (overlapPoint r.val ≫ BoundaryComplex.base δ I.unop.card) ≫ a) ∧
      ∀ i : Fin I.unop.card,
        l ≫ overlapPoint x.val ≫ BoundaryComplex.coord ν i =
          (overlapPoint r.val ≫ BoundaryComplex.coord δ i) ≫ b := by
  let q := BoundaryComplex.powerMap sq (Function.Embedding.refl (Fin I.unop.card))
  let x := BoundaryComplex.tupleMap sq (Function.Embedding.refl (Fin I.unop.card)) r
  let _ : LocallyQuasiFinite q := overlapPowerQuasiFinite sq I.unop.card
  obtain ⟨φ, hφ⟩ := overlapPoint_map q r.val
  have pointSq : CommSq (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (overlapPoint r.val) (overlapPoint (q r.val)) q := ⟨hφ⟩
  refine ⟨x, φ, rfl, ?_, ?_⟩
  · have baseSq : CommSq q (BoundaryComplex.base δ I.unop.card)
        (BoundaryComplex.base ν I.unop.card) a := ⟨WidePullback.lift_base ..⟩
    exact (pointSq.vert_comp baseSq).w
  · intro i
    have coordSq : CommSq q (BoundaryComplex.coord δ i) (BoundaryComplex.coord ν i) b :=
      ⟨WidePullback.lift_π ..⟩
    exact (pointSq.vert_comp coordSq).w

/-- Compare the common geometric fibre with the chart fibre; both projections
are recorded so sections can be compared by pullback extensionality. -/
private theorem overlapFibreSquare {T S R U Z X : Scheme.{0}}
    {w : T ⟶ R} {v : S ⟶ U} {a : R ⟶ U} {ρ : Z ⟶ R} {π : X ⟶ U} {q : Z ⟶ X}
    (sq : IsPullback q ρ π a) (l : T ≅ S) (hl : l.hom ≫ v = w ≫ a) :
    ∃ d : pullback w ρ ≅ pullback v π,
      d.hom ≫ pullback.fst v π = pullback.fst w ρ ≫ l.hom ∧
      d.hom ≫ pullback.snd v π = pullback.snd w ρ ≫ q := by
  have upper := (IsPullback.of_hasPullback w ρ).flip.paste_horiz sq
  have lower : IsPullback (w ≫ a) l.hom (𝟙 U) v :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans hl.symm⟩
  have big : IsPullback (pullback.fst w ρ ≫ l.hom) (pullback.snd w ρ ≫ q) v π := by
    simpa only [Category.comp_id] using (upper.paste_vert lower).flip
  exact ⟨big.isoPullback, big.isoPullback_hom_fst, big.isoPullback_hom_snd⟩

/-- A common section agrees in the two geometric fibres, on underlying points. -/
private theorem overlapSectionPoint {K L M : Type} [Field K] [Field L] [Field M]
    {R U Z X : Scheme.{0}} {w : Spec (.of M) ⟶ R} {ρ : Z ⟶ R} {π : X ⟶ U}
    {vx : Spec (.of K) ⟶ U} {vy : Spec (.of L) ⟶ U}
    {qs qt : Z ⟶ X} {ls : Spec (.of M) ⟶ Spec (.of K)} {lt : Spec (.of M) ⟶ Spec (.of L)}
    (ds : pullback w ρ ≅ pullback vx π) (dt : pullback w ρ ≅ pullback vy π)
    (df₀ : ds.hom ≫ pullback.fst vx π = pullback.fst w ρ ≫ ls)
    (df₁ : dt.hom ≫ pullback.fst vy π = pullback.fst w ρ ≫ lt)
    (dq₀ : ds.hom ≫ pullback.snd vx π = pullback.snd w ρ ≫ qs)
    (dq₁ : dt.hom ≫ pullback.snd vy π = pullback.snd w ρ ≫ qt)
    (sx : Spec (.of K) ⟶ pullback vx π) (sy : Spec (.of L) ⟶ pullback vy π)
    (hx : sx ≫ pullback.fst vx π = 𝟙 _) (hy : sy ≫ pullback.fst vy π = 𝟙 _)
    (k : Spec (.of M) ⟶ Z) (hk : k ≫ ρ = w)
    (hks : k ≫ qs = ls ≫ sx ≫ pullback.snd vx π)
    (hkt : k ≫ qt = lt ≫ sy ≫ pullback.snd vy π) :
    (ds.symm ≪≫ dt).hom (sx default) = sy default := by
  let f := pullback.lift (𝟙 _) k ((Category.id_comp w).trans hk.symm)
  have fs : f ≫ ds.hom = ls ≫ sx := by
    apply pullback.hom_ext
    · simp only [Category.assoc, df₀, f, pullback.lift_fst_assoc, hx,
        Category.comp_id, Category.id_comp]
    · simpa only [Category.assoc, dq₀, f, pullback.lift_snd_assoc] using hks
  have ft : f ≫ dt.hom = lt ≫ sy := by
    apply pullback.hom_ext
    · simp only [Category.assoc, df₁, f, pullback.lift_fst_assoc, hy,
        Category.comp_id, Category.id_comp]
    · simpa only [Category.assoc, dq₁, f, pullback.lift_snd_assoc] using hkt
  have pair : (ls ≫ sx) ≫ (ds.symm ≪≫ dt).hom = lt ≫ sy := by
    rw [← fs, ← ft]
    simp [Category.assoc]
  simpa only [Scheme.Hom.comp_apply, Subsingleton.elim (ls default) default,
    Subsingleton.elim (lt default) default] using
    congrArg (fun e : Spec (.of M) ⟶ pullback vy π => e default) pair

/-- Two geometric tuples related by a section-preserving fibre isomorphism
have the same labelled graph up to renumbering. -/
private theorem overlapGraphOfIso {I : Labelsᵒᵖ} (x y : A.Tuple I)
    (φ : TupleField y ≃+* TupleField x) (d : C.fibre x ≅ C.fibre y)
    (df : d.hom ≫ C.fibreMap y = C.fibreMap x ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    (marks : ∀ i, d.hom (C.fibreMark x i default) = C.fibreMark y i default)
    (nodes : ∀ i, d.hom (C.fibreNode (C.nodeNormalization h) x i default) =
      C.fibreNode (C.nodeNormalization h) y i default) :
    DeltaGN.Contracts (C.markedGraph h I x) (C.markedGraph h I y) := by
  let F := Classical.choose (C.exists_stableNumbering h I x)
  let G := Classical.choose (C.exists_stableNumbering h I y)
  let _ : IsProper (C.fibreMap y) := (tupleFibreFacts C y).proper
  let _ : LocallyOfFiniteType (C.fibreMap y) := IsProper.toLocallyOfFiniteType
  let _ : LocallyOfFinitePresentation (C.fibreMap x) :=
    locallyOfFinitePresentation (tupleFibreFacts C x).relNodal.1.1
  let _ : LocallyOfFinitePresentation (C.fibreMap y) :=
    locallyOfFinitePresentation (tupleFibreFacts C y).relNodal.1.1
  exact numberedContractsOfIso F G (Classical.choose_spec (C.exists_stableNumbering h I x))
    (Classical.choose_spec (C.exists_stableNumbering h I y))
    (isFinite_normalizationOverField (TupleField y) (C.fibreMap y)) φ d df marks nodes

/-- The two projections of an overlap tuple have isomorphic labelled geometric fibres. -/
theorem overlap_contraction (I : Labelsᵒᵖ)
    (r : (BoundaryComplex.branchSpaces A.overlapMap).obj I) :
    ∃ x y : A.Tuple I,
      A.sourceMap.app I (ConnectedComponents.mk r) = ConnectedComponents.mk x ∧
      A.targetMap.app I (ConnectedComponents.mk r) = ConnectedComponents.mk y ∧
      DeltaGN.Contracts (C.markedGraph h I x) (C.markedGraph h I y) := by
  let s := A.groupoid.source.left
  let t := A.groupoid.target.left
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : Etale s := A.etaleSource
  let _ : Etale t := A.etaleTarget
  let _ : IsLocallyNoetherian A.groupoid.arrows.left := LocallyOfFiniteType.isLocallyNoetherian s
  let E := A.divisor.comap s
  let _ : IsFinite A.branchMap := by
    first
    | exact finiteBranchMap_for_restriction C h
  let _ : IsNormal (divisorNormalizationScheme E) :=
    Scheme.isNormal_normalizationScheme E.subscheme _
  obtain ⟨bs, hs, es⟩ := overlapChartSquare s A.divisor E rfl
  obtain ⟨bt, ht, et⟩ := overlapChartSquare t A.divisor E A.invariant.symm
  have sm : A.sourceMap = BoundaryComplex.mapOfPullback hs :=
    (Category.id_comp A.sourceMap).symm.trans es
  have tm : A.targetMap = BoundaryComplex.mapOfPullback ht := et
  obtain ⟨x, φs, hx, bx, cx⟩ := overlapTupleImage hs I r
  obtain ⟨y, φt, hy, by', cy⟩ := overlapTupleImage ht I r
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [sm]
    exact hx
  · rw [tm]
    exact hy
  obtain ⟨Z, ρ, qs, qt, m, ss, st, mover, ms, mt⟩ := overlapCurveSquare C
  let N := C.nodeNormalization h
  obtain ⟨j, jover, js, jt⟩ := overlapNodeMap A.divisor ss st N hs ht
  let w := overlapPoint r.val ≫ BoundaryComplex.base A.overlapMap I.unop.card
  let ls := Spec.map (CommRingCat.ofHom φs.toRingHom)
  let lt := Spec.map (CommRingCat.ofHom φt.toRingHom)
  let _ : IsIso ls := inferInstanceAs (IsIso (Spec.map φs.toCommRingCatIso.hom))
  let _ : IsIso lt := inferInstanceAs (IsIso (Spec.map φt.toCommRingCatIso.hom))
  have bxs : ls ≫ basePoint (A := A) x = w ≫ s := bx
  have byt : lt ≫ basePoint (A := A) y = w ≫ t := by'
  obtain ⟨ds, dfs, dqs⟩ := overlapFibreSquare ss (asIso ls) bxs
  obtain ⟨dt, dft, dqt⟩ := overlapFibreSquare st (asIso lt) byt
  let φ : TupleField (A := A) y ≃+* TupleField (A := A) x := φt.trans φs.symm
  let l := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have fields : ls ≫ l = lt := by
    change Spec.map (CommRingCat.ofHom φs.toRingHom) ≫
      Spec.map (CommRingCat.ofHom φ.toRingHom) = Spec.map (CommRingCat.ofHom φt.toRingHom)
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => φs.apply_symm_apply (φt a)
  apply overlapGraphOfIso C h x y φ (ds.symm ≪≫ dt)
  · apply (cancel_epi ds.hom).1
    change ds.hom ≫ (ds.inv ≫ dt.hom) ≫ C.fibreMap y =
      ds.hom ≫ C.fibreMap x ≫ l
    calc
      _ = dt.hom ≫ C.fibreMap y := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = pullback.fst w ρ ≫ lt := dft
      _ = (pullback.fst w ρ ≫ ls) ≫ l := by rw [Category.assoc, fields]
      _ = _ := (eq_whisker dfs.symm l).trans (Category.assoc ds.hom (C.fibreMap x) l)
  · intro i
    apply overlapSectionPoint ds dt dfs dft dqs dqt (C.fibreMark x i) (C.fibreMark y i)
      (C.fibreMark_over x i) (C.fibreMark_over y i) (w ≫ m i)
    · rw [Category.assoc, mover, Category.comp_id]
    · have baseSq : CommSq ls w (basePoint (A := A) x) s := ⟨bxs⟩
      have markSq : CommSq s (m i) (C.mark i) qs := ⟨(ms i).symm⟩
      have proj : C.fibreMark x i ≫ pullback.snd (basePoint x) C.π =
          basePoint x ≫ C.mark i := pullback.lift_snd ..
      exact (baseSq.vert_comp markSq).w.symm.trans (whisker_eq ls proj.symm)
    · have baseSq : CommSq lt w (basePoint (A := A) y) t := ⟨byt⟩
      have markSq : CommSq t (m i) (C.mark i) qt := ⟨(mt i).symm⟩
      have proj : C.fibreMark y i ≫ pullback.snd (basePoint y) C.π =
          basePoint y ≫ C.mark i := pullback.lift_snd ..
      exact (baseSq.vert_comp markSq).w.symm.trans (whisker_eq lt proj.symm)
  · intro i
    let c := overlapPoint r.val ≫ BoundaryComplex.coord A.overlapMap i
    apply overlapSectionPoint ds dt dfs dft dqs dqt (C.fibreNode N x i) (C.fibreNode N y i)
      (C.fibreNode_over N x i) (C.fibreNode_over N y i) (c ≫ j)
    · change (c ≫ j) ≫ ρ = w
      rw [Category.assoc, jover]
      exact (Category.assoc _ _ _).trans
        (congrArg (overlapPoint r.val ≫ ·) (WidePullback.π_arrow _ i))
    · let v := tuplePoint (A := A) x ≫ BoundaryComplex.coord A.branchMap i
      have coordSq : CommSq ls c v bs := ⟨cx i⟩
      have nodeSq : CommSq bs j N.node qs := ⟨js.symm⟩
      have proj : C.fibreNode N x i ≫ pullback.snd (basePoint x) C.π =
          v ≫ N.node := pullback.lift_snd ..
      exact (coordSq.vert_comp nodeSq).w.symm.trans (whisker_eq ls proj.symm)
    · let v := tuplePoint (A := A) y ≫ BoundaryComplex.coord A.branchMap i
      have coordSq : CommSq lt c v bt := ⟨cy i⟩
      have nodeSq : CommSq bt j N.node qt := ⟨jt.symm⟩
      have proj : C.fibreNode N y i ≫ pullback.snd (basePoint y) C.π =
          v ≫ N.node := pullback.lift_snd ..
      exact (coordSq.vert_comp nodeSq).w.symm.trans (whisker_eq lt proj.symm)

end OverlapComparison


/-- Passing to the graph quotient turns local contractions into local constancy. -/
def chartValue (I : Labelsᵒᵖ) :
    LocallyConstant (A.Tuple I) ((DeltaGN g n h).obj I) :=
  ⟨fun x => Quot.mk _ (C.markedGraph h I x), by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    obtain ⟨V, hv, hx, hy⟩ := C.local_contractions h I x
    exact ⟨V, hv, hx, fun y hmem => (Quot.sound (hy y hmem)).symm⟩⟩

def chartMap : BoundaryComplex.ofNormalization A.branchMap ⟶ DeltaGN g n h where
  app I := ↾(DeltaG.onComponents (C.chartValue h I))
  naturality {I J} u := by
    ext z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    exact (Quot.sound (C.restrict_contraction h u x)).symm

@[simp] theorem chartMap_mk (I : Labelsᵒᵖ) (x : A.Tuple I) :
    (C.chartMap h).app I (ConnectedComponents.mk x) = Quot.mk _ (C.markedGraph h I x) := rfl

private theorem agree_on_components_of_lifts
    {R X Y M : Type*} [TopologicalSpace R] {rel : M → M → Prop}
    (s t : ConnectedComponents R → Y) (f : Y → Quot rel)
    (point : X → Y) (graph : X → M)
    (eval : ∀ x, f (point x) = Quot.mk rel (graph x))
    (lift : ∀ r : R, ∃ x y, s (ConnectedComponents.mk r) = point x ∧
      t (ConnectedComponents.mk r) = point y ∧ rel (graph x) (graph y)) :
    ∀ z, f (s z) = f (t z) := by
  intro z
  obtain ⟨r, rfl⟩ := ConnectedComponents.surjective_coe z
  obtain ⟨x, y, hx, hy, hxy⟩ := lift r
  rw [hx, hy, eval, eval]
  exact Quot.sound hxy

private theorem comp_eq_of_app_eq
    {J : Type*} [Category J] {F G H : J ⥤ Type _}
    (s t : F ⟶ G) (f : G ⟶ H)
    (w : ∀ (I : J) (x : F.obj I),
      f.app I (s.app I x) = f.app I (t.app I x)) :
    s ≫ f = t ≫ f := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  exact w I

theorem chartMap_agrees : A.sourceMap ≫ C.chartMap h = A.targetMap ≫ C.chartMap h :=
  comp_eq_of_app_eq A.sourceMap A.targetMap (C.chartMap h) (fun I =>
    agree_on_components_of_lifts
      (R := (BoundaryComplex.branchSpaces A.overlapMap).obj I)
      (X := A.Tuple I)
      (Y := ConnectedComponents (A.Tuple I))
      (rel := @DeltaGN.Contracts g n I.unop.card)
      (fun z => A.sourceMap.app I z)
      (fun z => A.targetMap.app I z)
      (fun z => (C.chartMap h).app I z)
      ConnectedComponents.mk
      (C.markedGraph h I)
      (C.chartMap_mk h I)
      (C.overlap_contraction h I))


/-- The forward comparison from the boundary complex on this atlas. -/
def toDeltaGN : A.boundary ⟶ DeltaGN g n h :=
  coequalizer.desc (C.chartMap h) (C.chartMap_agrees h)

end Atlas.CurveModel

namespace Atlas

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g n : ℕ} (A : Atlas B hZ S g n)

def tupleClass (I : Labelsᵒᵖ) (x : A.Tuple I) : A.boundary.obj I :=
  (coequalizer.π A.sourceMap A.targetMap).app I (ConnectedComponents.mk x)

end Atlas

namespace Atlas

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  (A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n)

/-- Evaluation of the comparison on the boundary class of an ordered tuple. -/
@[simp] theorem toDeltaGN_on_tuple (C : A.CurveModel) (h : DeltaGN.StableRange g n)
    (I : Labelsᵒᵖ) (x : A.Tuple I) :
    (C.toDeltaGN h).app I (A.tupleClass I x) = Quot.mk _ (C.markedGraph h I x) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (coequalizer.π_desc (C.chartMap h) (C.chartMap_agrees h)) I)
    (ConnectedComponents.mk x)

theorem toDeltaGN_unique (C : A.CurveModel) (h : DeltaGN.StableRange g n)
    (q : A.boundary ⟶ DeltaGN g n h)
    (hq : ∀ I (x : A.Tuple I), q.app I (A.tupleClass I x) = Quot.mk _ (C.markedGraph h I x)) :
    q = C.toDeltaGN h := by
  apply coequalizer.hom_ext (f := A.sourceMap) (g := A.targetMap)
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
  exact (hq I x).trans (A.toDeltaGN_on_tuple C h I x).symm

end Atlas

/-- Specialize the chartwise comparison to the constructed zero-mark complex atlas.
For arbitrary `n`, `Atlas.CurveModel.toDeltaGN` is the comparison on a given atlas. -/
def boundaryToDeltaGNZero (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (g : ℕ) (h : DeltaGN.StableRange g 0) :
    (complexChartZero B hZ hC g h).1.boundary ⟶ DeltaGN g 0 h :=
  (complexChartZero B hZ hC g h).2.toDeltaGN h

end Moduli.Curves.PointedBoundary

end
