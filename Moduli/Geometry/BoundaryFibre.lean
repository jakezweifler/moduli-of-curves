module

public import Moduli.Curves.PointedPresentation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.RegularGerm

/-!
# Geometric fibres of the pointed boundary chart

An ordered tuple determines a geometric fibre, its marked points, and selected nodes.
The normalized boundary identifies the selected nodes in the chart family.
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
def globalNodeModel : Model A.presentation.chartObject where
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

/-- The normalized boundary is finite over the chart. -/
theorem finite_branchMap (C : A.CurveModel) (h : DeltaGN.StableRange g n) :
    IsFinite A.branchMap := by
  let Q := globalNodeModel C
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : IsReduced A.divisor.subscheme := A.reduced
  let _ : IsProper C.π := Q.proper
  let _ : LocallyOfFinitePresentation C.π := Q.locallyFP
  exact finiteNormalization_of_transverse C.π Q.nodal A.divisor
    (nodeImage_eq_support C h) (transverseNodeCharts C h)

end

section FibreGeometry

open LocalBranches PointedFamilyBoundary DeltaG
open Moduli.Curves.StablePair

attribute [local instance] Space.pointTopology

/-- Geometric properties used to number the components and nodes of a tuple fibre. -/
structure NumberingFibreFacts {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) (g : ℕ) : Prop where
  proper : IsProper f
  relNodal : IsAtWorstNodalOfRelativeDimensionOne f
  constants : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop)
  dimension : topologicalKrullDim X = 1
  nodal : letI : X.Over (Spec (.of K)) := ⟨f⟩
          Stacks.Curves.HasAtWorstNodalSingularities K X
  genus_eq : genus f = g

/-- The geometric fibre of the chart at a branch tuple has genus `g` and is proper and nodal. -/
theorem tupleFibreFacts {I : Labelsᵒᵖ} (x : A.Tuple I) :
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

end FibreGeometry

end Atlas.CurveModel
end Moduli.Curves.PointedBoundary

end
