module

public import Moduli.Curves.PointedPresentation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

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

/-- The normalized boundary identifies over the atlas with the nodal locus of its curve.
This is the geometric branch–node theorem, étale locally given by xy = t. -/
theorem exists_nodeNormalization (h : DeltaGN.StableRange g n) :
    Nonempty (NodeNormalization C.π A.branchMap) := by
  sorry

def nodeNormalization (h : DeltaGN.StableRange g n) :=
  Classical.choice (C.exists_nodeNormalization h)

/-- Enumerate the components and nodes of the stable geometric fibre and prove its genus
and pointed vertex stability. Smooth marked sections each lift to one component. -/
theorem exists_stableNumbering (I : Labelsᵒᵖ) (x : A.Tuple I) :
    ∃ F : FibreNumbering (C.fibreMap x) (fun i => C.fibreMark x i default)
      (fun i => C.fibreNode (C.nodeNormalization h) x i default), F.StableOfGenus g := by
  sorry

def markedGraph (I : Labelsᵒᵖ) (x : A.Tuple I) : DeltaGN.Marked g n I.unop.card :=
  (Classical.choose (C.exists_stableNumbering h I x)).marked
    (Classical.choose_spec (C.exists_stableNumbering h I x))

/-- Near a tuple only unselected nodes can smooth. All marking labels survive.
The finite enumerations can change, which is allowed by `Contracts`. -/
theorem local_contractions (I : Labelsᵒᵖ) (x : A.Tuple I) :
    ∃ V : Set (A.Tuple I), IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, DeltaGN.Contracts (C.markedGraph h I x) (C.markedGraph h I y) := by
  sorry

/-- Forgetting or permuting branches computes the same marked curve after a change of
geometric field and numbering. All curve markings retain their original labels. -/
theorem restrict_contraction {I J : Labelsᵒᵖ} (u : I ⟶ J) (x : A.Tuple I) :
    DeltaGN.Contracts (DeltaGN.Marked.restrict u.unop (C.markedGraph h I x))
      (C.markedGraph h J (((BoundaryComplex.branchSpaces A.branchMap).map u) x)) := by
  sorry

/-- The two projections of an overlap tuple give isomorphic pointed geometric curves,
with matching labelled nodes. Express their equality by a graph contraction. -/
theorem overlap_contraction (I : Labelsᵒᵖ)
    (r : (BoundaryComplex.branchSpaces A.overlapMap).obj I) :
    ∃ x y : A.Tuple I,
      A.sourceMap.app I (ConnectedComponents.mk r) = ConnectedComponents.mk x ∧
      A.targetMap.app I (ConnectedComponents.mk r) = ConnectedComponents.mk y ∧
      DeltaGN.Contracts (C.markedGraph h I x) (C.markedGraph h I y) := by
  sorry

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

theorem chartMap_agrees : A.sourceMap ≫ C.chartMap h = A.targetMap ≫ C.chartMap h := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨r, rfl⟩ := ConnectedComponents.surjective_coe z
  obtain ⟨x, y, hx, hy, hxy⟩ := C.overlap_contraction h I r
  let value : ConnectedComponents (A.Tuple I) → (DeltaGN g n h).obj I :=
    fun t => (C.chartMap h).app I t
  exact (congrArg value hx).trans ((C.chartMap_mk h I x).trans
    ((Quot.sound hxy).trans ((C.chartMap_mk h I y).symm.trans (congrArg value hy).symm)))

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
