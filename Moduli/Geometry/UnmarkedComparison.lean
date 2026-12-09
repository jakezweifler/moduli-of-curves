module

public import Moduli.Curves.LocalBranches

/-!
# The unmarked boundary comparison

This specializes the geometric-fibre constructions to the unmarked stable-curve
atlas. Its remaining graph lemmas concern genus, stability, specialization,
restriction of labels, and descent over atlas overlaps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace Moduli.CGP.DeltaG

/-- An isomorphism of marked dual graphs allows reversal of the two flags at
any node. The label condition fixes each selected node individually. -/
structure MarkedIso {g n : ℕ} (M N : Marked g n) where
  vertices : M.graph.graph.Vertex ≃ N.graph.graph.Vertex
  edges : M.graph.graph.Edge ≃ N.graph.graph.Edge
  ends : ∀ e,
    (vertices (M.graph.graph.src e) = N.graph.graph.src (edges e) ∧
      vertices (M.graph.graph.dst e) = N.graph.graph.dst (edges e)) ∨
    (vertices (M.graph.graph.src e) = N.graph.graph.dst (edges e) ∧
      vertices (M.graph.graph.dst e) = N.graph.graph.src (edges e))
  weights : ∀ v, M.graph.graph.weight v = N.graph.graph.weight (vertices v)
  labels : ∀ i, edges (M.label i) = N.label i

/-- An isomorphism gives a contraction with empty set of collapsed edges. -/
theorem MarkedIso.contracts {g n : ℕ} {M N : Marked g n} (e : MarkedIso M N) :
    Contracts M N := by
  classical
  have allKept (i : M.graph.graph.Edge) : i ∈ Set.range e.edges.symm.toEmbedding :=
    ⟨e.edges i, e.edges.symm_apply_apply i⟩
  refine ⟨{ vertex := e.vertices, onto := e.vertices.surjective, keep := e.edges.symm.toEmbedding,
            ends := ?_, components := ?_, weights := ?_ }, ?_⟩
  · intro i
    simpa using e.ends (e.edges.symm i)
  · intro x y
    constructor
    · intro h
      obtain rfl := e.vertices.injective h
      exact Relation.EqvGen.refl x
    · intro h
      have hxy : x = y := Relation.EqvGen.rec
        (motive := fun a b _ => a = b)
        (fun _ _ ⟨i, hi, _, _⟩ => (hi (allKept i)).elim)
        (fun _ => rfl) (fun _ _ _ ih => ih.symm)
        (fun _ _ _ _ _ ih ij => ih.trans ij) h
      exact congrArg e.vertices hxy
  · intro y
    have hv : M.graph.graph.vertexFiber (H := N.graph.graph) e.vertices y =
        {e.vertices.symm y} := by
      ext v
      simp [WeightedGraph.vertexFiber, Equiv.eq_symm_apply]
    have he : M.graph.graph.collapsedEdgesAt (H := N.graph.graph)
        e.vertices e.edges.symm.toEmbedding y = ∅ := by
      ext i
      simp [WeightedGraph.collapsedEdgesAt]
    simpa [hv, he] using (e.weights (e.vertices.symm y)).symm
  · intro i
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_eq] using (e.labels i).symm

/-- Re-enumerating the same fibre and reversing any of its flags changes
the marked graph by an isomorphism fixing the selected nodes. -/
def SplitFibre.renumber {k : Type} [Field k] {C : Scheme.{0}} {f : C ⟶ Spec (.of k)}
    (F H : SplitFibre f) {g n : ℕ} (hF : F.StableOfGenus g) (hH : H.StableOfGenus g)
    (l : Fin n ↪ FibreNodes f) : MarkedIso (F.mark hF l) (H.mark hH l) where
  vertices := F.vertices.trans H.vertices.symm
  edges := F.nodes.trans H.nodes.symm
  ends e := by
    let j := H.nodes.symm (F.nodes e)
    have hj : H.nodes j = F.nodes e := H.nodes.apply_symm_apply _
    let ν := C.normalization (@finite_irreducibleComponents_of_isCompact C F.locallyNoetherian)
    have hs : {z | ν z = (F.nodes e).val} = {z | ν z = (H.nodes j).val} := by rw [hj]
    let σ := (F.flags e).trans ((Set.equivOfEq hs).trans (H.flags j).symm)
    have hp (i : Fin 2) : (F.flags e i).val = (H.flags j (σ i)).val := by
      simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]
      rfl
    have he (i : Fin 2) : H.vertices.symm (F.vertices (F.endpoint e i)) =
        H.endpoint j (σ i) := by
      simp only [SplitFibre.endpoint, Equiv.apply_symm_apply]
      apply congrArg H.vertices.symm
      apply Subtype.ext
      exact congrArg _root_.irreducibleComponent (hp i)
    have h01 : σ 0 ≠ σ 1 := fun h => Fin.zero_ne_one (σ.injective h)
    have hsides : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by omega
    change (_ = H.endpoint j 0 ∧ _ = H.endpoint j 1) ∨
      (_ = H.endpoint j 1 ∧ _ = H.endpoint j 0)
    obtain ⟨h0, h1⟩ | ⟨h0, h1⟩ := hsides
    · left
      exact ⟨(he 0).trans (congrArg (H.endpoint j) h0), (he 1).trans (congrArg (H.endpoint j) h1)⟩
    · right
      exact ⟨(he 0).trans (congrArg (H.endpoint j) h0), (he 1).trans (congrArg (H.endpoint j) h1)⟩
  weights v := by
    change F.weight v = H.weight (H.vertices.symm (F.vertices v))
    exact congrArg (SplitFibre.componentGenus f F.locallyNoetherian)
      (H.vertices.apply_symm_apply (F.vertices v)).symm
  labels i := by
    change H.nodes.symm (F.nodes (F.nodes.symm (l i))) = H.nodes.symm (l i)
    rw [Equiv.apply_symm_apply]

/-- The graph cell on a single fibre is independent of all three enumerations. -/
theorem SplitFibre.cell_eq {k : Type} [Field k] {C : Scheme.{0}} {f : C ⟶ Spec (.of k)}
    (F H : SplitFibre f) {g n : ℕ} (hF : F.StableOfGenus g) (hH : H.StableOfGenus g)
    (l : Fin n ↪ FibreNodes f) :
    (Quot.mk _ (F.mark hF l) : Cell g n) = Quot.mk _ (H.mark hH l) :=
  Quot.sound (F.renumber H hF hH l).contracts

/-- Agreement on components can be checked by lifting each point of the
overlap and comparing its two graph values on the chart. -/
theorem ChartGraphs.agree_of_point_lifts {BD U BE R : Scheme.{0}} {ν : BD ⟶ U} {μ : BE ⟶ R}
    {g : ℕ} (d : ChartGraphs ν g)
    (s t : BoundaryComplex.ofNormalization μ ⟶ BoundaryComplex.ofNormalization ν)
    (h : ∀ I (r : (BoundaryComplex.branchSpaces μ).obj I),
      ∃ x y : (BoundaryComplex.branchSpaces ν).obj I,
        s.app I (ConnectedComponents.mk r) = ConnectedComponents.mk x ∧
        t.app I (ConnectedComponents.mk r) = ConnectedComponents.mk y ∧
        d.atPoint I x = d.atPoint I y) :
    s ≫ d.chartMap = t ≫ d.chartMap := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨r, rfl⟩ := ConnectedComponents.surjective_coe z
  obtain ⟨x, y, hx, hy, hxy⟩ := h I r
  let q : ConnectedComponents ((BoundaryComplex.branchSpaces ν).obj I) → (DeltaG g).obj I :=
    fun a => d.chartMap.app I a
  exact (congrArg q hx).trans ((d.chartMap_mk I x).trans
    (hxy.trans ((d.chartMap_mk I y).symm.trans (congrArg q hy).symm)))

namespace StableCurveBoundaryAtlas

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g : ℕ} (A : StableCurveBoundaryAtlas B hZ S g)

/-- Geometric input at a tuple. The incidence isomorphism is between two
schemes obtained from the actual stable family and its boundary chart. -/
structure PointModel (I : Labelsᵒᵖ) (x : A.Tuple I) where
  lift : A.GeometricLift I x
  splitFibre : SplitFibre lift.fibreMap
  stable : splitFibre.StableOfGenus g
  incidence : FibreIncidence lift.fibreMap A.branchMap lift.toChart

variable {A} in
/-- The geometric rule before passage to the graph quotient. -/
def PointModel.marked {I : Labelsᵒᵖ} {x : A.Tuple I} (p : A.PointModel I x) :
    Marked g I.unop.card :=
  p.splitFibre.mark p.stable (p.lift.selectedBranches.trans p.incidence.toNodes)

/-- Boundary of the source pullback of the chart divisor on the groupoid arrows. -/
abbrev overlapMap :=
  letI := A.locallyNoetherian
  letI := A.etaleSource
  letI : IsLocallyNoetherian A.groupoid.arrows.left :=
    LocallyOfFiniteType.isLocallyNoetherian A.groupoid.source.left
  BoundaryComplex.normalizationToAmbient (A.divisor.comap A.groupoid.source.left)

abbrev sourceMap : BoundaryComplex.ofNormalization A.overlapMap ⟶
    BoundaryComplex.ofNormalization A.branchMap :=
  letI := A.locallyNoetherian
  letI := A.etaleSource
  letI : IsLocallyNoetherian A.groupoid.arrows.left :=
    LocallyOfFiniteType.isLocallyNoetherian A.groupoid.source.left
  BoundaryComplex.etaleChartMap A.groupoid.source.left A.divisor

abbrev targetMap : BoundaryComplex.ofNormalization A.overlapMap ⟶
    BoundaryComplex.ofNormalization A.branchMap :=
  letI := A.locallyNoetherian
  letI := A.etaleSource
  letI := A.etaleTarget
  letI : IsLocallyNoetherian A.groupoid.arrows.left :=
    LocallyOfFiniteType.isLocallyNoetherian A.groupoid.source.left
  let e := congrArg (fun D : A.groupoid.arrows.left.IdealSheafData =>
    BoundaryComplex.ofNormalization (BoundaryComplex.normalizationToAmbient D)) A.invariant.symm
  eqToHom e ≫ BoundaryComplex.etaleChartMap A.groupoid.target.left A.divisor

/-- Component of the stack boundary represented by an ordered tuple on this chart. -/
def boundaryClass (I : Labelsᵒᵖ) (x : A.Tuple I) : A.boundary.obj I :=
  (coequalizer.π A.sourceMap A.targetMap).app I (ConnectedComponents.mk x)

/-- The remaining variation statements about geometric fibres. Near a given
curve only unmarked edges can smooth. On restriction or overlap one may choose
different geometric fields and numberings. Their full graphs agree up to
label-preserving isomorphism. For an overlap we only need compatible representatives of its two
images in connected components. -/
structure ForwardData where
  model : ∀ I (x : A.Tuple I), A.PointModel I x
  smoothing : ∀ I (x : A.Tuple I), ∃ U : Set (A.Tuple I), IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, Contracts (model I x).marked (model I y).marked
  forget : ∀ {I J : Labelsᵒᵖ} (u : I ⟶ J) (x : A.Tuple I),
    Nonempty (MarkedIso (Marked.restrict u.unop (model I x).marked)
      (model J (((BoundaryComplex.branchSpaces A.branchMap).map u) x)).marked)
  overlap : ∀ I (r : (BoundaryComplex.branchSpaces A.overlapMap).obj I),
    ∃ x y : A.Tuple I,
      A.sourceMap.app I (ConnectedComponents.mk r) = ConnectedComponents.mk x ∧
      A.targetMap.app I (ConnectedComponents.mk r) = ConnectedComponents.mk y ∧
      Nonempty (MarkedIso (model I x).marked (model I y).marked)

namespace ForwardData

variable {A} (d : A.ForwardData)

/-- Constancy in the graph quotient follows from the local smoothing law. -/
def chartGraphs : ChartGraphs A.branchMap g where
  atPoint I := ⟨fun x => Quot.mk _ (d.model I x).marked, by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    obtain ⟨U, hU, hx, hy⟩ := d.smoothing I x
    exact ⟨U, hU, hx, fun y h => (Quot.sound (hy y h)).symm⟩⟩
  restriction u x := (Quot.sound (d.forget u x).some.contracts).symm

theorem chartGraphs_agree :
    A.sourceMap ≫ d.chartGraphs.chartMap = A.targetMap ≫ d.chartGraphs.chartMap := by
  apply d.chartGraphs.agree_of_point_lifts A.sourceMap A.targetMap
  intro I r
  obtain ⟨x, y, hx, hy, h⟩ := d.overlap I r
  exact ⟨x, y, hx, hy, Quot.sound h.some.contracts⟩

end ForwardData

/-- The forward map on the boundary of the presented Stacks pair. -/
def toDeltaG (d : A.ForwardData) : A.boundary ⟶ DeltaG g :=
  coequalizer.desc d.chartGraphs.chartMap d.chartGraphs_agree

/-- Evaluation on a representative, including tuples with additional unmarked nodes. -/
@[simp] theorem toDeltaG_on_tuple (d : A.ForwardData) (I : Labelsᵒᵖ) (x : A.Tuple I) :
    (A.toDeltaG d).app I (A.boundaryClass I x) = Quot.mk _ (d.model I x).marked :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (coequalizer.π_desc d.chartGraphs.chartMap d.chartGraphs_agree) I)
    (ConnectedComponents.mk x)

/-- These values determine the morphism at every level. -/
theorem toDeltaG_unique (d : A.ForwardData) (q : A.boundary ⟶ DeltaG g)
    (h : ∀ I (x : A.Tuple I), q.app I (A.boundaryClass I x) = Quot.mk _ (d.model I x).marked) :
    q = A.toDeltaG d := by
  apply coequalizer.hom_ext (f := A.sourceMap) (g := A.targetMap)
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
  exact (h I x).trans (A.toDeltaG_on_tuple d I x).symm

/-- Different choices of fields, numberings and flags induce the same map
whenever the two marked geometric fibres are isomorphic at each tuple. -/
theorem toDeltaG_eq_of_markedIso (d d' : A.ForwardData)
    (h : ∀ I (x : A.Tuple I), Nonempty (MarkedIso (d.model I x).marked (d'.model I x).marked)) :
    A.toDeltaG d = A.toDeltaG d' := by
  apply A.toDeltaG_unique d'
  intro I x
  exact (A.toDeltaG_on_tuple d I x).trans (Quot.sound (h I x).some.contracts)

/-- At the empty label set the map lands at the unique smooth corolla. -/
theorem toDeltaG_augmentation (d : A.ForwardData) (hg : 2 ≤ g) (x : A.boundary.level 0) :
    (A.toDeltaG d).app (op ⟨0⟩) x = ofGraph (corolla g hg) :=
  augmentation_eq hg _

end StableCurveBoundaryAtlas

/-- The forward morphism specialized to the complex stable/smooth pair. -/
abbrev boundaryToDeltaGComplex {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g : ℕ}
    (A : StableCurveBoundaryAtlas B hZ (complexBaseObject B hZ hC) g) (d : A.ForwardData) :
    A.boundary ⟶ DeltaG g := A.toDeltaG d

end Moduli.CGP.DeltaG

namespace Moduli.Curves.BoundaryAtlas

open TopologicalSpace Moduli.CGP Moduli.CGP.DeltaG Moduli.Curves.LocalBranches

section ComplexComparison

variable (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
  (hC : B.Contains (Spec (.of ℂ))) (g : ℕ) (hg : 2 ≤ g)

local notation "A" => complexBoundaryAtlas B hZ hC g hg

/-- The normalization exact sequence counts a nonseparating node once
in the arithmetic genus and a separating node once as well. -/
theorem fibreGraph_genus {I : Labelsᵒᵖ} {x : (A).Tuple I} (l : (A).GeometricLift I x) :
    l.dualGraphFibre.graph.HasGenus (genus l.fibreMap) := by
  -- The quotient of the normalization sheaf by the structure sheaf
  -- has one copy of the residue field per geometric node.
  sorry

/-- The Stacks stability condition on components, with both flags of each
loop counted in the valence. -/
theorem fibreGraph_stability {I : Labelsᵒᵖ} {x : (A).Tuple I} (l : (A).GeometricLift I x) :
    ∀ v, 3 ≤ 2 * l.dualGraphFibre.weight v + l.dualGraphFibre.graph.valence v := by
  -- Apply stability on each normalized component with all its node flags.
  sorry

theorem complexFibreGraph_stable {I : Labelsᵒᵖ} {x : (A).Tuple I} (l : (A).GeometricLift I x) :
    l.dualGraphFibre.StableOfGenus g := by
  let _ := l.dualGraphFibre.locallyNoetherian
  refine ⟨positive_normalization_components l.dualGraphFibre.vertices l.dimension_fibre,
    fibreGraph_connected B hZ hC g hg l, ?_, fibreGraph_stability B hZ hC g hg l⟩
  simpa only [l.fibreMap_genus] using fibreGraph_genus B hZ hC g hg l

/-- The pointwise rule. Vertices are components of the normalized fibre.
Edges are its nodes and the ordered tuple labels the corresponding actual nodes. -/
def complexPointModel (I : Labelsᵒᵖ) (x : (A).Tuple I) : (A).PointModel I x where
  lift := (A).geometricLift I x
  splitFibre := ((A).geometricLift I x).dualGraphFibre
  stable := complexFibreGraph_stable B hZ hC g hg _
  incidence := complexFibreIncidence B hZ hC g hg _

local notation "model" => complexPointModel B hZ hC g hg

/-- Reading an edge label in the pointwise graph recovers the node selected
by that branch in the original Stacks curve. -/
theorem complexPointModel_node_at_label (I : Labelsᵒᵖ) (x : (A).Tuple I) (i : Fin I.unop.card) :
    let l := (A).geometricLift I x
    l.dualGraphFibre.nodes ((model I x).marked.label i) = complexLabelledNodes B hZ hC g hg l i := by
  let l := (A).geometricLift I x
  change l.dualGraphFibre.nodes (l.dualGraphFibre.nodes.symm _) = _
  exact l.dualGraphFibre.nodes.apply_symm_apply _

/-- Specialization on an ordered-branch chart. A nearby fibre contracts
only unlabelled edges, adding their cycle genera to the vertex weights. -/
theorem complexPointModel_smoothing (I : Labelsᵒᵖ) (x : (A).Tuple I) :
    ∃ W : Set ((A).Tuple I), IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, Contracts (model I x).marked (model I y).marked := by
  -- Partially normalize along the persistent labelled sections. On a
  -- connected piece the arithmetic genus is constant in this proper flat
  -- family. The remaining nodes give exactly the contracted edges.
  sorry

/-- A face forgets some labels. Independent choices of algebraic closures
and scheme representatives preserve the full marked fibre up to isomorphism. -/
theorem complexPointModel_forget {I J : Labelsᵒᵖ} (u : I ⟶ J) (x : (A).Tuple I) :
    Nonempty (MarkedIso (Marked.restrict u.unop (model I x).marked)
      (model J (((BoundaryComplex.branchSpaces (A).branchMap).map u) x)).marked) := by
  -- Use GeometricLift.selectedBranches_restrict, compare closures over a
  -- common algebraically closed field and use the relative normalization square.
  sorry

/-- The two maps of the stack groupoid induce the same labelled dual graph. -/
theorem complexPointModel_overlap (I : Labelsᵒᵖ)
    (r : (BoundaryComplex.branchSpaces (A).overlapMap).obj I) :
    ∃ x y : (A).Tuple I,
      (A).sourceMap.app I (ConnectedComponents.mk r) = ConnectedComponents.mk x ∧
      (A).targetMap.app I (ConnectedComponents.mk r) = ConnectedComponents.mk y ∧
      Nonempty (MarkedIso (model I x).marked (model I y).marked) := by
  -- The groupoid arrow identifies the two actual stable families; the
  -- pullback square for the node incidence identifies each of its labels.
  sorry

/-- The forward comparison data for the actual complex Stacks pair. -/
def complexForwardData : (A).ForwardData where
  model := complexPointModel B hZ hC g hg
  smoothing := complexPointModel_smoothing B hZ hC g hg
  forget := complexPointModel_forget B hZ hC g hg
  overlap := complexPointModel_overlap B hZ hC g hg

/-- From the boundary complex of the smooth locus in the official stable
stack over ℂ to the combinatorial symmetric delta complex of weighted graphs.
The geometric lemmas still admitted in this file are prerequisites of this map. -/
def toDeltaGComplex : (complexBoundaryAtlas B hZ hC g hg).boundary ⟶ Moduli.CGP.DeltaG g :=
  (A).toDeltaG (complexForwardData B hZ hC g hg)

/-- Value of the map on an ordered tuple of branches, in every degree. -/
@[simp] theorem toDeltaGComplex_on_tuple (I : Labelsᵒᵖ) (x : (A).Tuple I) :
    (toDeltaGComplex B hZ hC g hg).app I ((A).boundaryClass I x) =
      Quot.mk _ (model I x).marked :=
  (A).toDeltaG_on_tuple (complexForwardData B hZ hC g hg) I x

end ComplexComparison
end Moduli.Curves.BoundaryAtlas

end
