module

public import Moduli.Geometry.BoundaryFibre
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

/-!
# The marked dual graph of a boundary tuple

Number the components and nodes of the geometric fibre, attach the labelled legs,
and prove that the resulting weighted graph is stable of genus `g`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open scoped BigOperators

namespace Moduli.Curves.PointedBoundary

namespace Atlas.CurveModel

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)

section FibreConstruction

open LocalBranches PointedFamilyBoundary DeltaG
open Moduli.Curves.StablePair

attribute [local instance] Space.pointTopology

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

theorem chartMark_smooth (i : Fin n) (u : A.groupoid.objects.left) :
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

end Atlas.CurveModel
end Moduli.Curves.PointedBoundary

end
