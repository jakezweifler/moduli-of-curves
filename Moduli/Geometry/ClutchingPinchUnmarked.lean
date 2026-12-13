module

public import Moduli.Geometry.ClutchingPinchStability
import StacksFrontier.AlgebraicGeometry.Chow.ClopenDecomposition.Coproduct
import StacksFrontier.AlgebraicGeometry.Curves.NodalVectorFieldsVanishing
import StacksFrontier.AlgebraicGeometry.Curves.SingularGenusZero
import StacksFrontier.AlgebraicGeometry.Curves.StableCurveGroundFieldExtension
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionDegree
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.GlobalSections

/-!
# The unmarked pinching has no rational tails or bridges

A rational tail or bridge has genus zero before normalization. Over an
algebraically closed field its normalization map is therefore an isomorphism.
All flags on the corresponding vertex give distinct points of the intersection
with the complementary curve. Its degree is at least three by graph stability.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Moduli.CGP TopologicalSpace
open Moduli.Curves.Clutching Moduli.Curves.StablePair
open Moduli.Curves.LocalBranches Moduli.CGP.DeltaG Stacks.Curves

namespace Moduli.Curves.PointedBoundary.VertexModels.PinchingData

open Atlas.CurveModel

section Components

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}

set_option maxHeartbeats 1400000 in
/-- A singular integral curve of genus zero would have a nontrivial finite
extension of the ground field in the constants of its normalization. -/
private theorem normal_genus_zero (p : X ⟶ Spec (.of K)) [IsCurve K p] [IsProper p]
    [IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop)] (hg : genus p = 0) :
    IsNormal X := by
  rw [isNormal_iff_stalk_normal]
  intro x
  have reg : IsRegularLocalRing (X.presheaf.stalk x) := by
    by_contra hn
    obtain ⟨L,hL,a,_,_,_,_,_,⟨fin,lt⟩,_⟩ :=
      exists_projectiveLine_normalization_of_genus_eq_zero K p ⟨x,hn⟩ hg
    let _ := hL
    let _ := a
    let _ := fin
    let e := AlgEquiv.ofBijective (Algebra.ofId K L)
      (show Function.Bijective (algebraMap K L) from IsAlgClosed.algebraMap_bijective_of_isIntegral)
    have hd : Module.finrank K L = 1 := e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self _)
    exact (Nat.ne_of_gt lt) hd
  let _ : IsDomain (X.presheaf.stalk x) := IsRegularLocalRing.isDomain _
  let _ : UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    IsRegularLocalRing.uniqueFactorizationMonoid _
  exact ⟨inferInstance, UniqueFactorizationMonoid.instIsIntegrallyClosed⟩

private abbrev cutPoints (Z : irreducibleComponents X) : Set X :=
  (Z : Set X) ∩ ((complementaryCurveIdeal
    (Scheme.IdealSheafData.vanishingIdeal (X.componentCloseds Z))).support : Set X)

set_option maxHeartbeats 1600000 in
/-- A rational bridge has intersection degree two and a rational tail has
intersection degree one. Nodal intersections are reduced. -/
private theorem small_intersection [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [IsReduced X] (hequi : Equidimensional X) (hdim : topologicalKrullDim X = 1)
    (hnodal : HasAtWorstNodalSingularities K X) (C : X.IdealSheafData)
    (bad : IsRationalTail K X C ∨ IsRationalBridge K X C) :
    ∃ Z : irreducibleComponents X,
      genus (componentStructure (k := K) Z) = 0 ∧
      IsNormal (X.reducedComponent Z) ∧ (cutPoints Z).encard ≤ 2 := by
  classical
  let _ : IsIntegral C.subscheme := bad.elim (fun t => t.isIntegral) (fun t => t.isIntegral)
  let Z : irreducibleComponents X := ⟨C.support,bad.elim
    (fun t => t.support_mem_irreducibleComponents) (fun t => t.support_mem_irreducibleComponents)⟩
  let p := C.subschemeι ≫ (X ↘ Spec (.of K))
  have hC : C = Scheme.IdealSheafData.vanishingIdeal (X.componentCloseds Z) :=
    C.eq_vanishingIdeal_of_isReduced_subscheme _ (by ext; rfl)
  let _ : IsCurve K p := by
    change IsCurve K (C.subschemeι ≫ (X ↘ Spec (.of K)))
    rw [hC]
    exact isCurve_componentStructure hequi hdim Z
  let _ : IsProperVariety K p := {}
  let _ : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (Stacks.AlgebraicGeometry.UnitsNormalProper.bijective_structMap K p)
  have hg : genus p = 0 := by
    rcases bad with ht | hb
    · exact ht.genus_eq_zero
    · let _ : Field Γ(C.subscheme, ⊤) := (isField_of_universallyClosed K p).toField
      let _ := Stacks.AlgebraicGeometry.ProperGeomConnected.isProper_toSpecΓ p
      exact genus_eq_zero_of_genus_eq_zero C.subscheme.toSpecΓ p hb.genus_eq_zero
  refine ⟨Z,?_,?_,?_⟩
  · change genus ((Scheme.IdealSheafData.vanishingIdeal (X.componentCloseds Z)).subschemeι ≫
      (X ↘ Spec (.of K))) = 0
    rw [← hC]
    exact hg
  · change IsNormal (Scheme.IdealSheafData.vanishingIdeal (X.componentCloseds Z)).subscheme
    rw [← hC]
    exact normal_genus_zero p hg
  · let _ : Algebra K Γ(C.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
    have hone : Module.finrank K Γ(C.subscheme, ⊤) = 1 :=
      (finrank_globalSections_eq_finrank_of_factor K p p (by simp)).trans (Module.finrank_self K)
    have hcard := finrank_globalSections_intersection_eq_ncard hequi hdim hnodal Z
    change _ = (cutPoints Z).ncard at hcard
    rw [← hC] at hcard
    have hc : (cutPoints Z).ncard = 1 ∨ (cutPoints Z).ncard = 2 := by
      rcases bad with ht | hb
      · exact Or.inl (hcard.symm.trans ((finrank_globalSections_intersection_of_isRationalTail ht).trans
          hone))
      · right
        exact hcard.symm.trans ((finrank_globalSections_intersection_of_isRationalBridge hb).trans
          (by rw [hone, Nat.mul_one]))
    have fin : (cutPoints Z).Finite := by
      by_contra hinf
      have hzero := Set.Infinite.ncard (show (cutPoints Z).Infinite from hinf)
      omega
    exact (Set.encard_le_coe_iff_finite_ncard_le (k := 2)).mpr ⟨fin, by omega⟩

/-- A node on a normal component also belongs to another component. -/
private theorem in_cut [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [IsReduced X] (hequi : Equidimensional X) (hdim : topologicalKrullDim X = 1)
    (Z : irreducibleComponents X) [IsNormal (X.reducedComponent Z)]
    (y : X.reducedComponent Z) (hy : IsNode K X (X.reducedComponentι Z y)) :
    X.reducedComponentι Z y ∈ cutPoints Z := by
  refine ⟨X.reducedComponentι_mem Z y, ?_⟩
  by_contra hoff
  obtain ⟨u,_,v,_,hne,hu,hv⟩ := exists_ne_mem_nodePoints_of_notMem hequi hdim Z
    (X.reducedComponentι_mem Z y) hy hoff
  let q := componentStructure (k := K) Z
  let ν := normalizationOverField K q
  let _ : IsIso ν := ((X.reducedComponent Z).isIso_normalization_iff_isNormal
    (finite_irreducibleComponents_of_locallyOfFiniteType K q)).mpr inferInstance
  exact hne (ν.isOpenEmbedding.injective
    ((X.reducedComponentι Z).isClosedEmbedding.injective (hu.trans hv.symm)))

end Components

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g : ℕ}
    {G : DeltaGN.StableGraph g 0} {P : VertexModels B hZ hC G} (Q : PinchingData P)

section GeometricFibre

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} {p : X ⟶ Spec (.of K)}
    {b : Spec (.of K) ⟶ P.product} {j : X ⟶ P.components.curve Q.affine}

set_option maxHeartbeats 1800000 in
/-- A normal component of the pinched fibre is an actual vertex curve.
Keep the equality with the original normalization map, needed for the flags. -/
private theorem vertex_of_normal [IsLocallyNoetherian X]
    (sq : IsPullback j p (P.family Q.affine) b)
    (Z : irreducibleComponents X) [IsNormal (X.reducedComponent Z)] :
    let D := P.components.baseChange b
    ∃ (a : D.total ⟶ X) (i : G.graph.Vertex) (d : D.X i ≅ X.reducedComponent Z),
      a ≫ j = P.components.mapTotal b ≫ P.components.glue Q.affine ∧
      a ≫ p = D.projection ∧ d.hom ≫ X.reducedComponentι Z = D.part i ≫ a := by
  classical
  intro D
  let H := finite_irreducibleComponents_of_isCompact X
  let Y := X.normalizationScheme H
  let W (Z : irreducibleComponents X) :=
    (X.reducedComponent Z).normalizationScheme (X.finite_irreducibleComponents_reducedComponent Z)
  let ν := (X.reducedComponent Z).normalization (X.finite_irreducibleComponents_reducedComponent Z)
  let _ : IsIso ν := ((X.reducedComponent Z).isIso_normalization_iff_isNormal _).mpr inferInstance
  obtain ⟨e,v,ha,hp,hr⟩ := P.normalized_components Q.affine sq
  obtain ⟨u,hu⟩ := X.exists_iso_normalizationScheme_sigma_reducedComponent H
  let l := Sigma.ι W Z ≫ u.hom
  let _ : IsOpenImmersion (Sigma.ι W Z) := (sigmaOpenCover W).map_prop Z
  let _ : IsClosedImmersion (Sigma.ι W Z) := Stacks.Chow.isClosedImmersion_sigmaι W Z
  let _ : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion (Sigma.ι W Z ≫ u.hom))
  let _ : IsClosedImmersion l := inferInstanceAs (IsClosedImmersion (Sigma.ι W Z ≫ u.hom))
  have cl : IsClopen (Set.range l) :=
    ⟨l.isClosedEmbedding.isClosed_range, IsOpenImmersion.isOpen_range l⟩
  have ir : IsIrreducible (Set.range l) := by
    let _ : IsIntegral (W Z) := (X.reducedComponent Z).isIntegral_normalizationScheme _
    simpa only [Set.image_univ] using (IrreducibleSpace.isIrreducible_univ (W Z)).image l
      l.continuous.continuousOn
  obtain ⟨z,hz⟩ := ir.nonempty
  let U := (sigmaOpenCover D.X).pushforwardIso e.hom
  let i : G.graph.Vertex := U.idx z
  have zi : z ∈ Set.range (D.part i ≫ e.hom) := U.covers z
  have zv : z ∈ (v i).val := (hr i) ▸ zi
  have sub := (v i).property.1.isPreirreducible.isPreconnected.subset_isClopen cl ⟨z,zv,hz⟩
  have ran : Set.range (D.part i ≫ e.hom) = Set.range l :=
    (hr i).trans (Set.Subset.antisymm sub ((v i).property.2 ir sub))
  let _ : IsOpenImmersion (D.part i) := (sigmaOpenCover D.X).map_prop i
  let d := IsOpenImmersion.isoOfRangeEq (D.part i ≫ e.hom) l ran
  have hd : d.hom ≫ l = D.part i ≫ e.hom := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hl : l ≫ X.normalization H = ν ≫ X.reducedComponentι Z := by
    change (Sigma.ι W Z ≫ u.hom) ≫ X.normalization H = _
    exact (Category.assoc _ _ _).trans ((congrArg (fun h => Sigma.ι W Z ≫ h) hu).trans
      (Sigma.ι_comp_desc (fun Z : irreducibleComponents X =>
        (X.reducedComponent Z).normalization (X.finite_irreducibleComponents_reducedComponent Z) ≫
          X.reducedComponentι Z) Z))
  refine ⟨e.hom ≫ X.normalization H,i,d ≪≫ asIso ν,ha,hp,?_⟩
  change (d.hom ≫ ν) ≫ X.reducedComponentι Z = _
  rw [Category.assoc, ← hl, ← Category.assoc, hd, Category.assoc]

set_option maxHeartbeats 1800000 in
private theorem three_attaching_points [IsLocallyNoetherian X] [IsReduced X]
    [IsProper p] [LocallyOfFinitePresentation p]
    (hk : B.Contains (Spec (.of K))) (sq : IsPullback j p (P.family Q.affine) b)
    (facts : NumberingFibreFacts p (genus p)) (hequi : Equidimensional X)
    (Z : irreducibleComponents X) [IsNormal (X.reducedComponent Z)]
    (hg : genus (X.reducedComponentι Z ≫ p) = 0) : 3 ≤ (cutPoints Z).encard := by
  let _ : X.Over (Spec (.of K)) := ⟨p⟩
  let _ : IsProper (X ↘ Spec (.of K)) := facts.proper
  let D := P.components.baseChange b
  obtain ⟨a,i,d,ha,hp,hd⟩ := Q.vertex_of_normal sq Z
  have di : d.hom ≫ X.reducedComponentι Z ≫ p = D.π i := by
    rw [← Category.assoc, hd, Category.assoc, hp, D.part_projection]
  have zero : G.graph.weight i = 0 :=
    (P.vertex_genus hk b i).symm.trans ((congrArg genus di).symm.trans
      ((genus_comp_iso_eq K (X.reducedComponentι Z ≫ p) d).trans hg))
  have hr : 3 ≤ G.arity i := by
    have hv := G.stable_vertex i
    rw [DeltaGN.StableRange, zero] at hv
    omega
  let y (t : Fin (G.arity i)) := d.hom (D.mark i t default)
  let x (t : Fin (G.arity i)) := X.reducedComponentι Z (y t)
  have inj : Function.Injective x := fun t u h =>
    D.distinct i default (d.hom.isOpenEmbedding.injective
      ((X.reducedComponentι Z).isClosedEmbedding.injective h))
  have inside (t : Fin (G.arity i)) : x t ∈ cutPoints Z := by
    have eq : x t = (D.slot ⟨i,t⟩ ≫ a) default :=
      congrArg (fun l : D.X i ⟶ X => l (D.mark i t default)) hd
    have bad : ¬ (p.stalkMap (x t)).hom.FormallySmooth := by
      rw [eq]
      exact (Q.slot_special sq (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
        (fun i => Fin.elim0 i) a ha hp ⟨i,t⟩).resolve_right (fun h => Fin.elim0 h.choose)
    have node := (facts.nodal (x t) (closed_node p facts.relNodal ⟨x t,bad⟩)).resolve_left
      (fun hs => bad (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap p (x t) hs))
    exact in_cut (K := K) hequi facts.dimension Z (y t) node
  let u : Fin (G.arity i) := ⟨0,by omega⟩
  let v : Fin (G.arity i) := ⟨1,by omega⟩
  let w : Fin (G.arity i) := ⟨2,by omega⟩
  exact three_le_encard_of_mem (inside u) (inside v) (inside w)
    (inj.ne (show u ≠ v by simp [u,v])) (inj.ne (show u ≠ w by simp [u,w]))
    (inj.ne (show v ≠ w by simp [v,w]))

set_option maxHeartbeats 2000000 in
theorem stable_unmarked_geometric (h : DeltaGN.StableRange g 0)
    (hk : B.Contains (Spec (.of K))) (sq : IsPullback j p (P.family Q.affine) b) :
    HasGenusTwoNoRationalTailNoRationalBridge K p := by
  let _ : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) sq Q.proper
  let _ : GeometricallyConnected p :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq (P.family_connected Q.affine)
  have hn := IsAtWorstNodalOfRelativeDimensionOne.of_isPullback sq Q.nodal
  let _ : LocallyOfFinitePresentation p := locallyOfFinitePresentation hn.1.1
  let facts := CutComparison.numberingFactsOfNodal p hn
  let _ : X.Over (Spec (.of K)) := ⟨p⟩
  let _ : IsProper (X ↘ Spec (.of K)) := facts.proper
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let _ : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  let _ : IsReduced X := isReduced_of_hasAtWorstNodalSingularities K X facts.nodal
  let _ : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton p
  have hequi := equidimensional_of_connectedSpace_of_topologicalKrullDim_eq_one facts.dimension
  have no (C : X.IdealSheafData) : ¬ (IsRationalTail K X C ∨ IsRationalBridge K X C) := by
    intro bad
    obtain ⟨Z,hg,hnormal,hsmall⟩ := small_intersection hequi facts.dimension facts.nodal C bad
    have hlarge := Q.three_attaching_points hk sq facts hequi Z hg
    exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (hlarge.trans hsmall)
  refine ⟨?_, fun C t => no C (.inl t), facts.proper, fun C t => no C (.inr t)⟩
  let e := sq.isoIsPullback _ _ (IsPullback.of_hasPullback (P.family Q.affine) b)
  have ep : e.hom ≫ pullback.snd (P.family Q.affine) b = p :=
    sq.isoIsPullback_hom_snd _ _ _
  let _ : IsProper (P.family Q.affine) := Q.proper
  have hg : genus p = g := (congrArg genus ep).symm.trans
    ((genus_comp_iso_eq K (pullback.snd (P.family Q.affine) b) e).trans
      (Q.geometric_genus b (Q.graph_at_field hk (IsPullback.of_hasPullback _ _))))
  rw [hg]
  unfold DeltaGN.StableRange at h
  omega

end GeometricFibre

/-- Pass to an algebraic closure of the unique residue field and descend
the unmarked condition to the original point of the site. -/
theorem unmarked_field (h : DeltaGN.StableRange g 0) {K : Type} [Field K]
    (hk : B.Contains (Spec (.of K))) {X : Scheme.{0}} {p : X ⟶ Spec (.of K)}
    {b : Spec (.of K) ⟶ P.product} {j : X ⟶ P.components.curve Q.affine}
    (sq : IsPullback j p (P.family Q.affine) b) :
    HasGenusTwoNoRationalTailNoRationalBridge K p := by
  let _ : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) sq Q.proper
  let _ : GeometricallyConnected p :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq (P.family_connected Q.affine)
  have hn := IsAtWorstNodalOfRelativeDimensionOne.of_isPullback sq Q.nodal
  let facts := CutComparison.numberingFactsOfNodal p hn
  let _ : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop) := facts.constants
  let _ : IsIso p.appTop := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of K)).inv p.appTop
  let s : Spec (.of K) := default
  let L := AlgebraicClosure ((Spec (.of K)).residueField s)
  let u := geometricPoint s
  have hl : B.Contains (Spec (.of L)) :=
    chartPointField_in_site B hk (𝟙 (Spec (.of K))) s
  have left := IsPullback.of_hasPullback p u
  exact (hasGenusTwoNoRationalTailNoRationalBridge_iff_of_isPullback left facts.dimension
    (ConcreteCategory.bijective_of_isIso _) facts.nodal).mpr
      (Q.stable_unmarked_geometric h hl (left.paste_horiz sq))

theorem unmarked_stable (h : DeltaGN.StableRange g 0) :
    Pointed.IsStable g Q.pointed := by
  apply Q.stable_zero Q.genus_eq
  intro p
  let t : p.siteObject ⟶ Q.absoluteBase := p.value
  let T := BigFppfOver.toScheme B integerBase hZ
  let _ := Space.preservesLimitsOfShape_walkingCospan_toScheme B integerBase hZ
  have sq : IsPullback (T.map (pullback.fst Q.projection t))
      (T.map (pullback.snd Q.projection t)) (P.family Q.affine) (T.map t) :=
    (IsPullback.of_hasPullback Q.projection t).map T
  exact Q.unmarked_field h (K := p.carrier) p.siteObject.left.2 sq

end Moduli.Curves.PointedBoundary.VertexModels.PinchingData
end
