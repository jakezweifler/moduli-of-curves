module

public import Moduli.Geometry.ClutchingPinchElliptic
import StacksFrontier.AlgebraicGeometry.Quot.CurveAutomorphismDerivationsAlgebraic
import StacksFrontier.AlgebraicGeometry.Quot.ModuliStableCurvesDeligneMumfordAlgebraic
import StacksFrontier.AlgebraicGeometry.Quot.ModuliStableCurvesUnconditional
import StacksFrontier.AlgebraicGeometry.Quot.CurvesStableOpenSubstack
import StacksFrontier.AlgebraicGeometry.Quot.StableReduction.SmoothStableContraction
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartFinitePoints
import StacksFrontier.AlgebraicGeometry.Spaces.QcqsOverAffine
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.AutomorphismSchemeDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Higher-genus components

The group scheme representing automorphisms of a stable curve is quasi-compact
by the stable polarization and unramified by the vanishing of derivations.
Its fibre over the unique point of the base field is therefore finite.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Moduli.CGP Opposite
open Moduli.Curves.Clutching Moduli.Curves.StablePair
open Moduli.Curves.PointedBoundary.ComponentAutomorphisms

namespace Moduli.Curves.PointedBoundary.VertexModels

section Aut

open AlgebraicGeometry.curvesSmall

attribute [local implicit_reducible] schemeSpace ShrinkHoms.fromShrinkHoms ShrinkHoms.inverse
  curvesSmall curvesSmallBased

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase} {K : Type} [Field K]
    (X : Over (Spec (.of K))) [IsProper X.hom] (hk : B.Contains (Spec (.of K)))
    (hdim : topologicalKrullDim X.left ≤ 1)

/-- Quasi-compactness of the isomorphism space on the site gives compactness
of the underlying scheme when it is representable. -/
private theorem compact_aut [(autIsomSpace (hZ := hZ) X hk hdim).IsRepresentable]
    (hs : IsStableCurveFamily B hZ (curveFamilyOfScheme X B hZ hk hdim)) :
    CompactSpace (autGroupScheme (hZ := hZ) X hk hdim).X.left := by
  let σ := stableCurvesPolarization B hZ
  let h := curvesFiberedCategory_isAlgebraicStack.{0,1} B hZ
  let y := curveFiber (hZ := hZ) X hk hdim
  let I := autIsomSpace (hZ := hZ) X hk hdim
  let U := integerSiteObject B hZ hk
  have hc := σ.isQuasiCompact_relocalizeToYoneda_isomSpace h y y hs hs
  have qc := (Space.isQuasiCompact_relocalizeToYoneda_iff B (Spec (.of K)) integerBase
    hk hZ U.hom I).mp hc
  have hi : Space.IsQuasiCompactSpace B (Spec (.of K)) hk I :=
    Space.isQuasiCompactSpace_of_isQuasiCompact B (Spec (.of K)) hk
      (isAlgebraicSpace_yoneda B (Spec (.of K)) hk _)
      (Space.isQuasiCompactSpace_yoneda_of_isAffine B (Spec (.of K)) hk
        (Over.mk (𝟙 (B.obj hk))) (inferInstanceAs (IsAffine (Spec (.of K))))) _ qc
  exact Space.compactSpace_of_isQuasiCompactSpace_yoneda_obj B (Spec (.of K)) hk
    (Space.isQuasiCompactSpace_of_iso B (Spec (.of K)) hk I.reprW.symm hi)

set_option maxHeartbeats 2100000 in
/-- The automorphism functor at the identity of the base contains the actual
scheme automorphisms. We need an injection, so no choice of coordinates on
the representing group scheme enters the proof. -/
private theorem finite_fixedAut_of_group
    [(autIsomSpace (hZ := hZ) X hk hdim).IsRepresentable]
    (fin : Finite (autGroupScheme (hZ := hZ) X hk hdim).X.left)
    {r : ℕ} (m : Fin r → (Spec (.of K) ⟶ X.left)) : Finite (FixedAut X.hom m) := by
  let G := (autGroupScheme (hZ := hZ) X hk hdim).X
  let hG := contains_autGroupScheme_left (hZ := hZ) X hk hdim
  let hX := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact X.hom hk
  let U := integerSiteObject B hZ hk
  let F := curveFamilyOfScheme X B hZ hk hdim
  let q := F.toBase.hom
  let S := (schemeSpace F.base).obj
  let H := Space.relativeHomSections B integerBase hZ F.total.obj F.total.obj S q q
    F.total.property F.total.property (schemeSpace F.base).property U
  let R := Space.RelativeMorphism B integerBase hZ F.total.obj F.total.obj S q q S
  let E := Space.RelativeMorphism.baseEqEquiv (𝟙 S) (fun a : R => a.IsRelativeIso)
  let t := pullback.snd (𝟙 S) q
  let _ : IsIso t := inferInstanceAs (IsIso (pullback.snd (𝟙 S) q))
  let d (a : FixedAut X.hom m) := integerSiteMap B hZ hX hX a.val.hom
  let u (a : FixedAut X.hom m) : F.total.obj ⟶ F.total.obj := yoneda.map (d a)
  have hu (a : FixedAut X.hom m) : u a ≫ q = q := by
    have he : d a ≫ integerSiteMap B hZ hX hk X.hom = integerSiteMap B hZ hX hk X.hom :=
      (integerSiteMap_comp _ _).trans (congrArg _ a.property.1)
    change yoneda.map (d a) ≫ yoneda.map (integerSiteMap B hZ hX hk X.hom) = _
    rw [← yoneda.map_comp,he]
    rfl
  let pair (a : FixedAut X.hom m) :=
    (⟨t ≫ u a, by rw [Category.assoc,hu]⟩ :
      {l : pullback (𝟙 S) q ⟶ F.total.obj // l ≫ q = t ≫ q})
  have hi (a : FixedAut X.hom m) :
      (⟨𝟙 S,(pair a).val,(pair a).property⟩ : R).IsRelativeIso := by
    let _ : IsIso (d a) := by
      let T := BigFppfOver.toScheme B integerBase hZ
      let _ := (BigFppfOver.fullyFaithfulToScheme B integerBase hZ specULiftZIsTerminal).full
      let _ := (BigFppfOver.fullyFaithfulToScheme B integerBase hZ specULiftZIsTerminal).faithful
      let _ : IsIso (T.map (d a)) := a.val.isIso_hom
      exact isIso_of_reflects_iso (d a) T
    let _ : IsIso (u a) := inferInstanceAs (IsIso (yoneda.map (d a)))
    let c : R := ⟨𝟙 S,(pair a).val,(pair a).property⟩
    have he : c.baseChangeMap ≫ t = t ≫ u a :=
      Space.RelativeMorphism.baseChangeMap_comp_snd c
    let _ : IsIso (c.baseChangeMap ≫ t) := he.symm ▸ inferInstanceAs (IsIso (t ≫ u a))
    exact IsIso.of_isIso_comp_right c.baseChangeMap t
  let φ (a : FixedAut X.hom m) := E.symm ⟨pair a,hi a⟩
  have inj : Function.Injective φ := by
    intro a b hab
    have h : (pair a).val = (pair b).val := congrArg (fun l => l.val.val) (E.symm.injective hab)
    have e : d a = d b := yoneda.map_injective ((cancel_epi t).mp h)
    exact Subtype.ext (Iso.ext (congrArg (BigFppfOver.toScheme B integerBase hZ).map e))
  let α (a : FixedAut X.hom m) : (CurveFamily.autFunctor F).toFunctor.obj (op U) :=
    ⟨H.symm (φ a).val,by
      change (H (H.symm (φ a).val)).IsRelativeIso
      erw [H.apply_symm_apply (φ a).val]
      exact (φ a).property.2⟩
  have base (a : FixedAut X.hom m) :
      (CurveFamily.autFunctorProjection F).app (op U) (α a) = 𝟙 U := by
    change yonedaEquiv (H (H.symm (φ a).val)).base = 𝟙 U
    erw [H.apply_symm_apply (φ a).val, (φ a).property.1]
    exact (congrArg yonedaEquiv (yoneda.map_id U).symm).trans (yonedaEquiv_yoneda_map _)
  obtain ⟨ε,hε,_⟩ := exists_yonedaIso_autFunctor (hZ := hZ) X hk hdim
  let v (a : FixedAut X.hom m) : U ⟶ integerSiteObject B hZ hG := ε.inv.app (op U) (α a)
  have hv (a : FixedAut X.hom m) : ε.hom.app (op U) (v a) = α a :=
    (ε.app (op U)).toEquiv.apply_symm_apply _
  have v_over (a : FixedAut X.hom m) : (v a).left.hom ≫ G.hom = 𝟙 _ := by
    have eq : (CurveFamily.autFunctorProjection F).app _ (ε.hom.app (op U) (v a)) =
        v a ≫ integerSiteMap B hZ hG hk G.hom :=
      congrArg (fun l => l.app (op U) (v a)) hε
    rw [hv,base] at eq
    exact congrArg (BigFppfOver.toScheme B integerBase hZ).map eq.symm
  let _ : Finite G.left := fin
  let pt (a : FixedAut X.hom m) : G.left := (v a).left.hom (default : Spec (.of K))
  apply Finite.of_injective pt
  intro a b hab
  have eq : v a = v b := Over.OverMorphism.ext (ObjectProperty.hom_ext _
    (DeltaG.field_sections_ext G.hom (v_over a) (v_over b) hab))
  have ab : α a = α b := by rw [← hv a,eq,hv]
  exact inj (Subtype.ext (H.symm.injective (congrArg Subtype.val ab)))

set_option maxHeartbeats 2800000 in
/-- Finiteness for stable curves over algebraically closed fields. A
group with all its markings fixed injects into the entire automorphism group. -/
theorem finite_fixedAut_of_stable [IsAlgClosed K]
    (hs : IsStableCurveFamily B hZ (curveFamilyOfScheme X B hZ hk hdim))
    {r : ℕ} (m : Fin r → (Spec (.of K) ⟶ X.left)) : Finite (FixedAut X.hom m) := by
  let h := curvesFiberedCategory_isAlgebraicStack.{0,1} B hZ
  let x := curveFieldPoint X hk hdim h
  let I := autIsomSpace (hZ := hZ) X hk hdim
  let U := integerSiteObject B hZ hk
  let M := Stack.automorphismGroupSpace B integerBase hZ (curvesAlgebraicStack B hZ h).val
    (curvesAlgebraicStack B hZ h).property x.base ⟨x.obj,x.over⟩
  have hlft : Space.IsLocallyOfFiniteType B (Spec (.of K)) hk
      ((Space.isTerminal_yoneda_obj_base B (Spec (.of K)) hk).from I) :=
    Space.holdsOnEveryEtaleChart_of_isTerminal B (Spec (.of K)) hk
      (Stack.isTerminal_siteTerminalSpace B integerBase hZ U)
      (Space.isTerminal_yoneda_obj_base B (Spec (.of K)) hk) _ _
      (isLocallyOfFiniteType_automorphismGroupSpace_curveFieldPoint X hk hdim h)
  let _ : I.IsRepresentable :=
    Space.GroupOverField.isRepresentable_of_isSeparatedOver_of_isLocallyOfFiniteType
      (Iso.refl _) M (isSeparatedOver_autIsomSpace (hZ := hZ) X hk hdim) hlft
  let G := (autGroupScheme (hZ := hZ) X hk hdim).X
  let _ : LocallyOfFiniteType G.hom := locallyOfFiniteType_autGroupScheme (hZ := hZ) X hk hdim hlft
  let _ : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
  let _ : IsProper (X.left ↘ Spec (.of K)) := ‹IsProper X.hom›
  obtain ⟨hnodal,dim,hΓ,hg,ht,hb⟩ :=
    (isStableCurveFamily_curveFamilyOfScheme_iff hk X hdim).mp hs
  let _ : ConnectedSpace X.left := connectedSpace_of_isIso_globalSections K X.hom
  let _ : Unramified G.hom :=
    (unramified_autGroupScheme_iff_subsingleton_derivations (hZ := hZ) X hk hdim).mpr
      (Stacks.Curves.subsingleton_schemeMorphismDerivations_of_isStableOverAlgClosed
        Stacks.Curves.subsingleton_sheafDerivation_of_hasAtWorstNodalSingularities X.left
        dim hnodal hg ht hb)
  let _ : CompactSpace G.left := compact_aut X hk hdim hs
  let _ : LocallyQuasiFinite G.hom := locallyQuasiFinite_of_unramified _
  let _ : QuasiCompact G.hom := quasiCompact_of_compactSpace _
  have fin : Finite G.left := by
    have hpre := G.hom.finite_preimage_singleton default
    have full : G.hom ⁻¹' {default} = Set.univ :=
      Set.eq_univ_of_forall fun z => Subsingleton.elim (G.hom z) default
    rw [full] at hpre
    exact Set.finite_univ_iff.mp hpre
  exact finite_fixedAut_of_group (hZ := hZ) X hk hdim fin m

end Aut

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n k : ℕ} {G : DeltaGN.StableGraph g n}

set_option maxHeartbeats 1800000 in
theorem higher_genus_aut (P : VertexModels B hZ hC G) : P.HigherGenusAut := by
  intro i hw K _ _ hk b
  let D := P.components.baseChange b
  have sq : IsPullback (pullback.snd b (P.components.π i)) (D.π i) (P.components.π i) b :=
    (IsPullback.of_hasPullback _ _).flip
  have right : IsPullback (pullback.snd (P.restriction i) (P.model i).π)
      (P.components.π i) (P.model i).π (P.restriction i) :=
    (IsPullback.of_hasPullback _ _).flip
  let _ : IsProper (D.π i) := D.proper i
  let _ : Smooth (D.π i) := MorphismProperty.of_isPullback (P := @Smooth) sq (P.smooth i)
  let _ : GeometricallyConnected (D.π i) :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq (P.connected i)
  let _ : ConnectedSpace (D.X i) := GeometricallyConnected.connectedSpace_of_subsingleton (D.π i)
  let _ : IsIntegral (D.X i) := isIntegral_of_smooth_of_connectedSpace (D.π i)
  have hn := IsAtWorstNodalOfRelativeDimensionOne.of_isPullback
    (sq.paste_horiz right) (P.model i).globalNodeModel.nodal
  have dim := (CutComparison.numberingFactsOfNodal (D.π i) hn).dimension
  let Y := Over.mk (D.π i)
  let _ : IsProper Y.hom := D.proper i
  let facts := CutComparison.numberingFactsOfNodal (D.π i) hn
  have hg : 2 ≤ genus (D.π i) := (P.vertex_genus hk b i).symm ▸ hw
  have stable : IsStableCurveFamily B hZ (curveFamilyOfScheme Y B hZ hk dim.le) := by
    apply (isStableCurveFamily_curveFamilyOfScheme_iff hk Y dim.le).mpr
    let _ : (D.X i).Over (Spec (.of K)) := ⟨D.π i⟩
    let _ : IsProper (D.X i ↘ Spec (.of K)) := D.proper i
    exact ⟨facts.nodal, dim, facts.constants, hg, not_isRationalTail_of_irreducibleSpace K (D.X i),
      not_isRationalBridge_of_irreducibleSpace K (D.X i)⟩
  exact finite_fixedAut_of_stable Y hk dim.le stable (D.mark i)

/-- All pointed and unpointed cases for the same geometric pushout. -/
def PinchingData.toStablePinching {M : DeltaGN.Marked g n k}
    {P : VertexModels B hZ hC M.graph} (Q : PinchingData P) (h : DeltaGN.StableRange g n) :
    StablePinching B hZ hC M :=
  Q.stablePinchingOfHigherGenus (M := M) h (fun _ => P.higher_genus_aut)

end Moduli.Curves.PointedBoundary.VertexModels
end
