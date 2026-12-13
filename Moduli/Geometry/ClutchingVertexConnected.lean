module

public import Moduli.Geometry.ClutchingModels
public import Moduli.Geometry.ClutchingConnected
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyBaseChange
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
import StacksFrontier.AlgebraicGeometry.Quot.PrestableCurveFamilyFibres
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.AutomaticProperties
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.SmoothProperCurveCriteria

/-!
# Geometric connectedness of the universal curve on each vertex chart

Prestable curves have universally constant global functions. We use this
only at the algebraic closures of the residue fields of the chart, whose
spectra belong to the chosen site. Connectedness of the resulting curves
then implies geometric connectedness without any size restriction on
further extensions of the residue fields.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Moduli.Curves.PointedBoundary

/-- Test geometric connectedness using one specified geometric point over
each scheme point. We put the point first in the pullback, as in the chart
description of the family. -/
theorem geometricallyConnected_of_residue_closures {X S : Scheme.{0}} (f : X ⟶ S)
    (h : ∀ s : S, ConnectedSpace ↥(pullback
      (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
        (AlgebraicClosure (S.residueField s)))) ≫ S.fromSpecResidueField s) f)) :
    GeometricallyConnected f := by
  apply (GeometricallyConnected.iff_geometricallyConnected_fiber f).mpr
  intro s
  apply geometricallyConnected_of_connectedSpace_pullback_algebraicClosure (S.residueField s)
  let u := Spec.map (CommRingCat.ofHom
    (algebraMap (S.residueField s) (AlgebraicClosure (S.residueField s))))
  let e := pullbackLeftPullbackSndIso f (S.fromSpecResidueField s) u ≪≫
    pullbackSymmetry f (u ≫ S.fromSpecResidueField s)
  exact e.hom.homeomorph.connectedSpace_iff.mpr (h s)

open Opposite Moduli.CGP Moduli.Curves.StablePair
open LocalBranches PointedFamilyBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}

namespace Atlas.CurveModel

variable {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n} (C : A.CurveModel)

attribute [local instance] Space.pointTopology

/-- The curve over any field-valued chart point in the site has only
constant global functions. The point need not lie on the boundary. -/
theorem constants_at_field {K : Type} [Field K] (hk : B.Contains (Spec (.of K)))
    (p : Spec (.of K) ⟶ A.groupoid.objects.left) :
    IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.fst p C.π).appTop) := by
  let Q := globalNodeModel C
  let _ : IsProper C.π := Q.proper
  let z := Q.fieldPointAt hk p
  let f := pullback.fst p C.π
  have proper : IsProper f := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback p C.π).flip Q.proper
  let _ : LocallyOfFiniteType f := @IsProper.toLocallyOfFiniteType _ _ f proper
  let hV := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f hk
  let V : BigFppfOver B integerBase hZ := Over.mk (ObjectProperty.homMk
    (f ≫ z.siteObject.hom.hom) : B.obj hV ⟶ B.obj hZ)
  let v : V ⟶ z.siteObject := integerOverMap f
  let q : V ⟶ Q.curve := integerOverMap (pullback.snd p C.π)
  let a : z.siteObject ⟶ Q.base := integerOverMap p
  have ha : a ≫ Q.toBase = z.value := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    rfl
  have lifted : IsPullback q v Q.projection a := by
    apply IsPullback.of_map_of_faithful (BigFppfOver.toScheme B integerBase hZ)
    exact (IsPullback.of_hasPullback p C.π).flip
  have sq := (isPullback_schemeSpaceMap_iff.mpr lifted).paste_horiz Q.square
  have comp : schemeSpaceMap a ≫ schemeSpaceMap Q.toBase = schemeSpaceMap z.value :=
    ((schemeSpaceFunctor B integerBase hZ).map_comp a Q.toBase).symm.trans
      (congrArg (fun m => schemeSpaceMap m) ha)
  rw [comp] at sq
  have raw : IsPullback (schemeSpaceMap q ≫ Q.toCurve).hom (yoneda.map v)
      (PointedFamilyBoundary.family A.presentation.chartObject).curve.toBase.hom
      (yonedaEquiv.symm z.value) := by
    rw [show yonedaEquiv.symm z.value = yoneda.map z.value from
      yonedaEquiv.symm_apply_eq.mpr (yonedaEquiv_yoneda_map _).symm]
    exact AlgebraicSpaces.isPullback_hom B integerBase hZ sq
  exact (CurveFamily.fibre_standing_of_isPrestableCurveFamily
    (p := z) (prestable A.presentation.chartObject) raw).2.1

/-- Geometric connectedness of the represented chart family follows from
prestableness. This concerns its fibres, independently of whether the
parameter space is connected. -/
theorem geometricallyConnected : GeometricallyConnected C.π := by
  apply geometricallyConnected_of_residue_closures
  intro s
  let U := A.groupoid.objects.left
  let K := AlgebraicClosure (U.residueField s)
  let p : Spec (.of K) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap (U.residueField s) K)) ≫ U.fromSpecResidueField s
  have hk : B.Contains (Spec (.of K)) :=
    chartPointField_in_site B A.objects_in_site (𝟙 U) s
  have := C.constants_at_field hk p
  exact connectedSpace_of_isIso_globalSections K (pullback.fst p C.π)

end Atlas.CurveModel

namespace VertexModels

variable {G : DeltaGN.StableGraph g n} (P : VertexModels B hZ hC G)

/-- The pullback to the product of the open charts still has geometrically
connected fibres at every vertex. -/
theorem connected (v : G.graph.Vertex) : GeometricallyConnected (P.components.π v) := by
  let _ : GeometricallyConnected (P.model v).π := (P.model v).geometricallyConnected
  exact inferInstanceAs (GeometricallyConnected (pullback.fst (P.restriction v) (P.model v).π))

/-- Smoothness on the vertex open and the relative dimension of the
prestable family give smoothness of relative dimension one. -/
theorem smooth_one (v : G.graph.Vertex) : SmoothOfRelativeDimension 1 (P.components.π v) := by
  have hs := P.smooth v
  have hn : IsAtWorstNodalOfRelativeDimensionOne (P.components.π v) :=
    IsAtWorstNodalOfRelativeDimensionOne.of_isPullback
      (IsPullback.of_hasPullback (P.restriction v) (P.model v).π).flip
      (P.model v).globalNodeModel.nodal
  exact Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq _ 1 hn.1.2

/-- The disconnected family before identification is a smooth relative curve. -/
theorem projection_smooth_one : SmoothOfRelativeDimension 1 P.components.projection := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{0} 1)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @SmoothOfRelativeDimension 1)
    (f := P.components.π) P.smooth_one

/-- The actual clutched family has geometrically connected fibres. -/
theorem family_connected (a : P.components.AffinePairs) : GeometricallyConnected (P.family a) :=
  P.components.geometricallyConnected_toBase a P.connected

end VertexModels
end Moduli.Curves.PointedBoundary
end
