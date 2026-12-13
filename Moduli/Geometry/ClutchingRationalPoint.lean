module

public import Moduli.Geometry.ClutchingSmoothFibre
public import Mathlib.Analysis.Complex.Polynomial.Basic
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineProperties
import StacksFrontier.AlgebraicGeometry.Curves.ProjectiveLinesGluedAtDoublePointsPoints
import StacksFrontier.AlgebraicGeometry.Curves.SmoothVectorFields
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineProjModel
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedPoint

/-!
# A point on each smooth genus-zero vertex chart

Mark the projective line at the first finitely many nonnegative integers
in its affine chart. Realizing this pointed curve on the atlas proves
nonemptiness independently of any connectedness theorem for moduli.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Moduli.CGP

namespace Moduli.Curves.PointedBoundary.Atlas.CurveModel

open Polynomial in
private theorem affine_points_injective :
    Function.Injective (fun t : ℂ => projectiveLineXChartPoint t default) := by
  intro a b hab
  have pt (x : Spec (.of ℂ)) :
      projectiveLineXChartPoint a x = projectiveLineXChartPoint b x := by
    rw [Subsingleton.elim x default]
    exact hab
  have eq : projectiveLineXChartPoint a = projectiveLineXChartPoint b :=
    projectiveLine_point_ext (projectiveLineXChartPoint_comp_structureMorphism a)
      (projectiveLineXChartPoint_comp_structureMorphism b) (pt _)
  rw [projectiveLineXChartPoint, projectiveLineXChartPoint, cancel_mono] at eq
  have he := congrArg (fun φ : CommRingCat.of ℂ[X] ⟶ CommRingCat.of ℂ => φ.hom X)
    (Spec.map_injective eq)
  simpa using he

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 2000000 in
/-- A model of the pointed genus-zero moduli problem contains a smooth
point for every stable number of markings. -/
theorem smooth_open_nonempty_of_genus_zero (C : A.CurveModel)
    (h : DeltaGN.StableRange g n) (zero : g = 0) :
    Nonempty ↥((smoothOpen A).toScheme) := by
  let f := projectiveLine ℂ ↘ Spec (.of ℂ)
  let e := projectiveLineIsoProj ℂ
  have he := projectiveLineIsoProj_hom_comp_projToSpecCoeff ℂ
  let _ : IsProper f := isProper_of_iso_projectiveLine f e he
  let hc : IsCurve ℂ f := isCurve_of_iso_projectiveLine f e he
  let _ : Smooth f := smooth_of_iso_projectiveLine f e he
  let _ : SmoothOfRelativeDimension 1 f :=
    Stacks.Curves.smoothOfRelativeDimension_one_of_isCurve f
  let _ : IsIntegral (projectiveLine ℂ) := hc.toIsVariety.toIsIntegral
  let _ : GeometricallyConnected f :=
    geometricallyConnected_of_connectedSpace_of_section f (projectiveLineXChartPoint (0 : ℂ))
      (projectiveLineXChartPoint_comp_structureMorphism _)
  have hg : genus f = g := (genus_of_iso_projectiveLine f e he).trans zero.symm
  let m (i : Fin n) := projectiveLineXChartPoint (i.val : ℂ)
  have hm (i : Fin n) : m i ≫ f = 𝟙 _ := projectiveLineXChartPoint_comp_structureMorphism _
  have inj : Function.Injective (fun i => m i default) := by
    intro i j hij
    have hcast : (i.val : ℂ) = (j.val : ℂ) := affine_points_injective hij
    exact Fin.ext (Nat.cast_injective hcast)
  obtain ⟨p,_⟩ := C.realize_smooth_fibre h hC (𝟙 _) f hg m hm inj
  exact ⟨p default⟩

end Moduli.Curves.PointedBoundary.Atlas.CurveModel
end
