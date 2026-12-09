module

public import Moduli.Curves.PointedBoundaryAtlas
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamiliesEtaleLocallyHProjective
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilyRelativeDualizingSheafExists
public import StacksFrontier.AlgebraicGeometry.Quot.StableCurveFamilyTotalScheme

/-!
# Scheme models for the pointed boundary atlas

The zero-mark presentation has a scheme model of its universal curve.
For any number of marks, every stable pointed family has a projective
scheme model étale-locally on its base, as an object of the pointed
category with a morphism preserving every labelled section.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Moduli.CGP Moduli.Curves.StablePair Moduli.Curves.PointedFamilyBoundary

namespace Moduli.Curves.PointedBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase} {g n : ℕ}

/-- A fixed family whose underlying curve is stable has a single representing
scheme for its total space. -/
theorem representedTotal_of_stable (F : CurveFamily B hZ) (hF : IsStableCurveFamily B hZ F) :
    ∃ T : BigFppfOver B integerBase hZ, Nonempty (schemeSpace T ≅ F.total) := by
  obtain ⟨T, hT, ⟨e⟩⟩ :=
    CurveFamily.exists_iso_schemeSpace_total_of_isStableCurveFamily hF
      CurveFamily.exists_isRelativeDualizingSheaf_of_isPrestable
  exact ⟨integerSiteObject B hZ hT, ⟨e.symm⟩⟩

/-- On the smooth locus in genus at least two, the unmarked curve is stable
for every number of labels. Its total space is therefore a scheme. -/
theorem representedTotal_of_smoothPointed (hg : 2 ≤ g)
    (F : Pointed.Family B hZ n) (hF : Pointed.IsSmooth g F) :
    ∃ T : BigFppfOver B integerBase hZ, Nonempty (schemeSpace T ≅ F.curve.total) :=
  representedTotal_of_stable F.curve
    (((Moduli.Curves.StablePair.smooth_iff_smooth_and_stable hg F.curve).mp hF.2).2.1)

/-- Étale-locally on the base, a stable pointed object is represented by a projective
scheme over the new base. The morphism in the pointed category preserves the sections. -/
theorem exists_etale_projective_pointed_lift (X : StableObject B hZ g n)
    (x : (family X).curve.base.left.1) :
    ∃ (Y : StableObject B hZ g n) (f : Y ⟶ X),
      Etale f.hom.val.baseMap.left.hom ∧ x ∈ Set.range f.hom.val.baseMap.left.hom ∧
      ∃ (T : BigFppfOver B integerBase hZ) (p : T ⟶ (family Y).curve.base),
        IsProjectiveMorphism p.left.hom ∧
        ∃ e : schemeSpace T ≅ (family Y).curve.total,
          e.hom ≫ (family Y).curve.toBase = schemeSpaceMap p := by
  obtain ⟨J, V, φ, he, hc, hm⟩ :=
    CurveFamily.exists_etaleCovering_isPullback_isProjectiveMorphism (family X).curve
  obtain ⟨j, hj⟩ := hc x
  obtain ⟨Z, toCurve, projection, sq, hproj⟩ := hm j
  let Q : Model X := ⟨V j, Z, φ j, projection, toCurve, sq, he j⟩
  let F := (family X).curve
  let C := F.ofIsPullback B hZ Q.toBase Q.toCurve (schemeSpaceMap Q.projection) Q.square
  let m := F.homOfIsPullback B hZ Q.toBase Q.toCurve (schemeSpaceMap Q.projection) Q.square
  let Y : Pointed.Family B hZ n :=
    ⟨C, fun i => schemeSpaceMap (Q.mark i), fun i => by
      change schemeSpaceMap (Q.mark i) ≫ schemeSpaceMap Q.projection = 𝟙 _
      exact ((schemeSpaceFunctor B integerBase hZ).map_comp _ _).symm.trans
        ((congrArg (schemeSpaceFunctor B integerBase hZ).map (Q.mark_over i)).trans
          ((schemeSpaceFunctor B integerBase hZ).map_id _))⟩
  let a : Y ⟶ family X := ⟨m, Q.mark_toCurve⟩
  let Y' : StableObject B hZ g n := ⟨Y, Pointed.stable_of_hom a X.property⟩
  let f : Y' ⟶ X := ObjectProperty.homMk a
  refine ⟨Y', f, Q.etaleBase, hj, Q.curve, Q.projection, hproj, Iso.refl _, ?_⟩
  exact Category.id_comp _

/-- The right-hand side of the boundary atlas equivalence for zero labels. -/
theorem exists_presentation_with_scheme_curve_zero (B : BigFppfSite.{0})
    (hZ : B.Contains integerBase) (hC : B.Contains (Spec (CommRingCat.of ℂ)))
    (g : ℕ) (h : DeltaGN.StableRange g 0) :
    ∃ P : EtalePresentation B hZ (DeltaG.complexBaseObject B hZ hC) g 0,
      Smooth P.groupoid.objects.hom ∧ ∃ T : BigFppfOver B integerBase hZ,
        Nonempty (schemeSpace T ≅ (P.marked (Over.mk (𝟙 P.U))).curve.total) := by
  have hg : 2 ≤ g := by
    change 2 < 2 * g + 0 at h
    omega
  let P := emptyPresentation (BoundaryAtlas.complexPresentation B hZ hC g hg)
  let z := Over.mk (𝟙 P.U)
  have hF : Pointed.IsStable g (P.marked z) := (P.toStable.toFunctor.obj z).y.property
  have hU : IsStableCurveFamily B hZ (P.marked z).curve :=
    ((Pointed.isStable_zero (P.marked z)).mp hF).1
  exact ⟨P, BoundaryAtlas.complexChart_smooth B hZ hC g hg,
    representedTotal_of_stable (P.marked z).curve hU⟩

/-- The zero-mark boundary atlas with its scheme model of the universal curve. -/
theorem exists_boundary_atlas_with_scheme_curve_zero (B : BigFppfSite.{0})
    (hZ : B.Contains integerBase) (hC : B.Contains (Spec (CommRingCat.of ℂ)))
    (g : ℕ) (h : DeltaGN.StableRange g 0) :
    ∃ A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g 0,
      Smooth A.groupoid.objects.hom ∧ Nonempty A.CurveModel :=
  (exists_smooth_boundary_atlas_iff B hZ hC g 0 h).2
    (exists_presentation_with_scheme_curve_zero B hZ hC g h)

/-- Choose the zero-mark atlas together with the scheme model on that same atlas. -/
def complexChartZero (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (g : ℕ) (h : DeltaGN.StableRange g 0) :
    Σ A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g 0, A.CurveModel := by
  let hex := exists_boundary_atlas_with_scheme_curve_zero B hZ hC g h
  exact ⟨Classical.choose hex, Classical.choice (Classical.choose_spec hex).2⟩

/-!
For positive numbers of labels, the unresolved theorem in this module has the
following statement. The display is documentation.

    theorem exists_presentation_with_scheme_curve_succ (B : BigFppfSite.{0})
        (hZ : B.Contains integerBase) (hC : B.Contains (Spec (CommRingCat.of ℂ)))
        (g n : ℕ) (h : DeltaGN.StableRange g (n + 1)) :
        ∃ P : EtalePresentation B hZ (DeltaG.complexBaseObject B hZ hC) g (n + 1),
          Smooth P.groupoid.objects.hom ∧ ∃ T : BigFppfOver B integerBase hZ,
            Nonempty (schemeSpace T ≅ (P.marked (Over.mk (𝟙 P.U))).curve.total)

The étale morphism in `exists_etale_projective_pointed_lift` covers a point
of the base of a given family. Constructing a smooth scheme presenting the
whole pointed category still requires a moduli-level construction.
-/

end Moduli.Curves.PointedBoundary

end
