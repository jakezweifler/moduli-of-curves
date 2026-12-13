module

public import Moduli.Geometry.BoundaryClutchingComparison
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Closed points of the comparison spaces

For an atlas locally of finite type over ℂ the finite branch powers are
Jacobson. The distinct-branch condition cuts out an open, so a closed point
of the tuple space is already closed in the power. The product of the
restricted vertex-arrow schemes is locally of finite type by étaleness.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 60000

namespace Moduli.Curves.PointedBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}

private theorem complex_point_of_closed {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ))
    (ft : LocallyOfFiniteType p) (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ u : Spec (.of ℂ) ⟶ X, u default = x ∧ u ≫ p = 𝟙 _ := by
  let _ : LocallyOfFiniteType p := ft
  exact ⟨pointOfClosedPoint p x hx, pointOfClosedPoint_apply p x hx default,
    pointOfClosedPoint_comp p x hx⟩

namespace Atlas.CurveModel

variable {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)

private theorem ordered_jacobson {D U : Scheme.{0}} (ν : D ⟶ U)
    [IsFinite ν] [JacobsonSpace U] (k : ℕ) :
    JacobsonSpace (BoundaryComplex.OrderedBranches ν k) := by
  let _ : IsFinite (BoundaryComplex.base ν k) :=
    TupleDensity.finite_tuple_power ν k
  let _ : JacobsonSpace (BoundaryComplex.Power ν k) :=
    LocallyOfFiniteType.jacobsonSpace (BoundaryComplex.base ν k)
  exact JacobsonSpace.of_isOpenEmbedding
    (BoundaryComplex.isOpen_orderedBranches ν k).isOpenEmbedding_subtypeVal

private theorem ordered_closed {D U : Scheme.{0}} (ν : D ⟶ U)
    [IsFinite ν] [JacobsonSpace U] (k : ℕ)
    (x : BoundaryComplex.OrderedBranches ν k) (hx : IsClosed {x}) :
    IsClosed ({x.val} : Set (BoundaryComplex.Power ν k)) := by
  let _ : IsFinite (BoundaryComplex.base ν k) :=
    TupleDensity.finite_tuple_power ν k
  let _ : JacobsonSpace (BoundaryComplex.Power ν k) :=
    LocallyOfFiniteType.jacobsonSpace (BoundaryComplex.base ν k)
  have eq := (BoundaryComplex.isOpen_orderedBranches ν k).isOpenEmbedding_subtypeVal.preimage_closedPoints
  exact (Set.ext_iff.mp eq x).mpr hx

include C h

/-- A Jacobson chart suffices, even without a finite-type structure map. -/
theorem jacobson_tuple_of_jacobson (I : Labelsᵒᵖ)
    [JacobsonSpace A.groupoid.objects.left] : JacobsonSpace (A.Tuple I) :=
  @ordered_jacobson _ _ A.branchMap (C.finite_branchMap h) ‹JacobsonSpace A.groupoid.objects.left› I.unop.card

theorem jacobson_tuple (I : Labelsᵒᵖ)
    (ft : LocallyOfFiniteType A.groupoid.objects.hom) : JacobsonSpace (A.Tuple I) := by
  let _ : JacobsonSpace A.groupoid.objects.left :=
    LocallyOfFiniteType.jacobsonSpace (Y := Spec (.of ℂ)) A.groupoid.objects.hom
  exact C.jacobson_tuple_of_jacobson h I

theorem exists_complex_tuple (I : Labelsᵒᵖ)
    (ft : LocallyOfFiniteType A.groupoid.objects.hom)
    (x : A.Tuple I) (hx : IsClosed ({x} : Set (A.Tuple I))) :
    ∃ u : Spec (.of ℂ) ⟶ BoundaryComplex.Power A.branchMap I.unop.card,
      u default = x.val ∧
      u ≫ BoundaryComplex.base A.branchMap I.unop.card ≫ A.groupoid.objects.hom = 𝟙 _ := by
  let _ : JacobsonSpace A.groupoid.objects.left :=
    LocallyOfFiniteType.jacobsonSpace (Y := Spec (.of ℂ)) A.groupoid.objects.hom
  let _ : IsFinite A.branchMap := C.finite_branchMap h
  let _ : IsFinite (BoundaryComplex.base A.branchMap I.unop.card) :=
    TupleDensity.finite_tuple_power A.branchMap _
  exact complex_point_of_closed _
    (@locallyOfFiniteType_comp _ _ _ (BoundaryComplex.base A.branchMap I.unop.card)
      _ inferInstance ft) x.val (ordered_closed A.branchMap I.unop.card x hx)

end Atlas.CurveModel

namespace VertexModels

variable {G : DeltaGN.StableGraph g n} (P : VertexModels B hZ hC G)

private theorem restricted_arrow_ft {X R : Scheme.{0}} (s t : R ⟶ X)
    (U : X.Opens) (hs : Etale s) :
    LocallyOfFiniteType (s.resLE U ((s ⁻¹ᵁ U) ⊓ (t ⁻¹ᵁ U)) inf_le_left) := by
  let _ : Etale s := hs
  infer_instance

theorem product_locallyOfFiniteType
    (ft : ∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom) :
    LocallyOfFiniteType (WidePullback.base P.baseMap) :=
  widePullback_locallyOfFiniteType P.baseMap (fun v =>
    @locallyOfFiniteType_comp _ _ _ (P.locus v).ι _ inferInstance (ft v))

theorem arrows_locallyOfFiniteType
    (ft : ∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom) :
    LocallyOfFiniteType (WidePullback.base P.arrows.base) := by
  apply widePullback_locallyOfFiniteType
  intro v
  have src : LocallyOfFiniteType (P.arrows.src v) :=
    restricted_arrow_ft (P.atlas v).groupoid.source.left (P.atlas v).groupoid.target.left
      (P.locus v) (P.atlas v).etaleSource
  exact @locallyOfFiniteType_comp _ _ _ (P.arrows.src v) (P.baseMap v) src
    (@locallyOfFiniteType_comp _ _ _ (P.locus v).ι _ inferInstance (ft v))

theorem arrows_jacobson
    (ft : ∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom) :
    JacobsonSpace P.arrows.space := by
  let _ : LocallyOfFiniteType (WidePullback.base P.arrows.base) :=
    P.arrows_locallyOfFiniteType ft
  exact LocallyOfFiniteType.jacobsonSpace (WidePullback.base P.arrows.base)

theorem exists_complex_arrow
    (ft : ∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom)
    (z : P.arrows.space) (hz : IsClosed ({z} : Set P.arrows.space)) :
    ∃ u : Spec (.of ℂ) ⟶ P.arrows.space,
      u default = z ∧ u ≫ WidePullback.base P.arrows.base = 𝟙 _ :=
  complex_point_of_closed _ (P.arrows_locallyOfFiniteType ft) z hz

end VertexModels

end Moduli.Curves.PointedBoundary
end
