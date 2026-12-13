module

public import Moduli.Geometry.ClutchingRational
public import Moduli.Geometry.ClutchingRecoverSplitting
public import Moduli.Geometry.ClutchingChartTransfer
public import Moduli.Geometry.ClutchingPinchHigherGenus

/-!
# Comparison from the geometry of the vertex families

The forward and reverse directions have different inputs. Realization
only uses products of rational curves. Recovery only uses the graphs of
fully labelled tuples. Neither criterion assumes that the comparison
has any prescribed fibres or that any pair of atlas lifts agree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.Clutching Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}

namespace Atlas.CurveModel

variable (C : A.CurveModel) (h : DeltaGN.StableRange g n)

/-- No automorphism test, incidence identification or assumed atlas lift
is needed in the all-rational case. -/
theorem rationalPinchings_of_nodal_products
    (products : ∀ G : DeltaGN.StableGraph g n, G.AllWeightsZero → 0 < G.graph.edgeCount →
      ∃ P : VertexModels B hZ hC G,
        (∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom) ∧
        Nonempty P.PinchingData) :
    C.RationalPinchings h := by
  apply C.rationalPinchings_of_stable h
  intro G zero pos
  obtain ⟨P,ft,⟨Q⟩⟩ := products G zero pos
  let M : DeltaGN.Marked g n G.graph.edgeCount := ⟨G, Function.Embedding.refl _⟩
  exact ⟨Q.rationalPinching (M := M) h zero,ft⟩

/-- Recovery uses the geometric input only for graphs that occur.
All Jacobson conditions on the product arrows follow from finite type. -/
theorem closedRecovery_of_nodal_products (I : Labelsᵒᵖ)
    (products : ∀ y : A.Tuple I, IsClosed ({y} : Set (A.Tuple I)) →
      (C.markedGraph h I y).FullyLabelled →
      ∃ P : VertexModels B hZ hC (C.markedGraph h I y).graph,
        (∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom) ∧
        Nonempty P.PinchingData) :
    C.ClosedRecovery h I := by
  apply C.closedRecovery_of_stable h I
  intro y hy full
  obtain ⟨P,ft,⟨Q⟩⟩ := products y hy full
  exact ⟨Q.toStablePinching (M := C.markedGraph h I y) h,ft⟩

/-- A single supply of nodal products for nonempty edge sets suffices.
The original map is the one constructed in BoundaryToDeltaGN. -/
theorem toDeltaGN_isIso_of_nodal_products
    (ft : LocallyOfFiniteType A.groupoid.objects.hom)
    (products : ∀ G : DeltaGN.StableGraph g n, 0 < G.graph.edgeCount →
      ∃ P : VertexModels B hZ hC G,
        (∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom) ∧
        Nonempty P.PinchingData) :
    IsIso (C.toDeltaGN h) := by
  apply C.toDeltaGN_isIso_of_closed_pinchings h
  · apply C.rationalPinchings_of_nodal_products h
    intro G _ pos
    exact products G pos
  · intro I pos _
    refine ⟨C.jacobson_tuple h I ft, C.closedRecovery_of_nodal_products h I ?_⟩
    intro y _ full
    apply products
    exact Nat.zero_lt_of_lt ((C.markedGraph h I y).label ⟨0,pos⟩).isLt

end Atlas.CurveModel

/-- The missing positive-mark presentation statement in PointedPresentation,
spelled out here as an explicit input. The zero-mark case is in the project. -/
def PositivePresentations (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (.of ℂ))) : Prop :=
  ∀ g n : ℕ, DeltaGN.StableRange g (n+1) →
    ∃ P : EtalePresentation B hZ (DeltaG.complexBaseObject B hZ hC) g (n+1),
      Smooth P.groupoid.objects.hom ∧ ∃ T : BigFppfOver B integerBase hZ,
        Nonempty (schemeSpace T ≅ (P.marked (Over.mk (𝟙 P.U))).curve.total)

namespace PositivePresentations

variable (H : PositivePresentations B hZ hC)

include H in
theorem atlas (g n : ℕ) (h : DeltaGN.StableRange g n) :
    ∃ A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n,
      Smooth A.groupoid.objects.hom ∧ Nonempty A.CurveModel := by
  cases n with
  | zero => exact exists_boundary_atlas_with_scheme_curve_zero B hZ hC g h
  | succ n =>
    exact (exists_smooth_boundary_atlas_iff B hZ hC g (n+1) h).2 (H g n h)

include H in
theorem vertices (G : DeltaGN.StableGraph g n) :
    ∃ P : VertexModels B hZ hC G,
      ∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom := by
  classical
  choose a sm models using fun v : G.graph.Vertex =>
    H.atlas _ _ (G.stable_vertex v)
  refine ⟨⟨a,fun v => Classical.choice (models v)⟩, ?_⟩
  intro v
  let _ : Smooth (a v).groupoid.objects.hom := sm v
  exact inferInstanceAs (LocallyOfFiniteType (a v).groupoid.objects.hom)

include H in
theorem target_finite_type (A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n)
    (h : DeltaGN.StableRange g n) : LocallyOfFiniteType A.groupoid.objects.hom := by
  apply A.locallyOfFiniteType_of_presentation
  obtain ⟨U,sm,_⟩ := H.atlas _ _ h
  exact ⟨U.presentation,sm⟩

end PositivePresentations
end Moduli.Curves.PointedBoundary
end
