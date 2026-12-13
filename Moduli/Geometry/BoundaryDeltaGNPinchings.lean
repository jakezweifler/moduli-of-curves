module

public import Moduli.Geometry.ClutchingCriteria
public import Moduli.Geometry.ClutchingLoopPairs
public import Moduli.Geometry.ClutchingLocal

/-!
# Realization, recovery and the comparison map

The remaining local input concerns only the scheme pushout of a smooth
proper curve along disjoint pairs of sections. It makes no reference to
a graph, a moduli stack or the comparison map. For a supplied family of
atlases one may instead use the graph-specific criteria below.

The downstream isomorphism still uses connectedness of smooth moduli
through BoundaryClutchingComparison. Realization constructs points of
the smooth genus-zero charts from marked projective lines.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.Clutching

namespace Moduli.Curves.Clutching

/-- The local geometric input. No connectedness of the smooth source
is assumed. Both branches may belong to the same connected component. -/
def ClosedNodeCharts : Prop :=
  ∀ {S X : Scheme.{0}} [IsLocallyNoetherian S] [JacobsonSpace S]
    (π : X ⟶ S) [IsProper π] [SmoothOfRelativeDimension 1 π]
    {E : Type} [Finite E] (D : Pinching π E) (e : E) (s : S),
    IsClosed ({s} : Set S) → Nonempty (SplitChart D.toBase (D.node e s))

end Moduli.Curves.Clutching

namespace Moduli.Curves.PointedBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}

namespace VertexModels

variable {G : DeltaGN.StableGraph g n} (P : VertexModels B hZ hC G)

/-- Produce pinching data from the local models at closed section points.
The affine-pair condition also holds when the flags are on the same vertex. -/
theorem pinching_of_charts
    (ft : ∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom)
    (charts : ClosedNodeCharts) : Nonempty P.PinchingData := by
  let _ : IsLocallyNoetherian P.product := P.product_locallyNoetherian ft
  let _ : JacobsonSpace P.product := P.product_jacobson ft
  let _ : IsProper P.components.projection := P.components.proper_projection
  let _ : SmoothOfRelativeDimension 1 P.components.projection := P.projection_smooth_one
  exact ⟨P.ofClosedCharts P.affinePairs ft
    (charts P.components.projection (P.components.pinch P.affinePairs))⟩

end VertexModels

namespace Atlas.CurveModel

variable (C : A.CurveModel) (h : DeltaGN.StableRange g n)

/-- Surjectivity input requires only the pointed genus-zero charts.
In particular no connectedness input for any moduli space is supplied. -/
theorem rationalPinchings_of_charts
    (rational : ∀ r, DeltaGN.StableRange 0 r →
      ∃ U : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) 0 r,
        LocallyOfFiniteType U.groupoid.objects.hom ∧ Nonempty U.CurveModel)
    (charts : ClosedNodeCharts) : C.RationalPinchings h := by
  classical
  apply C.rationalPinchings_of_nodal_products h
  intro G zero _
  have vertex (v : G.graph.Vertex) :
      ∃ U : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) (G.graph.weight v) (G.arity v),
        LocallyOfFiniteType U.groupoid.objects.hom ∧ Nonempty U.CurveModel := by
    have hv := G.stable_vertex v
    rw [zero v] at hv ⊢
    exact rational _ hv
  choose U ft models using vertex
  let P : VertexModels B hZ hC G := ⟨U,fun v => Classical.choice (models v)⟩
  exact ⟨P,ft,P.pinching_of_charts ft charts⟩

/-- The arrow comparison and its Jacobson condition come from the same
models as the comparison of the normalized vertex curves. -/
theorem closedRecovery_of_charts (I : Labelsᵒᵖ)
    (present : PositivePresentations B hZ hC)
    (charts : ClosedNodeCharts) : C.ClosedRecovery h I := by
  apply C.closedRecovery_of_nodal_products h I
  intro y _ _
  obtain ⟨P,ft⟩ := present.vertices (C.markedGraph h I y).graph
  exact ⟨P,ft,P.pinching_of_charts ft charts⟩

theorem jacobson_and_closedRecovery (I : Labelsᵒᵖ)
    (present : PositivePresentations B hZ hC)
    (charts : ClosedNodeCharts) :
    JacobsonSpace (A.Tuple I) ∧ C.ClosedRecovery h I :=
  ⟨C.jacobson_tuple h I (present.target_finite_type A h),
    C.closedRecovery_of_charts h I present charts⟩

/-- Apply the project's closed-points criterion to the original comparison
map. The presentation and local chart hypotheses are explicit. -/
theorem toDeltaGN_isIso_of_vertex_charts
    (present : PositivePresentations B hZ hC) (charts : ClosedNodeCharts) :
    IsIso (C.toDeltaGN h) := by
  apply C.toDeltaGN_isIso_of_closed_pinchings h
  · apply C.rationalPinchings_of_charts h _ charts
    intro r hr
    obtain ⟨U,sm,model⟩ := present.atlas 0 r hr
    let _ : Smooth U.groupoid.objects.hom := sm
    exact ⟨U,inferInstance,model⟩
  · intro I _ _
    exact C.jacobson_and_closedRecovery h I present charts

end Atlas.CurveModel
end Moduli.Curves.PointedBoundary
end
