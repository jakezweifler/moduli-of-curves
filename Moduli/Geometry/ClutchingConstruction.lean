module

public import Moduli.Geometry.ClutchingLocal
public import Moduli.Geometry.ClutchingGenus
public import Moduli.Geometry.ClutchingNormalization
public import Moduli.Geometry.ClutchingLifts

/-!
# From vertex charts to the family used in the comparison

For locally finite type vertex charts over the complex numbers we need
split charts only above closed base points. Only vertices carrying loops
need the local projectivity hypothesis. The genus is then supplied by the
identification of the components of the normalization.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP
open Moduli.Curves.Clutching Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary.VertexModels

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n k : ℕ}
    {G : DeltaGN.StableGraph g n} (P : VertexModels B hZ hC G)

theorem product_jacobson
    (ft : ∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom) :
    JacobsonSpace P.product := by
  have : LocallyOfFiniteType (WidePullback.base P.baseMap) :=
    widePullback_locallyOfFiniteType P.baseMap (fun v =>
      @locallyOfFiniteType_comp _ _ _ (P.locus v).ι _ inferInstance (ft v))
  exact LocallyOfFiniteType.jacobsonSpace (WidePullback.base P.baseMap)

theorem pairs_of_loops (loops : ∀ e : G.graph.Edge, G.graph.src e = G.graph.dst e →
    IsLocallyProjective (P.components.π (G.graph.src e))) : P.components.AffinePairs :=
  P.components.affine_pairs_of_locallyProjective_loops loops

theorem ofClosedCharts (a : P.components.AffinePairs)
    (ft : ∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom)
    (charts : ∀ e s, IsClosed ({s} : Set P.product) →
      Nonempty (SplitChart (P.family a) (P.components.node a e s))) : PinchingData P := by
  let _ := P.product_jacobson ft
  exact ⟨a, P.product_locallyNoetherian ft,
    P.components.nodal_of_split_charts_at_closed_nodes a P.smooth_one charts⟩

namespace PinchingData

variable {P}

/-- Pulling the normalization map back from the glued curve gives the
normalization of the field fibre, with the map to that fibre specified. -/
theorem normalization_at (Q : PinchingData P) {K : Type} [Field K]
    (a : Spec (.of K) ⟶ P.product) :
    let j := pullback.fst (P.family Q.affine) a
    let b := P.components.glue Q.affine
    ∃ (L : IsLocallyNoetherian (pullback (P.family Q.affine) a))
      (e : pullback b j ≅ (pullback (P.family Q.affine) a).normalizationScheme
        (@finite_irreducibleComponents_of_isCompact _ L)),
      e.hom ≫ (pullback (P.family Q.affine) a).normalization
        (@finite_irreducibleComponents_of_isCompact _ L) = pullback.snd b j := by
  let π := P.family Q.affine
  let j := pullback.fst π a
  let b := P.components.glue Q.affine
  let _ : IsProper π := Q.proper
  let _ : IsLocallyNoetherian (pullback π a) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd π a)
  let _ := P.projection_smooth_one
  exact ⟨inferInstance, (P.components.pinch Q.affine).normalization_after_field
    (IsPullback.of_hasPullback π a) (IsPullback.of_hasPullback b j)⟩

/-- Positive markings. No separate assumption on the arithmetic genus of
the glued curve or a choice of its atlas lifts is required. -/
def stablePinchingSucc {m : ℕ} {M : DeltaGN.Marked g (m+1) k}
    {P : VertexModels B hZ hC M.graph} (Q : PinchingData P)
    (hr : DeltaGN.StableRange g (m+1)) (components : Q.GeometricGraph)
    (fibres : ∀ (K : Type) [Field K] [IsAlgClosed K] (Z : Pointed.Family B hZ (m+1))
      (b : Z.curve.base.left.1 ≅ Spec (.of K)), (Z ⟶ Q.pointed) →
      ¬ IsSmoothFamily B hZ Z.curve → Nonempty (NormalizedFibre Z b)) :
    StablePinching B hZ hC M :=
  ⟨P,Q,Q.stable_succ hr (Q.genus_of_geometricGraph components) fibres⟩

/-- No markings. Use the unpointed moduli predicate on the same family. -/
def stablePinchingZero {M : DeltaGN.Marked g 0 k}
    {P : VertexModels B hZ hC M.graph} (Q : PinchingData P)
    (components : Q.GeometricGraph)
    (fibres : ∀ p : Space.FieldValuedPoint B integerBase hZ (schemeSpace Q.absoluteBase).obj,
      HasGenusTwoNoRationalTailNoRationalBridge p.carrier
        ((BigFppfOver.toScheme B integerBase hZ).map
          (pullback.snd Q.projection (show p.siteObject ⟶ Q.absoluteBase from p.value)))) :
    StablePinching B hZ hC M :=
  ⟨P,Q,Q.stable_zero (Q.genus_of_geometricGraph components) fibres⟩

end PinchingData
end Moduli.Curves.PointedBoundary.VertexModels
end
