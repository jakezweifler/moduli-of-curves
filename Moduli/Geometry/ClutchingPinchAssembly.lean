module

public import Moduli.Geometry.ClutchingPinchRational
public import Moduli.Geometry.ClutchingPinchUnmarked

/-! # Assembly of stable pinching data -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Moduli.CGP
open Moduli.Curves.Clutching Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary.VertexModels.PinchingData

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n k : ℕ}
    {G : DeltaGN.StableGraph g n} {P : VertexModels B hZ hC G}

/-- Only positively marked families require a pointwise automorphism test. -/
def StabilityTests (_Q : PinchingData P) : Prop :=
  0 < n → P.FiniteVertexAut

theorem stable_of_tests (Q : PinchingData P) (h : DeltaGN.StableRange g n)
    (t : Q.StabilityTests) : Pointed.IsStable g Q.pointed := by
  cases n with
  | zero => exact Q.unmarked_stable h
  | succ m => exact Q.pointed_stable h (t (Nat.succ_pos _))

/-- The actual pushout with its given labels. -/
def stablePinching {M : DeltaGN.Marked g n k} {P : VertexModels B hZ hC M.graph}
    (Q : PinchingData P) (h : DeltaGN.StableRange g n) (t : Q.StabilityTests) :
    StablePinching B hZ hC M := ⟨P,Q,Q.stable_of_tests h t⟩

/-- For an all-rational graph the three-point theorem discharges every
remaining automorphism test. No restriction on the number of legs. -/
def rationalPinching {M : DeltaGN.Marked g n k} {P : VertexModels B hZ hC M.graph}
    (Q : PinchingData P) (h : DeltaGN.StableRange g n) (zero : M.graph.AllWeightsZero) :
    StablePinching B hZ hC M :=
  Q.stablePinching (M := M) h (fun _ => P.rational_vertex_aut zero)

end Moduli.Curves.PointedBoundary.VertexModels.PinchingData
end
