module

public import Moduli.Geometry.BoundaryTupleDensity
public import Moduli.Geometry.ClutchingCover

/-!
# Comparison via the smooth normalization of the fully labelled strata

This file uses the original comparison and the original coequalizer. The
clutching input is restricted to graphs with exactly the prescribed nodes.
No specialization relation or connectedness of any boundary stratum is an
input to the comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.CGP.DeltaGN.SmoothStrata

namespace Moduli.Curves.PointedBoundary.Atlas.CurveModel

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)

/-- The normalized components can be parametrized using any connected
presentations. No additional boundary atlases occur in this version. -/
theorem toDeltaGN_bijective_of_connected_clutching (I : Labelsᵒᵖ) (pos : 0 < I.unop.card)
    (glue : ∀ M : DeltaGN.Marked g n I.unop.card, M.FullyLabelled →
      ∃ P : M.graph.graph.Vertex → DeltaGN.ParameterChart, (∀ v, (P v).Connected) ∧
        Nonempty (Clutching (C.markedGraph h I)
          (A.sourceMap.app I) (A.targetMap.app I) M P)) :
    Function.Bijective ((C.toDeltaGN h).app I) := by
  have lc : LocallyConnectedSpace (A.Tuple I) :=
    locallyConnected_tuple (A := A) I (finite_branchMap C h)
  let p := (coequalizer.π A.sourceMap A.targetMap).app I
  have onto : Function.Surjective p := by
    intro z
    obtain ⟨x,hx⟩ := tupleClass_surjective A I z
    exact ⟨ConnectedComponents.mk x,hx⟩
  have agree : ∀ r, p (A.sourceMap.app I r) = p (A.targetMap.app I r) := fun r =>
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (coequalizer.condition A.sourceMap A.targetMap) I) r
  exact @DeltaGN.SmoothStrata.bijective (A.Tuple I) _ _ _ g n I.unop.card lc
    (C.markedGraph h I)
    (A.sourceMap.app I) (A.targetMap.app I) p onto agree ((C.toDeltaGN h).app I)
    (A.toDeltaGN_on_tuple C h I) (C.dense_fullyLabelled h I pos) glue

/-- The remaining geometric construction when using smooth opens of
pointed atlases at the vertices. All flags, including both flags of a loop,
are among the markings at the corresponding vertex. -/
def HasSmoothClutching (I : Labelsᵒᵖ) : Prop :=
  ∀ M : DeltaGN.Marked g n I.unop.card, M.FullyLabelled →
    ∃ P : ∀ v : M.graph.graph.Vertex, Atlas B hZ (DeltaG.complexBaseObject B hZ hC)
        (M.graph.graph.weight v) (M.graph.arity v),
      Nonempty (Clutching (C.markedGraph h I)
        (A.sourceMap.app I) (A.targetMap.app I) M (fun v => (P v).smoothChart))

/-- Connectedness is applied solely to the ordinary smooth pointed moduli
spaces indexed by vertices. Their stable range follows from graph stability. -/
theorem toDeltaGN_bijective_of_clutching (I : Labelsᵒᵖ) (pos : 0 < I.unop.card)
    (glue : C.HasSmoothClutching h I) : Function.Bijective ((C.toDeltaGN h).app I) := by
  apply C.toDeltaGN_bijective_of_connected_clutching h I pos
  intro M full
  obtain ⟨P,hP⟩ := glue M full
  exact ⟨_,fun v => (P v).smoothModuli_connected (M.graph.stable_vertex v),hP⟩

/-- All levels, including the augmentation and the empty levels. -/
theorem toDeltaGN_bijective_all_of_clutching
    (glue : ∀ I : Labelsᵒᵖ, 0 < I.unop.card → I.unop.card + 3 ≤ 3 * g + n →
      C.HasSmoothClutching h I)
    (I : Labelsᵒᵖ) : Function.Bijective ((C.toDeltaGN h).app I) := by
  by_cases hz : I.unop.card = 0
  · have eq : I = op (⟨0⟩ : Labels) := by
      apply Opposite.unop_injective
      change I.unop = ⟨0⟩
      exact (show ∀ J : Labels, J.card = 0 → J = ⟨0⟩ from by
        rintro ⟨j⟩ hJ
        exact congrArg Labels.mk hJ) I.unop hz
    rw [eq]
    exact C.toDeltaGN_bijective_augmentation h
  have pos := Nat.pos_of_ne_zero hz
  rcases Nat.lt_or_ge (3 * g + n) (I.unop.card + 3) with hi | hi
  · exact C.toDeltaGN_bijective_above_bound h I hi
  · exact C.toDeltaGN_bijective_of_clutching h I pos (glue I pos hi)

theorem toDeltaGN_isIso_of_clutching
    (glue : ∀ I : Labelsᵒᵖ, 0 < I.unop.card → I.unop.card + 3 ≤ 3 * g + n →
      C.HasSmoothClutching h I) :
    IsIso (C.toDeltaGN h) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro I
  exact (isIso_iff_bijective _).2 (C.toDeltaGN_bijective_all_of_clutching h glue I)

/-- A construction using only actual chart arrows and an open cover of
the parameter scheme. The two descent arguments are supplied by Lean. -/
theorem toDeltaGN_isIso_of_clutchingCovers
    (glue : ∀ I : Labelsᵒᵖ, 0 < I.unop.card → I.unop.card + 3 ≤ 3 * g + n →
      ∀ M : DeltaGN.Marked g n I.unop.card, M.FullyLabelled →
        ∃ P : ∀ v : M.graph.graph.Vertex, Atlas B hZ (DeltaG.complexBaseObject B hZ hC)
            (M.graph.graph.weight v) (M.graph.arity v),
          Nonempty (ClutchingCover (C.markedGraph h I)
            (A.sourceMap.app I) (A.targetMap.app I) M (fun v => (P v).smoothChart))) :
    IsIso (C.toDeltaGN h) := by
  apply C.toDeltaGN_isIso_of_clutching h
  intro I pos hi M full
  have lc : LocallyConnectedSpace (A.Tuple I) :=
    locallyConnected_tuple (A := A) I (finite_branchMap C h)
  obtain ⟨P,⟨D⟩⟩ := glue I pos hi M full
  exact ⟨P,⟨@ClutchingCover.toClutching g n I.unop.card (A.Tuple I) _ _ _ _ _ M
    (fun v => (P v).smoothChart) lc D⟩⟩

/-- In the unique stable case with no room for an edge, the entire comparison
is an isomorphism without any clutching assumption. -/
theorem toDeltaGN_isIso_three_pointed_rational (bound : 3 * g + n ≤ 3) :
    IsIso (C.toDeltaGN h) := by
  apply C.toDeltaGN_isIso_of_clutching h
  intro I pos hi
  omega

end Moduli.Curves.PointedBoundary.Atlas.CurveModel
end
