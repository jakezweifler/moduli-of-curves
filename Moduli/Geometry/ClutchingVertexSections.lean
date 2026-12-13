module

public import Moduli.Geometry.ClutchingNormalizedPieces
public import Moduli.Geometry.ClutchingIncidence
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Tactic.FinCases
import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType
import StacksFrontier.AlgebraicGeometry.Curves.LinearSeries

/-!
# The individual pointed curves cut out by a graph splitting

Index the points on each component by the slots of the *target* graph.
First take the inverse of the entire slot permutation, including its
independent interchanges of the two ends of each loop. This avoids
transport between different enumerations of the marks of a vertex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP Topology
open Moduli.Curves.LocalBranches Moduli.Curves.Clutching
open Moduli.Curves.PointedBoundary.Atlas.CurveModel

namespace Moduli.Curves.PointedBoundary.FibreNumbering

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
  {g n k : ℕ} {f : X ⟶ Spec (.of K)} {m : Fin n → X} {l : Fin k → X}
  (D : FibreNumbering f m l)

abbrev normalCurve := X.normalizationScheme
  (@finite_irreducibleComponents_of_isCompact X D.locallyNoetherian)

abbrev nu : D.normalCurve ⟶ X :=
  X.normalization (@finite_irreducibleComponents_of_isCompact X D.locallyNoetherian)

abbrev pieceProjection (v : Fin D.vertexCount) : piece D v ⟶ Spec (.of K) :=
  (pieceIdeal D v).subschemeι ≫ D.nu ≫ f

/-- Closedness lifts through a finite map. The whole preimage is closed,
and every singleton in that preimage is closed in its discrete topology. -/
private theorem closed_up {Y : Scheme.{0}} (π : Y ⟶ X) [IsFinite π] (y : Y)
    (hy : IsClosed ({π y} : Set X)) : IsClosed ({y} : Set Y) := by
  let T : Set Y := π ⁻¹' {π y}
  have hT : IsClosed T := hy.preimage π.continuous
  let _ : DiscreteTopology T :=
    isDiscrete_iff_discreteTopology.mp (π.isDiscrete_preimage_singleton (π y))
  let z : T := ⟨y,rfl⟩
  have hz : IsClosed ({z} : Set T) := isClosed_discrete _
  simpa only [Set.image_singleton, z] using hT.isClosedEmbedding_subtypeVal.isClosedMap _ hz

variable (hs : D.StableOfGenus g) {M : DeltaGN.Marked g n k}

/-- Underlying points before transporting the slots. -/
def specialPoint : Fin n ⊕ (Fin D.edgeCount × Fin 2) → D.normalCurve
  | .inl i => D.liftedMark i
  | .inr (e,t) => (D.flags e t).val

private theorem special_inj (inj : Function.Injective m)
    (good : ∀ i, (f.stalkMap (m i)).hom.FormallySmooth) :
    Function.Injective D.specialPoint := by
  have apart (i e t) : D.liftedMark i ≠ (D.flags e t).val := by
    intro h
    have eq : m i = (D.nodes e).val :=
      (D.mark_over i).symm.trans ((congrArg D.nu h).trans (D.flags e t).property)
    exact (D.nodes e).property (eq ▸ good i)
  rintro (i | ⟨e,t⟩) (j | ⟨d,u⟩) h
  · exact congrArg Sum.inl (inj ((D.mark_over i).symm.trans
      ((congrArg D.nu h).trans (D.mark_over j))))
  · exact (apart i d u h).elim
  · exact (apart j e t h.symm).elim
  · have ed : e = d := D.nodes.injective (Subtype.ext
      ((D.flags e t).property.symm.trans ((congrArg D.nu h).trans (D.flags d u).property)))
    subst d
    have tu : t = u := (D.flags e).injective (Subtype.ext h)
    subst u
    rfl

private theorem special_closed (facts : NumberingFibreFacts f g)
    (closed : ∀ i, IsClosed ({m i} : Set X)) (i) :
    IsClosed ({D.specialPoint i} : Set D.normalCurve) := by
  let _ : IsLocallyNoetherian X := D.locallyNoetherian
  let _ : IsProper f := facts.proper
  let _ : LocallyOfFinitePresentation f := locallyOfFinitePresentation facts.relNodal.1.1
  let _ : IsFinite D.nu := isFinite_normalizationOverField K f
  apply closed_up D.nu
  rcases i with i | ⟨e,t⟩
  · change IsClosed ({D.nu (D.liftedMark i)} : Set X)
    rw [show D.nu (D.liftedMark i) = m i from D.mark_over i]
    exact closed i
  · change IsClosed ({D.nu (D.flags e t).val} : Set X)
    rw [show D.nu (D.flags e t).val = (D.nodes e).val from (D.flags e t).property]
    exact closed_node f facts.relNodal (D.nodes e)

def slotPoint (s : DeltaGN.Marked.Splitting (D.marked hs) M) (i : M.graph.Slot) :
    D.normalCurve :=
  D.specialPoint ((D.marked hs).graph.slotEquiv.symm (s.slotEquiv.symm i))

variable (s : DeltaGN.Marked.Splitting (D.marked hs) M)

theorem slotPoint_leg (i : Fin n) :
    D.slotPoint hs s (M.graph.legSlot i) = D.liftedMark i := by
  rw [slotPoint, ← s.slotEquiv_leg, Equiv.symm_apply_apply]
  simp only [DeltaGN.StableGraph.legSlot, Equiv.symm_apply_apply]; rfl

theorem slotPoint_flag (e : Fin D.edgeCount) (t : Fin 2) :
    D.slotPoint hs s (M.graph.flagSlot (s.edge e) (s.side e t)) = (D.flags e t).val := by
  have h : s.slotEquiv.symm (M.graph.flagSlot (s.edge e) (s.side e t)) =
      (D.marked hs).graph.flagSlot e t :=
    (congrArg s.slotEquiv.symm (s.slotEquiv_flag e t).symm).trans
      (s.slotEquiv.symm_apply_apply _)
  rw [slotPoint, h]
  exact congrArg D.specialPoint ((D.marked hs).graph.slotEquiv.symm_apply_apply
    (Sum.inr (e,t)))

theorem slotPoint_vertex (i : M.graph.Slot) :
    D.vertexOf (D.slotPoint hs s i) = s.vertex.symm i.1 := by
  obtain ⟨j, rfl⟩ := s.slotEquiv.surjective i
  rw [s.slot_vertex, Equiv.symm_apply_apply]
  rcases (D.marked hs).graph.slot_cases j with ⟨a, rfl⟩ | ⟨e, t, rfl⟩
  · rw [s.slotEquiv_leg, slotPoint_leg]
    rfl
  · erw [s.slotEquiv_flag, slotPoint_flag]
    fin_cases t <;> rfl

theorem slotPoint_mem (i : M.graph.Slot) :
    D.slotPoint hs s i ∈ Set.range (pieceIdeal D (s.vertex.symm i.1)).subschemeι := by
  rw [← D.slotPoint_vertex hs s i]
  unfold pieceIdeal
  rw [Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
  change D.slotPoint hs s i ∈ (D.vertices (D.vertexOf (D.slotPoint hs s i))).val
  rw [vertexOf, Equiv.apply_symm_apply]
  exact mem_irreducibleComponent

/-- The sections on one normalized component, in the order prescribed by
the comparison graph. The chosen point is closed over the algebraically
closed field even when the original atlas point is not closed. -/
theorem exists_vertex_sections (facts : NumberingFibreFacts f g)
    (inj : Function.Injective m) (good : ∀ i, (f.stalkMap (m i)).hom.FormallySmooth)
    (closed : ∀ i, IsClosed ({m i} : Set X)) (v : M.graph.graph.Vertex)
    [IsProper (D.pieceProjection (s.vertex.symm v))] :
    ∃ a : Fin (M.graph.arity v) → (Spec (.of K) ⟶ piece D (s.vertex.symm v)),
      (∀ i, a i ≫ D.pieceProjection (s.vertex.symm v) = 𝟙 _) ∧
      Function.Injective (fun i => a i default) ∧
      ∀ i, (pieceIdeal D (s.vertex.symm v)).subschemeι (a i default) =
        D.slotPoint hs s ⟨v,i⟩ := by
  let w := s.vertex.symm v
  let j := (pieceIdeal D w).subschemeι
  let p := D.pieceProjection w
  let _ : LocallyOfFiniteType p := @IsProper.toLocallyOfFiniteType _ _ p
    (inferInstanceAs (IsProper (D.pieceProjection (s.vertex.symm v))))
  choose y hy using fun i : Fin (M.graph.arity v) => D.slotPoint_mem hs s ⟨v,i⟩
  have hc (i) : IsClosed ({y i} : Set (piece D w)) := by
    have hh : IsClosed ({j (y i)} : Set D.normalCurve) := by
      rw [show j (y i) = D.slotPoint hs s ⟨v,i⟩ from hy i]
      exact D.special_closed facts closed _
    have he : j ⁻¹' {j (y i)} = ({y i} : Set (piece D w)) := by
      ext z
      exact j.isClosedEmbedding.injective.eq_iff
    rw [← he]
    exact hh.preimage j.continuous
  let a (i) := pointOfClosedPoint p (y i) (hc i)
  have image (i) : j (a i default) = D.slotPoint hs s ⟨v,i⟩ := by
    unfold a
    rw [pointOfClosedPoint_apply]
    exact hy i
  refine ⟨a, fun i => pointOfClosedPoint_comp p _ _, ?_, image⟩
  intro i l eq
  have e : D.slotPoint hs s ⟨v,i⟩ = D.slotPoint hs s ⟨v,l⟩ :=
    (image i).symm.trans ((congrArg j eq).trans (image l))
  have u := D.special_inj inj good e
  have t := s.slotEquiv.symm.injective ((D.marked hs).graph.slotEquiv.symm.injective u)
  exact eq_of_heq (Sigma.mk.inj_iff.mp t).2

end Moduli.Curves.PointedBoundary.FibreNumbering
end
