module

public import Moduli.Geometry.BoundaryToDeltaGN
public import Moduli.Geometry.DeltaGNStrata
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# The boundary comparison for any pointed atlas

The map is the existing `C.toDeltaGN h`. Surjectivity alone only requires
realization of fully labelled graphs with all weights zero. For the isomorphism
we also use exact strata with partial labellings, specialization along graph
contractions, and connectedness of each stratum modulo the overlap.

The geometric hypotheses are arguments of the theorems below. Existence of
a pointed atlas is a separate question.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP

namespace Moduli.Curves.PointedBoundary.Atlas.CurveModel

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)

private theorem projection_surjective (A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n)
    (I : Labelsᵒᵖ) :
    Function.Surjective ((coequalizer.π A.sourceMap A.targetMap).app I) := by
  let E := (evaluation Labelsᵒᵖ (Type 0)).obj I
  change Function.Surjective (E.map (coequalizer.π A.sourceMap A.targetMap))
  exact (epi_iff_surjective _).mp (by infer_instance)

/-- Every boundary cell has an actual ordered tuple on this atlas. -/
theorem tupleClass_surjective (A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n)
    (I : Labelsᵒᵖ) : Function.Surjective (A.tupleClass I) := by
  intro z
  obtain ⟨a, ha⟩ := projection_surjective A I z
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe a
  exact ⟨x, (congrArg (fun u => (coequalizer.π A.sourceMap A.targetMap).app I u) hx).trans ha⟩

/-- A single ordered tuple for each fully labelled graph of rational
components suffices. A further refinement of that graph is allowed. -/
theorem toDeltaGN_surjective_of_rational
    (realize : ∀ G : DeltaGN.StableGraph g n, G.AllWeightsZero →
      ∃ x : A.Tuple (op ⟨G.graph.edgeCount⟩),
        DeltaGN.Contracts (C.markedGraph h (op ⟨G.graph.edgeCount⟩) x)
          ⟨G, Function.Embedding.refl _⟩)
    (I : Labelsᵒᵖ) : Function.Surjective ((C.toDeltaGN h).app I) := by
  refine DeltaGN.surjective_of_zero_weight_graphs (C.toDeltaGN h) ?_ I
  intro G hG
  obtain ⟨x, hx⟩ := realize G hG
  exact ⟨A.tupleClass _ x, (A.toDeltaGN_on_tuple C h _ x).trans (Quot.sound hx)⟩

/-- The graph bound forces both sides to be empty in every higher level. -/
theorem toDeltaGN_bijective_above_bound (I : Labelsᵒᵖ)
    (hi : 3 * g + n < I.unop.card + 3) :
    Function.Bijective ((C.toDeltaGN h).app I) := by
  let empty : IsEmpty ((DeltaGN g n h).obj I) :=
    DeltaGN.level_isEmpty_of_edge_bound h hi
  exact ⟨fun x _ _ => (empty.false ((C.toDeltaGN h).app I x)).elim,
    fun z => (empty.false z).elim⟩

/-- Only graph types and geometric witnesses appear in the hypotheses.
In particular no equality of graph quotient classes is assumed to lift. -/
theorem toDeltaGN_bijective_of_strata (I : Labelsᵒᵖ)
    (realize : DeltaGN.Strata.RealizesRational (C.markedGraph h I))
    (specialize : DeltaGN.Strata.HasSpecializations (C.markedGraph h I))
    (connect : DeltaGN.Strata.ConnectedStrata (C.markedGraph h I)
      (A.sourceMap.app I) (A.targetMap.app I)) :
    Function.Bijective ((C.toDeltaGN h).app I) := by
  let p := (coequalizer.π A.sourceMap A.targetMap).app I
  have agree : ∀ r, p (A.sourceMap.app I r) = p (A.targetMap.app I r) := fun r =>
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (coequalizer.condition A.sourceMap A.targetMap) I) r
  exact DeltaGN.Strata.bijective_of_strata (C.markedGraph h I)
    (A.sourceMap.app I) (A.targetMap.app I) p (projection_surjective A I)
    agree ((C.toDeltaGN h).app I) (A.toDeltaGN_on_tuple C h I)
    realize specialize connect

/-- The comparison is an isomorphism once the geometric inputs are
available in the finite range of potentially nonempty levels. -/
theorem toDeltaGN_isIso_of_strata
    (realize : ∀ I : Labelsᵒᵖ, I.unop.card + 3 ≤ 3 * g + n →
      DeltaGN.Strata.RealizesRational (C.markedGraph h I))
    (specialize : ∀ I : Labelsᵒᵖ, I.unop.card + 3 ≤ 3 * g + n →
      DeltaGN.Strata.HasSpecializations (C.markedGraph h I))
    (connect : ∀ I : Labelsᵒᵖ, I.unop.card + 3 ≤ 3 * g + n →
      DeltaGN.Strata.ConnectedStrata (C.markedGraph h I)
        (A.sourceMap.app I) (A.targetMap.app I)) :
    IsIso (C.toDeltaGN h) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro I
  apply (isIso_iff_bijective _).2
  rcases Nat.lt_or_ge (3 * g + n) (I.unop.card + 3) with hi | hi
  · exact C.toDeltaGN_bijective_above_bound h I hi
  · exact C.toDeltaGN_bijective_of_strata h I (realize I hi) (specialize I hi) (connect I hi)

end Moduli.Curves.PointedBoundary.Atlas.CurveModel

end
