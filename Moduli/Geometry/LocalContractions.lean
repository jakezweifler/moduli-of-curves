module

public import Moduli.Geometry.BoundaryGraph
public import Moduli.Geometry.TupleSpecialization
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Local contractions of marked dual graphs

The tuple power carries a map to the curve for every coordinate. A given
atlas provides the sections at the marks and the geometric numberings.
We apply the comparison on the power before restricting to the ordered locus.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open scoped BigOperators

namespace Moduli.Curves.PointedBoundary.Atlas.CurveModel

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)

open CutComparison LocalBranches PointedFamilyBoundary Stacks.Divisors

private def numberedCurve (I : Labelsᵒᵖ) (x : A.Tuple I) :
    CutComparison.Curve (TupleField x) g n I.unop.card where
  Z := C.fibre x
  p := C.fibreMap x
  marks := fun i => C.fibreMark x i default
  selected := fun i => C.fibreNode (C.nodeNormalization h) x i default
  F := Classical.choose (C.exists_stableNumbering h I x)
  stable := Classical.choose_spec (C.exists_stableNumbering h I x)

/-- The coordinate is followed by the specified normalization-to-node map.
Its value is a morphism into the total curve, before taking points. -/
private def selectedMap (I : Labelsᵒᵖ) (i : Fin I.unop.card) :
    BoundaryComplex.Power A.branchMap I.unop.card ⟶ C.total.left.1 :=
  BoundaryComplex.coord A.branchMap i ≫ (C.nodeNormalization h).node

private theorem selectedMap_over (I : Labelsᵒᵖ) (i : Fin I.unop.card) :
    selectedMap C h I i ≫ C.π = BoundaryComplex.base A.branchMap I.unop.card := by
  simp only [selectedMap, Category.assoc, NodeNormalization.node_over,
    BoundaryComplex.coord, BoundaryComplex.base, WidePullback.π_arrow]

private def onTuplePower (I : Labelsᵒᵖ) (x : A.Tuple I) :
    OnPower (numberedCurve C h I x) C.π C.mark (BoundaryComplex.base A.branchMap I.unop.card)
      (selectedMap C h I) (tuplePoint x) where
  j := pullback.snd (basePoint x) C.π
  cart := (IsPullback.of_hasPullback (basePoint x) C.π).flip
  mark := C.fibreMark x
  mark_id := C.fibreMark_over x
  mark_map i := by
    change C.fibreMark x i ≫ pullback.snd (basePoint x) C.π = basePoint x ≫ C.mark i
    rw [fibreMark, pullback.lift_snd]
  mark_val _ := rfl
  node := C.fibreNode (C.nodeNormalization h) x
  node_id := C.fibreNode_over (C.nodeNormalization h) x
  node_map i := by
    change C.fibreNode (C.nodeNormalization h) x i ≫ pullback.snd (basePoint x) C.π =
      tuplePoint x ≫ selectedMap C h I i
    rw [fibreNode, pullback.lift_snd, Category.assoc, selectedMap]
  node_val _ := rfl

private theorem mark_avoids_incidence (i : Fin n) (z : A.groupoid.objects.left) :
    C.mark i z ∉ Set.range (relativeSingularIdeal C.π).subschemeι := by
  let F := globalNodeModel C
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : LocallyOfFinitePresentation C.π := F.locallyFP
  let _ : Flat C.π := flat F.nodal.1.1
  have hd := (relativeDimension_iff_forall_topologicalKrullDimAt C.π 1).mpr F.nodal.1.2
  intro hz
  exact (mem_fittingIdeal_relativeDifferentials_iff_not_smoothAt C.π 1 hd _).mp hz
    (InfinitesimalLifting.formallySmooth_stalkMap_smoothAt C.π _
      (Scheme.Hom.mem_smoothLocus.mp (C.chartMark_smooth i z)))

private theorem tuplePoint_value {I : Labelsᵒᵖ} (x : A.Tuple I) :
    tuplePoint x default = x.val := by
  simp only [tuplePoint, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply
    (X := BoundaryComplex.Power A.branchMap I.unop.card) x.val _

/-- Near a tuple only unselected nodes can smooth. All marking labels survive.
The finite enumerations can change, which is allowed by `Contracts`. -/
theorem local_contractions (I : Labelsᵒᵖ) (x : A.Tuple I) :
    ∃ V : Set (A.Tuple I), IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, DeltaGN.Contracts (C.markedGraph h I x) (C.markedGraph h I y) := by
  let F := globalNodeModel C
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : IsProper C.π := F.proper
  obtain ⟨O, ho, hx, near⟩ := CutComparison.onPower
    (K := TupleField x)
    (A := numberedCurve C h I x)
    (f := C.π) (m := C.mark)
    (a := BoundaryComplex.base A.branchMap I.unop.card)
    (d := selectedMap C h I) (w := tuplePoint x)
    F.nodal C.mark_over
    (mark_avoids_incidence C) (selectedMap_over C h I)
    (onTuplePower C h I x)
  rw [tuplePoint_value x] at hx
  refine ⟨{t | t.val ∈ O}, ho.preimage continuous_subtypeVal, hx, ?_⟩
  intro y hy
  have hy' : tuplePoint y default ∈ O := by rw [tuplePoint_value]; exact hy
  exact near (tuplePoint y) hy' _ (onTuplePower C h I y)

/-- The actual injection of retained edges, including the labelled edges. -/
theorem exists_open_labelled_edge_embedding (I : Labelsᵒᵖ) (x : A.Tuple I) :
    ∃ V : Set (A.Tuple I), IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V,
      ∃ e : (C.markedGraph h I y).graph.graph.Edge ↪ (C.markedGraph h I x).graph.graph.Edge,
        ∀ i, e ((C.markedGraph h I y).label i) = (C.markedGraph h I x).label i := by
  obtain ⟨O, ho, hx, near⟩ := C.local_contractions h I x
  refine ⟨O, ho, hx, ?_⟩
  intro y hy
  obtain ⟨c, hc⟩ := near y hy
  exact ⟨c.keep, hc⟩

theorem local_contractions_of_small_type
    (I : Labelsᵒᵖ) (x : A.Tuple I) :
    ∃ V : Set (A.Tuple I), IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, DeltaGN.Contracts (C.markedGraph h I x) (C.markedGraph h I y) :=
  C.local_contractions h I x

theorem local_contractions_of_no_nodes (I : Labelsᵒᵖ) (x : A.Tuple I) :
    ∃ V : Set (A.Tuple I), IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, DeltaGN.Contracts (C.markedGraph h I x) (C.markedGraph h I y) :=
  C.local_contractions h I x

end Moduli.Curves.PointedBoundary.Atlas.CurveModel

end
