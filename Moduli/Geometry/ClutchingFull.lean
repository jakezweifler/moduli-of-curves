module

public import Moduli.Geometry.BoundaryDeltaGNClutching
public import Moduli.Geometry.ClutchingTuple
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

/-!
# Exhaustion of the singular points in a clutching tuple

A point of the geometric fibre and a point on the chart need not have
the same residue field. We pass to a point of their fibre product over
the ordered branch power. The resulting residue-field morphism remembers
the chosen branch, even if the normalization is not split at this point.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary.EtalePresentation.InputCurve.LocalTuple

section Comparison

/-- A lift over a reduced test scheme lying on a section factors through
the pulled-back section. -/
private theorem on_section {X Y S T R : Scheme.{0}} [IsReduced R]
    {f : X ⟶ S} [IsSeparated f] {g : Y ⟶ T} {a : Y ⟶ X} {u : T ⟶ S}
    (sq : IsPullback a g f u) (s : S ⟶ X) (t : T ⟶ Y)
    (hs : s ≫ f = 𝟙 _) (ht : t ≫ g = 𝟙 _) (ha : t ≫ a = u ≫ s)
    (m : R ⟶ Y) (b : R ⟶ T) (hb : m ≫ g = b)
    (mem : Set.range (m ≫ a) ⊆ Set.range s) : m = b ≫ t := by
  have : IsClosedImmersion (s ≫ f) := by rw [hs]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s f
  let r := IsClosedImmersion.liftOfReduced s (m ≫ a) mem
  have hr : r ≫ s = m ≫ a := IsClosedImmersion.liftOfReduced_fac _ _ mem
  have eq : r = b ≫ u := by
    calc
      r = (r ≫ s) ≫ f := by rw [Category.assoc, hs, Category.comp_id]
      _ = b ≫ u := by rw [hr, Category.assoc, sq.w, ← Category.assoc, hb]
  apply sq.hom_ext
  · rw [Category.assoc, ha, ← Category.assoc, ← eq, hr]
  · rw [Category.assoc, ht, Category.comp_id, hb]

set_option maxHeartbeats 1600000 in
/-- Compare a fibre section with the section selected on a common chart.
The maps into W are the points of the ordered branch power on both sides. -/
private theorem compare_sections
    {X Y D Z S T U J W R : Scheme.{0}} {n : ℕ}
    {f : X ⟶ S} [IsSeparated f] {g : Y ⟶ T} {π : D ⟶ U} {p : Z ⟶ J}
    {a : Y ⟶ X} {u : T ⟶ S} {q : Y ⟶ D} {v : T ⟶ U} {d : Z ⟶ D}
    (input : IsPullback a g f u) (chart : IsPullback q g π v)
    (w : J ⟶ W) (base : W ⟶ U) (fibre : IsPullback d p π (w ≫ base))
    (e : R ⟶ T) (power : R ⟶ W) (base_eq : power ≫ base = e ≫ v)
    (s : Fin n → (S ⟶ X)) (t : Fin n → (T ⟶ Y))
    (sectionZ : Fin n → (J ⟶ Z)) (branch : Fin n → (W ⟶ D))
    (hs : ∀ i, s i ≫ f = 𝟙 _) (ht : ∀ i, t i ≫ g = 𝟙 _)
    (ha : ∀ i, t i ≫ a = u ≫ s i)
    (hz : ∀ i, sectionZ i ≫ p = 𝟙 _) (hd : ∀ i, sectionZ i ≫ d = w ≫ branch i)
    (coords : ∀ i, power ≫ branch i = e ≫ t i ≫ q)
    (z : Z) (r : R) (wr : (p ≫ w) z = power r)
    (exhaust : ∀ y : Y, q y = d z → ∃ i, s i (f (a y)) = a y) :
    ∃ i, sectionZ i (p z) = z := by
  obtain ⟨o, ho, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := p ≫ w) (g := power) z r wr
  let P := pullback (p ≫ w) power
  let j := P.fromSpecResidueField o
  let α := j ≫ pullback.fst (p ≫ w) power
  let β := j ≫ pullback.snd (p ≫ w) power
  have point : α default = z := by
    simpa only [α, j, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using ho
  have matchW : α ≫ p ≫ w = β ≫ power := by
    simp only [α, β, Category.assoc, pullback.condition]
  have matchU : (α ≫ d) ≫ π = (β ≫ e) ≫ v := by
    rw [Category.assoc α d π, fibre.w, Category.assoc β e v, ← base_eq]
    simpa only [Category.assoc] using congrArg (fun l => l ≫ base) matchW
  let m := chart.lift (α ≫ d) (β ≫ e) matchU
  have mq : m ≫ q = α ≫ d := chart.lift_fst _ _ _
  have mg : m ≫ g = β ≫ e := chart.lift_snd _ _ _
  have meet : q (m default) = d z := by
    rw [← Scheme.Hom.comp_apply, mq, Scheme.Hom.comp_apply, point]
  obtain ⟨i, hi⟩ := exhaust (m default) meet
  have range : Set.range (m ≫ a) ⊆ Set.range (s i) := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x default, Scheme.Hom.comp_apply]
    exact ⟨_, hi⟩
  have mi := on_section input (s i) (t i) (hs i) (ht i) (ha i) m (β ≫ e) mg range
  have coord : α ≫ p ≫ w ≫ branch i = β ≫ power ≫ branch i := by
    simpa only [Category.assoc] using congrArg (fun l => l ≫ branch i) matchW
  have fac : α = α ≫ p ≫ sectionZ i := by
    apply fibre.hom_ext
    · rw [Category.assoc α (p ≫ sectionZ i) d, Category.assoc p (sectionZ i) d,
        hd, coord, coords, ← mq, mi]
      simp only [Category.assoc]
    · rw [Category.assoc α (p ≫ sectionZ i) p, Category.assoc p (sectionZ i) p,
        hz, Category.comp_id]
  refine ⟨i, ?_⟩
  simpa only [Scheme.Hom.comp_apply, point] using
    congrArg (fun l : Spec (P.residueField o) ⟶ Z => l default) fac.symm

end Comparison

open Atlas Atlas.CurveModel BoundaryComplex

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
    {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
    {X : (restrictToBase (DeltaG.complexBaseObject B hZ hC)
      (Pointed.moduliStableCurves B hZ g n)).val.obj}
    {M : InputCurve X} {C : A.CurveModel} {h : DeltaGN.StableRange g n}
    {I : Labelsᵒᵖ} {s : NodeSections M.π I.unop.card}
    {V : BigFppfOver B (Spec (CommRingCat.of ℂ)) hC} {k : V ⟶ X.x}
    {l : A.presentation.Lift X k}
    (L : M.LocalTuple C h I s l)

set_option maxHeartbeats 4000000 in
/-- Every geometric node is selected if the original sections exhaust
the singular points of the input family. -/
theorem fibre_exhaust
    (exhaust : ∀ x, x ∉ M.π.smoothLocus → ∃ i, s.node i (M.π x) = x)
    (t : V.left.1) (z : C.fibre (L.tuple t))
    (hz : ¬ ((C.fibreMap (L.tuple t)).stalkMap z).hom.FormallySmooth) :
    ∃ i, C.fibreNode (C.nodeNormalization h) (L.tuple t) i default = z := by
  let x := L.tuple t
  let N := C.nodeNormalization h
  let d := pullback.snd (basePoint x) C.π
  let p := C.fibreMap x
  let D := globalNodeModel C
  let _ : IsProper M.π := M.model.proper
  let _ : LocallyOfFinitePresentation C.π := D.locallyFP
  let _ : LocallyOfFinitePresentation L.projection :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) L.input_square
      M.locallyFP
  let _ : LocallyOfFinitePresentation p :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      (IsPullback.of_hasPullback (basePoint x) C.π).flip D.locallyFP
  have hπ : Flat C.π := flat D.nodal.1.1
  have hf : Flat M.π := flat M.model.nodal.1.1
  have fibre : IsPullback d p C.π (basePoint x) :=
    (IsPullback.of_hasPullback (basePoint x) C.π).flip
  have ns : d z ∉ C.π.smoothLocus := by
    have hns : z ∉ p.smoothLocus := fun hsm => hz (Scheme.Hom.mem_smoothLocus.mp hsm)
    rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback fibre (.inl hπ)] at hns
    exact hns
  have cover (y : L.curve) (hy : L.toChart y = d z) :
      ∃ i, s.node i (M.π (L.toInput y)) = L.toInput y := by
    apply exhaust
    have bad : y ∉ L.projection.smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback L.chart_square (.inl hπ)]
      change L.toChart y ∉ C.π.smoothLocus
      rw [hy]
      exact ns
    rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback L.input_square (.inl hf)] at bad
    exact bad
  obtain ⟨r, hr⟩ := V.left.1.surjective_reductionι t
  have wr : (p ≫ tuplePoint x) z = L.power r := by
    rw [Scheme.Hom.comp_apply]
    have hpt : tuplePoint x (p z) = x.val := by
      rw [tuplePoint, Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply (X := Power A.branchMap I.unop.card) x.val _
    exact hpt.trans ((congrArg (fun u => (L.tuple u).val) hr.symm).trans (L.points r))
  let branch (i : Fin I.unop.card) := coord A.branchMap i ≫ N.node
  have hd (i : Fin I.unop.card) :
      C.fibreNode N x i ≫ d = tuplePoint x ≫ branch i := by
    simp only [d, fibreNode, pullback.lift_snd, branch, Category.assoc]
  obtain ⟨i, hi⟩ := compare_sections L.input_square L.chart_square (tuplePoint x)
    (base A.branchMap I.unop.card) fibre V.left.1.reductionι L.power L.base_eq
    s.node L.node (C.fibreNode N x) branch s.over L.node_over L.node_input
    (C.fibreNode_over N x) hd L.coord_eq z r wr cover
  exact ⟨i, (congrArg (C.fibreNode N x i) (Subsingleton.elim default (p z))).trans hi⟩

set_option maxHeartbeats 2000000 in
/-- The clutching tuple belongs to the fully labelled stratum. -/
theorem full
    (exhaust : ∀ x, x ∉ M.π.smoothLocus → ∃ i, s.node i (M.π x) = x)
    (t : V.left.1) : (C.markedGraph h I (L.tuple t)).FullyLabelled := by
  let F := Classical.choose (C.exists_stableNumbering h I (L.tuple t))
  change Function.Surjective F.label
  intro e
  obtain ⟨i, hi⟩ := L.fibre_exhaust exhaust t (F.nodes e).val (F.nodes e).property
  exact ⟨i, F.nodes.injective (Subtype.ext ((F.selected_eq i).trans hi))⟩

end Moduli.Curves.PointedBoundary.EtalePresentation.InputCurve.LocalTuple
end
