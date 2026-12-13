module

public import Moduli.Geometry.BoundaryClutchingComparison
import all Moduli.Geometry.BoundaryGraphCompatibility

/-!
# Scheme comparisons used for recovery

A test curve identifies two pullbacks, including the marked sections and the
paired sections. The tests involve no lifts to the clutching cover, no
overlap of tuples, and no connected components.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open BoundaryComplex

namespace Moduli.Curves.PointedBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  {I : Labelsᵒᵖ} {M : DeltaGN.Marked g n I.unop.card}

namespace Atlas.CurveModel

/-- Both projections of the universal atlas arrow, including all markings. -/
theorem recoveryOverlapCurve {S : BigFppfOver B integerBase hZ}
    {A : Atlas B hZ S g n} (C : A.CurveModel) :
    ∃ (Z : Scheme.{0}) (ρ : Z ⟶ A.groupoid.arrows.left) (qs qt : Z ⟶ C.total.left.1)
      (m : Fin n → (A.groupoid.arrows.left ⟶ Z)),
      IsPullback qs ρ C.π A.groupoid.source.left ∧ IsPullback qt ρ C.π A.groupoid.target.left ∧
      (∀ i, m i ≫ ρ = 𝟙 _) ∧ (∀ i, m i ≫ qs = A.groupoid.source.left ≫ C.mark i) ∧
      (∀ i, m i ≫ qt = A.groupoid.target.left ≫ C.mark i) :=
  overlapCurveSquare C

/-- The curve over the given ordered tuple is obtained by pulling back the
pinching. Both sides have the same legs and the same ordered nodes. -/
def RecoveryAt (C : A.CurveModel) (h : DeltaGN.StableRange g n)
    (F : StablePinching B hZ hC M) (x : A.Tuple I) : Prop :=
  ∃ W : Scheme.{0}, B.Contains W ∧
    ∃ (w : W) (u : W ⟶ Power A.branchMap I.unop.card) (p : W ⟶ F.P.product),
      u w = x.val ∧
      (u ≫ base A.branchMap I.unop.card) ≫ A.groupoid.objects.hom =
        p ≫ WidePullback.base F.P.baseMap ∧
      ∃ (Y : Scheme.{0}) (r : Y ⟶ W) (a : Y ⟶ C.total.left.1)
        (b : Y ⟶ F.P.components.curve F.Q.affine),
        IsPullback a r C.π (u ≫ base A.branchMap I.unop.card) ∧
        IsPullback b r (F.P.family F.Q.affine) p ∧
        (∀ i : Fin n, ∃ l : W ⟶ Y, l ≫ r = 𝟙 _ ∧
          l ≫ a = (u ≫ base A.branchMap I.unop.card) ≫ C.mark i ∧
          l ≫ b = p ≫ F.P.components.gluedMark F.Q.affine i) ∧
        ∀ i : Fin I.unop.card, ∃ l : W ⟶ Y, l ≫ r = 𝟙 _ ∧
          l ≫ a = u ≫ coord A.branchMap i ≫ (C.nodeNormalization h).node ∧
          l ≫ b = p ≫ F.P.components.node F.Q.affine (M.label i)

end Atlas.CurveModel

namespace VertexModels

/-- The two fibres along a vertex arrow have a common presentation with
identical legs and identical nodes, indexed by all edges of the graph. -/
def CompatibleAt {G : DeltaGN.StableGraph g n} (P : VertexModels B hZ hC G)
    (a : P.components.AffinePairs) {W : Scheme.{0}} (z : W ⟶ P.arrows.space) : Prop :=
  ∃ (Y : Scheme.{0}) (r : Y ⟶ W) (s t : Y ⟶ P.components.curve a),
    IsPullback s r (P.family a) (z ≫ P.arrows.source) ∧
    IsPullback t r (P.family a) (z ≫ P.arrows.target) ∧
    (∀ i : Fin n, ∃ l : W ⟶ Y, l ≫ r = 𝟙 _ ∧
      l ≫ s = (z ≫ P.arrows.source) ≫ P.components.gluedMark a i ∧
      l ≫ t = (z ≫ P.arrows.target) ≫ P.components.gluedMark a i) ∧
    ∀ e : G.graph.Edge, ∃ l : W ⟶ Y, l ≫ r = 𝟙 _ ∧
      l ≫ s = (z ≫ P.arrows.source) ≫ P.components.node a e ∧
      l ≫ t = (z ≫ P.arrows.target) ≫ P.components.node a e

end VertexModels

end Moduli.Curves.PointedBoundary
end
