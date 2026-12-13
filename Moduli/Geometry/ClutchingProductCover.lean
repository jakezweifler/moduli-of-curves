module

public import Moduli.Geometry.ClutchingProduct

/-!
# Descent of the product of vertex charts to labelled strata

A comparison over each point of the product of arrow schemes suffices.
Applying it to simultaneous identity arrows gives the overlap condition,
and applying it to a single nonidentity factor gives the vertex change.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Moduli.CGP.DeltaGN.SmoothStrata.ProductChart.Arrows

variable {K : Type} [Field K] [IsSepClosed K] {g n k : ℕ} {B H W : Type}
  [TopologicalSpace B] [TopologicalSpace W]

/-- Assemble a clutching cover from the geometric comparison on
the product of arrow schemes. The parameter space is the actual
scheme product, including all its non-closed points. -/
def cover (graph : B → Marked g n k) (s t : H → ConnectedComponents B)
    (M : Marked g n k) {X : M.graph.graph.Vertex → Scheme.{0}}
    {f : ∀ i, X i ⟶ Spec (.of K)} {R : ∀ i, X i → X i → Prop}
    (D : Arrows X f R)
    (π : W → T X f) (op : IsOpenMap π) (surj : Function.Surjective π)
    (tuple : W → B) (cont : Continuous tuple)
    (realizes : ∀ w, SameType (graph (tuple w)) M)
    (normalize : ∀ x, (graph x).FullyLabelled → SameType (graph x) M → ∃ w, tuple w = x)
    (compatible : ∀ (z : D.space) (u v : W), π u = D.source z → π v = D.target z →
      ∃ r, s r = ConnectedComponents.mk (tuple u) ∧ t r = ConnectedComponents.mk (tuple v)) :
    ClutchingCover graph s t M (charts X R) where
  T := T X f
  W := W
  coord := coord X f R
  onto := onto X f R
  slices := slices X f R
  fibres := fibres X f R
  π := π
  openMap := op
  cover := surj
  tuple := tuple
  continuous := cont
  realizes := realizes
  normalize := normalize
  overlap := by
    intro u v h
    apply compatible (D.identity (π u)) u v
    · rw [← Scheme.Hom.comp_apply, D.identity_source]
      rfl
    · rw [← Scheme.Hom.comp_apply, D.identity_target]
      exact h.symm
  changeVertex := by
    intro i a b v h
    obtain ⟨z, ha, hb⟩ := D.change i a b v h
    obtain ⟨u, hu⟩ := surj (D.source z)
    obtain ⟨w, hw⟩ := surj (D.target z)
    exact ⟨u, w, (congrArg (coord X f R) hu).trans ha,
      (congrArg (coord X f R) hw).trans hb, compatible z u w hu hw⟩

end Moduli.CGP.DeltaGN.SmoothStrata.ProductChart.Arrows
end
