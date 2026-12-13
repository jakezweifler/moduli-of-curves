module

public import Moduli.Geometry.DeltaGNSmoothStrata

/-!
# Descent from a cover of a product of smooth charts

The projection from a scheme product to a tuple of points generally has
more than one point in its fibre. Retain the product itself as T, and use
the preconnectedness of these fibres. W is an open surjective cover of T
on which one has actual ordered tuples of branches.
-/

@[expose] public noncomputable section

namespace Moduli.CGP.DeltaGN.SmoothStrata

variable {g n k : ℕ} {X R : Type} [TopologicalSpace X]
    {graph : X → Marked g n k} {s t : R → ConnectedComponents X}
    {M : Marked g n k} {P : M.graph.graph.Vertex → ParameterChart}

/-- The geometric data of a product chart and a cover lifting the glued
family. Only individual overlap arrows are requested. -/
structure ClutchingCover (graph : X → Marked g n k) (s t : R → ConnectedComponents X)
    (M : Marked g n k) (P : M.graph.graph.Vertex → ParameterChart) where
  T : Type
  [topT : TopologicalSpace T]
  W : Type
  [topW : TopologicalSpace W]
  coord : T → Choices P
  onto : Function.Surjective coord
  slices : SliceOpen coord
  fibres : ∀ a, IsPreconnected {z | coord z = a}
  π : W → T
  openMap : IsOpenMap π
  cover : Function.Surjective π
  tuple : W → X
  continuous : Continuous tuple
  realizes : ∀ w, SameType (graph (tuple w)) M
  normalize : ∀ x, (graph x).FullyLabelled → SameType (graph x) M → ∃ w, tuple w = x
  overlap : ∀ u v, π u = π v →
    ∃ r, s r = ConnectedComponents.mk (tuple u) ∧ t r = ConnectedComponents.mk (tuple v)
  changeVertex : ∀ i a b, Vary i a b → (P i).arrow (a i) (b i) →
    ∃ u v, coord (π u) = a ∧ coord (π v) = b ∧
      ∃ r, s r = ConnectedComponents.mk (tuple u) ∧ t r = ConnectedComponents.mk (tuple v)

attribute [instance] ClutchingCover.topT ClutchingCover.topW

private theorem locallyConstant_desc {T W Y : Type} [TopologicalSpace T] [TopologicalSpace W]
    (π : W → T) (op : IsOpenMap π) (onto : Function.Surjective π)
    (f : W → Y) (loc : IsLocallyConstant f)
    (same : ∀ u v, π u = π v → f u = f v) :
    ∃ F : T → Y, IsLocallyConstant F ∧ ∀ u, f u = F (π u) := by
  let r := Function.surjInv onto
  have hr : ∀ a, π (r a) = a := Function.rightInverse_surjInv onto
  let F := f ∘ r
  refine ⟨F,?_,fun u => same _ _ (hr (π u)).symm⟩
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro a
  obtain ⟨U,hU,ha,e⟩ := (IsLocallyConstant.iff_exists_open f).mp loc (r a)
  refine ⟨_,op U hU,⟨r a,ha,hr a⟩,?_⟩
  rintro b ⟨u,hu,hb⟩
  exact (same _ _ ((hr b).trans hb.symm)).trans (e _ hu)

variable [LocallyConnectedSpace X]

/-- Preconnected fibres are enough, since an invariant of atlas lifts
first descends to the actual product. -/
theorem ClutchingCover.same_coordinates (D : ClutchingCover graph s t M P)
    (u v : D.W) (e : D.coord (D.π u) = D.coord (D.π v)) :
    Strata.Joined s t (D.tuple u) (D.tuple v) := by
  let p := Function.Coequalizer.mk s t
  let f := fun w => p (ConnectedComponents.mk (D.tuple w))
  have lc : IsLocallyConstant f := (locallyConstant_components p).comp_continuous D.continuous
  have same (a b : D.W) (ha : D.π a = D.π b) : f a = f b := by
    obtain ⟨r,h₁,h₂⟩ := D.overlap a b ha
    unfold f
    rw [← h₁,← h₂]
    exact Quot.sound (.intro r)
  obtain ⟨F,hF,fac⟩ := locallyConstant_desc D.π D.openMap D.cover f lc same
  have eq : f u = f v := (fac u).trans
    ((hF.apply_eq_of_isPreconnected (D.fibres (D.coord (D.π v))) e rfl).trans (fac v).symm)
  exact Quot.eqvGen_exact eq

/-- In a single coordinate change, *one* compatible pair of lifts over
the two tuples of parameters suffices. All other choices descend. -/
def ClutchingCover.toClutching (D : ClutchingCover graph s t M P) :
    Clutching graph s t M P where
  W := D.W
  param := D.coord ∘ D.π
  onto := D.onto.comp D.cover
  slices := by
    classical
    intro U hU i a
    have e := D.slices _ (D.openMap U hU) i a
    rw [Set.image_image] at e
    exact e
  tuple := D.tuple
  continuous := D.continuous
  graph_of_gluing := D.realizes
  cut := D.normalize
  same := D.same_coordinates
  move := by
    intro i x y v h
    obtain ⟨u,w,hu,hw,r,hs,ht⟩ := D.changeVertex i _ _ v h
    have a := D.same_coordinates x u hu.symm
    have b := D.same_coordinates w y hw
    have c : Strata.Joined s t (D.tuple u) (D.tuple w) := by
      unfold Strata.Joined
      rw [← hs,← ht]
      exact .rel _ _ (.intro r)
    exact .trans _ _ _ a (.trans _ _ _ c b)

end Moduli.CGP.DeltaGN.SmoothStrata
end
