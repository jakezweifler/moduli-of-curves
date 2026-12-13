module

public import Moduli.Geometry.ClutchingProduct
public import Moduli.Geometry.ClutchingInverse

/-!
# Comparing arbitrary chart lifts of the clutching family

A chosen lift of a family to an atlas need not pass through a prescribed
point of that atlas. It is enough for the prescribed point to agree with
the chosen lift along one arrow. This permits choosing one open
neighbourhood over each parameter, irrespective of the size of the site.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Moduli.CGP.DeltaGN.SmoothStrata

variable {K : Type} [Field K] [IsSepClosed K] {I : Type} [Fintype I]
  {X : I → Scheme.{0}} {f : ∀ i, X i ⟶ Spec (.of K)} {R : ∀ i, X i → X i → Prop}
  {Y Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]

/-- Descend locally constant invariants of a family through the product of the
arrow schemes. The fibres of the point-coordinate map can be nontrivial. -/
theorem ProductChart.Arrows.constant (D : ProductChart.Arrows X f R)
    (connected : ∀ i, (ProductChart.charts X R i).Connected)
    (π : W → ProductChart.T X f) (op : IsOpenMap π) (onto : Function.Surjective π)
    (F : W → Y) (lc : IsLocallyConstant F)
    (compatible : ∀ (z : D.space) (u v : W), π u = D.source z → π v = D.target z →
      F u = F v) (u v : W) : F u = F v := by
  let r := Function.surjInv onto
  have sec : ∀ t, π (r t) = t := Function.rightInverse_surjInv onto
  let H := F ∘ r
  have same (x y : W) (e : π x = π y) : F x = F y := by
    apply compatible (D.identity (π x)) x y
    · rw [← Scheme.Hom.comp_apply, D.identity_source]
      rfl
    · rw [← Scheme.Hom.comp_apply, D.identity_target]
      exact e.symm
  have lift (x : W) : F x = H (π x) := same x _ (sec _).symm
  have loc : IsLocallyConstant H := by
    apply (IsLocallyConstant.iff_exists_open H).mpr
    intro t
    obtain ⟨U,hU,ht,eq⟩ := (IsLocallyConstant.iff_exists_open F).mp lc (r t)
    refine ⟨π '' U, op U hU, ⟨r t,ht,sec t⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (lift y).symm.trans (eq y hy)
  let c := ProductChart.coord X f R
  have fibre (x y : ProductChart.T X f) (e : c x = c y) : H x = H y :=
    loc.apply_eq_of_isPreconnected (ProductChart.fibres X f R (c y)) e rfl
  refine (lift u).trans (Eq.trans ?_ (lift v).symm)
  apply const_on_cover connected c (ProductChart.onto X f R)
    (ProductChart.slices X f R) H loc fibre
  intro i x y vary arrow
  obtain ⟨z,ex,ey⟩ := D.change i (c x) (c y) vary arrow
  exact (fibre x _ ex.symm).trans
    ((compatible z _ _ (sec _) (sec _)).trans (fibre _ y ey))

/-- An open map from each chosen neighbourhood in a family of local lifts. -/
structure OpenLifts (T Z : Type) [TopologicalSpace T] [TopologicalSpace Z] where
  U : T → Scheme.{0}
  π : ∀ t, U t → T
  openMap : ∀ t, IsOpenMap (π t)
  hit : ∀ t, ∃ u, π t u = t
  tuple : ∀ t, C(U t, Z)

namespace OpenLifts

variable {T : Type} [TopologicalSpace T] (L : OpenLifts T Z)

abbrev space := Σ t : T, ↥(L.U t)
def project (w : L.space) : T := L.π w.1 w.2
def value (w : L.space) : Z := L.tuple w.1 w.2

theorem isOpen : IsOpenMap L.project := isOpenMap_sigma.mpr L.openMap
theorem onto : Function.Surjective L.project := by
  intro t
  obtain ⟨u,hu⟩ := L.hit t
  exact ⟨⟨t,u⟩,hu⟩
theorem continuous : Continuous L.value :=
  continuous_sigma_iff.mpr (fun t => (L.tuple t).continuous)

end OpenLifts

variable {g n k : ℕ}

/-- Injectivity uses uniqueness on each exact stratum, with no existence
hypothesis on the target graphs. -/
theorem injective_of_exact_strata [LocallyConnectedSpace Z] (graph : Z → Marked g n k)
    (p : Z → Y) (onto : Function.Surjective p)
    (constant : ∀ x y, ConnectedComponents.mk x = ConnectedComponents.mk y → p x = p y)
    (q : Y → Cell g n k) (eval : ∀ x, q (p x) = Quot.mk Contracts (graph x))
    (dense : Dense (Full graph))
    (unique : ∀ x y, (graph x).FullyLabelled → (graph y).FullyLabelled →
      SameType (graph x) (graph y) → p x = p y) : Function.Injective q := by
  have rep (a : Y) : ∃ x, (graph x).FullyLabelled ∧ p x = a := by
    obtain ⟨z,rfl⟩ := onto a
    obtain ⟨x,hx,e⟩ := representative dense z
    exact ⟨x,hx,constant x z e⟩
  intro a b he
  exact ExactStrata.injective rep eval
    (fun x y hx hy e => unique x y hx hy ((cell_eq_iff_sameType hx hy).mp e)) he

/-- One representative over each fully labelled graph is enough to prove
surjectivity. For injectivity one only needs equality on the exact strata. -/
theorem bijective_of_exact_strata [LocallyConnectedSpace Z] (graph : Z → Marked g n k)
    (p : Z → Y) (onto : Function.Surjective p)
    (constant : ∀ x y, ConnectedComponents.mk x = ConnectedComponents.mk y → p x = p y)
    (q : Y → Cell g n k) (eval : ∀ x, q (p x) = Quot.mk Contracts (graph x))
    (dense : Dense (Full graph))
    (realizes : ∀ M : Marked g n k, M.FullyLabelled → ∃ x, SameType (graph x) M)
    (unique : ∀ x y, (graph x).FullyLabelled → (graph y).FullyLabelled →
      SameType (graph x) (graph y) → p x = p y) : Function.Bijective q := by
  refine ⟨injective_of_exact_strata graph p onto constant q eval dense unique, ?_⟩
  have lift (M : Marked g n k) (hM : M.FullyLabelled) :
      ∃ x, Quot.mk Contracts (graph x) = Quot.mk Contracts M := by
    obtain ⟨x,hx⟩ := realizes M hM
    exact ⟨x,Quot.sound hx.contracts⟩
  intro c
  exact ⟨_, ExactStrata.right exists_fullyLabelled_representative lift eval c⟩

end Moduli.CGP.DeltaGN.SmoothStrata
end
