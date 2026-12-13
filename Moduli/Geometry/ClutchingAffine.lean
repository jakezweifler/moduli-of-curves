module

public import Moduli.Geometry.ClutchingComponents
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeCurve
import Mathlib.Tactic.FinCases

/-!
# Affine neighbourhoods for clutching

For a non-loop edge the two points admit disjoint affine neighbourhoods
inside their respective summands. For a loop it suffices to apply the
finite-points theorem of Tag 0B9B to the vertex carrying that loop.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP
open Stacks.HilbertFibreAffineOpen

namespace Moduli.Curves.Clutching.Components

variable {g n : ℕ} {G : DeltaGN.StableGraph g n} {S : Scheme.{0}} (D : Components G S)

theorem flag_mem_part (e : G.graph.Edge) (t : Fin 2) (s : S) :
    D.flag (e,t) s ∈ (D.part (G.flagSlot e t).1).opensRange :=
  ⟨D.mark (G.flagSlot e t).1 (G.flagSlot e t).2 s, rfl⟩

/-- Edges between distinct components impose no affine-neighbourhood hypothesis. -/
theorem affine_pair_of_ne (e : G.graph.Edge) (hne : G.graph.src e ≠ G.graph.dst e)
    (s : S) : ∃ U : D.total.Opens, IsAffineOpen U ∧ ∀ t : Fin 2, D.flag (e,t) s ∈ U := by
  obtain ⟨U,hU,h₀,subU⟩ := exists_isAffineOpen_mem_and_subset (D.flag_mem_part e 0 s)
  obtain ⟨V,hV,h₁,subV⟩ := exists_isAffineOpen_mem_and_subset (D.flag_mem_part e 1 s)
  have hdis : Disjoint U V :=
    (disjoint_opensRange_sigmaι D.X _ _ hne).mono subU subV
  refine ⟨U ⊔ V, hU.sup_of_disjoint hV hdis, ?_⟩
  intro t
  fin_cases t
  · exact Or.inl h₀
  · exact Or.inr h₁

/-- For loops, use the affine neighbourhood theorem on the one summand
containing both points and take its image under the open immersion. -/
theorem affine_pair_of_eq (e : G.graph.Edge) (he : G.graph.src e = G.graph.dst e)
    (hf : HasAffineFinitePointsInFibres (D.π (G.graph.src e))) (s : S) :
    ∃ U : D.total.Opens, IsAffineOpen U ∧ ∀ t : Fin 2, D.flag (e,t) s ∈ U := by
  have hmem (t : Fin 2) : D.flag (e,t) s ∈ (D.part (G.graph.src e)).opensRange := by
    fin_cases t
    · exact D.flag_mem_part e 0 s
    · rw [he]
      exact D.flag_mem_part e 1 s
  choose x hx using (show ∀ t : Fin 2, ∃ z : D.X (G.graph.src e),
      D.part (G.graph.src e) z = D.flag (e,t) s from hmem)
  have hover (t : Fin 2) : D.π (G.graph.src e) (x t) = s := by
    rw [← D.part_projection, Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply, D.flag_over]
    rfl
  obtain ⟨U,hU,hu⟩ :=
    exists_isAffineOpen_forall_mem_of_hasAffineFinitePointsInFibres hf 2 s x hover
  let _ : IsAffine U.toScheme := hU
  let j := U.ι ≫ D.part (G.graph.src e)
  exact ⟨j.opensRange, isAffineOpen_opensRange j, fun t => ⟨⟨x t, hu t⟩, hx t⟩⟩

/-- It suffices to check the finite-points condition on components with loops. -/
theorem affine_pairs_of_loops
    (hf : ∀ e : G.graph.Edge, G.graph.src e = G.graph.dst e →
      HasAffineFinitePointsInFibres (D.π (G.graph.src e))) (e : G.graph.Edge) (s : S) :
    ∃ U : D.total.Opens, IsAffineOpen U ∧ ∀ t : Fin 2, D.flag (e,t) s ∈ U := by
  by_cases he : G.graph.src e = G.graph.dst e
  · exact D.affine_pair_of_eq e he (hf e he) s
  · exact D.affine_pair_of_ne e he s

/-- Only the components supporting loops need local projectivity. -/
theorem affine_pairs_of_locallyProjective_loops
    (hf : ∀ e : G.graph.Edge, G.graph.src e = G.graph.dst e →
      IsLocallyProjective (D.π (G.graph.src e))) (e : G.graph.Edge) (s : S) :
    ∃ U : D.total.Opens, IsAffineOpen U ∧ ∀ t : Fin 2, D.flag (e,t) s ∈ U :=
  D.affine_pairs_of_loops (fun a ha =>
    hasAffineFinitePointsInFibres_of_isLocallyProjective (hf a ha)) e s

theorem affine_pairs_of_projective_components (hf : ∀ v, IsProjective (D.π v))
    (e : G.graph.Edge) (s : S) :
    ∃ U : D.total.Opens, IsAffineOpen U ∧ ∀ t : Fin 2, D.flag (e,t) s ∈ U :=
  D.affine_pairs_of_loops (fun a _ =>
    hasAffineFinitePointsInFibres_of_isProjective _ (hf (G.graph.src a))) e s

/-- Over a field the proper curve hypothesis at each vertex suffices. -/
theorem affine_pairs_of_isCurve {k : Type} [Field k] (C : Components G (Spec (.of k)))
    (hC : ∀ v, IsCurve k (C.π v)) (e : G.graph.Edge) (s : Spec (.of k)) :
    ∃ U : C.total.Opens, IsAffineOpen U ∧ ∀ t : Fin 2, C.flag (e,t) s ∈ U := by
  apply C.affine_pairs_of_loops _ e s
  intro a _
  let _ := C.proper (G.graph.src a)
  let _ := hC (G.graph.src a)
  exact hasAffineFinitePointsInFibres_of_isCurve k _

theorem affine_pairs_of_affineFibres (hf : HasAffineFinitePointsInFibres D.projection)
    (e : G.graph.Edge) (s : S) :
    ∃ U : D.total.Opens, IsAffineOpen U ∧ ∀ t : Fin 2, D.flag (e,t) s ∈ U := by
  refine exists_isAffineOpen_forall_mem_of_hasAffineFinitePointsInFibres hf 2 s
    (fun t => D.flag (e,t) s) ?_
  intro t
  exact congrArg (fun f : S ⟶ S => f s) (D.flag_over (e,t))

theorem affine_pairs_of_isProjective (hf : IsProjective D.projection) (e : G.graph.Edge)
    (s : S) : ∃ U : D.total.Opens, IsAffineOpen U ∧ ∀ t : Fin 2, D.flag (e,t) s ∈ U :=
  D.affine_pairs_of_affineFibres (hasAffineFinitePointsInFibres_of_isProjective _ hf) e s

theorem affine_pairs_of_isLocallyProjective (hf : IsLocallyProjective D.projection)
    (e : G.graph.Edge) (s : S) :
    ∃ U : D.total.Opens, IsAffineOpen U ∧ ∀ t : Fin 2, D.flag (e,t) s ∈ U :=
  D.affine_pairs_of_affineFibres (hasAffineFinitePointsInFibres_of_isLocallyProjective hf) e s

end Moduli.Curves.Clutching.Components
end
