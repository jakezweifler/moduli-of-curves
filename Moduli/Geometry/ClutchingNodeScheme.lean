module

public import Moduli.Geometry.ClutchingNode
public import StacksFrontier.AlgebraicGeometry.Pushout.SchemePushout
public import StacksFrontier.AlgebraicGeometry.Curves.NodalChartIsNodal
public import StacksFrontier.AlgebraicGeometry.Curves.NodalEtaleLocalOnSource

/-!
# Pinching a pair of zero sections produces a nodal scheme

Both presentations give a pushout in schemes over an arbitrary affine
base. An étale neighbourhood mapping étale to this pinching has at worst
nodal singularities of relative dimension one over the same base.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks Polynomial

namespace Moduli.Curves.Clutching.SplitNode

universe u

variable (R : Type u) [CommRing R]

/-- Pinch the two marked points of the disjoint union to a single section. -/
theorem isPushout :
    IsPushout (Spec.map (CommRingCat.ofHom (markings R)))
      (Spec.map (CommRingCat.ofHom (diagonal R)))
      (Spec.map (CommRingCat.ofHom (branches R)))
      (Spec.map (CommRingCat.ofHom (origin R))) :=
  Stacks.Pushout.isPushout_spec_map_of_isPullback_of_surjective _ _ _ _
    (isPullback R) (markings_surjective R)

/-- Equivalently, identify the two origins by gluing along a common section. -/
theorem branches_isPushout :
    IsPushout (Spec.map (CommRingCat.ofHom (atZero R)))
      (Spec.map (CommRingCat.ofHom (atZero R)))
      (Spec.map (CommRingCat.ofHom (right R).toRingHom))
      (Spec.map (CommRingCat.ofHom (left R).toRingHom)) :=
  Stacks.Pushout.isPushout_spec_map_of_isPullback_of_surjective _ _ _ _
    (branches_isPullback R) (fun a => ⟨C a, aeval_C _ _⟩)

abbrev projection := Spec.map (CommRingCat.ofHom (algebraMap R (nodalChartRing R 0)))

theorem nodal : IsAtWorstNodalOfRelativeDimensionOne (projection R) :=
  Stacks.isAtWorstNodalOfRelativeDimensionOne_specMap_nodalChartRing (0 : R)

/-- A family with an étale cover by the unchanged nodal locus and
neighbourhoods étale over the split pinching is at worst nodal. -/
theorem nodal_of_cover {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {P : Presieve X} (hP : P ∈ Scheme.etalePrecoverage X)
    (h : ∀ ⦃U : Scheme.{u}⦄ ⦃g : U ⟶ X⦄, P g →
      IsAtWorstNodalOfRelativeDimensionOne (g ≫ f) ∨
        ∃ t : U ⟶ Spec (CommRingCat.of (nodalChartRing R 0)),
          Etale t ∧ g ≫ f = t ≫ projection R) :
    IsAtWorstNodalOfRelativeDimensionOne f := by
  refine isAtWorstNodalOfRelativeDimensionOne_of_forall_comp f hP ?_
  intro U g hg
  rcases h hg with hU | ⟨t, ht, eq⟩
  · exact hU
  · rw [eq]
    exact isAtWorstNodalOfRelativeDimensionOne_comp_etale _ t (nodal R)

end Moduli.Curves.Clutching.SplitNode
end
