module

public import Moduli.Geometry.ClutchingFamily
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Smoothness away from the identified pairs

On the complement of the edge sections, the structure map agrees with an
open part of the original disjoint union. Thus the original legs remain
smooth markings. For smooth vertex families the only possible singular
points are the specified edge sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP

namespace Moduli.Curves.Clutching.Components

variable {g n : ℕ} {G : DeltaGN.StableGraph g n} {S : Scheme.{0}}
  {D : Components G S} (h : D.AffinePairs)

theorem lfp_toBase [IsLocallyNoetherian S] :
    LocallyOfFinitePresentation (D.toBase h) :=
  LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr (D.pinch h).locallyOfFiniteType

/-- Every property local on the source passes from the vertex maps to the
open part of the gluing where the identification is an isomorphism. -/
theorem away_of_vertices (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
    (hs : ∀ v, P (D.π v)) : P ((D.pinch h).away.ι ≫ D.toBase h) := by
  let A := D.pinch h
  have hp : P (A.glue ≫ A.toBase) := by
    rw [Pinching.glue_over]
    exact IsZariskiLocalAtSource.sigmaDesc (P := P) (f := D.π) hs
  have hu := IsZariskiLocalAtSource.comp hp (A.glue ⁻¹ᵁ A.away).ι
  rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc] at hu
  have := A.away_iso
  have hi := IsZariskiLocalAtSource.comp hu (inv (A.glue ∣_ A.away))
  rw [IsIso.inv_hom_id_assoc] at hi
  exact hi

/-- Smoothness on the open complement of the newly formed sections. -/
theorem smooth_away (hs : ∀ v, Smooth (D.π v)) :
    Smooth ((D.pinch h).away.ι ≫ D.toBase h) := by
  have : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  exact D.away_of_vertices h @Smooth hs

/-- The relative dimension is unchanged on the same open. -/
theorem smoothOfRelativeDimension_away (d : ℕ)
    (hs : ∀ v, SmoothOfRelativeDimension d (D.π v)) :
    SmoothOfRelativeDimension d ((D.pinch h).away.ι ≫ D.toBase h) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} d) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{0} d)
  exact D.away_of_vertices h (@SmoothOfRelativeDimension d) hs

variable [LocallyOfFinitePresentation (D.toBase h)]

theorem away_le_smoothLocus (hs : ∀ v, Smooth (D.π v)) :
    (D.pinch h).away ≤ (D.toBase h).smoothLocus := by
  have := D.smooth_away h hs
  intro x hx
  change (⟨x, hx⟩ : (D.pinch h).away.toScheme) ∈
    (D.pinch h).away.ι ⁻¹ᵁ (D.toBase h).smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  exact Set.mem_univ _

/-- All unpaired markings on the glued family are smooth over the base. -/
theorem gluedMark_smooth (hs : ∀ v, Smooth (D.π v)) (i : Fin n) (s : S) :
    D.gluedMark h i s ∈ (D.toBase h).smoothLocus :=
  D.away_le_smoothLocus h hs (D.marks_away h i s)

/-- A singular point belongs to exactly one of the edge sections. -/
theorem singular_is_node (hs : ∀ v, Smooth (D.π v)) {x : D.curve h}
    (hx : x ∉ (D.toBase h).smoothLocus) :
    ∃! e : G.graph.Edge, D.node h e (D.toBase h x) = x := by
  have hmem : x ∈ Set.range (D.pinch h).nodes :=
    Classical.byContradiction fun hn => hx (D.away_le_smoothLocus h hs hn)
  obtain ⟨y, rfl⟩ := hmem
  obtain ⟨e, s, rfl⟩ := Pinching.exists_incl y
  change ∃! i, D.node h i (D.toBase h (D.node h e s)) = D.node h e s
  rw [← Scheme.Hom.comp_apply, D.node_over]
  refine ⟨e, rfl, fun i hi => ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp ((D.pinch h).node_disjoint hne) ⟨s, hi⟩ ⟨s, rfl⟩

/-- Once singularity at each node is known, the complement of the node
sections is exactly the smooth locus. -/
theorem smoothLocus_eq_away (hs : ∀ v, Smooth (D.π v))
    (hn : ∀ e s, D.node h e s ∉ (D.toBase h).smoothLocus) :
    (D.toBase h).smoothLocus = (D.pinch h).away := by
  refine le_antisymm ?_ (D.away_le_smoothLocus h hs)
  intro x hx
  change x ∉ Set.range (D.pinch h).nodes
  rintro ⟨y, rfl⟩
  obtain ⟨e, s, rfl⟩ := Pinching.exists_incl y
  exact hn e s hx

end Moduli.Curves.Clutching.Components
end
