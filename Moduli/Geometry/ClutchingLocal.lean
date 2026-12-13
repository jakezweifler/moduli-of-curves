module

public import Moduli.Geometry.ClutchingNodeScheme
public import Moduli.Geometry.ClutchingSmooth
public import StacksFrontier.AlgebraicGeometry.Curves.NodalChartNeighbourhoodOfNodal
public import StacksFrontier.AlgebraicGeometry.Curves.NodalLocality
public import StacksFrontier.AlgebraicGeometry.F6Rank136.SmoothIsNodal
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Tactic.Choose

/-!
# Checking nodality only at the identified sections

For the actual pinching, the complement of the specified sections is
already smooth of relative dimension one. Étale charts at the identified
points therefore suffice over an arbitrary base scheme. Neither flatness
nor a cover of the entire glued family is an additional hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks Stacks.NodalEtaleLocalStructure

namespace Moduli.Curves.Clutching

variable {S X : Scheme.{0}}

/-- A neighbourhood of a point of the glued curve which is étale over
the split node after an affine étale change of base. -/
structure SplitChart (f : X ⟶ S) (x : X) where
  R : Type
  [ring : CommRing R]
  U : Scheme.{0}
  source : U ⟶ X
  base : Spec (.of R) ⟶ S
  chart : U ⟶ Spec (.of (nodalChartRing R 0))
  etale_source : Etale source
  etale_base : Etale base
  etale_chart : Etale chart
  covers : x ∈ Set.range source
  «over» : source ≫ f = chart ≫ SplitNode.projection R ≫ base

attribute [instance] SplitChart.ring

/-- Interpret the explicit two-branch pushout as a chart with parameter zero. -/
def SplitChart.toNodalChart {f : X ⟶ S} {x : X} (c : SplitChart f x) :
    NodalChartNeighbourhood f x where
  base := c.R
  param := 0
  U := c.U
  toSource := c.source
  toBase := c.base
  toChart := c.chart
  pt := c.covers.choose
  etale_toSource := c.etale_source
  etale_toBase := c.etale_base
  etale_toChart := c.etale_chart
  pt_mem := c.covers.choose_spec
  comm := c.over

open Polynomial in
/-- Construct a split chart directly from a local pushout of the two
pointed affine lines. The comparison map to the standard node and its
étaleness follow from uniqueness of pushouts. -/
def SplitChart.of_pushout {f : X ⟶ S} {x : X} {U : Scheme.{0}}
    (src : U ⟶ X) [Etale src] (hx : x ∈ Set.range src)
    {R : Type} [CommRing R] (b : Spec (.of R) ⟶ S) [Etale b]
    (lines : Spec (.of (R[X] × R[X])) ⟶ U) (point : Spec (.of R) ⟶ U)
    (sq : IsPushout (Spec.map (CommRingCat.ofHom (SplitNode.markings R)))
      (Spec.map (CommRingCat.ofHom (SplitNode.diagonal R))) lines point)
    (hl : lines ≫ src ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (R[X] × R[X]))) ≫ b)
    (hp : point ≫ src ≫ f = b) : SplitChart f x := by
  let e := sq.isoIsPushout _ _ (SplitNode.isPushout R)
  refine ⟨R, U, src, b, e.hom, inferInstance, inferInstance, inferInstance,
    hx, ?_⟩
  apply sq.hom_ext
  · rw [hl, ← Category.assoc, show lines ≫ e.hom =
        Spec.map (CommRingCat.ofHom (SplitNode.branches R)) from
          sq.inl_isoIsPushout_hom _ _ (SplitNode.isPushout R)]
    have h : (SplitNode.branches R).comp (algebraMap R (nodalChartRing R 0)) =
        algebraMap R (R[X] × R[X]) :=
      RingHom.ext fun a => Prod.ext ((SplitNode.left R).commutes a) ((SplitNode.right R).commutes a)
    rw [SplitNode.projection, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h]
  · rw [hp, ← Category.assoc, show point ≫ e.hom =
        Spec.map (CommRingCat.ofHom (SplitNode.origin R)) from
          sq.inr_isoIsPushout_hom _ _ (SplitNode.isPushout R)]
    have h : (SplitNode.origin R).comp (algebraMap R (nodalChartRing R 0)) = RingHom.id R :=
      RingHom.ext fun a => ((aeval (0 : R)).comp (SplitNode.left R)).commutes a
    rw [SplitNode.projection, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h]
    simp

/-- Transport nodality from the standard chart through the two étale maps. -/
theorem nodal_on_chart {f : X ⟶ S} {x : X} (c : NodalChartNeighbourhood f x) :
    IsAtWorstNodalOfRelativeDimensionOne (c.toSource ≫ f) := by
  have := c.etale_toChart
  have := c.etale_toBase
  rw [c.comm]
  exact isAtWorstNodalOfRelativeDimensionOne_comp_etale _ c.toChart
    (isAtWorstNodalOfRelativeDimensionOne_comp_etale_base _ c.toBase
      (isAtWorstNodalOfRelativeDimensionOne_specMap_nodalChartRing c.param))

/-- One pointed étale neighbourhood per point suffices. -/
theorem nodal_of_etale_neighbourhoods (f : X ⟶ S)
    (h : ∀ x : X, ∃ (U : Scheme.{0}) (g : U ⟶ X),
      Etale g ∧ x ∈ Set.range g ∧ IsAtWorstNodalOfRelativeDimensionOne (g ≫ f)) :
    IsAtWorstNodalOfRelativeDimensionOne f := by
  choose U g he hc hn using h
  have cov : Presieve.ofArrows U g ∈ Scheme.etalePrecoverage X :=
    (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).mpr
      ⟨fun x => ⟨x, hc x⟩, he⟩
  exact (isAtWorstNodalOfRelativeDimensionOne_iff_of_etaleCovering f g cov).mpr hn

namespace Pinching

variable {π : X ⟶ S} [IsSeparated π] {E : Type} [Finite E] (D : Pinching π E)

/-- Only the points lying over the edge copies require new neighbourhoods. -/
theorem nodal_of_node_neighbourhoods
    (ha : SmoothOfRelativeDimension 1 (D.away.ι ≫ D.toBase))
    (hc : ∀ e s, ∃ (U : Scheme.{0}) (g : U ⟶ D.curve),
      Etale g ∧ D.node e s ∈ Set.range g ∧
        IsAtWorstNodalOfRelativeDimensionOne (g ≫ D.toBase)) :
    IsAtWorstNodalOfRelativeDimensionOne D.toBase := by
  apply nodal_of_etale_neighbourhoods
  intro x
  by_cases hx : x ∈ Set.range D.nodes
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨e,s,rfl⟩ := exists_incl y
    exact hc e s
  · exact ⟨D.away.toScheme, D.away.ι, inferInstance, ⟨⟨x,hx⟩,rfl⟩,
      isAtWorstNodalOfRelativeDimensionOne_of_smoothOfRelativeDimension _⟩

theorem nodal_iff_charts_at_nodes
    (ha : SmoothOfRelativeDimension 1 (D.away.ι ≫ D.toBase)) :
    IsAtWorstNodalOfRelativeDimensionOne D.toBase ↔
      ∀ e s, Nonempty (NodalChartNeighbourhood D.toBase (D.node e s)) := by
  refine ⟨fun hn _ _ => nonempty_nodalChartNeighbourhood_of_atWorstNodal _ hn _,
    fun hc => D.nodal_of_node_neighbourhoods ha ?_⟩
  intro e s
  obtain ⟨c⟩ := hc e s
  exact ⟨c.U, c.toSource, c.etale_toSource, ⟨c.pt, c.pt_mem⟩, nodal_on_chart c⟩

end Pinching

namespace Components

open Moduli.CGP

variable {g n : ℕ} {G : DeltaGN.StableGraph g n} {D : Components G S} (h : D.AffinePairs)

/-- A necessary and sufficient local condition at the identified sections
of the family associated to a stable graph. -/
theorem nodal_iff_charts_at_nodes (hs : ∀ v, SmoothOfRelativeDimension 1 (D.π v)) :
    IsAtWorstNodalOfRelativeDimensionOne (D.toBase h) ↔
      ∀ e s, Nonempty (NodalChartNeighbourhood (D.toBase h) (D.node h e s)) :=
  (D.pinch h).nodal_iff_charts_at_nodes (D.smoothOfRelativeDimension_away h 1 hs)

/-- In particular, it suffices to construct local models using the
split chart of the two glued affine lines, including for a loop. -/
theorem nodal_of_split_charts (hs : ∀ v, SmoothOfRelativeDimension 1 (D.π v))
    (hc : ∀ e s, Nonempty (SplitChart (D.toBase h) (D.node h e s))) :
    IsAtWorstNodalOfRelativeDimensionOne (D.toBase h) :=
  (D.nodal_iff_charts_at_nodes h hs).mpr fun e s => (hc e s).map SplitChart.toNodalChart

/-- Over a Jacobson base, it is enough to check the node charts at closed
base points. The image of each étale neighbourhood contains every
generalization of the chosen point. -/
theorem nodal_iff_charts_at_closed_nodes [JacobsonSpace S]
    (hs : ∀ v, SmoothOfRelativeDimension 1 (D.π v)) :
    IsAtWorstNodalOfRelativeDimensionOne (D.toBase h) ↔
      ∀ e s, IsClosed ({s} : Set S) →
        Nonempty (NodalChartNeighbourhood (D.toBase h) (D.node h e s)) := by
  refine ⟨fun hn e s _ => (D.nodal_iff_charts_at_nodes h hs).mp hn e s, fun hc => ?_⟩
  apply (D.pinch h).nodal_of_node_neighbourhoods (D.smoothOfRelativeDimension_away h 1 hs)
  intro e s
  obtain ⟨t, hst, ht⟩ := nonempty_inter_closedPoints (Z := closure ({s} : Set S))
    ⟨s, subset_closure (Set.mem_singleton s)⟩ isClosed_closure.isLocallyClosed
  obtain ⟨c⟩ := hc e t ht
  have := c.etale_toSource
  have hO : IsOpen (Set.range c.toSource) := by
    rw [← Set.image_univ]
    exact c.toSource.isOpenMap _ isOpen_univ
  have hspec := (specializes_iff_mem_closure.mpr hst).map (D.node h e).continuous
  exact ⟨c.U, c.toSource, c.etale_toSource, hspec.mem_open hO ⟨c.pt,c.pt_mem⟩,
    nodal_on_chart c⟩

theorem nodal_of_split_charts_at_closed_nodes [JacobsonSpace S]
    (hs : ∀ v, SmoothOfRelativeDimension 1 (D.π v))
    (hc : ∀ e s, IsClosed ({s} : Set S) →
      Nonempty (SplitChart (D.toBase h) (D.node h e s))) :
    IsAtWorstNodalOfRelativeDimensionOne (D.toBase h) :=
  (D.nodal_iff_charts_at_closed_nodes h hs).mpr fun e s ht =>
    (hc e s ht).map SplitChart.toNodalChart

end Components
end Moduli.Curves.Clutching
end
