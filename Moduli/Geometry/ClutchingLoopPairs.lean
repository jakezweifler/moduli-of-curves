module

public import Moduli.Geometry.ClutchingVertexConnected
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.SectionVanishingCriterion
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
public import StacksFrontier.AlgebraicGeometry.Divisors.CanonicalSectionZeroScheme
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
public import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.RelativelyAmpleDivisorNearFibre
public import StacksFrontier.AlgebraicGeometry.Stacks.ModuliEllipticCurvesZeroDivisor

/-!
# Common affine opens for the two flags of a loop

The first flag gives a section of the vertex curve. The section defines
a relative effective Cartier divisor, whose restriction to a smooth
connected fibre is one closed point. Its line bundle is therefore ample
on that fibre. Relative ampleness near the fibre gives the required
affine open containing both points. This argument works in all genera.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Moduli.CGP
open Stacks.Divisors Stacks.HilbertFibreAffineOpen Stacks.AlgebraicGeometry.ComponentDegrees
open AlgebraicGeometry.ModuliEllipticCurves

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

namespace Moduli.Curves.Clutching

/-- A pointed family here just packages the map and its section. No
elliptic-curve hypothesis enters the argument. -/
private theorem section_ample_over_field {k : Type} [Field k]
    (F : PointedFamily (Spec (.of k))) [IsProper F.map]
    [SmoothOfRelativeDimension 1 F.map] [ConnectedSpace F.total]
    (dim : topologicalKrullDim F.total ≤ 1) :
    haveI := Stacks.Divisors.isInvertible_divisorSheaf F.zeroDivisor
    Stacks.Ample.IsAmple F.total (divisorSheaf F.zeroDivisor) := by
  let _ : Smooth F.map := SmoothOfRelativeDimension.smooth 1 F.map
  let _ : IsIntegral F.total := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth F.map
  let D := F.zeroDivisor
  let _ : IsEffectiveCartierDivisor D := F.isEffectiveCartierDivisor_zeroDivisor
  let _ : Stacks.Ample.IsInvertibleModule F.total (divisorSheaf D) :=
    Stacks.Divisors.isInvertible_divisorSheaf D
  have nv (x : F.total) :
      x ∈ Stacks.Ample.nonvanishingLocus (divisorSheaf D) (divisorSheafGlobalSection D) ↔
        x ∉ Set.range F.zero := by
    rw [mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme, zeroScheme_canonicalSection]
    change x ∉ (F.zero.ker.support : Set F.total) ↔ _
    rw [Scheme.Hom.support_ker, F.zero.isClosedEmbedding.isClosed_range.closure_eq]
  apply (Stacks.AmpleBridge.isAmple_iff_isAmple F.total (divisorSheaf D)).mpr
  refine isAmple_of_mem_nonvanishingLocus_genericPointsOne k F.map dim
    (divisorSheaf D) (divisorSheafGlobalSection D) ?_ ?_
  · intro ζ hζ
    apply (nv ζ).mpr
    rintro ⟨y,hy⟩
    have closed : IsClosed ({ζ} : Set F.total) := by
      rw [← hy, ← Set.image_singleton]
      exact F.zero.isClosedEmbedding.isClosedMap _ isClosed_singleton
    have h := (mem_genericPointsOne_iff.mp hζ).2
    rw [closed.closure_eq] at h
    have hd : topologicalKrullDim ({ζ} : Set F.total) = 0 :=
      topologicalKrullDim_eq_zero_of_discreteTopology_nonempty
    exact zero_ne_one (hd.symm.trans h)
  · intro ζ hζ
    have whole := (mem_genericPointsOne_iff.mp hζ).1
    change closure ({ζ} : Set F.total) ∈ irreducibleComponents F.total at whole
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at whole
    refine ⟨F.zero default, by rw [whole]; trivial, fun hn => ?_⟩
    exact (nv _).mp hn ⟨_,rfl⟩

/-- Affine neighbourhoods of finite subsets of one fibre may be found
after restricting to any open neighbourhood of its base point. -/
private theorem finite_points_of_open {X S : Scheme.{0}} (f : X ⟶ S)
    (h : ∀ s : S, ∃ (T : Scheme.{0}) (j : T ⟶ S), IsOpenImmersion j ∧
      s ∈ Set.range j ∧ HasAffineFinitePointsInFibres (pullback.snd f j)) :
    HasAffineFinitePointsInFibres f := by
  intro s E hE hEs
  obtain ⟨T,j,hj,⟨t,ht⟩,hT⟩ := h s
  let p := pullback.fst f j
  let q := pullback.snd f j
  let _ : IsOpenImmersion p := inferInstanceAs (IsOpenImmersion (pullback.fst f j))
  have eq : p ≫ f = q ≫ j := pullback.condition
  have above (y : ↥(pullback f j)) (hy : y ∈ p ⁻¹' E) : q y = t := by
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← eq, Scheme.Hom.comp_apply, ht]
    exact hEs _ hy
  obtain ⟨U,hU,mem⟩ := hT t (p ⁻¹' E)
    (hE.preimage p.isOpenEmbedding.injective.injOn) above
  let _ : IsAffine U.toScheme := hU
  let i := U.ι ≫ p
  refine ⟨i.opensRange, isAffineOpen_opensRange i, fun x hx => ?_⟩
  obtain ⟨y,hy,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := j)
    x t ((hEs x hx).trans ht.symm)
  have hu : y ∈ U := mem (show pullback.fst f j y ∈ E from hy.symm ▸ hx)
  exact ⟨⟨y,hu⟩,hy⟩

/-- The line bundle of the section is ample on every fibre. Use a
neighbourhood for each fibre so that no global choice of embedding is
required. -/
private theorem finite_points_of_pointed (S : Scheme.{0}) (E : PointedFamily S)
    [IsProper E.map] [SmoothOfRelativeDimension 1 E.map] [GeometricallyConnected E.map] :
    HasAffineFinitePointsInFibres E.map := by
  let _ : Smooth E.map := SmoothOfRelativeDimension.smooth 1 E.map
  let _ : IsIso (E.zeroDivisor.subschemeι ≫ E.map) :=
    E.isIso_zeroDivisor_subschemeι_comp_map
  have isoProps {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
      LocallyOfFinitePresentation f ∧ Flat f := ⟨inferInstance, inferInstance⟩
  obtain ⟨lfp,flat⟩ := isoProps (E.zeroDivisor.subschemeι ≫ E.map)
  let _ : LocallyOfFinitePresentation E.zeroDivisor.subschemeι :=
    locallyOfFinitePresentation_of_comp E.zeroDivisor.subschemeι E.map
  apply finite_points_of_open E.map
  intro s
  let b := S.fromSpecResidueField s
  let F := E.pullback b
  let propF : IsProper F.map := inferInstanceAs (IsProper (pullback.snd E.map b))
  let smoothF : SmoothOfRelativeDimension 1 F.map :=
    E.smoothOfRelativeDimension_pullback_map b
  let connF : ConnectedSpace F.total :=
    GeometricallyConnected.geometrically_connectedSpace (f := E.map)
      b _ _ (IsPullback.of_hasPullback E.map b)
  have dim : topologicalKrullDim F.total ≤ 1 := by
    simpa only [Nat.cast_one] using!
      topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension 1 E.map s
  have eq : F.zeroDivisor = E.zeroDivisor.comap (E.map.fiberι s) :=
    E.zeroDivisor_pullback b
  let _ : IsEffectiveCartierDivisor (E.zeroDivisor.comap (E.map.fiberι s)) := by
    rw [← eq]
    exact F.isEffectiveCartierDivisor_zeroDivisor
  have ample := @C1590Private.isAmple_divisorSheaf_of_eq _ _ _ eq
    F.isEffectiveCartierDivisor_zeroDivisor ‹_›
    (@section_ample_over_field _ _ F propF smoothF connF dim)
  obtain ⟨T,j,hj,hmem,locals⟩ :=
    C1590Private.exists_isRelativelyAmple_divisorSheaf_near_fiber
      E.map E.zeroDivisor s ample
  obtain ⟨L,hL,hamp⟩ := locals _ _ _ (IsPullback.of_hasPullback E.map j)
  exact ⟨T,j,hj,hmem,hasAffineFinitePointsInFibres_of_isRelativelyAmple L hamp⟩

theorem finite_points_of_smooth_section {X S : Scheme.{0}} (p : X ⟶ S)
    (proper : IsProper p) (smooth : SmoothOfRelativeDimension 1 p)
    (connected : GeometricallyConnected p) (m : S ⟶ X) (hm : m ≫ p = 𝟙 _) :
    HasAffineFinitePointsInFibres p :=
  @finite_points_of_pointed S ⟨X,p,m,hm⟩ proper smooth connected

end Moduli.Curves.Clutching

namespace Moduli.Curves.PointedBoundary.VertexModels

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {G : DeltaGN.StableGraph g n} (P : VertexModels B hZ hC G)

/-- Each loop supplies its own polarizing marked section. -/
theorem affinePairs : P.components.AffinePairs := by
  refine P.components.affine_pairs_of_loops ?_
  intro e _
  let v := G.graph.src e
  let i : Fin (G.arity v) := (G.flagSlot e 0).2
  exact Clutching.finite_points_of_smooth_section (P.components.π v)
    (P.components.proper v) (P.smooth_one v) (P.connected v)
    (P.components.mark v i) (P.components.over v i)

end Moduli.Curves.PointedBoundary.VertexModels

end
