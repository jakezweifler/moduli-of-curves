module

public import Moduli.Geometry.PersistentNode
public import StacksFrontier.AlgebraicGeometry.Curves.NodalEtaleLocalStructure
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Algebra.MvPolynomial.Equiv
public import StacksFrontier.AlgebraicGeometry.Curves.NodalLocality
public import StacksFrontier.AlgebraicGeometry.Curves.NodalOverFieldCriterion
public import StacksFrontier.AlgebraicGeometry.Curves.StableLocus.NodalConnectedLocus
public import StacksFrontier.AlgebraicGeometry.F6Rank136.SmoothIsNodal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.Proper
import StacksFrontier.AlgebraicGeometry.Blowup.IsoOffCentre
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Topology.DiscreteSubset
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.Topology.Irreducible.IsolatedGenericPoint

/-!
# Cutting a family along persistent nodes

Work over the reduced locus on which the chosen node sheets are sections.
A section through the singular locus kills the smoothing parameter on an
étale neighbourhood. This identifies the blowup *of the family* étale
locally with the disjoint two-branch calculation in PersistentNode.

The field-fibre argument uses base change of the resulting finite morphism
and of its isomorphism off the centre. No assertion that blowups commute
with arbitrary closed base changes is needed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks Stacks.NodalEtaleLocalStructure
open Moduli.Curves.LocalBranches

namespace Moduli.Curves.PersistentNode

/-- A finite partial normalization, with conditions checked on the total
spaces. The final two conditions only involve the Fitting loci. -/
structure CutFamily {X S Y : Scheme.{0}} (f : X ⟶ S) (π : Y ⟶ X) (D : Closeds X) : Prop where
  nodal : IsAtWorstNodalOfRelativeDimensionOne (π ≫ f)
  finiteMap : IsFinite π
  away : IsIso (π ∣_ D.compl)
  clean : ∀ y, π y ∈ D → y ∉ Set.range (relativeSingularIdeal (π ≫ f)).subschemeι
  nodes : ∀ x ∈ D, x ∈ Set.range (relativeSingularIdeal f).subschemeι

private theorem range_comap {X T : Scheme.{0}} (I : X.IdealSheafData) (q : T ⟶ X) :
    Set.range (I.comap q).subschemeι = q ⁻¹' Set.range I.subschemeι := by
  simp only [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap,
    TopologicalSpace.Closeds.coe_preimage]

/-- Singularity is detected on either side of a common étale chart. -/
theorem chart_node_iff {X Y T S V : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ V)
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] (q : T ⟶ X) (a : T ⟶ Y) (b : V ⟶ S)
    [Etale q] [Etale a] [Etale b] (comm : q ≫ f = a ≫ g ≫ b) (t : T) :
    q t ∈ Set.range (relativeSingularIdeal f).subschemeι ↔
      a t ∈ Set.range (relativeSingularIdeal g).subschemeι := by
  have h : (relativeSingularIdeal f).comap q = (relativeSingularIdeal g).comap a := by
    rw [relativeSingularIdeal_comap_etale f q, comm, ← relativeSingularIdeal_comap_etale (g ≫ b),
      relativeSingularIdeal_comp_etale_base]
  change t ∈ q ⁻¹' Set.range (relativeSingularIdeal f).subschemeι ↔
    t ∈ a ⁻¹' Set.range (relativeSingularIdeal g).subschemeι
  rw [← range_comap, ← range_comap, h]

section PersistentChart

variable {X S : Scheme.{0}} {f : X ⟶ S} [LocallyOfFiniteType f]

omit [LocallyOfFiniteType f] in
/-- Pull a section back to the pointed étale neighbourhood in the
nodal diagram. An affine open through a lift is étale over both bases. -/
private theorem affine_node_lift [IsReduced S] (s : S ⟶ X) (hs : s ≫ f = 𝟙 _)
    (z : S) (d : StandardNodalDiagram f (s z)) :
    ∃ (R : CommRingCat.{0}) (_ : _root_.IsReduced R) (l : Spec R ⟶ d.U),
      d.pt ∈ Set.range l ∧ Etale (l ≫ d.familyU) ∧
      l ≫ d.toSource = (l ≫ d.familyU) ≫ d.toBase ≫ s := by
  let _ := d.etale_toSource
  let _ := d.etale_toBase
  let u := pullback.fst d.toSource s
  let v := pullback.snd d.toSource s
  obtain ⟨t, ht, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := d.toSource) (g := s) d.pt z d.pt_mem
  obtain ⟨R, w, hw, p, hp⟩ := Scheme.exists_Spec_apply_eq t
  let l := w ≫ u
  have e : l ≫ d.toSource = (w ≫ v) ≫ s := by
    simp only [l, u, v, Category.assoc, pullback.condition]
  have e' : (l ≫ d.familyU) ≫ d.toBase = w ≫ v := by
    rw [Category.assoc, ← d.comm_left, ← Category.assoc, e, Category.assoc, hs,
      Category.comp_id]
  have ev : Etale (w ≫ v) := by unfold v; infer_instance
  have ev' : Etale ((l ≫ d.familyU) ≫ d.toBase) := by rw [e']; exact ev
  have red : IsReduced (Spec R) := isReduced_of_smooth (w ≫ v)
  refine ⟨R, (affine_isReduced_iff R).mp red, l, ⟨p, ?_⟩,
    Etale.of_comp _ d.toBase, ?_⟩
  · change u (w p) = _
    rw [hp]
    exact ht
  · rw [← Category.assoc, e', e]

/-- A lift whose entire image consists of nodes lies scheme-theoretically
on the parameter divisor. Reducedness is used precisely in this step. -/
private theorem zero_parameter {x : X} (d : StandardNodalDiagram f x)
    {R : CommRingCat.{0}} [_root_.IsReduced R] (l : Spec R ⟶ d.U)
    (sing : ∀ t, d.toSource (l t) ∈ Set.range (relativeSingularIdeal f).subschemeι) :
    ∃ c : ULift.{0} ℤ →+* R, (l ≫ d.familyU) ≫ d.classifyV =
      nodalParameterMap c (0 : R) := by
  let I := (relativeSingularIdeal f).comap d.toSource
  have hsub : Set.range l ⊆ Set.range I.subschemeι := by
    unfold I
    rw [range_comap]
    rintro _ ⟨t, rfl⟩
    exact sing t
  let m := IsClosedImmersion.liftOfReduced I.subschemeι l hsub
  have hm : m ≫ I.subschemeι = l := IsClosedImmersion.liftOfReduced_fac _ _ hsub
  obtain ⟨j, _, hj⟩ := incidence_etale_over_parameter d
  let t := (Polynomial.X : Polynomial (ULift.{0} ℤ))
  let a := (l ≫ d.familyU) ≫ d.classifyV
  have hz : (Spec.preimage a) t = 0 := by
    apply (factors_parameterDivisor_iff t a).mp
    refine ⟨m ≫ j ≫ pullback.fst (parameterDivisor t) d.classifyV, ?_⟩
    have h₂ : j ≫ pullback.snd (parameterDivisor t) d.classifyV =
        I.subschemeι ≫ d.familyU := hj
    change _ = (l ≫ d.familyU) ≫ d.classifyV
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc j, h₂]
    rw [← Category.assoc m, ← Category.assoc m, hm]
  let φ := (Spec.preimage a).hom
  let c := φ.comp Polynomial.C
  have hφ : φ = Polynomial.eval₂RingHom c (0 : R) := by
    have h := eq_eval₂RingHom c φ rfl
    rw [show φ Polynomial.X = 0 from hz] at h
    exact h
  refine ⟨c, ?_⟩
  calc
    _ = Spec.map (CommRingCat.ofHom φ) := (Spec.map_preimage a).symm
    _ = _ := by rw [hφ]; rfl

omit [LocallyOfFiniteType f] in
/-- Re-base the right square of the nodal diagram by the affine parameter-zero
lift. The new map to the old model is itself étale. -/
private theorem pullback_split_model {x : X} (d : StandardNodalDiagram f x)
    {R : CommRingCat.{0}} (b : Spec R ⟶ d.V) (c : ULift.{0} ℤ →+* R)
    (h : b ≫ d.classifyV = nodalParameterMap c (0 : R)) :
    ∃ m : Spec (.of (nodalChartRing R 0)) ⟶ d.W, IsPullback m (nodeFamily (0 : R)) d.familyW b := by
  let α := Spec.map (CommRingCat.ofHom (chartClassify c (0 : R)))
  have sq : IsPullback α (nodeFamily (0 : R)) (standardNodalFamily (ULift.{0} ℤ))
      (b ≫ d.classifyV) := by rw [h]; exact isPullback_specMap_chartClassify c 0
  exact ⟨_, IsPullback.of_right' sq d.isPullback_model⟩

/-- Étale coordinates in which the chosen section is in the unsmoothed
equation xy=0. The common chart can be chosen inside any given neighbourhood. -/
theorem exists_persistent_chart [IsReduced S] (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _)
    (sing : ∀ z, s z ∈ Set.range (relativeSingularIdeal f).subschemeι)
    (z : S) (U : X.Opens) (hz : s z ∈ U) :
    ∃ (R : CommRingCat.{0}) (_ : _root_.IsReduced R) (T : Scheme.{0})
      (q : T ⟶ X) (a : T ⟶ Spec (.of (nodalChartRing R 0))) (b : Spec R ⟶ S),
      Etale q ∧ Etale a ∧ Etale b ∧ q ≫ f = a ≫ nodeFamily (0 : R) ≫ b ∧
      s z ∈ Set.range q ∧ Set.range q ⊆ (U : Set X) := by
  obtain ⟨d⟩ := nonempty_standardNodalDiagram_of_mem_relativeSingular f hf (sing z)
  let _ := d.etale_toSource
  let _ := d.etale_toBase
  let _ := d.etale_toModel
  obtain ⟨R, hR, l, ⟨r, hr⟩, hl, he⟩ := affine_node_lift s hs z d
  let b := l ≫ d.familyU
  let _ : Etale b := hl
  have allSing (t : Spec R) : d.toSource (l t) ∈ Set.range (relativeSingularIdeal f).subschemeι := by
    rw [← Scheme.Hom.comp_apply, he]
    exact sing _
  obtain ⟨c, hc⟩ := zero_parameter d l allSing
  obtain ⟨m, hm⟩ := pullback_split_model d b c hc
  let _ : Etale m := MorphismProperty.of_isPullback (P := @Etale) hm.flip hl
  let u := pullback.fst d.toModel m
  let v := pullback.snd d.toModel m
  let e := u ≫ d.toSource
  let A := e ⁻¹ᵁ U
  have h₀ : u ≫ d.familyU = v ≫ nodeFamily (0 : R) ≫ b := by
    unfold u v
    rw [← d.comm_model, ← Category.assoc, pullback.condition, Category.assoc, hm.w]
  have h₁ : e ≫ f = v ≫ nodeFamily (0 : R) ≫ b ≫ d.toBase := by
    unfold e
    rw [Category.assoc, d.comm_left, ← Category.assoc, h₀, Category.assoc, Category.assoc]
  have h₂ : d.familyW (d.toModel d.pt) = b r := by
    rw [← Scheme.Hom.comp_apply, d.comm_model]
    exact congrArg (fun p => d.familyU p) hr.symm
  obtain ⟨v₀, hv₀, _⟩ := Scheme.exists_preimage_of_isPullback hm (d.toModel d.pt) r h₂
  obtain ⟨t, ht, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := d.toModel) (g := m) d.pt v₀ hv₀.symm
  have et : e t = s z := (congrArg (fun p => d.toSource p) ht).trans d.pt_mem
  have hmem : t ∈ A := show e t ∈ U from et.symm ▸ hz
  let _ : Etale e := by unfold e u; infer_instance
  let _ : Etale v := by unfold v; infer_instance
  exact ⟨R, hR, A.toScheme, A.ι ≫ e, A.ι ≫ v, b ≫ d.toBase,
    inferInstance, inferInstance, inferInstance, by
    simpa only [Category.assoc] using congrArg (fun k => A.ι ≫ k) h₁,
    ⟨⟨t, hmem⟩, et⟩, by rintro _ ⟨p, rfl⟩; exact p.property⟩

end PersistentChart

section Model

/-- We need the relative dimension, since flatness alone would not rule out
isolated points in the geometric fibres of the cut family. -/
private theorem line_smooth_dim_one (R : Type) [CommRing R] :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))) := by
  have h : Algebra.IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1)
      (MvPolynomial.uniqueAlgEquiv R (Fin 1))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at h
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ h

/-- The standard branch chart is a closed immersion to the old model and an
affine line over the base. -/
private theorem branch_properties (R : Type) [CommRing R] (i : Fin 2) :
    let ρ := Spec.map (CommRingCat.ofHom (branchProjection R i).toRingHom)
    IsClosedImmersion ρ ∧ SmoothOfRelativeDimension 1 (ρ ≫ nodeFamily (0 : R)) := by
  have onto : Function.Surjective (branchProjection R i) := by
    intro p
    refine ⟨Polynomial.aeval (nodalGen R 0 i) p, ?_⟩
    have h : branchProjection R i (nodalGen R 0 i) = Polynomial.X := by simp [branchProjection]
    rw [← Polynomial.aeval_algHom_apply, h, Polynomial.aeval_X_left_apply]
  have comp : (branchProjection R i).toRingHom.comp (algebraMap R (nodalChartRing R 0)) =
      algebraMap R (Polynomial R) := RingHom.ext fun a => (branchProjection R i).commutes a
  refine ⟨IsClosedImmersion.spec_of_surjective _ onto, ?_⟩
  unfold nodeFamily
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, comp]
  exact line_smooth_dim_one R

/-- All three facts are established on the two standard open charts.
Unramifiedness refers to the map to the uncut curve. -/
theorem split_cut_structure (R : Type) [CommRing R] :
    let g := nodeFamily (0 : R)
    let p := AlgebraicGeometry.blowUpToBase (relativeSingularIdeal g)
    IsAtWorstNodalOfRelativeDimensionOne (p ≫ g) ∧ Unramified p ∧
      IsEmpty (relativeSingularIdeal (p ≫ g)).subscheme := by
  let g := nodeFamily (0 : R)
  let p := AlgebraicGeometry.blowUpToBase (relativeSingularIdeal g)
  obtain ⟨j, hj, cover, _, h⟩ := exists_branches_over_singularIdeal R
  let U : (AlgebraicGeometry.blowUp (relativeSingularIdeal g)).OpenCover :=
    { I₀ := Fin 2
      X := fun _ => Spec (CommRingCat.of (Polynomial R))
      f := j
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨cover, hj⟩ }
  let _ : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  let _ : SmoothOfRelativeDimension 1 (p ≫ g) := by
    apply (IsZariskiLocalAtSource.iff_of_openCover
      (P := @SmoothOfRelativeDimension.{0} 1) (f := p ≫ g) U).2
    intro i
    change SmoothOfRelativeDimension 1 (j i ≫ p ≫ g)
    rw [← Category.assoc, show j i ≫ p = _ from h i]
    exact (branch_properties R i).2
  have branch_closed (i : U.I₀) : IsClosedImmersion (U.f i ≫ p) := by
    change IsClosedImmersion (j i ≫ p)
    rw [show j i ≫ p = _ from h i]
    exact (branch_properties R i).1
  let _ : IsZariskiLocalAtSource (@LocallyOfFiniteType.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FiniteType)
  let _ : IsZariskiLocalAtSource (@FormallyUnramified.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FormallyUnramified)
  refine ⟨isAtWorstNodalOfRelativeDimensionOne_of_smoothOfRelativeDimension (p ≫ g), ?_,
    isEmpty_relativeSingularIdeal_subscheme_of_smoothOfRelativeDimension_one (p ≫ g)⟩
  apply (unramified_iff_locallyOfFiniteType_and_formallyUnramified p).2
  constructor
  · apply (IsZariskiLocalAtSource.iff_of_openCover
      (P := @LocallyOfFiniteType.{0}) (f := p) U).2
    intro i
    let _ := branch_closed i
    exact @AlgebraicGeometry.instLocallyOfFiniteTypeOfIsClosedImmersion _ _ _ (branch_closed i)
  · apply (IsZariskiLocalAtSource.iff_of_openCover
      (P := @FormallyUnramified.{0}) (f := p) U).2
    intro i
    let _ := branch_closed i
    infer_instance

end Model

/-- The following condition is local on the source. It combines nodality of
the cut with unramifiedness of its finite map and absence of singular points
above the specified open part of the original curve. -/
private def GoodCut {X S Y : Scheme.{0}} (f : X ⟶ S) (π : Y ⟶ X) (U : X.Opens) : Prop :=
  IsAtWorstNodalOfRelativeDimensionOne (π ≫ f) ∧ Unramified π ∧
    (∀ y, π y ∈ U → y ∉ Set.range (relativeSingularIdeal (π ≫ f)).subschemeι)

/-- Descent along arbitrary jointly surjective étale source charts. -/
private theorem goodCut_of_etale {X S Y : Scheme.{0}} (f : X ⟶ S) (π : Y ⟶ X)
    (U : X.Opens) (loc : ∀ y : Y, ∃ (T : Scheme.{0}) (u : T ⟶ Y),
      Etale u ∧ y ∈ Set.range u ∧ GoodCut f (u ≫ π) U) : GoodCut f π U := by
  choose T u prop using loc
  have hu (y : Y) := (prop y).1
  have cover (y : Y) := (prop y).2.1
  have good (y : Y) := (prop y).2.2
  let 𝒰 : Y.Cover Scheme.etalePrecoverage :=
    Scheme.Cover.mkOfCovers (↥Y) T u (fun y => ⟨y, cover y⟩) hu
  have nodal : IsAtWorstNodalOfRelativeDimensionOne (π ≫ f) := by
    refine MorphismProperty.IsLocalAtSource.of_zeroHypercover
      (P := @IsAtWorstNodalOfRelativeDimensionOne) 𝒰 fun y => ?_
    change IsAtWorstNodalOfRelativeDimensionOne (u y ≫ π ≫ f)
    rw [← Category.assoc]
    exact (good y).1
  have unram : Unramified π :=
    MorphismProperty.IsLocalAtSource.of_zeroHypercover (P := @Unramified) 𝒰
      (fun y => (good y).2.1)
  let _ : LocallyOfFinitePresentation (π ≫ f) := locallyOfFinitePresentation nodal.1.1
  refine ⟨nodal, unram, ?_⟩
  intro y hy hbad
  obtain ⟨t, ht⟩ := cover y
  let _ := hu y
  have hmem : t ∈ (u y) ⁻¹' Set.range (relativeSingularIdeal (π ≫ f)).subschemeι :=
    show u y t ∈ _ from ht.symm ▸ hbad
  have hft : LocallyOfFiniteType (π ≫ f) :=
    @instLocallyOfFiniteTypeOfLocallyOfFinitePresentation _ _ _
      (locallyOfFinitePresentation nodal.1.1)
  rw [← range_comap, relativeSingularIdeal_comap_etale, ← Category.assoc] at hmem
  exact (good y).2.2 t (by change π (u y t) ∈ U; rwa [ht]) hmem

/-- Away from the centre the comparison is an isomorphism, so the cut has
the same nodes as the old family there. -/
private theorem goodCut_off {X S Y : Scheme.{0}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) (π : Y ⟶ X) (D : Closeds X) (U : X.Opens)
    (iso : IsIso (π ∣_ D.compl)) (sub : ∀ x ∈ U,
      x ∈ Set.range (relativeSingularIdeal f).subschemeι → x ∈ D) :
    GoodCut f ((π ⁻¹ᵁ D.compl).ι ≫ π) U := by
  let v := (π ⁻¹ᵁ D.compl).ι ≫ π
  have et : Etale v := by
    unfold v
    rw [← (isPullback_morphismRestrict π D.compl).w]
    infer_instance
  refine ⟨isAtWorstNodalOfRelativeDimensionOne_comp_etale f v hf,
    unramified_of_etale v, ?_⟩
  intro t hU
  change t ∉ Set.range (relativeSingularIdeal (v ≫ f)).subschemeι
  rw [← relativeSingularIdeal_comap_etale, range_comap]
  exact fun h => (show v t ∉ D from t.property) (sub (v t) hU h)

/-- Transport the three properties across the common étale blowup chart.
In particular the model comparison uses only flat base changes. -/
private theorem goodCut_on_chart {X S T Y Z : Scheme.{0}} (f : X ⟶ S)
    (π : Y ⟶ X) (U : X.Opens) (R : CommRingCat.{0}) (q : T ⟶ X)
    (a : T ⟶ Spec (.of (nodalChartRing R 0))) (b : Spec R ⟶ S)
    [Etale q] [Etale a] [Etale b] (comm : q ≫ f = a ≫ nodeFamily (0 : R) ≫ b)
    (p : Z ⟶ T) (u : Z ⟶ Y)
    (v : Z ⟶ AlgebraicGeometry.blowUp (relativeSingularIdeal (nodeFamily (0 : R)))) [Etale v]
    (sq : IsPullback p u q π)
    (sm : IsPullback p v a (AlgebraicGeometry.blowUpToBase (relativeSingularIdeal (nodeFamily (0 : R))))) :
    GoodCut f (u ≫ π) U := by
  let g := nodeFamily (0 : R)
  let β := AlgebraicGeometry.blowUpToBase (relativeSingularIdeal g)
  obtain ⟨hn, hu, he⟩ := split_cut_structure R
  have eq : (u ≫ π) ≫ f = v ≫ (β ≫ g) ≫ b := by
    rw [← sq.w, Category.assoc, comm, ← Category.assoc, sm.w]
    simp only [β, g, Category.assoc]
  have hn' := isAtWorstNodalOfRelativeDimensionOne_comp_etale_base (β ≫ g) b hn
  have unram : Unramified (u ≫ π) := by
    rw [← sq.w]
    have hpa : Unramified (p ≫ a) := by
      rw [sm.w]
      exact MorphismProperty.comp_mem _ _ _ (unramified_of_etale v) hu
    exact MorphismProperty.comp_mem _ p q (unramified_of_comp p a) (unramified_of_etale q)
  let _ : LocallyOfFinitePresentation (β ≫ g) := locallyOfFinitePresentation hn.1.1
  refine ⟨by rw [eq]; exact isAtWorstNodalOfRelativeDimensionOne_comp_etale _ v hn',
    unram, ?_⟩
  intro z _
  rw [eq, ← relativeSingularIdeal_comap_etale, relativeSingularIdeal_comp_etale_base, range_comap]
  rintro ⟨t, _⟩
  exact he.false t

section Family

variable {X S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (f : X ⟶ S) [IsProper f] (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    {ι : Type} [Finite ι] (s : ι → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (U : X.Opens) (sub : (⋃ i, Set.range (s i)) ⊆ (U : Set X))
    (exactNodes : ∀ z ∈ U, z ∈ Set.range (relativeSingularIdeal f).subschemeι ↔
      z ∈ ⋃ i, Set.range (s i))
include hf sub exactNodes

omit [IsLocallyNoetherian S] in
/-- The actual blowup of the chosen sections is a nodal family, unramified
over the uncut curve and with no singular points above U. -/
theorem sectionBlowup_structure :
    let D := sectionCentre f s hs
    IsAtWorstNodalOfRelativeDimensionOne (AlgebraicGeometry.blowUpToBase D ≫ f) ∧ Unramified (AlgebraicGeometry.blowUpToBase D) ∧
      ∀ y, AlgebraicGeometry.blowUpToBase D y ∈ U → y ∉ Set.range (relativeSingularIdeal (AlgebraicGeometry.blowUpToBase D ≫ f)).subschemeι := by
  let : LocallyOfFiniteType f :=
    @IsProper.toLocallyOfFiniteType _ _ f ‹IsProper f›
  let D := sectionCentre f s hs
  let π := AlgebraicGeometry.blowUpToBase D
  have hD : (D.support : Set X) = ⋃ i, Set.range (s i) :=
    (Scheme.IdealSheafData.range_subschemeι D).symm.trans (range_sectionCentre f s hs)
  have hn (i : ι) (z : S) : s i z ∈ Set.range (relativeSingularIdeal f).subschemeι := by
    have h : s i z ∈ ⋃ j, Set.range (s j) := Set.mem_iUnion.mpr ⟨i, z, rfl⟩
    exact (exactNodes _ (sub h)).mpr h
  refine goodCut_of_etale f π U ?_
  intro y
  by_cases hy : π y ∈ D.support
  · have hy' : π y ∈ ⋃ i, Set.range (s i) := by rw [← hD]; exact hy
    obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hy'
    have hzU : s i z ∈ U := sub (Set.mem_iUnion.mpr ⟨i, z, rfl⟩)
    obtain ⟨R, hR, T, q, a, b, hq, ha, hb, comm, ⟨t, ht⟩, inside⟩ :=
      exists_persistent_chart hf (s i) (hs i) (hn i) z U hzU
    let _ : LocallyOfFinitePresentation (nodeFamily (0 : R)) := locallyOfFinitePresentation
      (isAtWorstNodalOfRelativeDimensionOne_specMap_nodalChartRing (0 : R)).1.1
    have points : q ⁻¹' (⋃ j, Set.range (s j)) =
        a ⁻¹' Set.range (relativeSingularIdeal (nodeFamily (0 : R))).subschemeι := by
      ext u
      exact (exactNodes (q u) (inside ⟨u, rfl⟩)).symm.trans
        (chart_node_iff f _ q a b comm u)
    obtain ⟨Z, p, u, v, sq, sm, hu, hv⟩ := blowup_on_split_chart f s hs R q a points
    obtain ⟨w, _, hw⟩ := Scheme.exists_preimage_of_isPullback sq t y (ht.trans hz)
    exact ⟨Z, u, hu, ⟨w, hw⟩, goodCut_on_chart f π U R q a b comm p u v sq sm⟩
  · have iso : IsIso (π ∣_ D.support.compl) := isIso_blowUpToBase_restrict_compl_support D
    refine ⟨_, (π ⁻¹ᵁ D.support.compl).ι, inferInstance, ⟨⟨y, hy⟩, rfl⟩,
      goodCut_off f hf π D.support U iso ?_⟩
    intro x hx hn'
    change x ∈ (D.support : Set X)
    rw [hD]
    exact (exactNodes x hx).mp hn'

/-- In particular the finite map has precisely the local properties of a
partial normalization, and these will pass to every geometric fibre. -/
theorem sectionBlowup_cutFamily :
    let D := sectionCentre f s hs
    CutFamily f (AlgebraicGeometry.blowUpToBase D) D.support := by
  let D := sectionCentre f s hs
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨hn, hu, hc⟩ := sectionBlowup_structure f hf s hs U sub exactNodes
  have hD : (D.support : Set X) = ⋃ i, Set.range (s i) :=
    (Scheme.IdealSheafData.range_subschemeι D).symm.trans (range_sectionCentre f s hs)
  have hsub (x : X) (hx : x ∈ D.support) : x ∈ ⋃ i, Set.range (s i) := by
    rw [← hD]; exact hx
  exact ⟨hn, IsFinite.of_isProper_of_locallyQuasiFinite (AlgebraicGeometry.blowUpToBase D),
    isIso_blowUpToBase_restrict_compl_support D, fun y hy => hc y (sub (hsub _ hy)),
    fun x hx => (exactNodes x (sub (hsub x hx))).mpr (hsub x hx)⟩

end Family

section FibreComparison

/-- Restricting to the inverse image of an open commutes with base change. -/
private theorem iso_away_of_pullback {Y X Z T : Scheme.{0}}
    {π : Y ⟶ X} {j : T ⟶ X} {a : Z ⟶ Y} {β : Z ⟶ T}
    (sq : IsPullback a β π j) (U : X.Opens) (hi : IsIso (π ∣_ U)) :
    IsIso (β ∣_ (j ⁻¹ᵁ U)) := by
  let W := β ⁻¹ᵁ (j ⁻¹ᵁ U)
  have hW : W ≤ a ⁻¹ᵁ (π ⁻¹ᵁ U) := by
    apply le_of_eq
    unfold W
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq.w]
  let v := a.resLE (π ⁻¹ᵁ U) W hW
  have hv : v ≫ (π ⁻¹ᵁ U).ι = W.ι ≫ a := Scheme.Hom.resLE_comp_ι a hW
  have r := isPullback_morphismRestrict β (j ⁻¹ᵁ U)
  have s := isPullback_morphismRestrict π U
  have t := isPullback_morphismRestrict j U
  have p : IsPullback (β ∣_ (j ⁻¹ᵁ U)) v (j ∣_ U) (π ∣_ U) := by
    refine IsPullback.of_bot ?_ ?_ s
    · rw [hv, t.w]
      exact r.paste_vert sq.flip
    · apply (cancel_mono U.ι).mp
      rw [Category.assoc, t.w, ← Category.assoc, r.w, Category.assoc, ← sq.w,
        Category.assoc v, s.w, ← Category.assoc v, hv, Category.assoc]
  exact p.isIso_fst_of_isIso hi

/-- The membership condition is unchanged on pulling back a nodal family. -/
theorem node_iff_pullback {T X K S : Scheme.{0}} {f : X ⟶ S} [LocallyOfFiniteType f]
    {j : T ⟶ X} {ft : T ⟶ K} {x : K ⟶ S} (sq : IsPullback j ft f x) (z : T) :
    z ∈ Set.range (relativeSingularIdeal ft).subschemeι ↔
      j z ∈ Set.range (relativeSingularIdeal f).subschemeι := by
  rw [← relativeSingularIdeal_comap_of_isPullback j ft f x sq]
  exact Set.ext_iff.mp (range_comap (relativeSingularIdeal f) j) z

/-- All the properties of a finite cut pass to arbitrary base changes. -/
theorem CutFamily.baseChange {Y X S Z T B : Scheme.{0}}
    {f : X ⟶ S} [LocallyOfFiniteType f] {π : Y ⟶ X} {U : Closeds X}
    (H : CutFamily f π U) {x : B ⟶ S} {j : T ⟶ X} {ft : T ⟶ B}
    (sx : IsPullback j ft f x) {a : Z ⟶ Y} {β : Z ⟶ T} (sz : IsPullback a β π j) :
    CutFamily ft β (U.preimage j.continuous) := by
  let _ := H.finiteMap
  let : LocallyOfFiniteType (π ≫ f) :=
    @instLocallyOfFiniteTypeOfLocallyOfFinitePresentation _ _ _
      (locallyOfFinitePresentation H.nodal.1.1)
  have sy := sz.paste_vert sx
  refine ⟨IsAtWorstNodalOfRelativeDimensionOne.of_isPullback sy H.nodal,
    MorphismProperty.of_isPullback (P := @IsFinite) sz H.finiteMap,
    iso_away_of_pullback sz U.compl H.away, ?_, ?_⟩
  · intro z hz hsing
    have hmem : π (a z) ∈ U := by
      rw [← Scheme.Hom.comp_apply, sz.w]
      exact hz
    exact H.clean _ hmem ((node_iff_pullback sy z).mp hsing)
  · intro t ht
    exact (node_iff_pullback sx t).mpr (H.nodes (j t) ht)

/-- An isomorphism over an open gives uniqueness of lifts there. -/
theorem CutFamily.unique_away {Y X S : Scheme.{0}} {f : X ⟶ S} {π : Y ⟶ X} {U : Closeds X}
    (H : CutFamily f π U) (y y' : Y) (eq : π y = π y') (out : π y ∉ U) : y = y' := by
  let _ := H.away
  let a : (π ⁻¹ᵁ U.compl).toScheme := ⟨y, out⟩
  let b : (π ⁻¹ᵁ U.compl).toScheme := ⟨y', show π y' ∉ U from eq ▸ out⟩
  have e : (π ∣_ U.compl) a = (π ∣_ U.compl) b := Subtype.ext
    ((morphismRestrict_base_coe π U.compl a).trans
      (eq.trans (morphismRestrict_base_coe π U.compl b).symm))
  exact congrArg Subtype.val ((π ∣_ U.compl).homeomorph.injective e)

/-- A nodal family is smooth precisely off its relative Fitting locus. -/
theorem formallySmooth_away {X S : Scheme.{0}} [IsLocallyNoetherian S]
    (f : X ⟶ S) (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    (x : X) (hx : x ∉ Set.range (relativeSingularIdeal f).subschemeι) :
    (f.stalkMap x).hom.FormallySmooth := by
  let _ : Flat f := flat hf.1.1
  let _ : LocallyOfFinitePresentation f := locallyOfFinitePresentation hf.1.1
  have d := (relativeDimension_iff_forall_topologicalKrullDimAt f 1).mpr hf.1.2
  apply InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f x
  by_contra h
  exact hx ((mem_fittingIdeal_relativeDifferentials_iff_not_smoothAt f 1 d x).mpr h)

/-- Smoothness above the centre applies equally well to a geometric fibre
after using CutFamily.baseChange. -/
theorem CutFamily.smooth_over_centre {Y X S : Scheme.{0}} [IsLocallyNoetherian S]
    {f : X ⟶ S} {π : Y ⟶ X} {U : Closeds X} (H : CutFamily f π U) (y : Y)
    (hy : π y ∈ U) : ((π ≫ f).stalkMap y).hom.FormallySmooth :=
  formallySmooth_away _ H.nodal y (H.clean y hy)

/-- A closed point is not generic on a nodal curve of pure dimension one. -/
private theorem closed_not_generic {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    (x : X) (h : IsClosed ({x} : Set X)) : x ∉ genericPoints X := by
  let _ : X.Over (Spec (.of k)) := ⟨f⟩
  let _ : LocallyOfFinitePresentation f := locallyOfFinitePresentation hf.1.1
  let _ : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType f)
  have dim := ((Stacks.Curves.isAtWorstNodalOfRelativeDimensionOne_iff_hasAtWorstNodalSingularities
    k X).mp hf).2.2
  exact Stacks.Topology.notMem_genericPoints_of_isClosed_singleton h
    (fun C hC => by rw [dim C hC]; exact one_ne_zero)

private theorem closed_in_discrete_fibre {Y X : Scheme.{0}} (π : Y ⟶ X) [LocallyQuasiFinite π]
    (y : Y) (h : IsClosed ({π y} : Set X)) : IsClosed ({y} : Set Y) := by
  exact isClosed_of_subset_discrete_closed (Set.singleton_subset_iff.mpr rfl)
    (π.isDiscrete_preimage_singleton (π y)) (h.preimage π.continuous)

/-- The relative singular locus of a nodal curve over a field has only
closed points because its structure morphism is unramified. -/
private theorem node_closed {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    (x : X) (hx : x ∈ Set.range (relativeSingularIdeal f).subschemeι) :
    IsClosed ({x} : Set X) := by
  obtain ⟨z, rfl⟩ := hx
  let _ : Unramified (singularMap f) := hf.2
  have hc : IsClosed ({z} : Set (relativeSingularIdeal f).subscheme) :=
    closed_in_discrete_fibre (singularMap f) z (by
      have e : ({singularMap f z} : Set (Spec (.of k))) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun _ => Subsingleton.elim _ _
      rw [e]; exact isClosed_univ)
  simpa only [Set.image_singleton] using
    (relativeSingularIdeal f).subschemeι.isClosedEmbedding.isClosedMap _ hc

/-- The complement of the centre contains every generic point of both
curves. This proves birationality even for a disconnected cut. -/
theorem CutFamily.birational {k : Type} [Field k] {X Y : Scheme.{0}}
    {f : X ⟶ Spec (.of k)} {π : Y ⟶ X} {U : Closeds X} (H : CutFamily f π U)
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) : IsBirational π := by
  let _ := H.finiteMap
  let : LocallyQuasiFinite π :=
    @instLocallyQuasiFiniteOfIsFinite _ _ π H.finiteMap
  refine isBirational_of_isIso_morphismRestrict π U.compl H.away ?_ ?_
  · intro y hy h
    exact closed_not_generic _ H.nodal y
      (closed_in_discrete_fibre π y (node_closed f hf _ (H.nodes _ h))) hy
  · intro x hx h
    exact closed_not_generic _ hf x (node_closed f hf _ (H.nodes _ h)) hx

/-- Fibre comparison in arbitrary cartesian presentations. The index E can be
the labels of the surviving sheets. Neither the field nor the enumerations on
a second fibre have to be chosen in advance. -/
theorem compare_cut_fibre {Y X S Z T : Scheme.{0}} {f : X ⟶ S} [IsProper f]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) {π : Y ⟶ X} {U : Closeds X}
    (H : CutFamily f π U) {k : Type} [Field k] {x : Spec (.of k) ⟶ S}
    {j : T ⟶ X} {ft : T ⟶ Spec (.of k)} (sx : IsPullback j ft f x)
    {a : Z ⟶ Y} {β : Z ⟶ T} (sz : IsPullback a β π j) {q : Z ⟶ Spec (.of k)}
    (hq : β ≫ ft = q) {E : Type} (w : E → ↥T) (hw : ∀ t : T, j t ∈ U ↔ ∃ e, w e = t) :
    IsFinite β ∧ IsBirational β ∧ IsAtWorstNodalOfRelativeDimensionOne q ∧
    (∀ z z' : Z, β z = β z' → (∀ e, β z ≠ w e) → z = z') ∧
    (∀ z : Z, ∀ e, β z = w e → (q.stalkMap z).hom.FormallySmooth) := by
  subst q
  let _ : IsLocallyNoetherian (Spec (.of k)) := isLocallyNoetherian_Spec.mpr inferInstance
  let : LocallyQuasiFinite π :=
    @instLocallyQuasiFiniteOfIsFinite _ _ π H.finiteMap
  let : LocallyOfFiniteType f :=
    @instLocallyOfFiniteTypeOfLocallyOfFinitePresentation _ _ f
      (locallyOfFinitePresentation hf.1.1)
  have F := H.baseChange sx sz
  refine ⟨F.finiteMap, F.birational (IsAtWorstNodalOfRelativeDimensionOne.of_isPullback sx hf),
    F.nodal, ?_, ?_⟩
  · intro z z' eq h
    apply F.unique_away z z' eq
    intro inside
    obtain ⟨e, he⟩ := (hw (β z)).mp inside
    exact h e he.symm
  · intro z e he
    exact F.smooth_over_centre z ((hw (β z)).mpr ⟨e, he.symm⟩)

end FibreComparison

section Family

/-- Flatness, geometric reducedness, properness and smoothness on the chosen
open follow from the local description of the blowup. -/
theorem sectionBlowup_nodal {X S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (f : X ⟶ S) [IsProper f] (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    {ι : Type} [Finite ι] (s : ι → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (U : X.Opens) (sub : (⋃ i, Set.range (s i)) ⊆ (U : Set X))
    (exactNodes : ∀ z ∈ U, z ∈ Set.range (relativeSingularIdeal f).subschemeι ↔
      z ∈ ⋃ i, Set.range (s i)) :
    let D := sectionCentre f s hs
    let p := AlgebraicGeometry.blowUpToBase D ≫ f
    IsProper p ∧ Flat p ∧ GeometricallyReduced p ∧
      (∀ z, AlgebraicGeometry.blowUpToBase D z ∈ U → (p.stalkMap z).hom.FormallySmooth) ∧
      IsIso (AlgebraicGeometry.blowUpToBase D ∣_ D.support.compl) := by
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨proper, iso⟩ := sectionBlowup_proper f s hs
  obtain ⟨hn, _, clean⟩ := sectionBlowup_structure f hf s hs U sub exactNodes
  exact ⟨proper, flat hn.1.1, geometricallyReduced_of_isAtWorstNodalOfRelativeDimensionOne _ hn,
    fun z hz => formallySmooth_away _ hn z (clean z hz), iso⟩

end Family

end Moduli.Curves.PersistentNode

end
