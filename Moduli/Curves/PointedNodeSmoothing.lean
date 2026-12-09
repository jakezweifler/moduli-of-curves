module

public import Moduli.Curves.StablePair
public import Moduli.Curves.NodeDiscriminant
public import Moduli.Geometry.DeltaGN
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.AlgebraicGeometry.ResidueField
public import StacksFrontier.AlgebraicGeometry.Curves.NodalEtaleLocalStructure
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.ProjectionTwoArrow
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothPresentationQuasiCompact
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.StalkwiseRegular
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.FlatAtDivisor
public import StacksFrontier.AlgebraicGeometry.Spaces.ConstructiblePoints
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpaceYoneda
public import StacksFrontier.AlgebraicGeometry.Quot.CurvesSmooth
public import StacksFrontier.RingTheory.NodalChart.Presentation
public import StacksFrontier.RingTheory.NodalChart.Smooth
public import StacksFrontier.RingTheory.NodalChart.CompleteLocalBase
public import StacksFrontier.Deformation.Examples.Geometric.CurveIsolatedSingularities
public import StacksFrontier.Deformation.Examples.Geometric.SchemesDeformationCategory
public import StacksFrontier.Deformation.Examples.Geometric.Localization
public import StacksFrontier.Deformation.Examples.Geometric.Completion
public import StacksFrontier.Deformation.LiftsOfObjects.Smoothness.Criterion
public import StacksFrontier.Deformation.Smooth.Pi

/-!
# Smoothing the nodes of a pointed stable curve

The single-node family is `xy = t`. We construct its marked formal deformation over
the dual numbers, then use Stacks Tag 0DZP to lift any tuple of these deformations to
one deformation of the curve. We also define the étale groupoid presentation
and the reduced discriminant of its classified family.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Moduli.CGP Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary

universe u v w v₁ w₁ v₂ w₂ v₃ w₃

namespace NodeSmoothing

open Stacks IsLocalRing Deformation Deformation.Examples

/-- The flat family over the parameter line whose equation is xy = t. -/
abbrev smoothingAlgebra (k : Type u) [Field k] :=
  nodalChartRing (Polynomial k) (Polynomial.X : Polynomial k)

theorem smoothingAlgebra_flat (k : Type u) [Field k] :
    Module.Flat (Polynomial k) (smoothingAlgebra k) := by
  let := syntomic_nodalChartRing (Polynomial.X : Polynomial k)
  infer_instance

/-- Base change of the parameter line, including its closed and generic fibres. -/
theorem smoothingAlgebra_baseChange {k A : Type u} [Field k] [CommRing A]
    (φ : Polynomial k →+* A) :
    IsPullback (Spec.map (CommRingCat.ofHom (nodalChartMap φ (Polynomial.X : Polynomial k))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (nodalChartRing A (φ Polynomial.X)))))
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (smoothingAlgebra k))))
      (Spec.map (CommRingCat.ofHom φ)) :=
  NodalEtaleLocalStructure.isPullback_specMap_nodalChartMap _ _

/-- Multiply the first coordinate by `factor` to induce a map of nodal chart rings. -/
def scaleNodalChart {K : Type u} [Field K] {a b : K} (factor : K) (h : factor * b = a) :
    nodalChartRing K a →ₐ[K] nodalChartRing K b :=
  nodalLift ![algebraMap K _ factor * nodalGen K b 0, nodalGen K b 1] (by
    change (algebraMap K _ factor * nodalGen K b 0) * nodalGen K b 1 = _
    rw [mul_assoc, nodalGen_zero_mul_nodalGen_one, ← map_mul, h])

theorem scaleNodalChart_gen_zero {K : Type u} [Field K] {a b : K} (m : K) (h : m * b = a) :
    scaleNodalChart m h (nodalGen K a 0) = algebraMap K _ m * nodalGen K b 0 :=
  nodalLift_nodalGen _ _ 0

theorem scaleNodalChart_gen_one {K : Type u} [Field K] {a b : K} (m : K) (h : m * b = a) :
    scaleNodalChart m h (nodalGen K a 1) = nodalGen K b 1 :=
  nodalLift_nodalGen _ _ 1

/-- For nonzero t, rescaling one coordinate gives xy=1, hence the multiplicative group. -/
def nonzeroFibreEquiv {k : Type u} [Field k] (c : k) (hc : c ≠ 0) :
    nodalChartRing k c ≃ₐ[k] nodalChartRing k 1 := by
  apply AlgEquiv.ofAlgHom (scaleNodalChart c (mul_one c))
    (scaleNodalChart c⁻¹ (inv_mul_cancel₀ hc))
  all_goals
    apply nodalChartRing_algHom_ext
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl <;>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, scaleNodalChart_gen_zero,
        scaleNodalChart_gen_one, map_mul, AlgHom.commutes]
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc, map_one, one_mul]

theorem nonzeroFibre_smooth {k : Type u} [Field k] (c : k) (hc : c ≠ 0) :
    Algebra.Smooth k (nodalChartRing k c) := by
  let := smooth_nodalChartRing_one k
  let e := (nonzeroFibreEquiv c hc).symm
  exact ⟨Algebra.FormallySmooth.of_equiv e, Algebra.FinitePresentation.equiv e⟩

/-- The intersection x=y=0 in the split nodal chart over a test ring. -/
def Origin {A : Type*} [CommRing A] (t : A) : Prop :=
  ∃ v : nodalChartRing A t →ₐ[A] A, ∀ i, v (nodalGen A t i) = 0

theorem origin_iff {A : Type*} [CommRing A] (t : A) : Origin t ↔ t = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    have h := congrArg v (nodalGen_zero_mul_nodalGen_one t)
    simpa only [map_mul, AlgHom.commutes, hv, zero_mul, Algebra.algebraMap_self_apply]
      using h.symm
  · rintro rfl
    exact ⟨nodalLift (fun _ => 0) (by simp), fun i => nodalLift_nodalGen _ _ i⟩

/-- A section of xy=εc extending the origin of the special fibre. -/
def OriginLifts {k : Type u} [Field k] (c : k) : Prop :=
  ∃ p : nodalChartRing (DualNumber k) (TrivSqZeroExt.inr c) →ₐ[DualNumber k] DualNumber k,
    ∀ i, (p (nodalGen _ _ i)).fst = 0

theorem singleNode {k : Type u} [Field k] (c : k) : OriginLifts c ↔ c = 0 :=
  NodeDiscriminant.lifts_origin_iff c

section NodeDeformation

open Stacks Deformation Deformation.Examples

/-- Over any Artinian test algebra the equation (xy=t) is an object of the
Stacks category of deformations of its special fibre. Its quotient map on
coefficients and its map on both branch coordinates define a pushout of rings.
For a dual-number test with (t=c\varepsilon) the special-fibre parameter is zero. -/
def nodeDeformation {k : Type u} [Field k] (D : ArtinianLocalAlgCat.{u,u,u} k k)
    (ρ : D ⟶ residueFieldBase k k) (t : D) :
    ringDeformationCategory (Λ := k) (k := k) (nodalChartRing k (ρ.hom t)) := by
  let X : FlatAlgebraCategory k k :=
    { base := D
      fiber := nodalChartRing D t
      flat := by let _ := syntomic_nodalChartRing t; infer_instance }
  let r : D →+* k := ρ.hom.toRingHom
  let g := CommRingCat.ofHom (algebraMap D (nodalChartRing D t))
  let h := CommRingCat.ofHom r
  let m := CommRingCat.ofHom (nodalChartMap r t)
  let s := CommRingCat.ofHom (algebraMap k (nodalChartRing k (r t)))
  have square : IsPushout g h m s := by
    have hp : IsPullback m.op s.op g.op h.op :=
      IsPullback.of_map_of_faithful Scheme.Spec
        (NodalEtaleLocalStructure.isPullback_specMap_nodalChartMap r t)
    exact hp.flip.unop
  let a : X ⟶ residueFieldAlgebra (Λ := k) (k := k) (nodalChartRing k (ρ.hom t)) :=
    { base := ρ, map := m, cartesian := square }
  exact Over.mk a

/-- The dual-number base with the residue-field identification required by Stacks.
Using `k` itself for the one-dimensional module avoids changing its carrier. -/
abbrev tangentBase (k : Type u) [Field k] :=
  (squareZeroExtensionArtinian k k).obj (FGModuleCat.of k k)

def tangentAug (k : Type u) [Field k] : tangentBase k ⟶ residueFieldBase k k :=
  (isTerminal_residueFieldBase (Λ := k) (k := k)).from _

theorem tangentAug_apply {k : Type u} [Field k] (a : tangentBase k) :
    (tangentAug k).hom a = a.fst := by
  have h := (tangentAug k).residue_comm a
  rw [residueFieldBase_residueEquiv_residue] at h
  exact h.trans (squareZeroExtensionArtinian_residue k k (FGModuleCat.of k k) a)

/-- The first-order family `xy = cε`, marked with the *same* split special
fibre `k[x,y]/(xy)` for every scalar, as an object of the deformation category. -/
def dualNodeDeformation {k : Type u} [Field k] (c : k) :
    ringDeformationCategory (Λ := k) (k := k) (nodalChartRing k 0) := by
  let t : tangentBase k := TrivSqZeroExt.inr c
  let X := nodeDeformation (tangentBase k) (tangentAug k) t
  have ht : (tangentAug k).hom t = 0 := tangentAug_apply t
  let m := X.hom ≫ eqToHom (congrArg
    (fun z => residueFieldAlgebra (Λ := k) (k := k) (nodalChartRing k z)) ht)
  exact Over.mk m

/-- The closed point at the crossing. -/
abbrev nodeOrigin (k : Type u) [Field k] : nodalChartRing k 0 →ₐ[k] k :=
  nodalLift (fun _ => 0) (by simp)

def nodeOriginPrime (k : Type u) [Field k] : PrimeSpectrum (nodalChartRing k 0) :=
  ⟨RingHom.ker (nodeOrigin k).toRingHom, RingHom.ker_isPrime _⟩

/-- The actual local ring of the affine split node at its origin, with flat
deformations over the dual numbers obtained by localization, including the
trivial deformation (`c=0`) and a smoothing (`c=1`). -/
def localNodeDeformation {k : Type u} [Field k] (c : k) :
    ringDeformationCategory (Λ := k) (k := k)
      (Localization.AtPrime (nodeOriginPrime k).asIdeal) :=
  localizedDeformation _ (dualNodeDeformation c)

end NodeDeformation

section CompleteNode

open IsLocalRing Stacks Stacks.NodalChart Deformation Deformation.Examples

/-- The two-variable power-series presentation of a split node. -/
abbrev CompletedSplitNode (k : Type u) [Field k] :=
  MvPowerSeries (Fin 2) k ⧸ Ideal.span
    {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1}

/-- The ideal used in completing the split nodal chart is the kernel of
evaluation at its origin. -/
theorem origin_eq_kernel (k : Type u) [Field k] :
    chartOrigin (maximalIdeal k) (0 : k) = (nodeOriginPrime k).asIdeal := by
  apply (chartOrigin_isMaximal (I := maximalIdeal k) (h := (0 : k)) (Ideal.zero_mem _)).eq_of_le
    (nodeOriginPrime k).isPrime.ne_top
  rw [chartOrigin_eq, maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact nodalLift_nodalGen _ _ _

/-- Complete the affine split node at its actual closed point. This identifies
the marking of the completed deformation with the standard formal singularity. -/
def completedOriginEquiv (k : Type u) [Field k] :
    let P := Localization.AtPrime (nodeOriginPrime k).asIdeal
    AdicCompletion (R := P) (maximalIdeal P) P ≃ₐ[k] CompletedSplitNode k := by
  let _ : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  let _ := chartOrigin_isMaximal (I := maximalIdeal k) (h := (0 : k)) (Ideal.zero_mem _)
  have h := exists_ringEquiv_adicCompletion_localization_chartOrigin_of_isAdicComplete
    k (0 : k) (Ideal.zero_mem _)
  let P := Localization.AtPrime (chartOrigin (maximalIdeal k) (0 : k))
  have model : Nonempty (AdicCompletion (R := P) (maximalIdeal P) P ≃ₐ[k] CompletedSplitNode k) := by
    obtain ⟨e, he⟩ := h
    have q : Ideal.span {((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1 - MvPowerSeries.C 0)} = Ideal.span
          {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1} := by simp
    let f : AdicCompletion (R := P) (maximalIdeal P) P ≃ₐ[k] _ := AlgEquiv.ofRingEquiv
      (f := e) fun x => he x
    exact ⟨f.trans (Ideal.quotientEquivAlgOfEq k q)⟩
  have liftModel (p : PrimeSpectrum (nodalChartRing k 0))
      (hp : p = ⟨chartOrigin (maximalIdeal k) 0, inferInstance⟩) :
      let L := Localization.AtPrime p.asIdeal
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃ₐ[k] CompletedSplitNode k) := by
    subst p
    exact model
  exact Classical.choice (liftModel (nodeOriginPrime k) (PrimeSpectrum.ext (origin_eq_kernel k).symm))

/-- Change the marking of a flat deformation through an algebra isomorphism.
The underlying flat family and its map to the Artinian base are preserved. -/
def changeNodeMarking {k P O : Type u} [Field k] [CommRing P] [CommRing O]
    [Algebra k P] [Algebra k O] (e : P ≃ₐ[k] O)
    (X : ringDeformationCategory (Λ := k) (k := k) P) :
    ringDeformationCategory (Λ := k) (k := k) O := by
  let E := e.toRingEquiv.toCommRingCatIso
  letI : IsIso E.hom := E.isIso_hom
  let m : residueFieldAlgebra (Λ := k) (k := k) P ⟶ residueFieldAlgebra (Λ := k) (k := k) O :=
    { base := 𝟙 _
      map := E.hom
      cartesian := by
        change IsPushout (CommRingCat.ofHom (algebraMap k P)) (𝟙 (CommRingCat.of k))
          E.hom (CommRingCat.ofHom (algebraMap k O))
        apply IsPushout.of_vert_isIso
        constructor
        ext a
        exact e.commutes a }
  exact Over.mk (X.hom ≫ m)

/-- Completion of one marked flat deformation at the inverse image of the
maximal ideal of its special fibre (0DYV). -/
def completeLocalMarking {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    [IsLocalRing P] [IsNoetherianRing P] (X : ringDeformationCategory (Λ := k) (k := k) P) :
    ringDeformationCategory (Λ := k) (k := k) (AdicCompletion (R := P) (maximalIdeal P) P) :=
  (adicCompletionFunctor (Λ := k) (k := k) P (maximalIdeal P)).functor.toFunctor.obj X

theorem completeLocalMarking_base {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    [IsLocalRing P] [IsNoetherianRing P] (X : ringDeformationCategory (Λ := k) (k := k) P) :
    (completeLocalMarking X).left.base = X.left.base :=
  Functor.congr_obj (adicCompletionFunctor (Λ := k) (k := k) P (maximalIdeal P)).functor.w X

/-- The completed first-order class with coefficient c in an arbitrarily
presented split completed local ring. Changing coordinates transports its
special-fibre marking through an actual algebra isomorphism. -/
def formalNodeDeformation {k O : Type u} [Field k] [CommRing O] [Algebra k O]
    (e : O ≃ₐ[k] CompletedSplitNode k) (c : k) :
    ringDeformationCategory (Λ := k) (k := k) O :=
  let P := Localization.AtPrime (nodeOriginPrime k).asIdeal
  letI : IsNoetherianRing (nodalChartRing k (0 : k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin 2) k ⧸ Ideal.span {nodalEquation k 0}))
  let change := (completedOriginEquiv k).trans e.symm
  changeNodeMarking change (completeLocalMarking (P := P) (localNodeDeformation c))

/-- The transported formal smoothing is a deformation over the *same*
dual-number base, so it is eligible for the tangent-space functor. -/
theorem formalNodeDeformation_base {k O : Type u} [Field k] [CommRing O] [Algebra k O]
    (e : O ≃ₐ[k] CompletedSplitNode k) (c : k) :
    (formalNodeDeformation e c).left.base = tangentBase k := by
  let P := Localization.AtPrime (nodeOriginPrime k).asIdeal
  let _ : IsNoetherianRing (nodalChartRing k (0 : k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin 2) k ⧸ Ideal.span {nodalEquation k 0}))
  change (completeLocalMarking (P := P) (localNodeDeformation c)).left.base = _
  exact (completeLocalMarking_base (P := P) (localNodeDeformation c)).trans rfl

end CompleteNode

/-- Extract the actual tuple of tangent objects, with its prescribed marking
at every coordinate, from surjectivity of the chain of three differentials. -/
theorem exists_prescribed_tangent_tuple {k : Type u} [Field k]
    {A : BasedCategory.{v,w} (ArtinianLocalAlgCat.{u,u,u} k k)}
    {B : BasedCategory.{v₁,w₁} (ArtinianLocalAlgCat.{u,u,u} k k)}
    {C : BasedCategory.{v₂,w₂} (ArtinianLocalAlgCat.{u,u,u} k k)}
    {D : BasedCategory.{v₃,w₃} (ArtinianLocalAlgCat.{u,u,u} k k)}
    (a : IsCofiberedInGroupoids A.p) (b : IsCofiberedInGroupoids B.p)
    (c : IsCofiberedInGroupoids C.p) (d : IsCofiberedInGroupoids D.p)
    (F : BasedFunctor A B) (G : BasedFunctor B C) (H : BasedFunctor C D)
    (hf : Function.Surjective (differential a b F))
    (hg : Function.Surjective (differential b c G))
    (hh : Function.Surjective (differential c d H))
    (Y : D.p.Fiber (tangentBase k)) :
    ∃ X : A.p.Fiber (tangentBase k),
      Nonempty ((fiberFunctor H (tangentBase k)).obj
        ((fiberFunctor G (tangentBase k)).obj ((fiberFunctor F (tangentBase k)).obj X)) ≅ Y) := by
  obtain ⟨z, hz⟩ := (hh.comp (hg.comp hf)) (classOf D d Y)
  obtain ⟨X, rfl⟩ := classOf_surjective A a (tangentBase k) z
  refine ⟨X, (classOf_eq_iff_nonempty_iso d _ _).mp ?_⟩
  change differential c d H (differential b c G (differential a b F (classOf A a X))) = _ at hz
  change mapIsomorphismClasses c d H (tangentBase k) (mapIsomorphismClasses b c G (tangentBase k)
    (mapIsomorphismClasses a b F (tangentBase k) (classOf A a X))) = _ at hz
  rwa [mapIsomorphismClasses_classOf, mapIsomorphismClasses_classOf, mapIsomorphismClasses_classOf] at hz

section SimultaneousCurve

open IsLocalRing Deformation Deformation.Examples

attribute [local instance 100] henselizationAlgebra

variable {k ι : Type u} [Field k] (X : Over (Spec (.of k))) (p : ι → X.left)
  [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

/-- The completed deformation of a chosen node of a marked scheme
deformation, using the three actual functors in 0DZP. -/
def restrictedCurveTangent
    (s : (schemeDeformationCategoryProjection (Λ := k) X).Fiber (tangentBase k)) (i : ι) :=
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  letI : ∀ i, Algebra k (X.left.presheaf.stalk (p i)) := fun i => stalkAlgebraOver X (p i)
  let O := fun j => X.left.presheaf.stalk (p j)
  let R := fun j => AdicCompletion (maximalIdeal (O j)) (O j)
  let L := piProj (fun j => ringDeformationBasedCategory k k (R j)) i
  let x₁ := (fiberFunctor (localRingFunctors (Λ := k) X p) (tangentBase k)).obj s
  let x₂ := (fiberFunctor (stalkHenselizationFunctors (Λ := k) X p) (tangentBase k)).obj x₁
  let x₃ := (fiberFunctor (stalkCompletionFunctors (Λ := k) X p) (tangentBase k)).obj x₂
  (fiberFunctor L (tangentBase k)).obj x₃

/-- The fibre object with coefficient c in the chosen completed coordinates. -/
abbrev formalTangent {O : Type u} [CommRing O] [Algebra k O]
    (e : O ≃ₐ[k] CompletedSplitNode k) (c : k) :
    (ringDeformationBasedCategory k k O).p.Fiber (tangentBase k) :=
  ⟨formalNodeDeformation e c, formalNodeDeformation_base e c⟩

/-- Prescribe the local marked isomorphism class at every node simultaneously.
The lift is a deformation of the scheme X with its original special fibre. -/
theorem smoothNodes [Finite ι] (hdim : topologicalKrullDim X.left ≤ 1)
    (hinj : Function.Injective p) (hc : ∀ i, IsClosed ({p i} : Set X.left))
    (hs : ∀ x : X.left, x ∉ Set.range p → x ∈ X.hom.smoothLocus) :
    letI : ∀ i, Algebra k (X.left.presheaf.stalk (p i)) := fun i => stalkAlgebraOver X (p i)
    ∀ (e : ∀ i, AdicCompletion (maximalIdeal (X.left.presheaf.stalk (p i)))
        (X.left.presheaf.stalk (p i)) ≃ₐ[k] CompletedSplitNode k) (c : ι → k),
    ∃ s : (schemeDeformationCategoryProjection (Λ := k) X).Fiber (tangentBase k),
      ∀ i, Nonempty (restrictedCurveTangent X p s i ≅ formalTangent (e i) (c i)) := by
  let : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let O : ι → Type u := fun i => X.left.presheaf.stalk (p i)
  let : ∀ i, Algebra k (O i) := fun i => stalkAlgebraOver X (p i)
  let R := fun i => AdicCompletion (maximalIdeal (O i)) (O i)
  have schemeDeformations := isDeformationCategory_schemeDeformationCategoryProjection (Λ := k) X
  let b := isCofiberedInGroupoids_pi_ringDeformation (Λ := k) (k := k) O
  let c := isCofiberedInGroupoids_pi_ringDeformation (Λ := k) (k := k)
    fun i => (henselization (O i) (maximalIdeal (O i)) : Type u)
  let d := isCofiberedInGroupoids_pi_ringDeformation (Λ := k) (k := k) R
  let F := localRingFunctors (Λ := k) X p
  let G := stalkHenselizationFunctors (Λ := k) X p
  let H := stalkCompletionFunctors (Λ := k) X p
  have chain := isSmooth_localRingFunctors_and_chain (Λ := k) X p hdim hinj hc hs
  have surj := ((isSmooth_iff_differential_surjective_and_lifts
    schemeDeformations
    (isDeformationCategory_pi_ringDeformation (Λ := k) (k := k) O) F).mp chain.1).1
  dsimp only
  intro e coeff
  let factors := fun i => ringDeformationBasedCategory k k (R i)
  let tuple : (piBasedCategory factors).p.Fiber (tangentBase k) :=
    ⟨⟨tangentBase k, fun i => (formalTangent (e i) (coeff i)).val,
      fun i => (formalTangent (e i) (coeff i)).property⟩, rfl⟩
  obtain ⟨s, ⟨φ⟩⟩ := exists_prescribed_tangent_tuple schemeDeformations.predeformation.cofibered
    b c d F G H surj
    chain.2.2.1.surjective chain.2.2.2.2.surjective tuple
  exact ⟨s, fun i => ⟨(fiberFunctor (piProj factors i) (tangentBase k)).mapIso φ⟩⟩

end SimultaneousCurve

end NodeSmoothing

section Discriminant

variable {B : BigFppfSite.{u}} {hZ : B.Contains integerBase} {n : ℕ}

attribute [local instance] Space.pointTopology

/-- The open subset of the base where the pointed curve has smooth fibre. -/
def smoothOpen (X : Pointed.Family B hZ n) : X.curve.base.left.1.Opens :=
  ⟨(Space.schemePointsHomeomorph B integerBase hZ X.curve.base).symm ⁻¹'
      CurveFamily.smoothBaseLocus B hZ X.curve,
    (CurveFamily.isOpen_smoothBaseLocus B hZ X.curve).preimage
      (Space.schemePointsHomeomorph B integerBase hZ X.curve.base).symm.continuous⟩

end Discriminant

open TopologicalSpace

/-- In a chart with labelled branches the reduced boundary has a local equation
which is a product of distinct members of a regular system of parameters. -/
def HasBoundaryParameters {X : Scheme.{u}} (D : X.IdealSheafData) : Prop :=
  ∀ x : X, x ∈ D.support →
    IsRegularLocalRing (X.presheaf.stalk x) ∧
    ∃ (t : List (X.presheaf.stalk x)) (r : ℕ),
      IsLocalRing.IsSystemOfParameters t ∧ Ideal.ofList t = IsLocalRing.maximalIdeal _ ∧
      1 ≤ r ∧ r ≤ t.length ∧ IdealSheafData.stalk D x = Ideal.span {(t.take r).prod}

/-- An étale groupoid presenting the pointed moduli category over the chosen base. -/
structure EtalePresentation (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (S : BigFppfOver B integerBase hZ) (g n : ℕ) where
  groupoid : Stacks.Groupoids.GroupoidScheme S.left.1
  objects_in_site : B.Contains groupoid.objects.left
  arrows_in_site : B.Contains groupoid.arrows.left
  pairs_in_site : B.Contains (pullback groupoid.source groupoid.target).left
  etaleSource : Etale groupoid.source.left
  etaleTarget : Etale groupoid.target.left
  presents : StacksRepresentableCFG.EquivalenceOver
    (Stack.quotientStack (groupoid.realization B S.left.2 objects_in_site arrows_in_site
      pairs_in_site)).p (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p

namespace EtalePresentation

attribute [local instance] Space.pointTopology

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g n : ℕ} (P : EtalePresentation B hZ S g n)

abbrev U := Space.schemeSiteObject B S.left.2 (X := P.groupoid.objects) P.objects_in_site
abbrev R := Space.schemeSiteObject B S.left.2 (X := P.groupoid.arrows) P.arrows_in_site
abbrev source : P.R ⟶ P.U := Space.schemeSiteMap B S.left.2 _ _ P.groupoid.source
abbrev target : P.R ⟶ P.U := Space.schemeSiteMap B S.left.2 _ _ P.groupoid.target
abbrev realization := P.groupoid.realization B S.left.2 P.objects_in_site
  P.arrows_in_site P.pairs_in_site

/-- The map from the chart scheme to the pointed stable stack classifies a family on every test scheme. -/
abbrev toStable :=
  ((Stack.schemeFibredCategoryEquivalence B S.left.1 S.left.2 P.U).functor.comp
    (Stack.quotientStackProjection P.realization)).comp P.presents.toBasedEquivalence.functor

abbrev marked (z : Over P.U) : Pointed.Family B hZ n := (P.toStable.toFunctor.obj z).y.obj

abbrev families := P.toStable.toFunctor ⋙ Pointed.familyOver S g n

theorem official_family_over (S : BigFppfOver B integerBase hZ) (g n : ℕ) :
    Pointed.familyOver S g n ⋙ curvesProjectionOver B hZ =
      (StablePair.restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p ⋙
        Over.map S.hom :=
  TwoFibreProductOver.snd_comp_eq.trans TwoFibreProductOver.fst_comp_eq.symm

theorem family_over :
    P.families ⋙ curvesProjectionOver B hZ = Over.forget P.U ⋙ Over.map S.hom := by
  change (P.toStable.toFunctor ⋙ Pointed.familyOver S g n) ⋙ curvesProjectionOver B hZ = _
  rw [Functor.assoc, official_family_over, ← Functor.assoc, P.toStable.w]
  rfl

/-- Transport from the base of the chosen family to the actual test scheme in the atlas. -/
def testBaseIso (z : Over P.U) :
    (P.marked z).curve.base.left.1 ≅ z.left.left.1 :=
  (BigFppfOver.toScheme B integerBase hZ).mapIso (eqToIso (Functor.congr_obj P.family_over z))

/-- The open on a test scheme obtained directly from its classified family. -/
def testOpen (z : Over P.U) : z.left.left.1.Opens :=
  (Opens.comap ⟨(P.testBaseIso z).inv, (P.testBaseIso z).inv.continuous⟩) (PointedBoundary.smoothOpen (P.marked z))

/-- The open of the atlas corresponding to the smooth-curve stack. -/
def smoothOpen : P.U.left.1.Opens := P.testOpen (Over.mk (𝟙 P.U))

/-- The reduced induced ideal on the complement of the smooth locus. -/
def divisor : P.U.left.1.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal P.smoothOpen.compl

theorem divisor_reduced : IsReduced P.divisor.subscheme :=
  Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _

/-- The map of schemes corresponding to the projection of the represented universal family. -/
def representedProjection (T : BigFppfOver B integerBase hZ)
    (e : schemeSpace T ≅ (P.marked (Over.mk (𝟙 P.U))).curve.total) :
    T.left.1 ⟶ P.U.left.1 :=
  let z := Over.mk (𝟙 P.U)
  let f : T ⟶ (P.marked z).curve.base :=
    (schemeSpaceFunctor B integerBase hZ).preimage (e.hom ≫ (P.marked z).curve.toBase)
  (BigFppfOver.toScheme B integerBase hZ).map f ≫ (P.testBaseIso z).hom

end EtalePresentation

namespace NodeSmoothing

open IsLocalRing

/-- The scheme fibre at a geometric lift of a chart point. -/
def geometricFibre {T U : Scheme.{0}} (f : T ⟶ U) (x : U) :
    Over (Spec (.of (AlgebraicClosure (ResidueField (U.presheaf.stalk x))))) :=
  let k := ResidueField (U.presheaf.stalk x)
  let xbar := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫
    U.fromSpecResidueField x
  Over.mk (pullback.snd f xbar)

instance proper_geometricFibre {T U : Scheme.{0}} (f : T ⟶ U) [IsProper f] (x : U) :
    IsProper (geometricFibre f x).hom := by
  change IsProper (pullback.snd f _)
  infer_instance

/-- At a point in its support the ideal sheaf of a reduced subscheme has
a radical, proper stalk ideal. -/
theorem stalk_radical_proper {V : Scheme.{0}} (D : V.IdealSheafData) [IsReduced D.subscheme]
    (z : V) (hz : z ∈ D.support) :
    (IdealSheafData.stalk D z).IsRadical ∧ IdealSheafData.stalk D z ≠ ⊤ := by
  have hr : z ∈ Set.range D.subschemeι := by rwa [Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨y, rfl⟩ := hr
  obtain ⟨U, hy⟩ := Stacks.Divisors.exists_affineOpens_mem (D.subschemeι y)
  have he := AlgebraicGeometry.stalk_ker_eq_of_affine_target D.subschemeι y U.1 U.2 hy
  rw [Scheme.IdealSheafData.ker_subschemeι] at he
  rw [he]
  refine ⟨(RingHom.ker_isRadical_iff_reduced_of_surjective
    (D.subschemeι.stalkMap_surjective y)).2 inferInstance, ?_⟩
  intro h
  have h1 : (1 : V.presheaf.stalk (D.subschemeι y)) ∈
      RingHom.ker (D.subschemeι.stalkMap y).hom := (Ideal.eq_top_iff_one _).mp h
  change (D.subschemeι.stalkMap y).hom 1 = 0 at h1
  exact one_ne_zero ((map_one _).symm.trans h1)

end NodeSmoothing

end Moduli.Curves.PointedBoundary

end
