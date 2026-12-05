module

public import StacksFrontier.RingTheory.NodalChart.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import StacksFrontier.RingTheory.IntegralClosure.Basic
public import Mathlib.RingTheory.Etale.Basic
public import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import StacksFrontier.RingTheory.RegularLocalRing.SystemOfParameters
public import StacksFrontier.RingTheory.RegularLocalRing.Basic
public import StacksFrontier.RingTheory.KrullDimension.SystemOfParameters.Regular

/-!
# The discriminant of a split node

In the standard chart `xy = t`, the closed locus `x = y = 0` maps
isomorphically onto `t = 0` on the base, including its scheme structure.
The isomorphism commutes with every change of coefficients. Separate
first-order smoothings give independent classes in the cotangent space.
In a regular local ring this identifies the reduced union of the node loci
with the product divisor. Its normalization is the product of the branch
rings, and its points over a field-valued point through every branch are
indexed by the nodes.
-/

@[expose] public noncomputable section

namespace Moduli.Curves.NodeDiscriminant

open Stacks

variable {R : Type*} [CommRing R]

/-- The coordinate ideal of the relative singular subscheme of `xy = t`. -/
def coordinateIdeal (t : R) : Ideal (nodalChartRing R t) :=
  Ideal.span {nodalGen R t 0, nodalGen R t 1}

/-- Functions on the closed subscheme of the base where the node persists. -/
abbrev DivisorRing (t : R) := R ⧸ Ideal.span {t}

/-- Functions on the closed subscheme cut out by both coordinates. -/
abbrev NodeRing (t : R) := nodalChartRing R t ⧸ coordinateIdeal t

theorem coordinate_mem (t : R) (i : Fin 2) : nodalGen R t i ∈ coordinateIdeal t := by
  fin_cases i <;> exact Ideal.subset_span (by simp)

@[simp] theorem mk_coordinate (t : R) (i : Fin 2) :
    Ideal.Quotient.mk (coordinateIdeal t) (nodalGen R t i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (coordinate_mem t i)

@[simp] theorem parameter_on_base (t : R) : algebraMap R (DivisorRing t) t = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

@[simp] theorem parameter_on_node (t : R) :
    Ideal.Quotient.mk (coordinateIdeal t) (algebraMap R (nodalChartRing R t) t) = 0 := by
  rw [← nodalGen_zero_mul_nodalGen_one (R := R) t, map_mul, mk_coordinate t 0, mk_coordinate t 1]
  exact zero_mul (0 : NodeRing t)

/-- Evaluation at the origin, with values on `t = 0`. -/
def atOrigin (t : R) : nodalChartRing R t →ₐ[R] DivisorRing t :=
  nodalLift (fun _ => 0) (by simp)

def toDivisor (t : R) : NodeRing t →ₐ[R] DivisorRing t :=
  Ideal.Quotient.liftₐ (coordinateIdeal t) (atOrigin t) (by
    have h : coordinateIdeal t ≤ RingHom.ker (atOrigin t).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ (rfl | h)
      · exact Stacks.nodalLift_nodalGen _ _ _
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact Stacks.nodalLift_nodalGen _ _ _
    exact fun _ ha => h ha)

/-- The structure morphism factors through the divisor on the base. -/
def fromDivisor (t : R) : DivisorRing t →ₐ[R] NodeRing t :=
  Ideal.Quotient.liftₐ (Ideal.span {t}) (Algebra.ofId R (NodeRing t)) (by
    have h : Ideal.span {t} ≤ RingHom.ker (algebraMap R (NodeRing t)) :=
      (Ideal.span_singleton_le_iff_mem _).mpr (parameter_on_node t)
    exact fun _ ha => h ha)

/-- The singular locus maps isomorphically to the closed subscheme `t = 0`,
even when the parameter is a zero divisor. -/
def equiv (t : R) : NodeRing t ≃ₐ[R] DivisorRing t := by
  apply AlgEquiv.ofAlgHom (toDivisor t) (fromDivisor t)
  · ext a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ((toDivisor t).comp (fromDivisor t)).commutes r
  · apply Ideal.Quotient.algHom_ext
    refine Stacks.nodalChartRing_algHom_ext (R := R) (h := t) (B := NodeRing t)
      (f := ((fromDivisor t).comp (toDivisor t)).comp (Ideal.Quotient.mkₐ R (coordinateIdeal t)))
      (g := (AlgHom.id R (NodeRing t)).comp (Ideal.Quotient.mkₐ R (coordinateIdeal t))) ?_
    intro i
    change fromDivisor t (toDivisor t (Ideal.Quotient.mk _ (nodalGen R t i))) =
      Ideal.Quotient.mk _ (nodalGen R t i)
    simp

/-- Scheme-theoretic image in the base, including nilpotents. -/
theorem kernel (t : R) :
    RingHom.ker (algebraMap R (NodeRing t)) = Ideal.span {t} := by
  ext a
  change algebraMap R (NodeRing t) a = 0 ↔ a ∈ Ideal.span {t}
  rw [← (equiv t).injective.eq_iff, map_zero, AlgEquiv.commutes]
  exact Ideal.Quotient.eq_zero_iff_mem

variable {S : Type*} [CommRing S]

/-- The map of coordinate quotients induced by coefficient change in the nodal chart. -/
def mapNode (φ : R →+* S) (t : R) : NodeRing t →+* NodeRing (φ t) :=
  Ideal.quotientMap _ (nodalChartMap φ t) (by
    apply Ideal.span_le.mpr
    rintro _ (rfl | h)
    · exact (Ideal.mem_comap).mpr (by simpa using coordinate_mem (φ t) 0)
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact (Ideal.mem_comap).mpr (by simpa using coordinate_mem (φ t) 1))

/-- The map of discriminant divisors induced by coefficient change. -/
def mapDivisor (φ : R →+* S) (t : R) : DivisorRing t →+* DivisorRing (φ t) :=
  Ideal.quotientMap _ φ ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.subset_span (Set.mem_singleton (φ t))))

theorem equiv_natural (φ : R →+* S) (t : R) (z : NodeRing t) :
    equiv (φ t) (mapNode φ t z) = mapDivisor φ t (equiv t z) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (equiv t z)
  have hz : algebraMap R (NodeRing t) a = z := (equiv t).injective ((equiv t).commutes a |>.trans ha)
  subst z
  change equiv (φ t) (Ideal.Quotient.mk _ (nodalChartMap φ t (algebraMap R _ a))) = _
  rw [nodalChartMap_algebraMap, Ideal.Quotient.mk_algebraMap, AlgEquiv.commutes, AlgEquiv.commutes]
  rfl

/-- A section of `xy = εc` reducing to the origin exists exactly when the
smoothing coefficient vanishes. There is no reducedness assumption on `k`. -/
theorem lifts_origin_iff {k : Type*} [CommRing k] (c : k) :
    (∃ p : nodalChartRing (DualNumber k) (TrivSqZeroExt.inr c) →ₐ[DualNumber k] DualNumber k,
      ∀ i, (p (nodalGen _ _ i)).fst = 0) ↔ c = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have h := congrArg p (nodalGen_zero_mul_nodalGen_one (TrivSqZeroExt.inr c : DualNumber k))
    rw [map_mul, AlgHom.commutes] at h
    have hh := congrArg TrivSqZeroExt.snd h
    simpa only [DualNumber.snd_mul, hp, zero_mul, mul_zero, add_zero,
      Algebra.algebraMap_self_apply, TrivSqZeroExt.snd_inr] using hh.symm
  · rintro rfl
    rw [TrivSqZeroExt.inr_zero]
    refine ⟨nodalLift (fun _ => 0) (by simp), ?_⟩
    intro i
    rw [nodalLift_nodalGen, TrivSqZeroExt.fst_zero]

/-- A pointed lift on a base lifts uniquely through a formally étale chart once
the point of the chart over the small quotient has been specified. Both
triangles are part of the conclusion, so the lift preserves the node test. -/
theorem lift_point_etale {A E T : Type*} [CommRing A] [CommRing E] [CommRing T]
    [Algebra A E] [Algebra.FormallyEtale A E] (p : A →+* T) (I : Ideal T) (hI : I ^ 2 = ⊥)
    (q : E →+* T ⧸ I) (hq : q.comp (algebraMap A E) = (Ideal.Quotient.mk I).comp p) :
    ∃! l : E →+* T, l.comp (algebraMap A E) = p ∧ (Ideal.Quotient.mk I).comp l = q := by
  let _ := p.toAlgebra
  let q' : E →ₐ[A] T ⧸ I := ⟨q, fun a => RingHom.congr_fun hq a⟩
  obtain ⟨l, hl, hunique⟩ := (Algebra.FormallyEtale.comp_bijective A E I hI).existsUnique q'
  refine ⟨l.toRingHom, ⟨l.comp_algebraMap, congrArg AlgHom.toRingHom hl⟩, ?_⟩
  rintro m ⟨hm, hred⟩
  let m' : E →ₐ[A] T := ⟨m, fun a => RingHom.congr_fun hm a⟩
  exact congrArg AlgHom.toRingHom (hunique m' (AlgHom.ext fun a => RingHom.congr_fun hred a))

section PointedSections

variable {k : Type*} [CommRing k]

abbrev reduction (k : Type*) [CommRing k] : DualNumber k →+* k :=
  (TrivSqZeroExt.fstHom k k k).toRingHom

/-- A section of a first-order family which goes through the specified point
of the special fibre. Both maps here are ring maps. -/
def HasPointedSection {A : Type*} [CommRing A] (b : DualNumber k →+* A) (q : A →+* k) : Prop :=
  ∃ p : A →+* DualNumber k, p.comp b = RingHom.id _ ∧ (reduction k).comp p = q

/-- Whether a marked point lifts is invariant under a formally étale
change of the total space, even with the lift in the special fibre fixed. -/
theorem hasPointedSection_etale {A E : Type*} [CommRing A] [CommRing E]
    [Algebra A E] [Algebra.FormallyEtale A E] (b : DualNumber k →+* A) (q : E →+* k) :
    HasPointedSection ((algebraMap A E).comp b) q ↔
      HasPointedSection b (q.comp (algebraMap A E)) := by
  constructor
  · rintro ⟨l, hl, hq⟩
    exact ⟨l.comp (algebraMap A E), hl, congrArg (·.comp (algebraMap A E)) hq⟩
  · rintro ⟨p, hp, hq⟩
    let d := reduction k
    have hd : Function.Surjective d := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
    let e := d.quotientKerEquivOfSurjective hd
    have heq (t : DualNumber k) : e (Ideal.Quotient.mk _ t) = d t :=
      RingHom.quotientKerEquivOfSurjective_apply_mk hd t
    obtain ⟨l, ⟨hl, hr⟩, _⟩ := lift_point_etale p (RingHom.ker d)
      (TrivSqZeroExt.kerIdeal_sq k k) (e.symm.toRingHom.comp q) (by
        ext a
        apply e.injective
        exact (e.apply_symm_apply _).trans ((RingHom.congr_fun hq a).symm.trans (heq _).symm))
    refine ⟨l, (congrArg (·.comp b) hl).trans hp, ?_⟩
    ext z
    exact (heq _).symm.trans ((congrArg e (RingHom.congr_fun hr z)).trans (e.apply_symm_apply _))

/-- On any pointed étale neighbourhood of `xy = εc`, the marked node has a
section over the dual numbers exactly when its smoothing coefficient is zero.
This criterion can be compared on two different neighbourhoods of the node. -/
theorem hasPointedSection_etale_node {E : Type*} [CommRing E] (c : k)
    [Algebra (nodalChartRing (DualNumber k) (TrivSqZeroExt.inr c)) E]
    [Algebra.FormallyEtale (nodalChartRing (DualNumber k) (TrivSqZeroExt.inr c)) E]
    (q : E →+* k)
    (hbase : (q.comp (algebraMap _ E)).comp (algebraMap (DualNumber k)
      (nodalChartRing (DualNumber k) (TrivSqZeroExt.inr c))) = reduction k)
    (horigin : ∀ i, q (algebraMap _ E (nodalGen (DualNumber k) (TrivSqZeroExt.inr c) i)) = 0) :
    HasPointedSection ((algebraMap _ E).comp (algebraMap (DualNumber k)
      (nodalChartRing (DualNumber k) (TrivSqZeroExt.inr c)))) q ↔ c = 0 := by
  rw [hasPointedSection_etale]
  let A := nodalChartRing (DualNumber k) (TrivSqZeroExt.inr c)
  let b := algebraMap (DualNumber k) A
  let q' := q.comp (algebraMap A E)
  constructor
  · rintro ⟨p, hp, hr⟩
    let p' : A →ₐ[DualNumber k] DualNumber k := ⟨p, fun r => RingHom.congr_fun hp r⟩
    exact (lifts_origin_iff c).mp ⟨p', fun i =>
      (RingHom.congr_fun hr (nodalGen _ _ i)).trans (horigin i)⟩
  · intro hc
    obtain ⟨p, hp⟩ := (lifts_origin_iff c).mpr hc
    let _ := (reduction k).toAlgebra
    let source : A →ₐ[DualNumber k] k :=
      ⟨(reduction k).comp p.toRingHom, fun r => congrArg (reduction k) (p.commutes r)⟩
    let target : A →ₐ[DualNumber k] k := ⟨q', fun r => RingHom.congr_fun hbase r⟩
    have he : source = target := Stacks.nodalChartRing_algHom_ext fun i => (hp i).trans (horigin i).symm
    exact ⟨p.toRingHom, p.comp_algebraMap, congrArg AlgHom.toRingHom he⟩

end PointedSections

section Tangent

open IsLocalRing

variable [IsLocalRing R]
variable (v : R →+* DualNumber (ResidueField R))
variable (hv : ∀ a, (v a).fst = residue R a)

/-- The infinitesimal coefficient on the maximal ideal of a pointed test. -/
def coefficient : maximalIdeal R →ₗ[R] ResidueField R where
  toFun a := (v a).snd
  map_add' a b := by change (v ((a : R) + b)).snd = _; rw [map_add]; rfl
  map_smul' r a := by
    change (v (r * (a : R))).snd = r • _
    rw [map_mul, DualNumber.snd_mul, hv, hv, (residue_eq_zero_iff _).2 a.property,
      mul_zero, add_zero, Algebra.smul_def, ResidueField.algebraMap_eq]

/-- A pointed dual-number test defines a residue-field linear functional on
the Zariski cotangent space. -/
def tangentFunctional : CotangentSpace R →ₗ[ResidueField R] ResidueField R :=
  LinearMap.extendScalarsOfSurjective (S := ResidueField R) residue_surjective
    (Ideal.Cotangent.lift (coefficient v hv) (by
      intro a b
      change (v ((a : R) * b)).snd = 0
      rw [map_mul, DualNumber.snd_mul, hv, hv, (residue_eq_zero_iff _).2 a.property,
        (residue_eq_zero_iff _).2 b.property, zero_mul, mul_zero, add_zero]))

@[simp] theorem tangentFunctional_apply (a : maximalIdeal R) :
    tangentFunctional v hv ((maximalIdeal R).toCotangent a) = (v a).snd := rfl

include hv in
/-- The result of pulling back the chart parameter along a pointed test. -/
theorem parameter_image (a : maximalIdeal R) :
    v a = TrivSqZeroExt.inr ((v a).snd) := by
  apply TrivSqZeroExt.ext
  · exact (hv _).trans ((residue_eq_zero_iff _).2 a.property)
  · rfl

/-- Persistence of the origin after pulling a node parameter back to a tangent vector. -/
theorem lifts_origin_after_test_iff (a : maximalIdeal R) :
    (∃ p : nodalChartRing (DualNumber (ResidueField R)) (v a)
          →ₐ[DualNumber (ResidueField R)] DualNumber (ResidueField R),
      ∀ i, (p (nodalGen _ _ i)).fst = 0) ↔
      tangentFunctional v hv ((maximalIdeal R).toCotangent a) = 0 := by
  conv_lhs => rw [parameter_image v hv a]
  exact lifts_origin_iff _

/-- One deformation smoothing each individual node and preserving the others
suffices. Its nonzero smoothing coefficient need not be normalized to one. -/
theorem independent_of_separate_smoothings {n : ℕ} (a : Fin n → maximalIdeal R)
    (tests : Fin n → R →+* DualNumber (ResidueField R))
    (pointed : ∀ i r, (tests i r).fst = residue R r)
    (persists : ∀ i j, i ≠ j → (tests i (a j)).snd = 0)
    (smooths : ∀ i, (tests i (a i)).snd ≠ 0) :
    IsPartOfRegularSystemOfParameters a := by
  let forms := fun i => (tests i (a i)).snd⁻¹ • tangentFunctional (tests i) (pointed i)
  apply LinearIndependent.of_pairwise_dual_eq_zero_one _ forms
  · intro i j hij
    simp only [forms, LinearMap.smul_apply, tangentFunctional_apply, persists i j hij, smul_zero]
  · intro i
    simp [forms, smul_eq_mul, smooths i]

end Tangent

open IsLocalRing

/-- Descend a geometric tangent test to one valued in the residue field.
The chosen nonzero smoothing coefficient goes to one, and every coefficient
which vanished still vanishes. Only the infinitesimal coefficient is projected. -/
theorem descend_geometric_test {R : Type*} [CommRing R] [IsLocalRing R] {k : Type*} [Field k]
    (σ : ResidueField R →+* k) (v : R →+* DualNumber k)
    (pointed : ∀ r, (v r).fst = σ (residue R r)) (z : R) (hz : (v z).snd ≠ 0) :
    ∃ w : R →+* DualNumber (ResidueField R),
      (∀ r, (w r).fst = residue R r) ∧ (w z).snd = 1 ∧
        ∀ r, (v r).snd = 0 → (w r).snd = 0 := by
  let := σ.toAlgebra
  let f := Algebra.linearMap (ResidueField R) k
  obtain ⟨π, hπ⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr σ.injective)
  have hone : π 1 = 1 := by
    have h := LinearMap.congr_fun hπ 1
    simpa [f] using h
  let c := (v z).snd⁻¹
  let φ (r : R) : DualNumber (ResidueField R) := ⟨residue R r, π (c * (v r).snd)⟩
  let w : R →+* DualNumber (ResidueField R) :=
    { toFun := φ
      map_zero' := by simp [φ]; rfl
      map_one' := by simp [φ]; rfl
      map_add' := fun r s => by
        apply TrivSqZeroExt.ext
        · exact map_add _ _ _
        · change π (c * (v (r + s)).snd) = π (c * (v r).snd) + π (c * (v s).snd)
          rw [map_add]; change π (c * ((v r).snd + (v s).snd)) = _
          rw [mul_add, map_add]
      map_mul' := fun r s => by
        apply TrivSqZeroExt.ext
        · exact map_mul _ _ _
        · change π (c * (v (r * s)).snd) = ((φ r) * (φ s)).snd
          rw [map_mul v, DualNumber.snd_mul, DualNumber.snd_mul, pointed, pointed]
          rw [mul_comm (v r).snd (σ (residue R s)), mul_comm (φ r).snd (φ s).fst]
          change π (c * (σ (residue R r) * (v s).snd + σ (residue R s) * (v r).snd)) =
            residue R r * π (c * (v s).snd) + residue R s * π (c * (v r).snd)
          rw [mul_add, mul_left_comm c, mul_left_comm c, map_add]
          exact congrArg₂ (· + ·) (π.map_smul (residue R r) _) (π.map_smul (residue R s) _) }
  refine ⟨w, fun _ => rfl, ?_, ?_⟩
  · change π ((v z).snd⁻¹ * (v z).snd) = 1
    rw [inv_mul_cancel₀ hz, hone]
  · intro r hr
    change π (c * (v r).snd) = 0
    rw [hr, mul_zero, map_zero]


/-- A family of geometric tangent directions separating these nodes gives a family
of residue-field directions with the same vanishing pattern. -/
theorem descend_separating_tests {R : Type*} [CommRing R] [IsLocalRing R] {k : Type*} [Field k]
    (σ : ResidueField R →+* k) {n : ℕ} (a : Fin n → maximalIdeal R)
    (tests : Fin n → R →+* DualNumber k)
    (pointed : ∀ i r, (tests i r).fst = σ (residue R r))
    (persists : ∀ i j, i ≠ j → (tests i (a j)).snd = 0)
    (smooths : ∀ i, (tests i (a i)).snd ≠ 0) :
    ∃ w : Fin n → R →+* DualNumber (ResidueField R),
      (∀ i r, (w i r).fst = residue R r) ∧ (∀ i j, i ≠ j → (w i (a j)).snd = 0) ∧
      ∀ i, (w i (a i)).snd ≠ 0 := by
  choose w hp h₁ h₀ using fun i => descend_geometric_test σ (tests i) (pointed i) (a i) (smooths i)
  exact ⟨w, hp, fun i j hij => h₀ i _ (persists i j hij), fun i => (h₁ i).trans_ne one_ne_zero⟩

/-- Geometric tests may take values in an extension of the residue field.
Their coefficients still detect linear independence in the original cotangent space. -/
theorem independent_of_geometric_smoothings {R : Type*} [CommRing R] [IsLocalRing R]
    {k : Type*} [Field k] (σ : ResidueField R →+* k) {n : ℕ} (a : Fin n → maximalIdeal R)
    (tests : Fin n → R →+* DualNumber k)
    (pointed : ∀ i r, (tests i r).fst = σ (residue R r))
    (persists : ∀ i j, i ≠ j → (tests i (a j)).snd = 0)
    (smooths : ∀ i, (tests i (a i)).snd ≠ 0) :
    IsPartOfRegularSystemOfParameters a := by
  obtain ⟨w, hp, h₀, h₁⟩ := descend_separating_tests σ a tests pointed persists smooths
  exact independent_of_separate_smoothings a w hp h₀ h₁



/-- Extend the actual smoothing parameters, in their given order, to a
regular parameter list in the convention used by the Stacks divisor API. -/
theorem extend_parameters [IsRegularLocalRing R] {n : ℕ} (a : Fin n → maximalIdeal R)
    (ha : IsPartOfRegularSystemOfParameters a) :
    ∃ tail : List R, IsRegularSystemOfParametersList
      (List.ofFn (fun i => (a i : R)) ++ tail) := by
  classical
  let k := ResidueField R
  let cot := (maximalIdeal R).toCotangent
  have hi : LinearIndependent k (cot ∘ a) := ha
  obtain ⟨b, hb⟩ := Stacks.RegularLocalRing.RegularQuotient.exists_span_range_union_range_eq_top hi
  choose y hy using fun j => (maximalIdeal R).toCotangent_surjective (b j)
  refine ⟨List.ofFn (fun j => (y j : R)), ?_, ?_⟩
  · have hspan : Submodule.span R (Set.range a ∪ Set.range y) = ⊤ := by
      apply CotangentSpace.span_image_eq_top_iff.mp
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
      rw [show (⇑(maximalIdeal R).toCotangent ∘ y) = b from funext hy]
      exact hb
    have h := congrArg (Submodule.map (maximalIdeal R).subtype) hspan
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, Set.image_union,
      ← Set.range_comp, ← Set.range_comp, Ideal.submodule_span_eq] at h
    change Ideal.span {r | r ∈ List.ofFn (fun i => (a i : R)) ++ List.ofFn (fun j => (y j : R))} = _
    convert h using 2
    ext r
    simp [Function.comp_def]
  · have hn : n ≤ Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) := by
      simpa using hi.fintype_card_le_finrank
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      List.length_append, List.length_ofFn, List.length_ofFn]
    congr 1
    change Module.finrank (ResidueField R) (CotangentSpace R) =
      n + (Module.finrank (ResidueField R) (CotangentSpace R) - n)
    omega

/-- Each smoothing parameter is prime. This also proves its vanishing locus is
one irreducible branch on the regular local base. -/
theorem prime_parameter [IsRegularLocalRing R] {n : ℕ} (a : Fin n → maximalIdeal R)
    (ha : IsPartOfRegularSystemOfParameters a) (i : Fin n) : Prime (a i : R) := by
  obtain ⟨tail, hlist⟩ := extend_parameters a ha
  have hlen := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [hlist.2] at hlen
  apply IsRegularLocalRing.prime_of_mem_of_ofList_eq_maximalIdeal hlist.1 (by exact_mod_cast hlen.symm)
  apply List.mem_append_left
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- The reduced union of the node branches has the product equation. Separate
first-order tests distinguish the prime divisors even when their closed
points coincide. The empty family gives the unit ideal. -/
theorem intersection_eq_product [IsRegularLocalRing R] {n : ℕ} (a : Fin n → maximalIdeal R)
    (tests : Fin n → R →+* DualNumber (ResidueField R))
    (pointed : ∀ i r, (tests i r).fst = residue R r)
    (persists : ∀ i j, i ≠ j → (tests i (a j)).snd = 0)
    (smooths : ∀ i, (tests i (a i)).snd ≠ 0) :
    (⨅ i, Ideal.span {(a i : R)}) = Ideal.span {(List.ofFn fun i => (a i : R)).prod} := by
  classical
  let _ : IsDomain R := IsRegularLocalRing.isDomain R
  let _ : UniqueFactorizationMonoid R := IsRegularLocalRing.uniqueFactorizationMonoid R
  let h := independent_of_separate_smoothings a tests pointed persists smooths
  have hrel : Pairwise (fun i j => IsRelPrime (a i : R) (a j : R)) := by
    intro i j hij
    apply (prime_parameter a h i).irreducible.isRelPrime_iff_not_dvd.mpr
    rintro ⟨b, hb⟩
    have hz : tests j (a i) = 0 := by
      rw [parameter_image (tests j) (pointed j), persists j i hij.symm, TrivSqZeroExt.inr_zero]
    apply smooths j
    rw [hb, map_mul, hz, zero_mul, TrivSqZeroExt.snd_zero]
  ext x
  rw [Ideal.mem_iInf, List.prod_ofFn, Ideal.mem_span_singleton]
  simp only [Ideal.mem_span_singleton]
  exact ⟨Fintype.prod_dvd_of_isRelPrime hrel, fun hx i => (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hx⟩

/-- The ideal generated by the product has no extra nilpotent structure. -/
theorem product_isRadical [IsRegularLocalRing R] {n : ℕ} (a : Fin n → maximalIdeal R)
    (tests : Fin n → R →+* DualNumber (ResidueField R))
    (pointed : ∀ i r, (tests i r).fst = residue R r)
    (persists : ∀ i j, i ≠ j → (tests i (a j)).snd = 0)
    (smooths : ∀ i, (tests i (a i)).snd ≠ 0) :
    (Ideal.span {(List.ofFn fun i => (a i : R)).prod}).IsRadical := by
  rw [← intersection_eq_product a tests pointed persists smooths]
  apply Ideal.isRadical_iInf
  intro i
  have hp := prime_parameter a (independent_of_separate_smoothings a tests pointed persists smooths) i
  exact ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isRadical

/-- A reduced closed germ with the same points as the union of the node
divisors already has the exact equation needed for normal crossings. -/
theorem reduced_union_eq_product [IsRegularLocalRing R] {n : ℕ} (a : Fin n → maximalIdeal R)
    (tests : Fin n → R →+* DualNumber (ResidueField R))
    (pointed : ∀ i r, (tests i r).fst = residue R r)
    (persists : ∀ i j, i ≠ j → (tests i (a j)).snd = 0)
    (smooths : ∀ i, (tests i (a i)).snd ≠ 0) (J : Ideal R) (hJ : J.IsRadical)
    (hunion : PrimeSpectrum.zeroLocus (J : Set R) =
      ⋃ i, PrimeSpectrum.zeroLocus ((Ideal.span {(a i : R)} : Ideal R) : Set R)) :
    J = Ideal.span {(List.ofFn fun i => (a i : R)).prod} := by
  rw [← intersection_eq_product a tests pointed persists smooths]
  have he := congrArg PrimeSpectrum.vanishingIdeal hunion
  rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hJ.radical, PrimeSpectrum.vanishingIdeal_iUnion] at he
  refine he.trans (iInf_congr fun i => ?_)
  rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  have hp := prime_parameter a (independent_of_separate_smoothings a tests pointed persists smooths) i
  exact ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).radical

/-- Killing an individual node parameter leaves a regular local ring. -/
theorem regular_branch [IsRegularLocalRing R] {n : ℕ} (a : Fin n → maximalIdeal R)
    (ha : IsPartOfRegularSystemOfParameters a) (i : Fin n) :
    IsRegularLocalRing (DivisorRing (a i : R)) := by
  let b : Fin 1 → maximalIdeal R := fun _ => a i
  have hb : IsPartOfRegularSystemOfParameters b :=
    (show LinearIndependent (ResidueField R) ((maximalIdeal R).toCotangent ∘ a) from ha).comp
      (fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim _ _)
  obtain ⟨tail, hlist⟩ := extend_parameters b hb
  have hgen := hlist.1
  have hlen := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [hlist.2] at hlen
  have hq := ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).1
    _ hgen (by exact_mod_cast hlen.symm)).2 1 (by simp)
  have hsingle : (List.ofFn fun j => (b j : R)) = [(a i : R)] := by rw [List.ofFn_succ]; rfl
  rw [hsingle] at hq
  rw [show ([(a i : R)] ++ tail).take 1 = [(a i : R)] from rfl] at hq
  rw [Ideal.ofList_singleton] at hq
  exact hq.1

section Normalization

variable {n : ℕ} (a : Fin n → R)

/-- Coordinate rings of the union and of the disjoint collection of sheets. -/
abbrev UnionRing := DivisorRing (List.ofFn a).prod
abbrev SheetRing := ∀ i, DivisorRing (a i)

/-- Restriction of a function on the union to all the individual sheets. -/
def restrictToSheets : UnionRing a →+* SheetRing a :=
  RingHom.pi fun i => Ideal.Quotient.lift _ (Ideal.Quotient.mk (Ideal.span {a i})) (by
    change Ideal.span {(List.ofFn a).prod} ≤ RingHom.ker (Ideal.Quotient.mk (Ideal.span {a i}))
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, List.prod_ofFn]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

@[simp] theorem restrict_mk (r : R) (i : Fin n) :
    restrictToSheets a (Ideal.Quotient.mk _ r) i = Ideal.Quotient.mk _ r := rfl

theorem restrict_injective
    (h : (⨅ i, Ideal.span {a i}) = Ideal.span {(List.ofFn a).prod}) :
    Function.Injective (restrictToSheets a) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← h, Ideal.mem_iInf]
  intro i
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (RingHom.mem_ker.mp hx) i)

/-- Product of the equations of all sheets other than sheet i. Its restriction
is supported on the i-th factor even when all the sheets intersect. -/
def separator (i : Fin n) : R := ∏ j ∈ Finset.univ.erase i, a j

theorem separator_off {i j : Fin n} (h : i ≠ j) :
    Ideal.Quotient.mk (Ideal.span {a j}) (separator a i) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩))

theorem separator_on (hp : ∀ i, Prime (a i))
    (hsep : ∀ i j, i ≠ j → ¬ a i ∣ a j) (i : Fin n) :
    Ideal.Quotient.mk (Ideal.span {a i}) (separator a i) ≠ 0 := by
  intro h
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨j, hj, hdiv⟩ := ((hp i).dvd_finsetProd_iff a).mp hd
  exact hsep i j (Finset.mem_erase.mp hj).1.symm hdiv

/-- Lift an arbitrary tuple of fractions' numerators after multiplying each
entry by its separator. No comaximality of different branch ideals is used. -/
theorem exists_restriction_mul_separator (z : SheetRing a) :
    ∃ r : UnionRing a, ∀ i, restrictToSheets a r i = z i *
      Ideal.Quotient.mk (Ideal.span {a i}) (separator a i) := by
  classical
  choose lift hlift using fun i => Ideal.Quotient.mk_surjective (z i)
  refine ⟨Ideal.Quotient.mk _ (∑ i, lift i * separator a i), ?_⟩
  intro i
  rw [restrict_mk, map_sum, Finset.sum_eq_single i, map_mul, hlift]
  · intro j _ hji
    rw [map_mul, separator_off a hji, mul_zero]
  · simp

/-- The product of the fraction fields of the individual branches. -/
abbrev SheetFractions := ∀ i, FractionRing (DivisorRing (a i))

def toSheetFractions : UnionRing a →+* SheetFractions a :=
  (algebraMap (SheetRing a) (SheetFractions a)).comp (restrictToSheets a)

theorem nonZeroDivisors_iff_on_sheets [∀ i, IsDomain (DivisorRing (a i))]
    (hinj : Function.Injective (restrictToSheets a))
    (hsep : ∀ i, Ideal.Quotient.mk (Ideal.span {a i}) (separator a i) ≠ 0) (z : UnionRing a) :
    z ∈ nonZeroDivisors (UnionRing a) ↔ ∀ i, restrictToSheets a z i ≠ 0 := by
  rw [mem_nonZeroDivisors_iff_left]
  constructor
  · intro hz i hi
    let w := Ideal.Quotient.mk (Ideal.span {(List.ofFn a).prod}) (separator a i)
    have hw : z * w = 0 := by
      apply hinj
      rw [map_mul, map_zero]
      ext j
      change restrictToSheets a z j * Ideal.Quotient.mk (Ideal.span {a j}) (separator a i) = 0
      by_cases hij : i = j
      · subst j; rw [hi, zero_mul]
      · rw [separator_off a hij, mul_zero]
    exact hsep i (congrArg (fun y => restrictToSheets a y i) (hz w hw) |>.trans (congrFun (map_zero (restrictToSheets a)) i))
  · intro hz w hw
    apply hinj
    rw [map_zero]
    funext i
    have he := congrArg (restrictToSheets a) hw
    rw [map_mul, map_zero] at he
    exact (mul_eq_zero.mp (congrFun he i)).resolve_left (hz i)

/-- The product of the branch fields really is the total ring of fractions of
the union. Separators give one common denominator for independent fractions. -/
theorem totalFractionRing [∀ i, IsDomain (DivisorRing (a i))]
    (hinj : Function.Injective (restrictToSheets a))
    (hsep : ∀ i, Ideal.Quotient.mk (Ideal.span {a i}) (separator a i) ≠ 0) :
    letI := (toSheetFractions a).toAlgebra
    IsFractionRing (UnionRing a) (SheetFractions a) := by
  let _ := (toSheetFractions a).toAlgebra
  apply (isLocalization_iff _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro y
    apply Pi.isUnit_iff.mpr
    intro i
    apply isUnit_iff_ne_zero.mpr
    change algebraMap (DivisorRing (a i)) (FractionRing (DivisorRing (a i))) (restrictToSheets a y i) ≠ 0
    simpa only [map_zero] using (IsFractionRing.injective (DivisorRing (a i)) (FractionRing (DivisorRing (a i)))).ne
      ((nonZeroDivisors_iff_on_sheets a hinj hsep y).mp y.property i)
  · intro z
    choose frac hfrac using fun i => IsLocalization.surj (nonZeroDivisors (DivisorRing (a i))) (z i)
    obtain ⟨num, hnum⟩ := exists_restriction_mul_separator a (fun i => (frac i).1)
    obtain ⟨den, hden⟩ := exists_restriction_mul_separator a (fun i => (frac i).2.val)
    have hden' : den ∈ nonZeroDivisors (UnionRing a) := by
      apply (nonZeroDivisors_iff_on_sheets a hinj hsep _).mpr
      intro i
      rw [hden]
      exact mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp (frac i).2.property) (hsep i)
    refine ⟨(num, ⟨den, hden'⟩), funext fun i => ?_⟩
    change z i * algebraMap _ (FractionRing _) (restrictToSheets a den i) =
      algebraMap _ (FractionRing _) (restrictToSheets a num i)
    rw [hnum, hden, map_mul, map_mul, ← mul_assoc, hfrac]
  · intro x y h
    refine ⟨1, ?_⟩
    suffices x = y by rw [this]
    apply hinj
    funext i
    exact IsFractionRing.injective (DivisorRing (a i)) _ (congrFun h i)

/-- The product of normal sheet rings is the integral closure of the union
inside their product of fraction fields. The coefficient algebra on the
union is the restriction map, not the diagonal map from the ambient ring. -/
theorem integralClosure_sheets [∀ i, IsDomain (DivisorRing (a i))]
    [∀ i, IsIntegrallyClosed (DivisorRing (a i))] :
    letI := (toSheetFractions a).toAlgebra
    IsIntegralClosure (SheetRing a) (UnionRing a) (SheetFractions a) := by
  let _ := (restrictToSheets a).toAlgebra
  let _ := (toSheetFractions a).toAlgebra
  let _ : IsScalarTower R (UnionRing a) (SheetRing a) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower (UnionRing a) (SheetRing a) (SheetFractions a) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Module.Finite (UnionRing a) (SheetRing a) :=
    Module.Finite.of_restrictScalars_finite R (UnionRing a) (SheetRing a)
  let _ : IsIntegrallyClosedIn (SheetRing a) (SheetFractions a) :=
    IsIntegralClosure.pi_iff.mpr fun _ => inferInstance
  exact IsIntegralClosure.of_isIntegrallyClosedIn

/-- Indices of all branches of a node-product germ give the normalization in
the actual total fraction ring, with no hypotheses besides regularity of the
stalk and independent node-smoothing tests. -/
theorem normalization_of_node_tests [IsRegularLocalRing R] (t : Fin n → maximalIdeal R)
    (tests : Fin n → R →+* DualNumber (ResidueField R))
    (pointed : ∀ i r, (tests i r).fst = residue R r)
    (persists : ∀ i j, i ≠ j → (tests i (t j)).snd = 0)
    (smooths : ∀ i, (tests i (t i)).snd ≠ 0) :
    let a := fun i => (t i : R)
    letI := (toSheetFractions a).toAlgebra
    IsFractionRing (UnionRing a) (SheetFractions a) ∧
      IsIntegralClosure (SheetRing a) (UnionRing a) (SheetFractions a) := by
  let a := fun i => (t i : R)
  have hi := independent_of_separate_smoothings t tests pointed persists smooths
  have hp : ∀ i, Prime (a i) := prime_parameter t hi
  let _ : ∀ i, IsRegularLocalRing (DivisorRing (a i)) := regular_branch t hi
  let _ : ∀ i, IsDomain (DivisorRing (a i)) := fun _ => IsRegularLocalRing.isDomain _
  let _ : ∀ i, UniqueFactorizationMonoid (DivisorRing (a i)) := fun _ => IsRegularLocalRing.uniqueFactorizationMonoid _
  let _ : ∀ i, IsIntegrallyClosed (DivisorRing (a i)) := fun _ => inferInstance
  have hsep (i j : Fin n) (hij : i ≠ j) : ¬ a i ∣ a j := by
    rintro ⟨b, hb⟩
    have hz : tests j (a i) = 0 := by
      rw [parameter_image (tests j) (pointed j) (t i), persists j i hij.symm, TrivSqZeroExt.inr_zero]
    apply smooths j
    change (tests j (a j)).snd = 0
    rw [hb, map_mul, hz, zero_mul, TrivSqZeroExt.snd_zero]
  exact ⟨totalFractionRing a (restrict_injective a (intersection_eq_product t tests pointed persists smooths))
    (separator_on a hp hsep), integralClosure_sheets a⟩

variable {k : Type*} [Field k]

/-- The field-valued point of the normalization labelled by the i-th node. -/
def sheetPoint (p : R →+* k) (hp : ∀ i, p (a i) = 0) (i : Fin n) :
    {q : SheetRing a →+* k // q.comp (algebraMap R (SheetRing a)) = p} := by
  let q : DivisorRing (a i) →+* k := Ideal.Quotient.lift _ p (by
    change Ideal.span {a i} ≤ RingHom.ker p
    exact (Ideal.span_singleton_le_iff_mem _).mpr (hp i))
  exact ⟨q.comp (Pi.evalRingHom (fun j => DivisorRing (a j)) i), rfl⟩

/-- The points of the normalized boundary over any field-valued base point
where all the parameters vanish are exactly the node labels, including over
field extensions. The proof uses the orthogonal idempotents of the sheets. -/
def sheetPointsEquiv (p : R →+* k) (hp : ∀ i, p (a i) = 0) :
    Fin n ≃ {q : SheetRing a →+* k // q.comp (algebraMap R (SheetRing a)) = p} := by
  classical
  let e (i : Fin n) : SheetRing a := Pi.single i 1
  have self (i : Fin n) : (sheetPoint a p hp i).1 (e i) = 1 := by
    simp [sheetPoint, e]
  have other {i j : Fin n} (h : i ≠ j) : (sheetPoint a p hp j).1 (e i) = 0 := by
    simp [sheetPoint, e, h.symm]
  apply Equiv.ofBijective (sheetPoint a p hp)
  constructor
  · intro i j heq
    by_contra hij
    exact one_ne_zero ((self i).symm.trans ((congrArg (fun q => q.val (e i)) heq).trans (other hij)))
  · intro q
    have hsum : ∑ i, e i = 1 := by
      ext j
      simp [e, Finset.sum_apply]
    obtain ⟨i, hi⟩ : ∃ i, q.1 (e i) ≠ 0 := by
      by_contra! hn
      have he := congrArg q.1 hsum
      rw [map_sum, map_one] at he
      simp [hn] at he
    refine ⟨i, Subtype.ext (RingHom.ext fun z => ?_)⟩
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (z i)
    have hz : (sheetPoint a p hp i).val z = p r := by
      simp only [sheetPoint, RingHom.comp_apply, Pi.evalRingHom_apply]
      rw [← hr]
      rfl
    have he : e i * z = e i * algebraMap R (SheetRing a) r := by
      ext j
      by_cases hj : j = i
      · subst j; simpa [e] using hr.symm
      · simp [e, Pi.single_eq_of_ne hj]
    rw [hz, ← RingHom.congr_fun q.property r]
    apply mul_left_cancel₀ hi
    simpa only [map_mul, RingHom.comp_apply] using (congrArg q.1 he).symm

end Normalization

end Moduli.Curves.NodeDiscriminant
