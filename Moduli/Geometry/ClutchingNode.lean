module

public import StacksFrontier.RingTheory.NodalChart.Basic
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Tactic.FinCases

/-!
# The local pushout of two pointed affine lines

Identify the two zero sections over an arbitrary commutative ring. On
coordinate rings the result is the pullback of the two evaluations at zero.
We identify this ring explicitly with the standard split nodal chart. The
base may have nilpotents and need not be a field.
-/

@[expose] public noncomputable section

open Stacks Polynomial

namespace Moduli.Curves.Clutching.SplitNode

variable (R : Type*) [CommRing R]

/-- The two restrictions from the node to the lines of its normalization. -/
def branch (i : Fin 2) : nodalChartRing R 0 →ₐ[R] R[X] :=
  nodalLift (fun j => if j = i then X else 0) (by fin_cases i <;> simp)

abbrev left := branch R 0
abbrev right := branch R 1

@[simp] theorem branch_gen (i j : Fin 2) :
    branch R i (nodalGen R 0 j) = if j = i then X else 0 := by
  simp [branch]

/-- Restricting either branch further to the marked point agrees. -/
theorem agree :
    (aeval (0 : R)).comp (left R) = (aeval (0 : R)).comp (right R) := by
  apply nodalChartRing_algHom_ext
  intro j
  fin_cases j <;> simp [left, right]

/-- The algebra of pairs of functions with equal values at the origin. -/
def matching : Subalgebra R (R[X] × R[X]) :=
  AlgHom.equalizer ((aeval (0 : R)).comp (AlgHom.fst R R[X] R[X]))
    ((aeval (0 : R)).comp (AlgHom.snd R R[X] R[X]))

theorem mem_matching (p q : R[X]) :
    (p, q) ∈ matching R ↔ aeval (0 : R) p = aeval (0 : R) q := Iff.rfl

def restrict : nodalChartRing R 0 →ₐ[R] matching R :=
  ((left R).prod (right R)).codRestrict (matching R)
    (fun z => DFunLike.congr_fun (agree R) z)

/-- A function vanishing on one line belongs to the ideal generated
by the coordinate of the opposite line. -/
theorem dvd_of_branch_zero {i j : Fin 2} (hne : i ≠ j) {z : nodalChartRing R 0}
    (hz : branch R i z = 0) : nodalGen R 0 j ∣ z := by
  let J := Ideal.span ({nodalGen R 0 j} : Set (nodalChartRing R 0))
  let q := Ideal.Quotient.mkₐ R J
  have drop : q (nodalGen R 0 j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have eq : q = (aeval (q (nodalGen R 0 i))).comp (branch R i) := by
    refine nodalChartRing_algHom_ext (R := R) (h := 0) (B := nodalChartRing R 0 ⧸ J)
      (f := q) (g := (aeval (q (nodalGen R 0 i))).comp (branch R i)) ?_
    intro l
    by_cases hi : l = i
    · simp [hi]
    · have hj : l = j := by omega
      simp only [AlgHom.comp_apply, branch_gen, hi, ↓reduceIte, map_zero]
      exact hj.symm ▸ drop
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q z = 0
  rw [eq, AlgHom.comp_apply, hz, map_zero]

theorem restrict_injective : Function.Injective (restrict R) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have h₀ : left R z = 0 := congrArg (fun x : matching R => x.val.1) hz
  have h₁ : right R z = 0 := congrArg (fun x : matching R => x.val.2) hz
  obtain ⟨w, rfl⟩ := dvd_of_branch_zero R (i := 0) (j := 1) (by decide) h₀
  have hw : right R w = 0 := by
    simp only [map_mul, right, branch_gen, ↓reduceIte] at h₁
    apply Polynomial.ext
    intro n
    rw [← coeff_X_mul, h₁, coeff_zero, coeff_zero]
  obtain ⟨v, rfl⟩ := dvd_of_branch_zero R (i := 1) (j := 0) (by decide) hw
  rw [← mul_assoc, mul_comm (nodalGen R 0 1), nodalGen_zero_mul_nodalGen_one,
    map_zero, zero_mul]

private theorem aeval_zero_poly (p : R[X]) :
    aeval (0 : R[X]) p = algebraMap R R[X] (aeval (0 : R) p) := by
  let c : R →ₐ[R] R[X] := Algebra.ofId R R[X]
  have eq : aeval (0 : R[X]) = c.comp (aeval (0 : R)) := by
    apply Polynomial.algHom_ext
    simp
  exact DFunLike.congr_fun eq p

/-- The explicit interpolating function is p(x)+q(y)-p(0). -/
def interpolate (p q : R[X]) : nodalChartRing R 0 :=
  aeval (nodalGen R 0 0) p + aeval (nodalGen R 0 1) q -
    algebraMap R _ (aeval (0 : R) p)

theorem interpolate_left {p q : R[X]} (h : aeval (0 : R) p = aeval (0 : R) q) :
    left R (interpolate R p q) = p := by
  simp only [interpolate, map_sub, map_add, ← aeval_algHom_apply, left, branch_gen,
    AlgHom.commutes]
  simp [aeval_zero_poly, h]

theorem interpolate_right (p q : R[X]) : right R (interpolate R p q) = q := by
  simp only [interpolate, map_sub, map_add, ← aeval_algHom_apply, right, branch_gen,
    AlgHom.commutes]
  simp [aeval_zero_poly]

theorem restrict_surjective : Function.Surjective (restrict R) := by
  rintro ⟨⟨p,q⟩,h⟩
  exact ⟨interpolate R p q, Subtype.ext
    (Prod.ext (interpolate_left R ((mem_matching R p q).mp h)) (interpolate_right R p q))⟩

/-- The standard nodal ring over R is the pullback of two copies of
R[X] over R by evaluation at zero. -/
def equiv : nodalChartRing R 0 ≃ₐ[R] matching R :=
  AlgEquiv.ofBijective (restrict R) ⟨restrict_injective R, restrict_surjective R⟩

@[simp] theorem equiv_left (z : nodalChartRing R 0) : (equiv R z).val.1 = left R z := rfl
@[simp] theorem equiv_right (z : nodalChartRing R 0) : (equiv R z).val.2 = right R z := rfl

/-- The universal property is over arbitrary rings of functions. The maps
into the two branch rings need only agree after evaluation at zero. -/
theorem existsUnique_lift {A : Type*} [CommRing A] (p q : A →+* R[X])
    (h : (aeval (0 : R)).toRingHom.comp p = (aeval (0 : R)).toRingHom.comp q) :
    ∃! f : A →+* nodalChartRing R 0,
      (left R).toRingHom.comp f = p ∧ (right R).toRingHom.comp f = q := by
  let F : A →+* matching R := (p.prod q).codRestrict (matching R)
    (fun a => (mem_matching R _ _).mpr (RingHom.congr_fun h a))
  let f := (equiv R).symm.toAlgHom.toRingHom.comp F
  have hf (a : A) : equiv R (f a) = F a := (equiv R).apply_symm_apply _
  refine ⟨f, ⟨RingHom.ext fun a => congrArg (fun x : matching R => x.val.1) (hf a),
    RingHom.ext fun a => congrArg (fun x : matching R => x.val.2) (hf a)⟩, ?_⟩
  rintro g ⟨h₁,h₂⟩
  apply RingHom.ext
  intro a
  apply (equiv R).injective
  rw [hf]
  exact Subtype.ext (Prod.ext (RingHom.congr_fun h₁ a) (RingHom.congr_fun h₂ a))

/-- The restriction to the two marked points on the disjoint union. -/
def markings : R[X] × R[X] →+* R × R :=
  (((aeval (0 : R)).toRingHom).comp (RingHom.fst _ _)).prod
    (((aeval (0 : R)).toRingHom).comp (RingHom.snd _ _))

theorem markings_surjective : Function.Surjective (markings R) := by
  rintro ⟨x,y⟩
  refine ⟨(C x, C y), Prod.ext ?_ ?_⟩
  · exact aeval_C _ _
  · exact aeval_C _ _

def diagonal : R →+* R × R := (RingHom.id R).prod (RingHom.id R)

def branches : nodalChartRing R 0 →+* R[X] × R[X] :=
  (left R).toRingHom.prod (right R).toRingHom

def origin : nodalChartRing R 0 →+* R :=
  (aeval (0 : R)).toRingHom.comp (left R).toRingHom

theorem pinch_commutes :
    (markings R).comp (branches R) = (diagonal R).comp (origin R) := by
  exact RingHom.ext fun x => Prod.ext rfl (DFunLike.congr_fun (agree R).symm x)

/-- The pinching square is a pullback of rings. The two marked points map
to the single origin by the fold map, dual to the diagonal on functions. -/
theorem existsUnique_pinch {A : Type*} [CommRing A] (u : A →+* R[X] × R[X]) (v : A →+* R)
    (h : (markings R).comp u = (diagonal R).comp v) :
    ∃! f : A →+* nodalChartRing R 0,
      (branches R).comp f = u ∧ (origin R).comp f = v := by
  have h₁ (a : A) : aeval (0 : R) (u a).1 = v a :=
    congrArg Prod.fst (RingHom.congr_fun h a)
  have h₂ (a : A) : aeval (0 : R) (u a).2 = v a :=
    congrArg Prod.snd (RingHom.congr_fun h a)
  obtain ⟨f, ⟨hL,hR⟩, hf⟩ := existsUnique_lift R ((RingHom.fst _ _).comp u)
    ((RingHom.snd _ _).comp u) (RingHom.ext fun a => (h₁ a).trans (h₂ a).symm)
  refine ⟨f, ⟨RingHom.ext fun a =>
    Prod.ext (RingHom.congr_fun hL a) (RingHom.congr_fun hR a), ?_⟩, ?_⟩
  · apply RingHom.ext
    intro a
    exact (congrArg (aeval (0 : R)) (RingHom.congr_fun hL a)).trans (h₁ a)
  · rintro g ⟨hg, -⟩
    exact hf g ⟨RingHom.ext fun a => congrArg Prod.fst (RingHom.congr_fun hg a),
      RingHom.ext fun a => congrArg Prod.snd (RingHom.congr_fun hg a)⟩

open CategoryTheory CategoryTheory.Limits

/-- The pullback in the orientation used by the scheme pushout lemma (Tag 0ET0). -/
theorem isPullback :
    IsPullback (CommRingCat.ofHom (origin R)) (CommRingCat.ofHom (branches R))
      (CommRingCat.ofHom (diagonal R)) (CommRingCat.ofHom (markings R)) := by
  have e : CommRingCat.ofHom (origin R) ≫ CommRingCat.ofHom (diagonal R) =
      CommRingCat.ofHom (branches R) ≫ CommRingCat.ofHom (markings R) :=
    CommRingCat.hom_ext (pinch_commutes R).symm
  have lift (s : PullbackCone (CommRingCat.ofHom (diagonal R))
      (CommRingCat.ofHom (markings R))) :=
    existsUnique_pinch R s.snd.hom s.fst.hom (congrArg CommRingCat.Hom.hom s.condition.symm)
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ e)
    (PullbackCone.IsLimit.mk e (fun s => CommRingCat.ofHom (lift s).choose) ?_ ?_ ?_)
  · exact fun s => CommRingCat.hom_ext (lift s).choose_spec.1.2
  · exact fun s => CommRingCat.hom_ext (lift s).choose_spec.1.1
  · intro s m h₁ h₂
    exact CommRingCat.hom_ext ((lift s).choose_spec.2 m.hom
      ⟨congrArg CommRingCat.Hom.hom h₂, congrArg CommRingCat.Hom.hom h₁⟩)

abbrev atZero : R[X] →+* R := (aeval (0 : R)).toRingHom

/-- The same node can be formed by gluing two separate pointed affine
lines. Both maps from their common marked section are closed immersions. -/
theorem branches_isPullback :
    IsPullback (CommRingCat.ofHom (left R).toRingHom) (CommRingCat.ofHom (right R).toRingHom)
      (CommRingCat.ofHom (atZero R))
      (CommRingCat.ofHom (atZero R)) := by
  let ev := CommRingCat.ofHom (atZero R)
  have e : CommRingCat.ofHom (left R).toRingHom ≫ ev =
      CommRingCat.ofHom (right R).toRingHom ≫ ev :=
    CommRingCat.hom_ext (congrArg AlgHom.toRingHom (agree R))
  have lift (s : PullbackCone ev ev) :=
    existsUnique_lift R s.fst.hom s.snd.hom (congrArg CommRingCat.Hom.hom s.condition)
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ e)
    (PullbackCone.IsLimit.mk e (fun s => CommRingCat.ofHom (lift s).choose) ?_ ?_ ?_)
  · exact fun s => CommRingCat.hom_ext (lift s).choose_spec.1.1
  · exact fun s => CommRingCat.hom_ext (lift s).choose_spec.1.2
  · intro s m h₁ h₂
    exact CommRingCat.hom_ext ((lift s).choose_spec.2 m.hom
      ⟨congrArg CommRingCat.Hom.hom h₁, congrArg CommRingCat.Hom.hom h₂⟩)

end Moduli.Curves.Clutching.SplitNode
end
