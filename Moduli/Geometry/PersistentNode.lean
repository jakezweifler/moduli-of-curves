module

public import Moduli.Curves.LocalBranches
public import StacksFrontier.RingTheory.NodalChart.Blowup
public import StacksFrontier.AlgebraicGeometry.Blowup.AffineBlowUpIso
public import StacksFrontier.AlgebraicGeometry.Blowup.DerivedPullbackAnnihilation
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.ProperFlatFibreGenus
import StacksFrontier.AlgebraicGeometry.Properties.ReducedSubschemeSmoothPullback
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ProperFlatGeomReduced
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ConnectedFibres
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.Proper
import StacksFrontier.AlgebraicGeometry.Blowup.IsoOffCentre
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.FlatBaseChange
import Mathlib.Tactic.FinCases

/-!
# Partial normalization along persistent nodes

The split-node calculation identifies the singular ideal whose blowup has two
smooth branches. Separating the nodes on an étale chart gives disjoint sections
on each reduced persistence locus. The final lemma compares the genera of
proper flat component families over a common neighbourhood.
-/

@[expose] public noncomputable section

namespace Moduli.Curves.PersistentNode

open Stacks Polynomial

universe u

section Algebra

variable {A L : Type u} [CommRing A] [CommRing L] [Algebra A L]
    {x y : A} [IsLocalization.Away x L]

private theorem otherBranch_zero (hxy : x * y = 0) : algebraMap A L y = 0 := by
  apply (IsLocalization.Away.algebraMap_isUnit (S := L) x).mul_left_cancel
  rw [← map_mul, hxy, map_zero, mul_zero]

/-- The transition to the other standard chart is the zero function on this chart. -/
theorem otherBranchFraction_zero (hxy : x * y = 0) :
    IsLocalization.mk' L y ⟨x, Submonoid.mem_powers x⟩ = 0 := by
  rw [IsLocalization.mk'_eq_mul_mk'_one, otherBranch_zero (L := L) hxy, zero_mul]

theorem affineBlowupAlgebra_pair_eq_bot (hxy : x * y = 0) :
    affineBlowupAlgebra (Ideal.span {x, y}) x L = ⊥ := by
  refine le_antisymm ?_ bot_le
  exact affineBlowupAlgebra_le_subalgebra (b := fun _ : Unit => y)
    (R := A) (by simp [Set.range_const]) (⊥ : Subalgebra A L)
    (fun a => (⊥ : Subalgebra A L).algebraMap_mem a) (fun _ => by
      rw [otherBranchFraction_zero (L := L) hxy]
      exact (⊥ : Subalgebra A L).zero_mem)

end Algebra

section Chart

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

private theorem exists_blowupChart_of_pair (x y : A) (hxy : x * y = 0)
    (gen : Algebra.adjoin R ({x, y} : Set A) = ⊤)
    (θ : A →ₐ[R] Polynomial R) (hx : θ x = Polynomial.X) (hy : θ y = 0) :
    ∃ e : ↥(affineBlowupAlgebra (Ideal.span {x, y}) x (Localization.Away x)) ≃+* Polynomial R,
      ∀ a : A, e (algebraMap A _ a) = θ a := by
  let L := Localization.Away x
  let U := affineBlowupAlgebra (Ideal.span {x, y}) x L
  let f : Polynomial R →+* L := (algebraMap A L).comp (aeval x).toRingHom
  have hinj : Function.Injective f := by
    intro p q hpq
    change algebraMap A L (aeval x p) = algebraMap A L (aeval x q) at hpq
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers x) L).mp hpq
    rcases c with ⟨c, hc'⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff c x).mp hc'
    have h := congrArg θ hc
    change θ (x ^ n * aeval x p) = θ (x ^ n * aeval x q) at h
    simp only [map_mul, map_pow, ← aeval_algHom_apply, hx, aeval_X_left_apply] at h
    exact (Polynomial.isRegular_X_pow n).1 h
  have ha (a : A) : f (θ a) = algebraMap A L a := by
    have hmem : a ∈ Algebra.adjoin R ({x, y} : Set A) := by rw [gen]; trivial
    induction hmem using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | hz
      · rw [hx]
        simp [f]
      · have : z = y := hz
        subst z
        rw [hy, map_zero, otherBranch_zero (L := L) hxy]
    | algebraMap r =>
      rw [AlgHom.commutes]
      change algebraMap A L (aeval x (C r)) = _
      rw [aeval_C]
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | mul a b _ _ ha hb => simp only [map_mul, ha, hb]
  have hmem (p : Polynomial R) : f p ∈ U := U.algebraMap_mem (aeval x p)
  have hsurj : ∀ z ∈ U, ∃ p : Polynomial R, f p = z := by
    intro z hz
    change z ∈ affineBlowupAlgebra (Ideal.span {x, y}) x L at hz
    rw [affineBlowupAlgebra_pair_eq_bot (L := L) hxy] at hz
    obtain ⟨a, ha'⟩ := Algebra.mem_bot.mp hz
    exact ⟨θ a, (ha a).trans ha'⟩
  refine ⟨affineBlowupChartEquiv L f hinj hmem hsurj, fun a => ?_⟩
  exact affineBlowupChartEquiv_apply (S := L) f hinj hmem hsurj _ _ (ha a)

end Chart

variable (R : Type u) [CommRing R]

private theorem range_fin_two {T : Type*} (f : Fin 2 → T) :
    Set.range f = {f 0, f 1} := by
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Projection to the ith branch sends its own coordinate to X and the other to 0. -/
def branchProjection (i : Fin 2) : nodalChartRing R 0 →ₐ[R] Polynomial R :=
  nodalLift (fun j => if j = i then Polynomial.X else 0) (by fin_cases i <;> simp)

def persistentNodeCenter : Ideal (nodalChartRing R 0) :=
  Ideal.span (Set.range (nodalGen R 0))

/-- The comparison of each standard affine blowup chart with the corresponding branch
line respects the morphism to the original nodal chart. -/
theorem exists_persistentBlowupChart (i : Fin 2) :
    ∃ e : ↥(affineBlowupAlgebra (persistentNodeCenter R) (nodalGen R 0 i)
      (Localization.Away (nodalGen R 0 i))) ≃+* Polynomial R,
      ∀ a, e (algebraMap (nodalChartRing R 0) _ a) = branchProjection R i a := by
  have hxy : nodalGen R 0 0 * nodalGen R 0 1 = 0 :=
    (nodalGen_zero_mul_nodalGen_one 0).trans (map_zero _)
  have hg := adjoin_nodalGen_eq_top (R := R) 0
  rw [range_fin_two] at hg
  unfold persistentNodeCenter
  rw [range_fin_two]
  fin_cases i
  · exact exists_blowupChart_of_pair _ _ hxy hg (branchProjection R 0)
      (by simp [branchProjection]) (by simp [branchProjection])
  · rw [Set.pair_comm]
    exact exists_blowupChart_of_pair _ _ ((mul_comm _ _).trans hxy)
      ((congrArg (Algebra.adjoin R) (Set.pair_comm _ _)).trans hg) (branchProjection R 1)
      (by simp [branchProjection]) (by simp [branchProjection])

section Scheme

open AlgebraicGeometry CategoryTheory Stacks.Blowup

/-- The blowup has a disjoint cover by two copies of the affine line. Their composites
with the blowup morphism are the two coordinate branches of the original node. -/
theorem exists_disjoint_branch_cover :
    ∃ j : Fin 2 → (Spec (CommRingCat.of (Polynomial R)) ⟶ blowUpSpec (persistentNodeCenter R)),
      (∀ i, IsOpenImmersion (j i)) ∧
      (∀ z, ∃ i p, (j i) p = z) ∧
      (∀ p q, (j 0) p ≠ (j 1) q) ∧
      ∀ i, j i ≫ toSpec (persistentNodeCenter R) =
        Spec.map (CommRingCat.ofHom (branchProjection R i).toRingHom) := by
  classical
  let I := persistentNodeCenter R
  let g := nodalGen R 0
  have hg (i : Fin 2) : g i ∈ I := Ideal.subset_span ⟨i, rfl⟩
  have he (i : Fin 2) :
      ∃ e : affineBlowup I (g i) ≃+* Polynomial R,
        ∀ a, e (algebraMap (nodalChartRing R 0) _ a) = branchProjection R i a := by
    obtain ⟨e, he⟩ := exists_persistentBlowupChart R i
    let t := Subalgebra.equivOfEq _ _ (affineBlowup_eq_affineBlowupAlgebra I (g i))
    exact ⟨t.toRingEquiv.trans e, fun a => (congrArg e (t.commutes a)).trans (he a)⟩
  choose e he using he
  let k (i : Fin 2) := blowUpSpecChart I (g i) (hg i)
  have (i : Fin 2) : IsOpenImmersion (k i) :=
    inferInstanceAs (IsOpenImmersion (blowUpSpecChart I (g i) (hg i)))
  let s (i : Fin 2) := Spec.map (CommRingCat.ofHom (e i).toRingHom)
  have (i : Fin 2) : IsIso (s i) :=
    inferInstanceAs (IsIso (Spec.map (e i).toCommRingCatIso.hom))
  have hzero : reesDegOne I (hg 0) * reesDegOne I (hg 1) = 0 := by
    apply Subtype.ext
    change monomial 1 (nodalGen R 0 0) * monomial 1 (nodalGen R 0 1) = 0
    simp [monomial_mul_monomial, nodalGen_zero_mul_nodalGen_one]
  have hd : (k 0).opensRange ⊓ (k 1).opensRange = ⊥ := by
    have chartRange (i : Fin 2) :
        (k i).opensRange = Proj.basicOpen (reesGrading I) (reesDegOne I (hg i)) :=
      Stacks.Blowup.opensRange_specAffineBlowupι I (g i) (hg i)
    rw [chartRange 0, chartRange 1]
    exact (Proj.basicOpen_mul (reesGrading I) (reesDegOne I (hg 0))
      (reesDegOne I (hg 1))).symm.trans
      ((congrArg (Proj.basicOpen (reesGrading I)) hzero).trans
        (Proj.basicOpen_zero (reesGrading I)))
  refine ⟨fun i => s i ≫ k i, fun i => inferInstance, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨i, y, hy⟩ := exists_mem_range_blowUpSpecChart I hg rfl z
    refine ⟨i, inv (s i) y, ?_⟩
    change (inv (s i) ≫ s i ≫ k i) y = z
    rwa [IsIso.inv_hom_id_assoc]
  · intro p q hpq
    have h₀ : (s 0 ≫ k 0) p ∈ (k 0).opensRange := ⟨s 0 p, rfl⟩
    have h₁ : (s 0 ≫ k 0) p ∈ (k 1).opensRange := by
      rw [hpq]
      exact ⟨s 1 q, rfl⟩
    have hz : (s 0 ≫ k 0) p ∈ (k 0).opensRange ⊓ (k 1).opensRange := ⟨h₀, h₁⟩
    rw [hd] at hz
    exact hz
  · intro i
    have hh : (e i).toRingHom.comp (algebraMap (nodalChartRing R 0) _) =
        (branchProjection R i).toRingHom := RingHom.ext (he i)
    change (s i ≫ k i) ≫ toSpec I = _
    rw [Category.assoc]
    dsimp only [s, k]
    rw [blowUpSpecChart_toSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hh]

/-- The ideal sheaf of the singular section on the affine persistent node. -/
abbrev persistentNodeIdeal :
    (Spec (CommRingCat.of (nodalChartRing R 0))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (nodalChartRing R 0))).inv.hom
      (persistentNodeCenter R))

private theorem transportBranchCover {T X Y S : Scheme.{u}}
    (e : X ≅ Y) (f : X ⟶ S) (g : Y ⟶ S) (comm : e.hom ≫ g = f)
    (a : Fin 2 → (T ⟶ S))
    (sourceCover : ∃ j : Fin 2 → (T ⟶ X),
      (∀ i, IsOpenImmersion (j i)) ∧ (∀ x, ∃ i p, (j i) p = x) ∧
      (∀ p q, (j 0) p ≠ (j 1) q) ∧ ∀ i, j i ≫ f = a i) :
    ∃ k : Fin 2 → (T ⟶ Y),
      (∀ i, IsOpenImmersion (k i)) ∧ (∀ y, ∃ i p, (k i) p = y) ∧
      (∀ p q, (k 0) p ≠ (k 1) q) ∧ ∀ i, k i ≫ g = a i := by
  obtain ⟨j, hj, covers, disjoint, overBase⟩ := sourceCover
  let k (i : Fin 2) : T ⟶ Y := j i ≫ e.hom
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · intro i
    let _ : IsOpenImmersion (j i) := hj i
    exact IsOpenImmersion.comp (j i) e.hom
  · intro y
    obtain ⟨x, hx⟩ := (Scheme.homeoOfIso e).surjective y
    obtain ⟨i, p, hp⟩ := covers x
    refine ⟨i, p, ?_⟩
    exact (congrArg (fun t : X => e.hom t) hp).trans hx
  · intro p q h
    exact disjoint p q ((Scheme.homeoOfIso e).injective h)
  · intro i
    calc
      k i ≫ g = j i ≫ (e.hom ≫ g) := Category.assoc (j i) e.hom g
      _ = j i ≫ f := congrArg (fun b : X ⟶ S => j i ≫ b) comm
      _ = a i := overBase i

/-- The branch cover in the ideal-sheaf blowup model, with its maps to the node.
This form can be pulled back along the étale maps of a relative nodal chart. -/
theorem exists_disjoint_sheaf_branch_cover :
    ∃ j : Fin 2 → (Spec (CommRingCat.of (Polynomial R)) ⟶
        AlgebraicGeometry.blowUp (persistentNodeIdeal R)),
      (∀ i, IsOpenImmersion (j i)) ∧
      (∀ z, ∃ i p, (j i) p = z) ∧
      (∀ p q, (j 0) p ≠ (j 1) q) ∧
      ∀ i, j i ≫ AlgebraicGeometry.blowUpToBase (persistentNodeIdeal R) =
        Spec.map (CommRingCat.ofHom (branchProjection R i).toRingHom) := by
  exact transportBranchCover
    (T := Spec (CommRingCat.of (Polynomial R)))
    (X := Stacks.Blowup.blowUpSpec (persistentNodeCenter R))
    (Y := AlgebraicGeometry.blowUp (persistentNodeIdeal R))
    (S := Spec (CommRingCat.of (nodalChartRing R 0)))
    (Stacks.Blowup.affineBlowUpIso (nodalChartRing R 0) (persistentNodeCenter R))
    (Stacks.Blowup.toSpec (persistentNodeCenter R))
    (AlgebraicGeometry.blowUpToBase (persistentNodeIdeal R))
    (Stacks.Blowup.affineBlowUpIso_hom_comp (nodalChartRing R 0) (persistentNodeCenter R))
    (fun i : Fin 2 => Spec.map (CommRingCat.ofHom (branchProjection R i).toRingHom))
    (exists_disjoint_branch_cover R)

end Scheme


section SingularIdeal

open AlgebraicGeometry CategoryTheory Moduli.Curves.LocalBranches Stacks

variable (R : Type u) [CommRing R]

/-- The centre computed in the affine blowup is the relative singular ideal
appearing in the node scheme of the pointed family. -/
theorem persistentNodeIdeal_eq_singularIdeal :
    persistentNodeIdeal R = relativeSingularIdeal (nodeFamily (0 : R)) := by
  let A := nodalChartRing R 0
  let e := specSectionsRingEquiv A
  have hon (i : Fin 2) :
      nodalSectionsAlgEquiv (0 : R) (nodalGen _ _ i) = e.symm (nodalGen R 0 i) := by
    change e.symm (nodalChartRingCongr (specSectionsRingEquiv R)
      ((specSectionsRingEquiv R).apply_symm_apply (0 : R)) (nodalGen _ _ i)) = _
    rw [nodalChartRingCongr_nodalGen]
  apply Scheme.IdealSheafData.ext_of_isAffine
  change Scheme.IdealSheafData.equivOfIsAffine (X := Spec (.of A))
      (Scheme.IdealSheafData.equivOfIsAffine.symm _) =
    (relativeSingularIdeal (nodeFamily (0 : R))).ideal ⟨⊤, isAffineOpen_top _⟩
  refine ((Scheme.IdealSheafData.equivOfIsAffine (X := Spec (.of A))).apply_symm_apply _).trans ?_
  rw [ideal_relativeSingularIdeal_specMap_nodalChartRing, hon, hon]
  change Ideal.map e.symm.toRingHom (Ideal.span (Set.range (nodalGen R 0))) = _
  simp only [range_fin_two, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  rfl


/-- In the project's relative singular-ideal notation, cutting the standard
persistent node gives its two disjoint branches over the original affine curve. -/
theorem exists_branches_over_singularIdeal :
    ∃ j : Fin 2 → (Spec (CommRingCat.of (Polynomial R)) ⟶
      blowUp (relativeSingularIdeal (nodeFamily (0 : R)))),
      (∀ i, IsOpenImmersion (j i)) ∧ (∀ z, ∃ i p, (j i) p = z) ∧
      (∀ p q, (j 0) p ≠ (j 1) q) ∧
      ∀ i, j i ≫ blowUpToBase (relativeSingularIdeal (nodeFamily (0 : R))) =
        Spec.map (CommRingCat.ofHom (branchProjection R i).toRingHom) := by
  rw [← persistentNodeIdeal_eq_singularIdeal]
  exact exists_disjoint_sheaf_branch_cover R

/-- The section x = y = 0 of the persistent node over R. -/
def splitOrigin (R : Type u) [CommRing R] : nodalChartRing R 0 →ₐ[R] R :=
  nodalLift (fun _ => 0) (by simp)

/-- Restriction of either branch to its origin gives the same point of the node. -/
private theorem eval_branch_at_zero (i : Fin 2) :
    (Polynomial.aeval (0 : R)).comp (branchProjection R i) = splitOrigin R := by
  apply nodalChartRing_algHom_ext
  intro l
  by_cases h : l = i <;> simp [branchProjection, splitOrigin, h]

/-- Scheme-theoretically each branch has one copy of the base above the
node section. The calculation does not assume the coefficient ring is reduced. -/
theorem branch_origin_cartesian (i : Fin 2) :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : R)).toRingHom))
      (𝟙 (Spec (.of R))) (Spec.map (CommRingCat.ofHom (branchProjection R i).toRingHom))
      (Spec.map (CommRingCat.ofHom (splitOrigin R).toRingHom)) := by
  have surj : Function.Surjective (branchProjection R i) := by
    intro p
    refine ⟨Polynomial.aeval (nodalGen R 0 i) p, ?_⟩
    have hx : branchProjection R i (nodalGen R 0 i) = Polynomial.X := by simp [branchProjection]
    rw [← Polynomial.aeval_algHom_apply, hx, Polynomial.aeval_X_left_apply]
  let _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (branchProjection R i).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ surj
  refine IsPullback.of_vert_isIso_mono ⟨?_⟩
  rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun a : nodalChartRing R 0 →ₐ[R] R => Spec.map (CommRingCat.ofHom a.toRingHom))
    (eval_branch_at_zero R i)

/-- The two flags above the persistent node are distinct sections of the cut
curve. Each is the full pullback of the origin on its open branch chart. -/
theorem exists_split_flag_sections :
    let p := blowUpToBase (relativeSingularIdeal (nodeFamily (0 : R)))
    let origin := Spec.map (CommRingCat.ofHom (splitOrigin R).toRingHom)
    let zero := Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : R)).toRingHom)
    ∃ j : Fin 2 → (Spec (.of (Polynomial R)) ⟶ blowUp (relativeSingularIdeal (nodeFamily (0 : R)))),
      (∀ i, IsOpenImmersion (j i)) ∧ (∀ z, ∃ i t, (j i) t = z) ∧
      (∀ i, IsPullback zero (𝟙 _) (j i ≫ p) origin) ∧
      (∀ a b, (zero ≫ j 0) a ≠ (zero ≫ j 1) b) ∧
      (∀ i, (zero ≫ j i) ≫ p = origin) := by
  obtain ⟨j, hj, cover, disjoint, bottom⟩ := exists_branches_over_singularIdeal R
  refine ⟨j, hj, cover, ?_, fun a b => disjoint _ _, ?_⟩
  · intro i
    rw [bottom i]
    exact branch_origin_cartesian R i
  · intro i
    rw [Category.assoc, bottom i]
    simpa only [Category.id_comp] using (branch_origin_cartesian R i).w

/-- On the standard chart with a persistent node the cut family is smooth
over the base, including when the base ring has nilpotents. -/
theorem smooth_cut_standard_node (R : Type u) [CommRing R] :
    Smooth (blowUpToBase (relativeSingularIdeal (nodeFamily (0 : R))) ≫ nodeFamily (0 : R)) := by
  obtain ⟨j, hj, cover, _, bottom⟩ := exists_branches_over_singularIdeal R
  let _ (i : Fin 2) : IsOpenImmersion (j i) := hj i
  let X := blowUp (relativeSingularIdeal (nodeFamily (0 : R)))
  let U : X.OpenCover :=
    { I₀ := Fin 2
      X := fun _ => Spec (CommRingCat.of (Polynomial R))
      f := j
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨cover, fun i => hj i⟩ }
  let _ : IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.Smooth.{u})
    (f := blowUpToBase (relativeSingularIdeal (nodeFamily (0 : R))) ≫ nodeFamily (0 : R)) U).2
  intro i
  change Smooth (j i ≫ blowUpToBase _ ≫ nodeFamily (0 : R))
  rw [← Category.assoc, bottom i]
  have comp : (branchProjection R i).toRingHom.comp (algebraMap R (nodalChartRing R 0)) =
      algebraMap R (Polynomial R) := RingHom.ext fun a => (branchProjection R i).commutes a
  unfold nodeFamily
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, comp]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
  apply RingHom.smooth_algebraMap.mpr
  exact ⟨Algebra.FormallySmooth.polynomial R, Algebra.FinitePresentation.polynomial R R⟩

end SingularIdeal

end Moduli.Curves.PersistentNode

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Moduli.Curves.PersistentNode

open Moduli.Curves.LocalBranches in
/-- Node sheets from the actual nodal family embed as a closed subscheme of
the pulled-back curve. Thus the section construction applies to the curve
on the étale chart, including all subsets of its sheets. -/
theorem exists_split_node_chart {X S : Scheme.{0}} (f : X ⟶ S) [IsProper f]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) (u : S) :
    ∃ V : EtaleNeighborhood S u,
      ∃ j : pullback (singularMap f) V.toBase ⟶ pullback f V.toBase,
        IsClosedImmersion j ∧
        j ≫ pullback.fst f V.toBase =
          pullback.fst (singularMap f) V.toBase ≫ (relativeSingularIdeal f).subschemeι ∧
        j ≫ pullback.snd f V.toBase = pullback.snd (singularMap f) V.toBase ∧
        ∃ (r : ℕ) (W : Fin r → (pullback (singularMap f) V.toBase).Opens),
          sSup (Set.range W) = ⊤ ∧ Pairwise (fun i k => Disjoint (W i) (W k)) ∧
          ∀ i, IsClosedImmersion ((W i).ι ≫ (j ≫ pullback.snd f V.toBase)) := by
  obtain ⟨V, r, W, cover, disj, closed⟩ := separate_nodes f hf u
  let q := V.toBase
  let n := singularMap f
  let i := (relativeSingularIdeal f).subschemeι
  have w : (pullback.fst n q ≫ i) ≫ f = pullback.snd n q ≫ q :=
    (Category.assoc _ _ _).trans (pullback.condition (f := n) (g := q))
  let j := pullback.lift (pullback.fst n q ≫ i) (pullback.snd n q) w
  have a : j ≫ pullback.fst f q = pullback.fst n q ≫ i := pullback.lift_fst _ _ _
  have b : j ≫ pullback.snd f q = pullback.snd n q := pullback.lift_snd _ _ _
  have sq : IsPullback j (pullback.fst n q) (pullback.fst f q) i := by
    apply IsPullback.of_right _ a (IsPullback.of_hasPullback f q).flip
    rw [b]
    exact (IsPullback.of_hasPullback n q).flip
  refine ⟨V, j, MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip
    (inferInstanceAs (IsClosedImmersion i)), a, b, r, W, cover, disj, ?_⟩
  intro l
  rw [b]
  exact closed l

/-- The reduced closed locus where all of the specified sheets are present. -/
def sheetIntersection {N S : Scheme.{0}} (p : N ⟶ S) {r : ℕ} (W : Fin r → N.Opens)
    (closed : ∀ i, IsClosedImmersion ((W i).ι ≫ p)) (J : Finset (Fin r)) :
    TopologicalSpace.Closeds S :=
  ⟨⋂ i : {i : Fin r // i ∈ J}, Set.range ((W i.val).ι ≫ p),
    isClosed_iInter fun i => by
      let _ := closed i.val
      exact ((W i.val).ι ≫ p).isClosedEmbedding.isClosed_range⟩

/-- The actual curve sections supplied by the separated sheets on the reduced
persistent locus. The last equality specifies their image in the original curve. -/
theorem exists_sections_on_sheetIntersection {N X S : Scheme.{0}}
    (node : N ⟶ X) [IsClosedImmersion node] (f : X ⟶ S) {r : ℕ} (W : Fin r → N.Opens)
    (closed : ∀ i, IsClosedImmersion ((W i).ι ≫ (node ≫ f)))
    (disj : Pairwise fun i j => Disjoint (W i) (W j)) (J : Finset (Fin r)) :
    let D := Scheme.IdealSheafData.vanishingIdeal (sheetIntersection (node ≫ f) W closed J)
    let b := D.subschemeι
    ∃ s : {i : Fin r // i ∈ J} → (D.subscheme ⟶ pullback f b),
      (∀ i, s i ≫ pullback.snd f b = 𝟙 _) ∧
      Pairwise (fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) ∧
      ∀ i t, ∃ u : (W i.val).toScheme, pullback.fst f b (s i t) = node ((W i.val).ι u) := by
  let Z := sheetIntersection (node ≫ f) W closed J
  let D := Scheme.IdealSheafData.vanishingIdeal Z
  let b := D.subschemeι
  let _ : IsReduced D.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal Z
  let Index := {i : Fin r // i ∈ J}
  have below (i : Index) : Set.range b ⊆ Set.range ((W i.val).ι ≫ (node ≫ f)) := by
    rw [show Set.range b = (Z : Set S) from Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Z]
    intro t ht
    exact Set.mem_iInter.mp ht i
  let lift (i : Index) : D.subscheme ⟶ (W i.val).toScheme := by
    let _ := closed i.val
    exact IsClosedImmersion.liftOfReduced ((W i.val).ι ≫ (node ≫ f)) b (below i)
  have fac (i : Index) : lift i ≫ ((W i.val).ι ≫ (node ≫ f)) = b := by
    let _ := closed i.val
    exact IsClosedImmersion.liftOfReduced_fac ((W i.val).ι ≫ (node ≫ f)) b (below i)
  let a (i : Index) := lift i ≫ (W i.val).ι ≫ node
  have af (i : Index) : a i ≫ f = 𝟙 _ ≫ b := by
    simpa only [a, Category.assoc, Category.id_comp] using fac i
  let s (i : Index) : D.subscheme ⟶ pullback f b := pullback.lift (a i) (𝟙 _) (af i)
  have pt (i : Index) (t : D.subscheme) :
      pullback.fst f b (s i t) = node ((W i.val).ι (lift i t)) :=
    congrArg (fun u : D.subscheme ⟶ X => u t) (pullback.lift_fst (a i) (𝟙 _) (af i))
  refine ⟨s, fun i => pullback.lift_snd (a i) (𝟙 _) (af i), ?_,
    fun i t => ⟨lift i t, pt i t⟩⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
  have hfst : pullback.fst f b (s j u) = pullback.fst f b (s i t) :=
    congrArg (pullback.fst f b).base hu
  have eqn := node.isClosedEmbedding.injective
    ((pt j u).symm.trans (hfst.trans (pt i t)))
  have other : (W i.val).ι (lift i t) ∈ W j.val := by
    rw [← eqn]
    exact (lift j u).property
  have both : (W i.val).ι (lift i t) ∈ W i.val ⊓ W j.val := ⟨(lift i t).property, other⟩
  rw [(disj (fun e => hij (Subtype.ext e))).eq_bot] at both
  exact both

/-- On the restricted curve there is an open containing all the chosen sections
on which they exhaust the pullback of the original node locus. This also
works for the empty set of chosen sheets. -/
theorem exists_open_with_exact_node_sections_and_points {N X S : Scheme.{0}}
    (node : N ⟶ X) [IsClosedImmersion node] (f : X ⟶ S) [IsSeparated f]
    {r : ℕ} (W : Fin r → N.Opens) (cover : sSup (Set.range W) = ⊤)
    (closed : ∀ i, IsClosedImmersion ((W i).ι ≫ (node ≫ f)))
    (disj : Pairwise fun i j => Disjoint (W i) (W j)) (J : Finset (Fin r)) :
    let D := Scheme.IdealSheafData.vanishingIdeal (sheetIntersection (node ≫ f) W closed J)
    let b := D.subschemeι
    ∃ (s : {i : Fin r // i ∈ J} → (D.subscheme ⟶ pullback f b)) (U : (pullback f b).Opens),
      (∀ i, s i ≫ pullback.snd f b = 𝟙 _) ∧
      Pairwise (fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) ∧
      (⋃ i, Set.range (s i)) ⊆ U.carrier ∧
      (∀ z ∈ U, pullback.fst f b z ∈ Set.range node ↔ z ∈ ⋃ i, Set.range (s i)) ∧
      ∀ i t, ∃ u : (W i.val).toScheme, pullback.fst f b (s i t) = node ((W i.val).ι u) := by
  classical
  let D := Scheme.IdealSheafData.vanishingIdeal (sheetIntersection (node ≫ f) W closed J)
  let b := D.subschemeι
  let g := pullback.fst f b
  let v := pullback.snd f b
  let j (i : Fin r) := (W i).ι ≫ node
  obtain ⟨s, sec, separate, point⟩ := exists_sections_on_sheetIntersection node f W closed disj J
  let omitted := {i : Fin r // i ∉ J}
  let bad : Set X := ⋃ k : omitted, Set.range (j k.val)
  have badClosed : IsClosed bad := by
    apply isClosed_iUnion_of_finite
    intro k
    let _ : IsClosedImmersion (j k.val ≫ f) := by
      simpa only [j, Category.assoc] using closed k.val
    let _ : IsClosedImmersion (j k.val) := IsClosedImmersion.of_comp (j k.val) f
    exact (j k.val).isClosedEmbedding.isClosed_range
  let U : (pullback f b).Opens := ⟨g ⁻¹' badᶜ, badClosed.isOpen_compl.preimage g.continuous⟩
  have square (z : ↥(pullback f b : Scheme.{0})) : f (g z) = b (v z) :=
    congrArg (fun u : pullback f b ⟶ S => u z) (pullback.condition (f := f) (g := b))
  refine ⟨s, U, sec, separate, ?_, ?_, point⟩
  · intro z hz
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.mp hz
    obtain ⟨u, hu⟩ := point i t
    change g (s i t) ∉ bad
    intro hb
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
    obtain ⟨w, hw⟩ := hk
    have eqn : (W k.val).ι w = (W i.val).ι u :=
      node.isClosedEmbedding.injective (hw.trans hu)
    have other : (W k.val).ι w ∈ W i.val := by
      rw [eqn]
      exact u.property
    have both : (W k.val).ι w ∈ W k.val ⊓ W i.val := ⟨w.property, other⟩
    have ne : k.val ≠ i.val := fun he => k.property (he.symm ▸ i.property)
    rw [(disj ne).eq_bot] at both
    exact both
  · intro z hz
    change g z ∉ bad at hz
    constructor
    · rintro ⟨a, ha⟩
      have hcov : a ∈ sSup (Set.range W) := by rw [cover]; trivial
      rw [sSup_range, Opens.mem_iSup] at hcov
      obtain ⟨i, hi⟩ := hcov
      let u : (W i).toScheme := ⟨a, hi⟩
      have hu : j i u = g z := ha
      have inJ : i ∈ J := by
        by_contra h
        exact hz (Set.mem_iUnion.mpr ⟨⟨i, h⟩, u, hu⟩)
      let k : {i : Fin r // i ∈ J} := ⟨i, inJ⟩
      let t := v z
      obtain ⟨u', hu'⟩ := point k t
      have overT : v (s k t) = t :=
        congrArg (fun l : D.subscheme ⟶ D.subscheme => l t) (sec k)
      have eqbase : ((W i).ι ≫ (node ≫ f)) u' = ((W i).ι ≫ (node ≫ f)) u := calc
        _ = f (g (s k t)) := congrArg (fun a : X => f a) hu'.symm
        _ = b (v (s k t)) := square _
        _ = b t := congrArg (fun a : D.subscheme => b a) overT
        _ = f (g z) := (square z).symm
        _ = _ := congrArg (fun a : X => f a) hu.symm
      let _ := closed i
      have heq : u' = u := ((W i).ι ≫ (node ≫ f)).isClosedEmbedding.injective eqbase
      exact Set.mem_iUnion.mpr ⟨k, t, g.isClosedEmbedding.injective
        (hu'.trans ((congrArg (fun w : (W i).toScheme => j i w) heq).trans hu))⟩
    · intro h
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.mp h
      obtain ⟨u, h⟩ := point i t
      exact ⟨(W i.val).ι u, h.symm⟩

theorem exists_open_with_exact_node_sections {N X S : Scheme.{0}}
    (node : N ⟶ X) [IsClosedImmersion node] (f : X ⟶ S) [IsSeparated f]
    {r : ℕ} (W : Fin r → N.Opens) (cover : sSup (Set.range W) = ⊤)
    (closed : ∀ i, IsClosedImmersion ((W i).ι ≫ (node ≫ f)))
    (disj : Pairwise fun i j => Disjoint (W i) (W j)) (J : Finset (Fin r)) :
    let D := Scheme.IdealSheafData.vanishingIdeal (sheetIntersection (node ≫ f) W closed J)
    let b := D.subschemeι
    ∃ (s : {i : Fin r // i ∈ J} → (D.subscheme ⟶ pullback f b)) (U : (pullback f b).Opens),
      (∀ i, s i ≫ pullback.snd f b = 𝟙 _) ∧
      Pairwise (fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) ∧
      (⋃ i, Set.range (s i)) ⊆ U.carrier ∧
      ∀ z ∈ U, pullback.fst f b z ∈ Set.range node ↔ z ∈ ⋃ i, Set.range (s i) := by
  obtain ⟨s, U, hs, hdis, hsub, heq, _⟩ :=
    exists_open_with_exact_node_sections_and_points node f W cover closed disj J
  exact ⟨s, U, hs, hdis, hsub, heq⟩

/-- The reduced union of the images of sections of a separated family. We use
this ideal on the reduced persistent locus. -/
def sectionCentre {X S : Scheme.{0}} (f : X ⟶ S) [IsSeparated f]
    {ι : Type*} [Finite ι] (s : ι → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _) :
    X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨⋃ i, Set.range (s i), isClosed_iUnion_of_finite
    fun i => by
      let _ : IsClosedImmersion (s i ≫ f) := by rw [hs i]; infer_instance
      let _ : IsClosedImmersion (s i) := IsClosedImmersion.of_comp (s i) f
      exact (s i).isClosedEmbedding.isClosed_range⟩

/-- The support of the cut centre consists of exactly the chosen sections. -/
theorem range_sectionCentre {X S : Scheme.{0}} (f : X ⟶ S) [IsSeparated f]
    {ι : Type*} [Finite ι] (s : ι → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _) :
    Set.range (sectionCentre f s hs).subschemeι = ⋃ i, Set.range (s i) :=
  Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _

/-- On a reduced base, the singular subscheme of the standard persistent
node is reduced. Its coordinate ring is R/(0). -/
theorem reduced_split_singular_scheme (R : Type) [CommRing R] [_root_.IsReduced R] :
    IsReduced (relativeSingularIdeal (LocalBranches.nodeFamily (0 : R))).subscheme := by
  let _ : _root_.IsReduced (NodeDiscriminant.DivisorRing (0 : R)) := by
    change _root_.IsReduced (R ⧸ Ideal.span ({0} : Set R))
    rw [Ideal.span_singleton_zero]
    let e := RingEquiv.quotientBot R
    constructor
    intro z hz
    apply e.injective
    rw [map_zero]
    exact (hz.map e.toRingHom).eq_zero
  obtain ⟨e, _⟩ := LocalBranches.standard_incidence (0 : R)
  exact isReduced_of_isOpenImmersion e.hom

/-- On an étale chart shared by the curve and the standard persistent node,
equality of the sets of node points suffices to identify the ideal sheaves.
Both centres are reduced before and after the étale pullbacks. -/
theorem centre_on_split_chart {X S T : Scheme.{0}} (f : X ⟶ S) [IsSeparated f]
    {ι : Type*} [Finite ι] (s : ι → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (R : Type) [CommRing R] [_root_.IsReduced R] (q : T ⟶ X) [Etale q]
    (a : T ⟶ Spec (.of (Stacks.nodalChartRing R 0))) [Etale a]
    (points : q ⁻¹' (⋃ i, Set.range (s i)) = a ⁻¹'
      Set.range (relativeSingularIdeal (LocalBranches.nodeFamily (0 : R))).subschemeι) :
    (sectionCentre f s hs).comap q =
      (relativeSingularIdeal (LocalBranches.nodeFamily (0 : R))).comap a := by
  let D := sectionCentre f s hs
  let K := relativeSingularIdeal (LocalBranches.nodeFamily (0 : R))
  have hD : IsReduced D.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  have dset : (D.support : Set X) = ⋃ i, Set.range (s i) :=
    (Scheme.IdealSheafData.range_subschemeι D).symm.trans (range_sectionCentre f s hs)
  refine Scheme.IdealSheafData.eq_of_isReduced_subscheme_of_support_eq _ _
    (D.isReduced_subscheme_comap_of_smooth q hD)
    (K.isReduced_subscheme_comap_of_smooth a (reduced_split_singular_scheme R)) (Closeds.ext ?_)
  rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
  change q ⁻¹' (D.support : Set X) = a ⁻¹' (K.support : Set (Spec (.of (Stacks.nodalChartRing R 0))))
  rw [dset, ← Scheme.IdealSheafData.range_subschemeι K]
  exact points

/-- The blowup of the actual curve and the smooth two-branch model have a
common étale chart over every chart identifying the node points. -/
theorem blowup_on_split_chart {X S T : Scheme.{0}} (f : X ⟶ S) [IsSeparated f]
    {ι : Type*} [Finite ι] (s : ι → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (R : Type) [CommRing R] [_root_.IsReduced R] (q : T ⟶ X) [Etale q]
    (a : T ⟶ Spec (.of (Stacks.nodalChartRing R 0))) [Etale a]
    (points : q ⁻¹' (⋃ i, Set.range (s i)) = a ⁻¹'
      Set.range (relativeSingularIdeal (LocalBranches.nodeFamily (0 : R))).subschemeι) :
    let D := sectionCentre f s hs
    let K := relativeSingularIdeal (LocalBranches.nodeFamily (0 : R))
    ∃ (Z : Scheme.{0}) (p : Z ⟶ T) (u : Z ⟶ AlgebraicGeometry.blowUp D) (v : Z ⟶ AlgebraicGeometry.blowUp K),
      IsPullback p u q (AlgebraicGeometry.blowUpToBase D) ∧ IsPullback p v a (AlgebraicGeometry.blowUpToBase K) ∧
      Etale u ∧ Etale v := by
  let D := sectionCentre f s hs
  let K := relativeSingularIdeal (LocalBranches.nodeFamily (0 : R))
  have hk : D.comap q = K.comap a := centre_on_split_chart f s hs R q a points
  obtain ⟨u, hu⟩ := AlgebraicGeometry.exists_isPullback_blowUpToBase_comap q D
  have right : ∃ v : AlgebraicGeometry.blowUp (D.comap q) ⟶ AlgebraicGeometry.blowUp K,
      IsPullback (AlgebraicGeometry.blowUpToBase (D.comap q)) v a (AlgebraicGeometry.blowUpToBase K) := by
    rw [hk]
    exact AlgebraicGeometry.exists_isPullback_blowUpToBase_comap a K
  obtain ⟨v, hv⟩ := right
  exact ⟨_, _, u, v, hu, hv,
    MorphismProperty.of_isPullback (P := @Etale) hu (inferInstanceAs (Etale q)),
    MorphismProperty.of_isPullback (P := @Etale) hv (inferInstanceAs (Etale a))⟩

/-- The family obtained by blowing up the union of the persistent sections
is proper, and the blowup is an isomorphism off that union. -/
theorem sectionBlowup_proper {X S : Scheme.{0}} [IsLocallyNoetherian X]
    (f : X ⟶ S) [IsProper f] {ι : Type*} [Finite ι] (s : ι → (S ⟶ X))
    (hs : ∀ i, s i ≫ f = 𝟙 _) :
    let D := sectionCentre f s hs
    IsProper (AlgebraicGeometry.blowUpToBase D ≫ f) ∧ IsIso (AlgebraicGeometry.blowUpToBase D ∣_ D.support.compl) := by
  let D := sectionCentre f s hs
  exact ⟨inferInstanceAs (IsProper (AlgebraicGeometry.blowUpToBase D ≫ f)),
    AlgebraicGeometry.isIso_blowUpToBase_restrict_compl_support D⟩

/-- On a flat chart the candidate family is computed by the chart blowup. -/
theorem sectionBlowup_on_flat_chart {Y X S : Scheme.{0}} (q : Y ⟶ X) [Flat q]
    (f : X ⟶ S) [IsSeparated f] {ι : Type*} [Finite ι] (s : ι → (S ⟶ X))
    (hs : ∀ i, s i ≫ f = 𝟙 _) :
    let D := sectionCentre f s hs
    ∃ u : AlgebraicGeometry.blowUp (D.comap q) ⟶ AlgebraicGeometry.blowUp D,
      IsPullback (AlgebraicGeometry.blowUpToBase (D.comap q)) u q (AlgebraicGeometry.blowUpToBase D) :=
  AlgebraicGeometry.exists_isPullback_blowUpToBase_comap q (sectionCentre f s hs)

/-- An étale neighbourhood splitting the sheets, with locally constant membership
in the image of each sheet. -/
def HasSheetChartAt {T S : Scheme.{0}} (π : T ⟶ S) (x : S) : Prop :=
  ∃ (U : EtaleNeighborhood S x) (r : ℕ) (W : Fin r → (pullback π U.toBase).Opens),
    let j (i : Fin r) := (W i).ι ≫ pullback.snd π U.toBase
    sSup (Set.range W) = ⊤ ∧ Pairwise (fun i k => Disjoint (W i) (W k)) ∧
    (∀ i, IsClosedImmersion (j i) ∧ Etale (j i)) ∧
    ∃ O : Set U.scheme, IsOpen O ∧ U.point ∈ O ∧ ∀ z ∈ O, ∀ i : Fin r,
      z ∈ Set.range (j i) ↔ U.point ∈ Set.range (j i)

private theorem hasSheetChartAt_of_finite_etale {T S : Scheme.{0}} (π : T ⟶ S)
    [IsFinite π] [Etale π] (x : S) : HasSheetChartAt π x := by
  classical
  let _ : Unramified π :=
    (unramified_iff_locallyOfFiniteType_and_formallyUnramified π).2 ⟨inferInstance, inferInstance⟩
  obtain ⟨U, r, W, cover, disj, closed⟩ :=
    exists_etaleNeighborhood_disjoint_closed_decomposition_of_finite_unramified π x
  let j (i : Fin r) := (W i).ι ≫ pullback.snd π U.toBase
  have et (i : Fin r) : Etale (j i) :=
    Etale.etale_comp (W i).ι (pullback.snd π U.toBase)
  let D (i : Fin r) : Set U.scheme := Set.range (j i)
  have clopen (i : Fin r) : IsClopen (D i) := by
    let _ : IsClosedImmersion (j i) := closed i
    have h := (Etale.iff_flat_and_formallyUnramified (f := j i)).mp (et i)
    have hopen : IsOpenMap (j i) :=
      @Scheme.Hom.isOpenMap _ _ (j i) (@UniversallyOpen.of_flat _ _ (j i) h.1 h.2.2)
    exact ⟨(j i).isClosedEmbedding.isClosed_range, hopen.isOpen_range⟩
  let O (i : Fin r) : Set U.scheme := if U.point ∈ D i then D i else (D i)ᶜ
  have op (i : Fin r) : IsOpen (O i) := by
    by_cases hi : U.point ∈ D i
    · simpa only [O, ite_eq_left hi] using (clopen i).isOpen
    · simpa only [O, ite_eq_right hi] using (clopen i).isClosed.isOpen_compl
  refine ⟨U, r, W, cover, disj, fun i => ⟨closed i, et i⟩,
    ⋂ i, O i, isOpen_iInter_of_finite op, Set.mem_iInter.mpr (fun i => ?_), ?_⟩
  · by_cases hi : U.point ∈ D i <;> simp [O, hi]
  · intro z hz i
    have hi := Set.mem_iInter.mp hz i
    change z ∈ D i ↔ U.point ∈ D i
    by_cases h : U.point ∈ D i
    · exact ⟨fun _ => h, fun _ => by simpa only [O, ite_eq_left h] using hi⟩
    · have hn : z ∉ D i := by simpa only [O, ite_eq_right h, Set.mem_compl_iff] using hi
      exact ⟨fun ht => (hn ht).elim, fun ht => (h ht).elim⟩

/-- The Stein factor indexes the connected components of a proper flat family
with geometrically reduced fibres. On an étale neighbourhood its sheets split.
After shrinking, precisely the sheets through the chosen point occur everywhere. -/
theorem exists_stein_sheet_chart {X S : Scheme.{0}} (f : X ⟶ S)
    [IsProper f] [Flat f] [GeometricallyReduced f] (fp : FinitePresentation f) (x : S) :
    let _ : QuasiCompact f := fp.2.1
    let _ : QuasiSeparated f := fp.2.2
    GeometricallyConnected f.toNormalization ∧ HasSheetChartAt f.fromNormalization x := by
  let _ : QuasiCompact f := fp.2.1
  let _ : QuasiSeparated f := fp.2.2
  obtain ⟨hfin, het⟩ :=
    Stacks.SteinFactorization.isFinite_and_etale_fromNormalization_of_properFlat f fp
  exact ⟨Stacks.SteinFactorization.geometricallyConnected_toNormalization_of_isProper f,
    @hasSheetChartAt_of_finite_etale f.normalization S f.fromNormalization hfin het x⟩



/-- Any finite collection of sections stays in its chosen pieces on a single
open neighbourhood. Apply this to the markings and the two branches of every
retained node after they have been separated on the chart. -/
theorem exists_open_sections_stay_in_pieces {S Y : Scheme.{0}} {ι J : Type*} [Finite ι]
    (W : J → Y.Opens) (cover : sSup (Set.range W) = ⊤) (s : ι → (S ⟶ Y)) (x : S) :
    ∃ (index : ι → J) (O : Set S), IsOpen O ∧ x ∈ O ∧
      ∀ z ∈ O, ∀ a, s a z ∈ W (index a) := by
  classical
  have containing (a : ι) : ∃ i, s a x ∈ W i := by
    have hx : s a x ∈ sSup (Set.range W) := by rw [cover]; trivial
    rwa [sSup_range, Opens.mem_iSup] at hx
  choose index hi using containing
  let V (a : ι) := (s a) ⁻¹' (W (index a) : Set Y)
  exact ⟨index, ⋂ a, V a, isOpen_iInter_of_finite (fun a => (W (index a)).isOpen.preimage
    (s a).continuous), Set.mem_iInter.mpr hi, fun _ hz => Set.mem_iInter.mp hz⟩

section GenusInFamilies

attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry.C1590Private
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

/-- A single open works for the genera of all the open-and-closed pieces of
a split proper flat family. The two geometric points may have different fields.
Each pullback curve only needs dimension at most one and global functions
equal to its ground field. -/
theorem exists_open_equal_piece_genera {S : Scheme.{0}} {V : Type*} [Finite V]
    {T : V → Scheme.{0}} (p : ∀ v, T v ⟶ S) [∀ v, IsProper (p v)] [∀ v, Flat (p v)]
    (fp : ∀ v, FinitePresentation (p v)) {K : Type} [Field K] (x : Spec (.of K) ⟶ S)
    (pt : Spec (.of K)) :
    ∃ O : Set S, IsOpen O ∧ x pt ∈ O ∧
      ∀ (v : V) {L : Type} [Field L] (y : Spec (.of L) ⟶ S) (u : Spec (.of L)),
        y u ∈ O →
        ∀ {X Y : Scheme.{0}} (a : X ⟶ T v) (f : X ⟶ Spec (.of K))
          (b : Y ⟶ T v) (g : Y ⟶ Spec (.of L)),
          IsPullback a f (p v) x → IsPullback b g (p v) y →
          topologicalKrullDim X ≤ 1 → topologicalKrullDim Y ≤ 1 →
          Function.Bijective f.appTop → Function.Bijective g.appTop → genus f = genus g := by
  let χ (v : V) : S → ℤ := DerivedFibreBetti.chiDerivedFibre S
    (derivedPushforwardModule (p v) (SheafOfModules.unit (T v).ringCatSheaf))
    (isPseudoCoherent_derivedPushforwardModule_unit (p v) (fp v))
  have lc (v : V) : IsLocallyConstant (χ v) := isLocallyConstant_chiDerivedFibre_unit (p v) (fp v)
  let O (v : V) := {z : S | χ v z = χ v (x pt)}
  refine ⟨⋂ v, O v, isOpen_iInter_of_finite (fun v => (lc v).isOpen_fiber _),
    Set.mem_iInter.mpr (fun _ => rfl), ?_⟩
  intro v L _ y u hy X Y a f b g ha hb dx dy hfx hgy
  exact genus_eq_of_chiDerivedFibre_eq (p v) (fp v) x y a f ha b g hb pt u dx dy hfx hgy
    (show χ v (x pt) = χ v (y u) from (Set.mem_iInter.mp hy v).symm)

end GenusInFamilies

end Moduli.Curves.PersistentNode

end
