module

public import Moduli.Curves.LocalBranches

/-!
# Keeping precisely a chosen collection of node sheets

At a point of a chart the separating tangent tests give independent
parameters. The ideal of any chosen subcollection is prime. Its generic
point lies on exactly those sheets. This only uses the regularity at the
point under consideration.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open IsLocalRing Stacks

namespace Moduli.Curves.LocalBranches

private theorem prime_subset {R : Type*} [CommRing R] [IsLocalRing R]
    [IsRegularLocalRing R] {m : ℕ} (a : Fin m → maximalIdeal R)
    (ha : IsPartOfRegularSystemOfParameters a) (P : Fin m → Prop) :
    (Ideal.span {x : R | ∃ j, P j ∧ (a j : R) = x}).IsPrime := by
  classical
  let T := {j : Fin m // P j}
  let e := (Fintype.equivFin T).symm
  let b := fun i => a (e i).val
  have hb : IsPartOfRegularSystemOfParameters b :=
    (show LinearIndependent (ResidueField R) ((maximalIdeal R).toCotangent ∘ a) from ha).comp
      (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
  obtain ⟨tail, hlist⟩ := NodeDiscriminant.extend_parameters b hb
  let L := List.ofFn fun i => (b i : R)
  have hlen := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [hlist.2] at hlen
  have hq := ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).1
    (L ++ tail) hlist.1 (by exact_mod_cast hlen.symm)).2 L.length (by simp)
  rw [List.take_left] at hq
  have eq : Ideal.span {x : R | ∃ j, P j ∧ (a j : R) = x} = Ideal.ofList L := by
    change _ = Ideal.span {r : R | r ∈ L}
    apply congrArg Ideal.span
    ext x
    change (∃ j, P j ∧ (a j : R) = x) ↔ x ∈ List.ofFn (fun i => (b i : R))
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
      exact ⟨i,congrArg (fun t : T => (a t.val : R)) hi⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,(e i).property,rfl⟩
  rw [eq, ← Ideal.Quotient.isDomain_iff_prime]
  let _ := hq.1
  exact IsRegularLocalRing.isDomain _

private theorem exact_parameter_prime {R : Type*} [CommRing R] [IsLocalRing R]
    [IsRegularLocalRing R] {k : Type*} [Field k] (σ : ResidueField R →+* k)
    {m : ℕ} (a : Fin m → maximalIdeal R) (t : Fin m → R →+* DualNumber k)
    (hr : ∀ i r, (t i r).fst = σ (residue R r))
    (hoff : ∀ i j, i ≠ j → (t i (a j)).snd = 0)
    (hon : ∀ i, (t i (a i)).snd ≠ 0) (P : Fin m → Prop) :
    ∃ q : PrimeSpectrum R, ∀ i, (a i : R) ∈ q.asIdeal ↔ P i := by
  have ha := NodeDiscriminant.independent_of_geometric_smoothings σ a t hr hoff hon
  let J := Ideal.span {x : R | ∃ j, P j ∧ (a j : R) = x}
  refine ⟨⟨J, prime_subset a ha P⟩, fun i => ⟨?_,fun hi => Ideal.subset_span ⟨i,hi,rfl⟩⟩⟩
  intro hi
  by_contra hn
  have le : J ≤ RingHom.ker (t i) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change t i (a j) = 0
    apply TrivSqZeroExt.ext
    · simp only [hr, (residue_eq_zero_iff _).2 (a j).property, map_zero, TrivSqZeroExt.fst_zero]
    · exact hoff i j (fun e => hn (e.symm ▸ hj))
  have hzero : t i (a i) = 0 := le hi
  exact hon i (by rw [hzero, TrivSqZeroExt.snd_zero])

/-- The generic point of a coordinate intersection preserves exactly
the chosen sheets. A sheet that misses z cannot contain a generization of z. -/
theorem generization_selected_sheets {N V : Scheme.{0}} (π : N ⟶ V)
    {r : ℕ} (W : Fin r → N.Opens)
    (hc : ∀ i, IsClosedImmersion ((W i).ι ≫ π))
    (tests : HasMarkedSheetTests π W) (z : V) (S : Set (Fin r)) (hne : S.Nonempty)
    (inside : ∀ i ∈ S, z ∈ Set.range ((W i).ι ≫ π)) :
    ∃ w : V, w ⤳ z ∧ ∀ i, w ∈ Set.range ((W i).ι ≫ π) ↔ i ∈ S := by
  let s (i : Fin r) := (W i).ι ≫ π
  obtain ⟨i₀,h₀⟩ := hne
  obtain ⟨reg,m,e,a,ha,t,hr,hoff,hon⟩ := tests z ⟨⟨i₀,inside i₀ h₀⟩⟩
  let _ : IsRegularLocalRing (V.presheaf.stalk z) := reg
  obtain ⟨q,hq⟩ := exact_parameter_prime
    (algebraMap (V.residueField z) (AlgebraicClosure (V.residueField z)))
    a t hr hoff hon (fun j => (e j).val ∈ S)
  let w := V.fromSpecStalk z q
  have hsp : w ⤳ z :=
    ((specializes_closedPoint q).map (V.fromSpecStalk z).continuous).trans
      (specializes_of_eq V.fromSpecStalk_closedPoint)
  have cut (j : Fin m) : w ∈ Set.range (s (e j).val) ↔ (e j).val ∈ S := by
    let f := s (e j).val
    let _ : IsClosedImmersion f := hc _
    have qc {X Y : Scheme} (p : X ⟶ Y) [IsClosedImmersion p] : QuasiCompact p := inferInstance
    let _ : QuasiCompact f := qc f
    have support : (f.ker.support : Set V) = Set.range f := by
      rw [Scheme.Hom.support_ker]
      exact f.isClosedEmbedding.isClosed_range.closure_eq
    change V.fromSpecStalk z q ∈ Set.range f ↔ _
    rw [← support]
    change q ∈ V.fromSpecStalk z ⁻¹' (f.ker.support : Set V) ↔ _
    rw [← stalk_vanishing_set f.ker z, show
      AlgebraicGeometry.IdealSheafData.stalk f.ker z = _ from ha j]
    change Ideal.span {(a j : V.presheaf.stalk z)} ≤ q.asIdeal ↔ _
    exact (Ideal.span_singleton_le_iff_mem _).trans (hq j)
  refine ⟨w,hsp,fun i => ?_⟩
  by_cases hz : z ∈ Set.range (s i)
  · obtain ⟨j,hj⟩ := e.surjective ⟨i,hz⟩
    have h := cut j
    rw [hj] at h
    exact h
  · let _ : IsClosedImmersion (s i) := hc i
    exact ⟨fun hw => (hz (hsp.mem_closed (s i).isClosedEmbedding.isClosed_range hw)).elim,
      fun hi => (hz (inside i hi)).elim⟩

end Moduli.Curves.LocalBranches
end
