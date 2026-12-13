module

public import Moduli.Geometry.FamilyCut
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import Mathlib.Tactic.FinCases

/-!
# Splitting the two branches of every persistent node

A section of the singular locus lifts étale locally through the common
chart with xy = 0. The two origins on the blown-up model then lift to the
blowup of the family. To keep non-rational branches separate we first
distinguish the two morphisms after every nonempty test. They give distinct
points when regarded as sections of the base-changed family.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks Moduli.Curves.NodeDiscriminant Moduli.Curves.LocalBranches

namespace Moduli.Curves.PersistentNode

/-- Two lifts distinguishable on every nonempty test, before changing the
target of the lifts to the fibre product over their new base. -/
private def TwoLifts {T Y X : Scheme.{0}} (π : Y ⟶ X) (s : T ⟶ X) : Prop :=
  ∃ a : Fin 2 → (T ⟶ Y), (∀ i, a i ≫ π = s) ∧
    ∀ {W : Scheme.{0}} (w : W ⟶ T), Nonempty W → w ≫ a 0 ≠ w ≫ a 1

private theorem TwoLifts.precomp {T Y X V : Scheme.{0}} {π : Y ⟶ X} {s : T ⟶ X}
    (h : TwoLifts π s) (v : V ⟶ T) : TwoLifts π (v ≫ s) := by
  obtain ⟨a, ha, disj⟩ := h
  refine ⟨fun i => v ≫ a i, fun i => by rw [Category.assoc, ha], ?_⟩
  intro W w hW
  simpa only [Category.assoc] using disj (w ≫ v) hW

/-- The quotient by the zero parameter still has a quotient-map presentation
in the incidence calculation. Its origin is induced by the split origin. -/
private theorem origin_over_zero (R : Type) [CommRing R] :
    parameterDivisor (0 : R) ≫ Spec.map (CommRingCat.ofHom (splitOrigin R).toRingHom) =
      originInChart (0 : R) := by
  have h : (Algebra.ofId R (DivisorRing (0 : R))).comp (splitOrigin R) = atOrigin (0 : R) := by
    apply nodalChartRing_algHom_ext
    intro i
    simp [splitOrigin, atOrigin]
  unfold parameterDivisor originInChart
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun a : nodalChartRing R 0 →ₐ[R] DivisorRing (0 : R) =>
    Spec.map (CommRingCat.ofHom a.toRingHom)) h

/-- Every map from a reduced scheme into the singular points of the model
factors through the origin and hence has the two indicated lifts. -/
private theorem model_two_lifts (R : Type) [CommRing R] {V : Scheme.{0}} [IsReduced V]
    (r : V ⟶ Spec (.of (nodalChartRing R 0)))
    (hr : Set.range r ⊆ Set.range (relativeSingularIdeal (nodeFamily (0 : R))).subschemeι) :
    TwoLifts (AlgebraicGeometry.blowUpToBase (relativeSingularIdeal (nodeFamily (0 : R)))) r := by
  let K := relativeSingularIdeal (nodeFamily (0 : R))
  let m := IsClosedImmersion.liftOfReduced K.subschemeι r hr
  have hm : m ≫ K.subschemeι = r := IsClosedImmersion.liftOfReduced_fac _ _ hr
  obtain ⟨e, he⟩ := standard_incidence_origin (0 : R)
  let t := m ≫ e.hom ≫ parameterDivisor (0 : R)
  let o := Spec.map (CommRingCat.ofHom (splitOrigin R).toRingHom)
  have hto : t ≫ o = r := by
    unfold t o
    rw [Category.assoc, Category.assoc, origin_over_zero R, he]
    exact hm
  let evalZero : Polynomial R →ₐ[R] R := Polynomial.aeval (0 : R)
  let zero : Spec (.of R) ⟶ Spec (.of (Polynomial R)) :=
    Spec.map (CommRingCat.ofHom (R := Polynomial R) (S := R) evalZero.toRingHom)
  obtain ⟨j, _, _, _, sep, bottom⟩ := exists_split_flag_sections R
  have fac (i : Fin 2) : (zero ≫ j i) ≫ AlgebraicGeometry.blowUpToBase K = o := bottom i
  refine ⟨fun i => t ≫ (zero ≫ j i), fun i => ?_, ?_⟩
  · change (t ≫ zero ≫ j i) ≫ AlgebraicGeometry.blowUpToBase K = r
    rw [Category.assoc, fac, hto]
  · intro W w hW eq
    obtain ⟨z⟩ := hW
    exact sep (t (w z)) (t (w z))
      (congrArg (fun a : W ⟶ AlgebraicGeometry.blowUp K => a z) eq)

/-- Transport the two lifts across the two cartesian blowup squares.
The common projection to the original curve chart is essential here. -/
private theorem two_lifts_of_common_chart {V T X M Y N Z : Scheme.{0}}
    {p : Z ⟶ T} {q : T ⟶ X} {a : T ⟶ M} {u : Z ⟶ Y} {v : Z ⟶ N}
    {π : Y ⟶ X} {β : N ⟶ M} (sq : IsPullback p u q π) (sm : IsPullback p v a β)
    (r : V ⟶ T) (h : TwoLifts β (r ≫ a)) :
    TwoLifts π (r ≫ q) := by
  obtain ⟨m, hm, sep⟩ := h
  let l (i : Fin 2) := sm.lift r (m i) (hm i).symm
  have lp (i : Fin 2) : l i ≫ p = r := sm.lift_fst _ _ _
  have lv (i : Fin 2) : l i ≫ v = m i := sm.lift_snd _ _ _
  refine ⟨fun i => l i ≫ u, fun i => ?_, ?_⟩
  · rw [Category.assoc, ← sq.w, ← Category.assoc, lp]
  · intro W w hW eq
    have h₀ : w ≫ l 0 = w ≫ l 1 := by
      apply sq.hom_ext
      · rw [Category.assoc, Category.assoc, lp, lp]
      · simpa only [Category.assoc] using eq
    apply sep w hW
    simpa only [Category.assoc, lv] using congrArg (fun k : W ⟶ Z => k ≫ v) h₀

/-- For one persistent section, first choose the pointed split chart in the
curve. Pulling it back by the section gives an étale chart of the base
itself over which both branches have lifts to the actual cut. -/
private theorem split_one {X S : Scheme.{0}} [IsReduced S]
    (f : X ⟶ S) [hp : IsProper f] (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    {E : Type} [Finite E] (s : E → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (U : X.Opens) (sub : (⋃ i, Set.range (s i)) ⊆ (U : Set X))
    (exactNodes : ∀ z ∈ U, z ∈ Set.range (relativeSingularIdeal f).subschemeι ↔
      z ∈ ⋃ i, Set.range (s i)) (e : E) (x : S) :
    ∃ (V : Scheme.{0}) (t : V ⟶ S), Etale t ∧ x ∈ Set.range t ∧
      TwoLifts (AlgebraicGeometry.blowUpToBase (sectionCentre f s hs)) (t ≫ s e) := by
  have hft : LocallyOfFiniteType f := @IsProper.toLocallyOfFiniteType _ _ f hp
  have sec (z : S) : s e z ∈ ⋃ i, Set.range (s i) := Set.mem_iUnion.mpr ⟨e, z, rfl⟩
  have sing (z : S) : s e z ∈ Set.range (relativeSingularIdeal f).subschemeι :=
    (exactNodes _ (sub (sec z))).mpr (sec z)
  obtain ⟨R, hR, T, q, a, b, hq, ha, hb, comm, ⟨z, hz⟩, inside⟩ :=
    exists_persistent_chart hf (s e) (hs e) sing x U (sub (sec x))
  have hfp : LocallyOfFinitePresentation (nodeFamily (0 : R)) :=
    locallyOfFinitePresentation
      (isAtWorstNodalOfRelativeDimensionOne_specMap_nodalChartRing (0 : R)).1.1
  have hmodel : LocallyOfFiniteType (nodeFamily (0 : R)) :=
    @instLocallyOfFiniteTypeOfLocallyOfFinitePresentation _ _ _ hfp
  let K := relativeSingularIdeal (nodeFamily (0 : R))
  have points : q ⁻¹' (⋃ i, Set.range (s i)) = a ⁻¹' Set.range K.subschemeι := by
    ext t
    exact (exactNodes (q t) (inside ⟨t, rfl⟩)).symm.trans
      (@chart_node_iff _ _ _ _ _ f (nodeFamily (0 : R)) hft hmodel q a b hq ha hb comm t)
  obtain ⟨Z, p, u, v, sq, sm, _, _⟩ := blowup_on_split_chart f s hs R q a points
  let r := pullback.fst q (s e)
  let t := pullback.snd q (s e)
  have hr : r ≫ q = t ≫ s e := pullback.condition
  have et : Etale t := @Etale.instSndScheme _ _ _ q (s e) hq
  have hred : IsReduced (pullback q (s e)) :=
    @isReduced_of_smooth _ _ t (@Etale.instSmooth _ _ t et) ‹IsReduced S›
  have hsing : Set.range (r ≫ a) ⊆ Set.range K.subschemeι := by
    rintro _ ⟨w, rfl⟩
    change r w ∈ a ⁻¹' Set.range K.subschemeι
    rw [← points]
    change q (r w) ∈ ⋃ i, Set.range (s i)
    rw [← Scheme.Hom.comp_apply, hr]
    exact sec (t w)
  obtain ⟨w, _, hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := s e) z x hz
  refine ⟨_, t, et, ⟨w, hw⟩, ?_⟩
  rw [← hr]
  exact two_lifts_of_common_chart sq sm r
    (@model_two_lifts R _ (pullback q (s e)) hred (r ≫ a) hsing)

/-- A finite collection of pointed étale charts can be refined while
retaining the given open subset of the preceding base chart. This also
covers the empty list of persistent sections. -/
private theorem split_simultaneously {X S Y B : Scheme.{0}} (π : Y ⟶ X)
    {E : Type} (s : E → (S ⟶ X)) (b : B ⟶ S) (x : B) (O : Set B) (ho : IsOpen O) (hx : x ∈ O)
    (one : ∀ e, ∃ (V : Scheme.{0}) (t : V ⟶ S), Etale t ∧ b x ∈ Set.range t ∧
      TwoLifts π (t ≫ s e)) (J : Finset E) :
    ∃ (T : Scheme.{0}) (t : T ⟶ B), Etale t ∧ x ∈ Set.range t ∧ Set.range t ⊆ O ∧
      ∀ e ∈ J, TwoLifts π ((t ≫ b) ≫ s e) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    let A : B.Opens := ⟨O, ho⟩
    exact ⟨A.toScheme, A.ι, inferInstance, ⟨⟨x, hx⟩, rfl⟩,
      by rintro _ ⟨z, rfl⟩; exact z.property, by simp⟩
  | @insert e J _ ih =>
    obtain ⟨T, t, ht, ⟨z, hz⟩, sub, prev⟩ := ih
    obtain ⟨V, v, hv, ⟨w, hw⟩, new⟩ := one e
    let q := pullback.fst (t ≫ b) v
    let r := pullback.snd (t ≫ b) v
    have sq : q ≫ t ≫ b = r ≫ v := pullback.condition
    have hzw : (t ≫ b) z = v w := (congrArg (fun y => b y) hz).trans hw.symm
    obtain ⟨u, hu, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := t ≫ b) (g := v) z w hzw
    have hq : Etale q := @Etale.instFstScheme _ _ _ (t ≫ b) v hv
    have hqt : Etale (q ≫ t) := @Etale.etale_comp _ _ q _ t hq ht
    refine ⟨_, q ≫ t, hqt, ⟨u, ?_⟩, ?_, ?_⟩
    · exact (congrArg (fun p => t p) hu).trans hz
    · rintro _ ⟨p, rfl⟩
      exact sub ⟨q p, rfl⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | old
      · rw [Category.assoc q t b, sq, Category.assoc]
        exact new.precomp r
      · simpa only [Category.assoc] using (prev d old).precomp q

/-- Equal values of two sections give a nonempty equalizing test, namely
the fibre product of the two sections. This avoids treating points of a
scheme-theoretic fibre product as pairs of topological points. -/
private theorem distinct_of_tests {T Z : Scheme.{0}} (p : Z ⟶ T)
    (a : Fin 2 → (T ⟶ Z)) (ha : ∀ i, a i ≫ p = 𝟙 _)
    (sep : ∀ {W : Scheme.{0}} (w : W ⟶ T), Nonempty W → w ≫ a 0 ≠ w ≫ a 1)
    (z : T) : Function.Injective (fun i => a i z) := by
  have ne : a 0 z ≠ a 1 z := by
    intro he
    obtain ⟨y, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := a 0) (g := a 1) z z he
    let l := pullback.fst (a 0) (a 1)
    let r := pullback.snd (a 0) (a 1)
    have eq : l ≫ a 0 = r ≫ a 1 := pullback.condition
    have lr : l = r := by
      simpa only [Category.assoc, ha, Category.comp_id] using
        congrArg (fun u : pullback (a 0) (a 1) ⟶ Z => u ≫ p) eq
    exact sep l ⟨y⟩ (eq.trans (congrArg (fun u => u ≫ a 1) lr.symm))
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (ne h).elim
  · exact (ne h.symm).elim
  · rfl

/-- Once the target has been base changed, the two lifts are sections
and their values are distinct at every point. -/
private theorem lift_pair_to_sections {T S Y X : Scheme.{0}} (f : X ⟶ S) (π : Y ⟶ X)
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) (b : T ⟶ S) (h : TwoLifts π (b ≫ s)) :
    let p := π ≫ f
    ∃ a : Fin 2 → (T ⟶ pullback p b), (∀ i, a i ≫ pullback.snd p b = 𝟙 _) ∧
      (∀ i, a i ≫ pullback.fst p b ≫ π = b ≫ s) ∧
      ∀ z : T, Function.Injective (fun i => a i z) := by
  let p := π ≫ f
  obtain ⟨m, hm, sep⟩ := h
  have hbase (i : Fin 2) : m i ≫ p = 𝟙 T ≫ b := by
    unfold p
    rw [← Category.assoc, hm, Category.assoc, hs, Category.comp_id, Category.id_comp]
  let a (i : Fin 2) : T ⟶ pullback p b := pullback.lift (m i) (𝟙 T) (hbase i)
  have fst (i : Fin 2) : a i ≫ pullback.fst p b = m i :=
    pullback.lift_fst (m i) (𝟙 T) (hbase i)
  have snd (i : Fin 2) : a i ≫ pullback.snd p b = 𝟙 T :=
    pullback.lift_snd (m i) (𝟙 T) (hbase i)
  refine ⟨a, snd, fun i => ?_, distinct_of_tests (pullback.snd p b) a snd ?_⟩
  · rw [← Category.assoc, fst, hm]
  · intro W w hW eq
    apply sep w hW
    simpa only [Category.assoc, fst] using
      congrArg (fun k : W ⟶ pullback p b => k ≫ pullback.fst p b) eq

/-- Split all the flags of the actual section blowup simultaneously on a
further étale chart inside the prescribed open. No orientation is imposed
on the corresponding pairs in the individual geometric fibres. -/
theorem exists_split_flags {X S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (f : X ⟶ S) [IsProper f] (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    {E : Type} [Finite E] (s : E → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (U : X.Opens) (sub : (⋃ i, Set.range (s i)) ⊆ (U : Set X))
    (exactNodes : ∀ z ∈ U, z ∈ Set.range (relativeSingularIdeal f).subschemeι ↔
      z ∈ ⋃ i, Set.range (s i))
    {B : Scheme.{0}} (b : B ⟶ S) [Etale b] (x : B) (O : Set B) (ho : IsOpen O) (hx : x ∈ O) :
    let π := AlgebraicGeometry.blowUpToBase (sectionCentre f s hs)
    let p := π ≫ f
    ∃ (T : Scheme.{0}) (t : T ⟶ B), Etale t ∧ x ∈ Set.range t ∧ Set.range t ⊆ O ∧
      ∃ a : E → Fin 2 → (T ⟶ pullback p (t ≫ b)),
        (∀ e i, a e i ≫ pullback.snd p (t ≫ b) = 𝟙 _) ∧
        (∀ e i, a e i ≫ pullback.fst p (t ≫ b) ≫ π = (t ≫ b) ≫ s e) ∧
        ∀ e (z : T), Function.Injective (fun i => a e i z) := by
  classical
  let _ := Fintype.ofFinite E
  let π := AlgebraicGeometry.blowUpToBase (sectionCentre f s hs)
  obtain ⟨T, t, et, lift, inside, pairs⟩ := split_simultaneously π s b x O ho hx
    (fun e => split_one f hf s hs U sub exactNodes e (b x)) Finset.univ
  choose a ha using fun e => lift_pair_to_sections f π (s e) (hs e) (t ≫ b)
    (pairs e (Finset.mem_univ e))
  exact ⟨T, t, et, lift, inside, a, fun e => (ha e).1, fun e => (ha e).2.1,
    fun e => (ha e).2.2⟩

end Moduli.Curves.PersistentNode

end
