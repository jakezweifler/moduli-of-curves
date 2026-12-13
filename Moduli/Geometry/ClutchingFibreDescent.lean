module

public import StacksFrontier.AlgebraicGeometry.Morphisms.ConstantOnFibres
public import StacksFrontier.AlgebraicGeometry.Curves.MulticrossGlobal.GlueingChain
import all StacksFrontier.AlgebraicGeometry.Curves.MulticrossGlueingResolution
import Moduli.Geometry.ClutchingStability
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

/-!
# Descending a map that identifies the two branches of every node

We use the characterization of a multicross curve by a chain of elementary
glueings. At one step, a section descends if its evaluations at the two
identified points agree. This suffices for the map of structure sheaves
even though the normalization does not induce an isomorphism on sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace Topology
open Stacks.GlueSquishFactor

namespace Moduli.Curves.Clutching.FibreDescent

variable {X Y Z : Scheme.{0}}

private theorem factorRing {A D E : CommRingCat.{0}} (i : D ⟶ E) (j : A ⟶ E)
    (inj : Function.Injective i) (im : ∀ a, j a ∈ Set.range i) :
    ∃ k : A ⟶ D, k ≫ i = j := by
  choose l hl using im
  let r : A →+* D :=
    { toFun := l
      map_one' := inj ((hl 1).trans (by simp))
      map_zero' := inj ((hl 0).trans (by simp))
      map_add' := fun a b => inj ((hl _).trans (by rw [map_add, map_add, hl, hl]))
      map_mul' := fun a b => inj ((hl _).trans (by rw [map_mul, map_mul, hl, hl])) }
  refine ⟨CommRingCat.ofHom r, ?_⟩
  apply ConcreteCategory.hom_ext
  exact hl

section SchemeDescent

variable (f : X ⟶ Y) (g : X ⟶ Z)
  (closed : IsClosedMap f.base) [Surjective f]
  (fib : ∀ x x' : X, f.base x = f.base x' → g.base x = g.base x')

open AlgebraicGeometry.Scheme.Hom

include closed fib

/-- Descent for a closed surjection with injective pullback on sections.
We only need descent of the sections pulled back from the target. -/
theorem descend (inj : ∀ V, Function.Injective (f.app V))
    (image : ∀ (U : Z.Opens) (V : Y.Opens) (e : f ⁻¹ᵁ V = g ⁻¹ᵁ U) (s : Γ(Z, U)),
      g.appLE U (f ⁻¹ᵁ V) e.le s ∈ Set.range (f.app V)) :
    ∃ l : Y ⟶ Z, f ≫ l = g := by
  let q := descBaseOfConstantOnFibres f g closed fib
  let W := Opens.map q
  have e (U : Z.Opens) : f ⁻¹ᵁ (W.obj U) = g ⁻¹ᵁ U :=
    preimage_descBaseOfConstantOnFibres f g closed fib U
  choose k hk using fun U : Z.Opens =>
    factorRing (f.app (W.obj U)) (g.appLE U _ (e U).le) (inj _) (image U (W.obj U) (e U))
  let d : Z.presheaf ⟶ q _* Y.presheaf :=
    { app := fun U => k U.unop
      naturality := by
        intro U U' i
        have : Mono (f.app (W.obj U'.unop)) := ConcreteCategory.mono_of_injective _ (inj _)
        apply (cancel_mono (f.app (W.obj U'.unop))).mp
        change (Z.presheaf.map i ≫ k U'.unop) ≫ f.app _ =
          (k U.unop ≫ Y.presheaf.map (W.map i.unop).op) ≫ f.app _
        rw [Category.assoc, hk, map_appLE, Category.assoc, f.naturality,
          ← Category.assoc, hk, appLE_map] }
  let m : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace := ⟨q, d⟩
  have comm : f.toPshHom ≫ m = g.toPshHom := by
    refine PresheafedSpace.Hom.ext _ _ (fac_descBaseOfConstantOnFibres f g closed fib) ?_
    refine NatTrans.ext (funext fun U => ?_)
    change k U.unop ≫ f.app _ ≫ X.presheaf.map _ = g.app U.unop
    erw [← Category.assoc, hk, appLE_map, appLE_eq_app]
  have localMap (y : Y) : IsLocalHom (m.stalkMap y).hom := by
    obtain ⟨x,rfl⟩ := f.surjective y
    have H : IsLocalHom ((f.toPshHom ≫ m).stalkMap x).hom := by
      rw [comm]
      exact g.prop x
    have hc := PresheafedSpace.stalkMap.comp f.toPshHom m x
    have hcomp : IsLocalHom ((f.toPshHom.stalkMap x).hom.comp
        (m.stalkMap (f.base x)).hom) := by
      rw [← CommRingCat.hom_comp, ← hc]
      exact H
    exact isLocalHom_of_comp _ (f.toPshHom.stalkMap x).hom
  let l : Y ⟶ Z := { __ := m, prop := localMap }
  refine ⟨l, Scheme.Hom.ext (fac_descBaseOfConstantOnFibres f g closed fib) fun U => ?_⟩
  change (k U ≫ f.app _) ≫ X.presheaf.map _ = _
  erw [hk, appLE_map, appLE_eq_app]

end SchemeDescent

variable {K : Type} [Field K]

/-- Two sections over a field are determined by their image points. -/
theorem section_ext (p : X ⟶ Spec (.of K)) (a b : Spec (.of K) ⟶ X)
    (ha : a ≫ p = 𝟙 _) (hb : b ≫ p = 𝟙 _) (h : a default = b default) : a = b := by
  let _ := isClosedImmersion_of_comp_eq_id p b hb
  let r := pullback.fst a b
  let _ : Surjective r := ⟨fun x => by
    change x ∈ Set.range (pullback.fst a b)
    rw [Scheme.Pullback.range_fst, Subsingleton.elim x default]
    exact ⟨default, h.symm⟩⟩
  let _ : IsIso r := isIso_of_isClosedImmersion_of_surjective r
  have e : pullback.fst a b = pullback.snd a b := by
    have w := congrArg (fun l => l ≫ p) (pullback.condition (f := a) (g := b))
    simpa only [Category.assoc, ha, hb, Category.comp_id] using w
  let _ : Epi r := IsIso.epi_of_iso r
  apply (cancel_epi r).mp
  change pullback.fst a b ≫ a = pullback.fst a b ≫ b
  exact pullback.condition.trans (congrArg (· ≫ b) e.symm)

variable [IsAlgClosed K]

set_option maxHeartbeats 900000 in
open Stacks.Curves in
private theorem one_step [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    (f : X ⟶ Y) (a b : Spec (.of K) ⟶ X) (hf : IsGlueingTwoPoints f a b)
    (p : Z ⟶ Spec (.of K)) (g : X ⟶ Z) (hg : g ≫ p = X ↘ Spec (.of K))
    (ker : ∀ x y : X, f x = f y → g x = g y) : ∃ l : Y ⟶ Z, f ≫ l = g := by
  have inj := app_injective_of_isGlueingTwoPoints f a b hf
  have : Surjective f := surjective_of_isGlueingTwoPoints f a b hf
  have data := hf
  obtain ⟨ha,hb,_,_,_,_,_,_,hab,hfin,⟨T,hT,hiso⟩,_⟩ := data
  have eq : a ≫ g = b ≫ g := by
    apply section_ext p
    · rw [Category.assoc, hg]; exact ha.comp_over
    · rw [Category.assoc, hg]; exact hb.comp_over
    · exact ker _ _ (congrArg (fun l : Spec (.of K) ⟶ Y => l default) hab)
  apply descend f g f.isClosedMap ker inj
  intro U V e s
  by_cases hx : (a ≫ f) (IsLocalRing.closedPoint K) ∈ V
  · have hy : (b ≫ f) (IsLocalRing.closedPoint K) ∈ V := hab ▸ hx
    apply (mem_range_app_iff_of_isGlueingTwoPoints f a b hf V hx hy _).mpr
    have hv : (a ≫ g) (IsLocalRing.closedPoint K) ∈ U := e.le (show a _ ∈ f ⁻¹ᵁ V from hx)
    have hw : (b ≫ g) (IsLocalRing.closedPoint K) ∈ U := e.le (show b _ ∈ f ⁻¹ᵁ V from hy)
    change sectionAt a _ _ (X.presheaf.map (homOfLE e.le).op (g.app U s)) =
      sectionAt b _ _ (X.presheaf.map (homOfLE e.le).op (g.app U s))
    refine (sectionAt_map a (homOfLE e.le) hx (g.app U s)).trans ?_
    refine (sectionAt_app g a U hv s).trans ?_
    refine Eq.trans ?_ ((sectionAt_map b (homOfLE e.le) hy (g.app U s)).trans
      (sectionAt_app g b U hw s)).symm
    have agree (l m : Spec (.of K) ⟶ Z) (hl : l (IsLocalRing.closedPoint K) ∈ U)
        (hm : m (IsLocalRing.closedPoint K) ∈ U) (h : l = m) :
        sectionAt l U hl s = sectionAt m U hm s := by subst m; rfl
    exact agree _ _ hv hw eq
  · have sub : V ≤ T := by
      intro y hy
      rw [← SetLike.mem_coe, hT]
      intro he
      change y = (a ≫ f) (IsLocalRing.closedPoint K) at he
      exact hx (he ▸ hy)
    have : IsIso (f.app V) := isIso_app_of_isIso_morphismRestrict f T V sub
    exact (ConcreteCategory.bijective_of_isIso (f.app V)).2 _

private theorem epi_of_sections (f : X ⟶ Y) [Surjective f]
    (inj : ∀ U, Function.Injective (f.app U)) : Epi f := by
  constructor
  intro T a b h
  have hb : a.base = b.base := by
    ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    exact congrArg (fun t : X ⟶ T => t x) h
  refine Scheme.Hom.ext hb fun U => ?_
  have : Mono (f.app (b ⁻¹ᵁ U)) := ConcreteCategory.mono_of_injective _ (inj _)
  have eq := Scheme.Hom.congr_app h U
  simp only [Scheme.Hom.comp_app] at eq
  rw [← cancel_mono (f.app (b ⁻¹ᵁ U)), Category.assoc, f.naturality,
    reassoc_of% eq]
  erw [Category.assoc _ (X.presheaf.map _), Scheme.Hom.presheaf_map_comp_presheaf_map_eq_id,
    Category.comp_id]

open Stacks.Curves in
theorem chain_surj_epi {V U : Over (Spec (.of K))} {f : V ⟶ U}
    (H : IsGlueingChain K f) : Surjective f.left ∧ Epi f.left := by
  induction H with
  | of_isIso i hi =>
    have : IsIso i.left := inferInstanceAs (IsIso ((Over.forget _).map i))
    exact ⟨inferInstance, inferInstance⟩
  | of_glueing i a b hi =>
    have h := surjective_of_isGlueingTwoPoints i.left a b hi
    exact ⟨h, epi_of_sections i.left (app_injective_of_isGlueingTwoPoints i.left a b hi)⟩
  | @comp U V W u v _ _ hu hv =>
    obtain ⟨hu,eu⟩ := hu
    obtain ⟨hv,ev⟩ := hv
    exact ⟨inferInstanceAs (Surjective (u.left ≫ v.left)), inferInstanceAs (Epi (u.left ≫ v.left))⟩

/-- On a chain of glueings, identifying points over the same point of
the curve suffices for descent of a morphism over the ground field. -/
theorem through_chain {V U : Over (Spec (.of K))} {f : V ⟶ U}
    (H : IsGlueingChain K f) (p : Z ⟶ Spec (.of K)) (g : V.left ⟶ Z)
    (base : g ≫ p = V.hom) (same : ∀ x y : V.left, f.left x = f.left y → g x = g y) :
    ∃ l : U.left ⟶ Z, f.left ≫ l = g := by
  induction H with
  | of_isIso i hi =>
    have : IsIso i.left := inferInstanceAs (IsIso ((Over.forget _).map i))
    exact ⟨inv i.left ≫ g, IsIso.hom_inv_id_assoc _ _⟩
  | of_glueing i a b hi => exact one_step i.left a b hi p g base same
  | @comp U V W u v hu hv ihu ihv =>
    obtain ⟨su,eu⟩ := chain_surj_epi hu
    obtain ⟨d,hd⟩ := ihu g base (fun x y h => same x y (congrArg v.left h))
    have db : d ≫ p = V.hom := by
      apply (cancel_epi u.left).mp
      rw [← Category.assoc, hd, base, Over.w]
    have ds (x y : V.left) (hxy : v.left x = v.left y) : d x = d y := by
      obtain ⟨a,rfl⟩ := su.surj x
      obtain ⟨b,rfl⟩ := su.surj y
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hd]
      exact same a b hxy
    obtain ⟨e,he⟩ := ihv d db ds
    exact ⟨e, (Category.assoc u.left v.left e).trans ((congrArg (u.left ≫ ·) he).trans hd)⟩

end Moduli.Curves.Clutching.FibreDescent
end
