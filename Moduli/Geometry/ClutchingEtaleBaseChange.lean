module

public import Moduli.Geometry.ClutchingFamily
public import StacksFrontier.AlgebraicGeometry.Pushout.BaseChangeCartesian
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
public import Mathlib.CategoryTheory.Extensive

/-!
# Changing the base of a simultaneous pinching

On a separated étale change of base, the pullback of the pinched curve is
the pushout of the pulled-back span (Stacks 0ECL). We compare two such
pullbacks using a common family of normalized curves with the same sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 60000

namespace Moduli.Curves.Clutching

/-- A common change of base commutes with a finite coproduct of families. -/
theorem coproduct_cartesian {I : Type} [Finite I] {S W : Scheme.{0}}
    {X Z : I → Scheme.{0}} (π : ∀ i, X i ⟶ S) (b : W ⟶ S)
    (a : ∀ i, Z i ⟶ X i) (ρ : ∀ i, Z i ⟶ W)
    (h : ∀ i, IsPullback (a i) (ρ i) (π i) b) :
    IsPullback (Sigma.desc (fun i => a i ≫ Sigma.ι X i)) (Sigma.desc ρ)
      (Sigma.desc π) b := by
  let c : Cofan X := colimit.cocone (Discrete.functor X)
  have univ : IsUniversalColimit c :=
    FinitaryPreExtensive.isUniversal_finiteCoproducts (colimit.isColimit (Discrete.functor X))
  exact univ.isPullback_of_isColimit_right π (Sigma.desc π) b a ρ h
    (d := colimit.cocone (Discrete.functor Z)) (colimit.isColimit (Discrete.functor Z))
    (fun i => Sigma.ι_comp_desc π i)

namespace Pinching

variable {X S W Z : Scheme.{0}} {π : X ⟶ S} {E : Type} [Finite E]

private abbrev changeCopies (b : W ⟶ S) (I : Type) : copies W I ⟶ copies S I :=
  Sigma.desc (fun i => b ≫ incl S i)

private theorem changeCopies_cartesian (b : W ⟶ S) (I : Type) [Finite I] :
    IsPullback (changeCopies b I) (fold W I) (fold S I) b :=
  coproduct_cartesian (X := fun _ : I => S) (Z := fun _ => W)
    (fun _ => 𝟙 S) b (fun _ => b) (fun _ => 𝟙 W) (fun _ => IsPullback.id_vert b)

/-- Form the primed pushout in Stacks 0ECL. Retain the equations on both
summands since the marks are on one summand and the nodes on the other. -/
private theorem cartesian_pushout
    (s : PushoutAlongClosedImmersionAndIntegralSituation.{0})
    (b : W ⟶ s.S) [Etale b] [IsSeparated b]
    {X' Y' Z' : Scheme.{0}} (i : Z' ⟶ X') (j : Z' ⟶ Y')
    (p : X' ⟶ W) (q : Y' ⟶ W) (r : Z' ⟶ W)
    (ip : i ≫ p = r) (jq : j ≫ q = r)
    (a : X' ⟶ s.X) (c : Y' ⟶ s.Y) (d : Z' ⟶ s.Z)
    (hx : IsPullback a p s.pX b) (hy : IsPullback c q s.pY b)
    (hz : IsPullback d r s.pZ b)
    (hi : i ≫ a = d ≫ s.i) (hj : j ≫ c = d ≫ s.j) :
    ∃ (T : Scheme.{0}) (u : X' ⟶ T) (v : Y' ⟶ T) (t : T ⟶ W)
      (l : T ⟶ pushoutScheme s),
      IsPushout i j u v ∧ u ≫ t = p ∧ v ≫ t = q ∧
      IsPullback l t (pushoutToBase s) b ∧
      u ≫ l = a ≫ pushoutInl s ∧ v ≫ l = c ≫ pushoutInr s := by
  let _ : LocallyQuasiFinite b := (locallyQuasiFinite_of_etale b).2
  let _ : Etale a := MorphismProperty.of_isPullback (P := @Etale) hx.flip ‹Etale b›
  let _ : Etale c := MorphismProperty.of_isPullback (P := @Etale) hy.flip ‹Etale b›
  let _ : Etale d := MorphismProperty.of_isPullback (P := @Etale) hz.flip ‹Etale b›
  let _ : IsSeparated a := MorphismProperty.of_isPullback (P := @IsSeparated) hx.flip ‹IsSeparated b›
  let _ : IsSeparated c := MorphismProperty.of_isPullback (P := @IsSeparated) hy.flip ‹IsSeparated b›
  let _ : IsSeparated d := MorphismProperty.of_isPullback (P := @IsSeparated) hz.flip ‹IsSeparated b›
  let _ : LocallyQuasiFinite a := (locallyQuasiFinite_of_etale a).2
  let _ : LocallyQuasiFinite c := (locallyQuasiFinite_of_etale c).2
  let _ : LocallyQuasiFinite d := (locallyQuasiFinite_of_etale d).2
  have left : IsPullback i d a s.i := by
    refine (IsPullback.of_bot ?_ hi.symm hx).flip
    rw [ip, s.i_over]
    exact hz
  have right : IsPullback j d c s.j := by
    refine (IsPullback.of_bot ?_ hj.symm hy).flip
    rw [jq, s.j_over]
    exact hz
  let D : CartesianDiagram s := {
    X' := X', Y' := Y', Z' := Z', i' := i, j' := j, f := a, g := c, h := d
    left_isPullback := left, right_isPullback := right }
  let po := (pushoutAlongClosedImmersionAndIntegral (inducedSituation s D)).isPushout
  let t := po.desc p q (ip.trans jq.symm)
  have ht : pushoutInl (inducedSituation s D) ≫ t = p := po.inl_desc _ _ _
  have kt : pushoutInr (inducedSituation s D) ≫ t = q := po.inr_desc _ _ _
  exact ⟨_, _, _, t, pushoutMap s D, po, ht, kt,
    isPullback_pushoutMap_of_isPullback s b D p q hx hy t ht kt,
    (pushoutMap_left_isPullback s D).w, (pushoutMap_right_isPullback s D).w⟩

variable [IsSeparated π] (D : Pinching π E)

/-- A comparison of the normalized curves respecting each flag induces a
cartesian comparison of the glued curves. -/
private theorem pinched_pullback
    (b : W ⟶ S) [Etale b] [IsSeparated b]
    (ρ : Z ⟶ W) (flag : E × Fin 2 → (W ⟶ Z))
    (hρ : ∀ i, flag i ≫ ρ = 𝟙 W) (a : Z ⟶ X)
    (ca : IsPullback a ρ π b) (ha : ∀ i, flag i ≫ a = b ≫ D.flag i) :
    ∃ (T : Scheme.{0}) (u : Z ⟶ T) (v : copies W E ⟶ T) (t : T ⟶ W)
      (l : T ⟶ D.curve),
      IsPushout (Sigma.desc flag) (forgetSide W E) u v ∧
      u ≫ t = ρ ∧ v ≫ t = fold W E ∧ IsPullback l t D.toBase b ∧
      u ≫ l = a ≫ D.glue ∧ v ≫ l = changeCopies b E ≫ D.nodes := by
  refine @cartesian_pushout W D.situation b ‹Etale b› ‹IsSeparated b› _ _ _
    (Sigma.desc flag) (forgetSide W E)
    ρ (fold W E) (fold W (E × Fin 2)) ?_ (forgetSide_over W E)
    a (changeCopies b E) (changeCopies b (E × Fin 2)) ca
    (changeCopies_cartesian b E) (changeCopies_cartesian b (E × Fin 2)) ?_ ?_
  · apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, hρ, fold, Sigma.ι_comp_desc]
  · change Sigma.desc flag ≫ a = changeCopies b (E × Fin 2) ≫ D.flags
    apply Sigma.hom_ext
    intro i
    simp only [changeCopies, flags, incl, Sigma.ι_comp_desc_assoc, ha,
      Category.assoc, Sigma.ι_comp_desc]
  · change forgetSide W E ≫ changeCopies b E = changeCopies b (E × Fin 2) ≫ forgetSide S E
    apply Sigma.hom_ext
    intro i
    simp only [changeCopies, forgetSide, incl, Sigma.ι_comp_desc_assoc,
      Category.assoc, Sigma.ι_comp_desc]

/-- Descend two cartesian comparisons with the same marked normalization
through the same pairing. All ordered nodes and all marked sections agree. -/
theorem simultaneous_pullback {n : ℕ} (m : Fin n → (S ⟶ X))
    (s t : W ⟶ S) [Etale s] [IsSeparated s] [Etale t] [IsSeparated t]
    (ρ : Z ⟶ W) (a b : Z ⟶ X)
    (ca : IsPullback a ρ π s) (cb : IsPullback b ρ π t)
    (flags : ∀ i, ∃ k : W ⟶ Z, k ≫ ρ = 𝟙 _ ∧
      k ≫ a = s ≫ D.flag i ∧ k ≫ b = t ≫ D.flag i)
    (marks : ∀ i, ∃ k : W ⟶ Z, k ≫ ρ = 𝟙 _ ∧
      k ≫ a = s ≫ m i ∧ k ≫ b = t ≫ m i) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ W) (f g : Y ⟶ D.curve),
      IsPullback f p D.toBase s ∧ IsPullback g p D.toBase t ∧
      (∀ i : Fin n, ∃ l : W ⟶ Y, l ≫ p = 𝟙 _ ∧
        l ≫ f = s ≫ m i ≫ D.glue ∧ l ≫ g = t ≫ m i ≫ D.glue) ∧
      ∀ e : E, ∃ l : W ⟶ Y, l ≫ p = 𝟙 _ ∧
        l ≫ f = s ≫ D.node e ∧ l ≫ g = t ≫ D.node e := by
  choose k hk ka kb using flags
  obtain ⟨Y,u,v,p,f,po,up,vp,hf,uf,vf⟩ := D.pinched_pullback s ρ k hk a ca ka
  obtain ⟨Y',u',v',p',g,po',up',vp',hg,ug,vg⟩ := D.pinched_pullback t ρ k hk b cb kb
  let e := po.isoIsPushout _ _ po'
  have hu : u ≫ e.hom = u' := po.inl_isoIsPushout_hom _ _ po'
  have hv : v ≫ e.hom = v' := po.inr_isoIsPushout_hom _ _ po'
  have he : e.hom ≫ p' = p := by
    apply po.hom_ext
    · rw [← Category.assoc, hu, up', up]
    · rw [← Category.assoc, hv, vp', vp]
  have ht : IsPullback (e.hom ≫ g) p D.toBase t := by
    have sq : IsPullback e.hom p p' (𝟙 W) :=
      IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id p).symm⟩
    simpa only [Category.id_comp] using sq.paste_horiz hg
  refine ⟨Y,p,f,e.hom ≫ g,hf,ht,?_,?_⟩
  · intro i
    obtain ⟨l,hl,la,lb⟩ := marks i
    refine ⟨l ≫ u, by rw [Category.assoc, up, hl], ?_, ?_⟩
    · rw [Category.assoc, uf, ← Category.assoc, la, Category.assoc]
    · rw [Category.assoc, ← Category.assoc u, hu, ug, ← Category.assoc, lb, Category.assoc]
  · intro i
    refine ⟨incl W i ≫ v, ?_, ?_, ?_⟩
    · rw [Category.assoc, vp]
      exact Sigma.ι_comp_desc _ _
    · rw [Category.assoc, vf]
      simp only [changeCopies, node, incl, Sigma.ι_comp_desc_assoc, Category.assoc]
    · rw [Category.assoc, ← Category.assoc v, hv, vg]
      simp only [changeCopies, node, incl, Sigma.ι_comp_desc_assoc, Category.assoc]

end Pinching
end Moduli.Curves.Clutching

end
