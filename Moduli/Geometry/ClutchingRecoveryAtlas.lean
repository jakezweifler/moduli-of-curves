module

public import Moduli.Geometry.ClutchingAtlas
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.TwoFibreProduct

/-!
# A comparison with prescribed composites

Factoring a vertical comparison through the arrow scheme has to retain
the comparison itself. In particular an arbitrary arrow with the right
endpoints need not take the specified ordered nodes to one another.
We use the equivalence with the relative product of the object chart
over the quotient stack (Stacks 04M9).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary.EtalePresentation

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g n : ℕ}
  (P : EtalePresentation B hZ S g n)

set_option maxHeartbeats 6000000 in
/-- A span of morphisms to the universal chart factors through the
universal span on the scheme of arrows. The two triangles commute in
the stable stack, with their given maps, before passing to points. -/
theorem factor_comparison
    {W : BigFppfOver B S.left.1 S.left.2} (s t : W ⟶ P.U)
    {X : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.obj}
    (a b : X ⟶ P.toStable.obj (Over.mk (𝟙 P.U)))
    (ha : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p.IsHomLift s a)
    (hb : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p.IsHomLift t b) :
    let Y := restrictToBase S (Pointed.moduliStableCurves B hZ g n)
    ∃ (Z : Y.val.obj) (j : W ⟶ P.R)
      (qs qt : Z ⟶ P.toStable.obj (Over.mk (𝟙 P.U))) (d : X ⟶ Z),
      Y.val.p.IsHomLift P.source qs ∧ Y.val.p.IsHomLift P.target qt ∧
      Y.val.p.IsHomLift j d ∧ j ≫ P.source = s ∧ j ≫ P.target = t ∧
      d ≫ qs = a ∧ d ≫ qt = b := by
  let Y := restrictToBase S (Pointed.moduliStableCurves B hZ g n)
  let G := P.realization
  let U := Stack.liftedFibredCategory G.objects
  let R := Stack.liftedFibredCategory G.arrows
  let Q := Stack.quotientStack G
  let π := Stack.liftedQuotientStackProjection G
  let e := P.presents.toBasedEquivalence
  let L := π.comp e.functor
  let univ : U.obj := ⟨P.U, ⟨𝟙 P.U⟩⟩
  let point {T : BigFppfOver B S.left.1 S.left.2} (u : T ⟶ P.U) : U.obj := ⟨T,⟨u⟩⟩
  let toUniv {T : BigFppfOver B S.left.1 S.left.2} (u : T ⟶ P.U) :
      point u ⟶ univ :=
    ⟨⟨u, eqToHom (congrArg Discrete.mk (Category.comp_id u).symm)⟩⟩
  have overUniv {T : BigFppfOver B S.left.1 S.left.2} (u : T ⟶ P.U) :
      Y.val.p.IsHomLift u (L.map (toUniv u)) := by
    apply (Functor.isHomLift_map_iff_of_comp_eq U.p Y.val.p L.toFunctor L.w u (toUniv u)).2
    exact (inferInstance : U.p.IsHomLift (U.p.map (toUniv u)) (toUniv u))
  have restrict (u : W ⟶ P.U) (f : X ⟶ L.obj univ) (hf : Y.val.p.IsHomLift u f) :
      ∃ d : X ⟶ L.obj (point u), Y.val.p.IsHomLift (𝟙 W) d ∧ d ≫ L.map (toUniv u) = f := by
    have := overUniv u
    have := Y.property.isStronglyCartesian_homLift u (L.map (toUniv u))
    exact (Functor.IsStronglyCartesian.universal_property Y.val.p u
      (L.map (toUniv u)) (𝟙 W) u (Category.id_comp _).symm f).exists
  obtain ⟨σ,hs,hσ⟩ := restrict s a ha
  obtain ⟨τ,ht,hτ⟩ := restrict t b hb
  have := Y.property.isStronglyCartesian_homLift (𝟙 W) σ
  let _ : IsIso σ := Functor.IsStronglyCartesian.isIso_of_base_isIso
    (p := Y.val.p) (f := 𝟙 W) σ
  have he : Functor.IsEquivalence e.functor.toFunctor := e.equiv.isEquivalence_functor
  let st : L.obj (point s) ⟶ L.obj (point t) := inv σ ≫ τ
  obtain ⟨m,hm⟩ := e.functor.toFunctor.map_surjective
    (show e.functor.obj (π.obj (point s)) ⟶ e.functor.obj (π.obj (point t)) from st)
  have hv : Q.p.IsHomLift (𝟙 W) m := by
    apply (Functor.isHomLift_map_iff_of_comp_eq Q.p Y.val.p e.functor.toFunctor
      e.functor.w (𝟙 W) m).1
    rw [hm]
    exact IsHomLift.comp_lift_id_left Y.val.p (𝟙 W) τ (inv σ)
  have := (Stack.isFiberedInGroupoids_quotientStack G).isStronglyCartesian_homLift (𝟙 W) m
  let _ : IsIso m := Functor.IsStronglyCartesian.isIso_of_base_isIso
    (p := Q.p) (f := 𝟙 W) m
  let D : TwoFibreProductOver U.p U.p Q.p π.toFunctor π.toFunctor :=
    ⟨W, point s, point t, rfl, rfl, asIso m, hv⟩
  let J := Stack.arrowToRelativeProduct G
  let _ : J.IsEquivalence := Stack.isEquivalence_arrowToRelativeProduct G
  let r : R.obj := ⟨P.R, ⟨𝟙 P.R⟩⟩
  have terminal (z : R.obj) : Nonempty (z ⟶ r) := by
    obtain ⟨T,⟨k⟩⟩ := z
    exact ⟨⟨⟨k, eqToHom (congrArg Discrete.mk (Category.comp_id k).symm)⟩⟩⟩
  let A := J.obj r
  let χ : D ⟶ A := (J.objObjPreimageIso D).inv ≫
    J.map (Classical.choice (terminal (J.objPreimage D)))
  let j : W ⟶ P.R := χ.hbase
  have leg {u : W ⟶ P.U} {q : P.R ⟶ P.U}
      (c : point u ⟶ point (𝟙 _ ≫ q)) (hc : U.p.IsHomLift j c) :
      j ≫ q = u ∧ ∃ l : point (𝟙 _ ≫ q) ⟶ univ,
        Y.val.p.IsHomLift q (L.map l) ∧ c ≫ l = toUniv u := by
    have hbase : U.p.map c = j := by
      have e' := IsHomLift.fac' U.p j c
      change U.p.map c = eqToHom (rfl : W = W) ≫ j ≫ eqToHom (rfl : P.R = P.R) at e'
      simpa using e'
    have hq := Discrete.eq_of_hom c.down.fiber
    change u = U.p.map c ≫ 𝟙 P.R ≫ q at hq
    rw [hbase, Category.id_comp] at hq
    refine ⟨hq.symm, toUniv (𝟙 _ ≫ q), ?_, ?_⟩
    · have hq' := overUniv (𝟙 P.R ≫ q)
      exact (show Y.val.p.IsHomLift q (L.map (toUniv (𝟙 P.R ≫ q))) by
        simpa only [Category.id_comp] using hq')
    · let _ : U.p.Faithful := Stack.liftedFibredCategory_faithful G.objects
      apply U.p.map_injective
      rw [Functor.map_comp, hbase]
      change j ≫ 𝟙 P.R ≫ q = u
      exact hq.symm
  obtain ⟨js,ls,hls,cs⟩ := leg (u := s) (q := P.source) χ.a χ.ha
  obtain ⟨jt,lt,hlt,ct⟩ := leg (u := t) (q := P.target) χ.b χ.hb
  have hc : Y.val.p.IsHomLift j (L.map χ.a) :=
    (Functor.isHomLift_map_iff_of_comp_eq U.p Y.val.p L.toFunctor L.w j χ.a).2 χ.ha
  have hα : Y.val.p.IsHomLift (𝟙 P.R) (e.functor.map A.iso.hom) :=
    (Functor.isHomLift_map_iff_of_comp_eq Q.p Y.val.p e.functor.toFunctor
      e.functor.w (𝟙 P.R) A.iso.hom).2 A.vertical
  refine ⟨L.obj A.x,j,L.map ls,e.functor.map A.iso.hom ≫ L.map lt,σ ≫ L.map χ.a,
    hls,@IsHomLift.comp_lift_id_left _ _ _ _ Y.val.p _ _ _ _ _ P.target (L.map lt) hlt
      (e.functor.map A.iso.hom) hα,
    @IsHomLift.comp_lift_id_left _ _ _ _ Y.val.p _ _ _ _ _ j (L.map χ.a) hc σ hs,
    js,jt,?_,?_⟩
  · change (σ ≫ L.toFunctor.map χ.a) ≫ L.toFunctor.map ls = a
    exact (Category.assoc σ _ _).trans ((congrArg (σ ≫ ·)
      ((L.toFunctor.map_comp χ.a ls).symm.trans (congrArg L.toFunctor.map cs))).trans hσ)
  · have comm : L.map χ.a ≫ e.functor.map A.iso.hom = st ≫ L.map χ.b := by
      change e.functor.toFunctor.map (π.toFunctor.map χ.a) ≫ e.functor.toFunctor.map A.iso.hom =
        st ≫ e.functor.toFunctor.map (π.toFunctor.map χ.b)
      rw [← Functor.map_comp, χ.w, Functor.map_comp, show e.functor.toFunctor.map D.iso.hom =
        st from hm]
      rfl
    have tailEq : L.map χ.b ≫ L.map lt = L.map (toUniv t) :=
      (L.toFunctor.map_comp χ.b lt).symm.trans (congrArg L.toFunctor.map ct)
    have cancel : σ ≫ st = τ := IsIso.hom_inv_id_assoc σ τ
    exact (Category.assoc σ _ _).trans ((congrArg (σ ≫ ·)
      ((Category.assoc (L.map χ.a) _ _).symm.trans
        ((congrArg (· ≫ L.map lt) comm).trans ((Category.assoc st _ _).trans
          (congrArg (st ≫ ·) tailEq))))).trans
      ((Category.assoc σ st _).symm.trans ((congrArg (· ≫ L.map (toUniv t)) cancel).trans hτ)))

end Moduli.Curves.PointedBoundary.EtalePresentation
end
