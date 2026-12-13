module

public import Moduli.Curves.PointedBoundaryAtlas
public import StacksFrontier.AlgebraicGeometry.Stacks.QuotientStackProjectionLocalEssSurj
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.PresentedFibreArrows
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.SieveToFamily

/-!
# Lifting a family to the boundary atlas

An object of the stable pointed stack has a family of local lifts to any of
its given scheme presentations. The cover is open and jointly surjective on
points. Comparing the lifts on an arbitrary test scheme over an overlap
gives a point of the actual arrow scheme of the presentation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary.EtalePresentation

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g n : ℕ} (P : EtalePresentation B hZ S g n)

set_option maxHeartbeats 4000000 in
/-- A chart together with the comparison to the given family over the given
base map. Such a comparison is automatically cartesian. -/
structure Lift (X : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.obj)
    {V : BigFppfOver B S.left.1 S.left.2} (k : V ⟶ X.x) where
  chart : V ⟶ P.U
  map : P.toStable.toFunctor.obj (Over.mk chart) ⟶ X
  «over» : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p.IsHomLift k map

set_option maxHeartbeats 4000000 in
/-- Stacks 044X applied to the inverse image of a stable pointed curve under
the presentation equivalence. The chosen fppf family has open image maps. -/
theorem exists_open_cover
    (X : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.obj) :
    ∃ E : PreZeroHypercover.{1} X.x,
      BigFppfOver.IsCovering B S.left.1 S.left.2 ⟨X.x, E⟩ ∧
      (∀ i, IsOpenMap (B.inclusion.map (E.f i).left)) ∧
      (∀ x : X.x.left.1, ∃ i, x ∈ Set.range (B.inclusion.map (E.f i).left)) ∧
      ∀ i, Nonempty (P.Lift X (E.f i)) := by
  let Q := Stack.quotientStack P.realization
  let p := (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p
  let e := P.presents.toBasedEquivalence
  obtain ⟨R, hR, hcov⟩ := Stack.localEssSurj_quotientStackProjectionHom P.realization X.x
    ⟨e.inverse.obj X, e.inverse.w_obj X⟩
  obtain ⟨E, hE, hle⟩ := BigFppfOver.exists_isCovering_sieve₀_le B S.left.1 S.left.2 hR
  have hE' : B.IsCovering ⟨X.x.left, E.map (Over.forget S.left)⟩ := hE
  refine ⟨E, hE, fun i => (B.fppfCovering hE').isOpenMap i,
    (B.jointlySurjective_and_flat_and_lfp_of_isCovering hE').1, ?_⟩
  suffices ∀ {V : BigFppfOver B S.left.1 S.left.2} {k : V ⟶ X.x},
      R.arrows k → Nonempty (P.Lift X k) from fun i => this (hle _ (E.sieve₀_f i))
  intro V k hk
  obtain ⟨z, φ, hφ⟩ := hcov hk
  let F := (Stack.objectSpaceLiftDown P.realization).comp
    (Stack.quotientStackProjection P.realization)
  have hφ' : Q.p.IsHomLift k φ := hφ
  have hz : (ULiftHom.objDown.{1, 1} z).base = V :=
    (F.w_obj z).symm.trans (@IsHomLift.domain_eq _ _ _ _ Q.p _ _ _ _ k φ hφ')
  subst V
  let u : (ULiftHom.objDown.{1, 1} z).base ⟶ P.U := (ULiftHom.objDown.{1, 1} z).fiber.as
  let c : e.functor.obj (e.inverse.obj X) ⟶ X := e.counitIso.hom.app X
  have hc : p.IsHomLift (𝟙 X.x) c := e.counitIso.hom.isHomLift' X
  have hmap : p.IsHomLift k (e.functor.map φ) :=
    (Functor.isHomLift_map_iff_of_comp_eq Q.p p e.functor.toFunctor e.functor.w k φ).2 hφ'
  exact ⟨⟨u, e.functor.map φ ≫ c, IsHomLift.comp_lift_id_right p k (e.functor.map φ) c⟩⟩

set_option maxHeartbeats 4000000 in
/-- A vertical comparison of chart families comes from a point of the
arrow scheme. Fullness on the quotient-stack fibre is essential here. -/
theorem exists_arrow_of_vertical {T : BigFppfOver B S.left.1 S.left.2}
    (u v : T ⟶ P.U)
    (m : P.toStable.toFunctor.obj (Over.mk u) ⟶ P.toStable.toFunctor.obj (Over.mk v))
    (hm : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p.IsHomLift (𝟙 T) m) :
    ∃ r : T ⟶ P.R, r ≫ P.source = u ∧ r ≫ P.target = v := by
  let Q := Stack.quotientStack P.realization
  let p := (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p
  let e := P.presents.toBasedEquivalence
  let q (w : T ⟶ P.U) := (Stack.pointwiseToQuotientStack P.realization).obj ⟨T, w⟩
  have he : Functor.IsEquivalence e.functor.toFunctor := e.equiv.isEquivalence_functor
  obtain ⟨a, ha⟩ := e.functor.toFunctor.map_surjective
    (show e.functor.toFunctor.obj (q u) ⟶ e.functor.toFunctor.obj (q v) from m)
  have h : Q.p.IsHomLift (𝟙 T) a :=
    (Functor.isHomLift_map_iff_of_comp_eq Q.p p e.functor.toFunctor e.functor.w (𝟙 T) a).1
      (by rw [ha]; exact hm)
  obtain ⟨arr, _⟩ := Stack.exists_evaluationArrow P.realization T u v a h
  let r := P.realization.toGroupoidInFunctors.evaluationArrowEquiv (op T) u v arr
  exact ⟨r.val, r.property.1, r.property.2⟩

set_option maxHeartbeats 4000000 in
/-- Restrict a local lift along a map of test schemes. -/
def Lift.restrict {P : EtalePresentation B hZ S g n}
    {X : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.obj}
    {V T : BigFppfOver B S.left.1 S.left.2} {k : V ⟶ X.x}
    (l : P.Lift X k) (i : T ⟶ V) : P.Lift X (i ≫ k) := by
  let a : (Over.mk (i ≫ l.chart) : Over P.U) ⟶ Over.mk l.chart := Over.homMk i rfl
  have ha : (Over.forget P.U).IsHomLift i a :=
    (inferInstance : (Over.forget P.U).IsHomLift ((Over.forget P.U).map a) a)
  let p := (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p
  have h₁ : p.IsHomLift i (P.toStable.map a) :=
    (Functor.isHomLift_map_iff_of_comp_eq (Over.forget P.U) p
      P.toStable.toFunctor P.toStable.w i a).2 ha
  have h₂ : p.IsHomLift k l.map := l.over
  exact ⟨i ≫ l.chart, P.toStable.map a ≫ l.map, inferInstance⟩

set_option maxHeartbeats 4000000 in
/-- Two lifts of the same family are related by an arrow after restriction
to any common test scheme, including the fibre product of the two bases. -/
theorem exists_overlap_arrow
    {X : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.obj}
    {V₁ V₂ T : BigFppfOver B S.left.1 S.left.2} {k₁ : V₁ ⟶ X.x} {k₂ : V₂ ⟶ X.x}
    (l₁ : P.Lift X k₁) (l₂ : P.Lift X k₂) (i : T ⟶ V₁) (j : T ⟶ V₂)
    (h : i ≫ k₁ = j ≫ k₂) :
    ∃ r : T ⟶ P.R, r ≫ P.source = i ≫ l₁.chart ∧ r ≫ P.target = j ≫ l₂.chart := by
  let Y := restrictToBase S (Pointed.moduliStableCurves B hZ g n)
  let a := l₁.restrict i
  let b := l₂.restrict j
  have ha : Y.val.p.IsHomLift (j ≫ k₂) a.map := by rw [← h]; exact a.over
  have hb : Y.val.p.IsHomLift (j ≫ k₂) b.map := b.over
  have := Y.property.isStronglyCartesian_homLift (j ≫ k₂) b.map
  let m := Functor.IsStronglyCartesian.map Y.val.p (j ≫ k₂) b.map
    (Category.id_comp _).symm a.map
  exact P.exists_arrow_of_vertical a.chart b.chart m (by unfold m; infer_instance)

end Moduli.Curves.PointedBoundary.EtalePresentation

end
