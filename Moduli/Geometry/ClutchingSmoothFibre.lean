module

public import Moduli.Geometry.ClutchingTuple
public import Moduli.Geometry.ClutchingPointed
import StacksFrontier.AlgebraicGeometry.F6Rank136.SmoothIsNodal
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange

/-!
# Realizing smooth pointed curves on a vertex chart

A smooth pointed curve over an algebraically closed field determines a
stable object in the stable range. An fppf cover lifting this object
has a section over the given field, so the comparison with the universal
chart family preserves all the given markings over that same field.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP
open Moduli.Curves.StablePair Moduli.Curves.LocalBranches Moduli.Curves.Clutching

namespace Moduli.Curves.PointedBoundary.Atlas.CurveModel

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel)

/-- The open complement of the boundary in the object scheme. -/
abbrev smoothOpen (A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n) :
    A.groupoid.objects.left.Opens := A.divisor.support.compl

private theorem smooth_fibre_genus {K : Type} [Field K]
    {V : Scheme.{0}} (f : V ⟶ Spec (.of K)) [IsProper f] (s : Spec (.of K)) :
    genus (f.fiberToSpecResidueField s) = genus f := by
  let L := (Spec (.of K)).residueField s
  let p := (Spec (.of K)).fromSpecResidueField s
  let φ : CommRingCat.of K ⟶ CommRingCat.of L := Spec.preimage p
  let _ : Algebra K L := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap K L)) = p := Spec.map_preimage _
  have sq : IsPullback (pullback.fst f p) (f.fiberToSpecResidueField s) f
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    erw [hφ]
    exact IsPullback.of_hasPullback f p
  exact genus_baseChange K L _ _ f sq

section Test

variable {X : (restrictToBase (DeltaG.complexBaseObject B hZ hC)
  (Pointed.moduliStableCurves B hZ g n)).val.obj}

set_option maxHeartbeats 2000000 in
private theorem field_lift (P : EtalePresentation B hZ (DeltaG.complexBaseObject B hZ hC) g n)
    {K : Type} [Field K] [IsAlgClosed K] (e : Spec (.of K) ≅ X.x.left.1) :
    Nonempty (P.Lift X (𝟙 X.x)) := by
  obtain ⟨E,hE,_,cover,lifts⟩ := P.exists_open_cover X
  obtain ⟨i,hi⟩ := cover (e.hom default)
  have hcov : B.IsCovering ⟨X.x.left,E.map (Over.forget (B.obj hC))⟩ := hE
  let q := (E.f i).left.hom
  let _ : LocallyOfFinitePresentation q :=
    ((B.jointlySurjective_and_flat_and_lfp_of_isCovering hcov).2 i).2
  let _ : LocallyOfFiniteType q := by infer_instance
  obtain ⟨z,hz⟩ := lift_geometricPoint_of_mem_range q e.hom hi
  have eq : (e.inv ≫ z) ≫ q = 𝟙 _ := by rw [Category.assoc, hz, e.inv_hom_id]
  have comm : q ≫ X.x.hom.hom = (E.X i).hom.hom :=
    congrArg B.inclusion.map (Over.w (E.f i))
  let k : X.x ⟶ E.X i := Over.homMk (ObjectProperty.homMk (e.inv ≫ z))
    (ObjectProperty.hom_ext _ (by
      change (e.inv ≫ z) ≫ (E.X i).hom.hom = X.x.hom.hom
      rw [← comm, ← Category.assoc, eq, Category.id_comp]))
  have hk : k ≫ E.f i = 𝟙 X.x := by
    apply Over.OverMorphism.ext
    exact ObjectProperty.hom_ext _ eq
  obtain ⟨l⟩ := lifts i
  exact hk ▸ (show Nonempty (P.Lift X (k ≫ E.f i)) from ⟨l.restrict k⟩)

set_option maxHeartbeats 3000000 in
private theorem chart_comparison (M : EtalePresentation.InputCurve X)
    (l : A.presentation.Lift X (𝟙 X.x)) (hs : Pointed.IsSmooth g X.y.obj) :
    ∃ (p : X.x.left.1 ⟶ (smoothOpen A).toScheme)
      (a : M.total.left.1 ⟶ C.total.left.1),
      p ≫ (smoothOpen A).ι ≫ A.groupoid.objects.hom = X.x.hom.hom ∧
      IsPullback a M.π C.π (p ≫ (smoothOpen A).ι) ∧
      ∀ i, M.mark i ≫ a = (p ≫ (smoothOpen A).ι) ≫ C.mark i := by
  let K := Pointed.markedFamilyOver (DeltaG.complexBaseObject B hZ hC) g n
  have off : ∀ x, l.chart.left.hom x ∉ A.divisor.support :=
    (A.smoothComplement X.x l.chart).2 (Pointed.smooth_of_hom (K.map l.map) hs)
  let U := smoothOpen A
  have hr : Set.range l.chart.left.hom ⊆ Set.range U.ι := by
    erw [U.range_ι]
    rintro _ ⟨x,rfl⟩
    exact off x
  let p := IsOpenImmersion.lift U.ι l.chart.left.hom hr
  have hp : p ≫ U.ι = l.chart.left.hom := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨Y,r,b,q,m,left,right,hm,mb,mq⟩ := M.exists_common_pullback C l
  have sq : IsPullback b r M.π (𝟙 X.x.left.1) := left
  let d := sq.lift (𝟙 M.total.left.1) M.π (by rw [Category.id_comp, Category.comp_id])
  have db : d ≫ b = 𝟙 _ := sq.lift_fst ..
  have dr : d ≫ r = M.π := sq.lift_snd ..
  have bd : b ≫ d = 𝟙 _ := by
    apply sq.hom_ext
    · rw [Category.assoc, db, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, dr, sq.w, Category.comp_id, Category.id_comp]
  let e : M.total.left.1 ≅ Y := ⟨d,b,db,bd⟩
  refine ⟨p,d ≫ q,?_,?_,?_⟩
  · rw [← Category.assoc,hp]
    exact congrArg B.inclusion.map (Over.w l.chart)
  · rw [hp]
    apply right.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · exact (Category.comp_id _).symm
    · exact dr.trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · intro i
    have mb' : m i ≫ b = M.mark i := (mb i).trans (Category.id_comp _)
    have md : M.mark i ≫ d = m i := by
      rw [← mb', Category.assoc, bd, Category.comp_id]
    rw [hp, ← Category.assoc, md, mq]; rfl

end Test

set_option maxHeartbeats 4000000 in
/-- Every smooth curve of the prescribed genus with distinct marked
points over an algebraically closed field is represented on the smooth
open of the atlas, compatibly with the given morphism to Spec ℂ. -/
theorem realize_smooth_fibre (h : DeltaGN.StableRange g n)
    {K : Type} [Field K] [IsAlgClosed K] (hK : B.Contains (Spec (.of K)))
    (k : Spec (.of K) ⟶ Spec (.of ℂ))
    {V : Scheme.{0}} (f : V ⟶ Spec (.of K))
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (hg : genus f = g) (m : Fin n → (Spec (.of K) ⟶ V))
    (hm : ∀ i, m i ≫ f = 𝟙 _) (hinj : Function.Injective fun i => m i default) :
    ∃ (p : Spec (.of K) ⟶ (smoothOpen A).toScheme) (a : V ⟶ C.total.left.1),
      p ≫ (smoothOpen A).ι ≫ A.groupoid.objects.hom = k ∧
      IsPullback a f C.π (p ≫ (smoothOpen A).ι) ∧
      ∀ i, m i ≫ a = (p ≫ (smoothOpen A).ι) ≫ C.mark i := by
  let S := DeltaG.complexBaseObject B hZ hC
  let T : BigFppfOver B (Spec (.of ℂ)) hC :=
    Over.mk (ObjectProperty.homMk k : B.obj hK ⟶ B.obj hC)
  let U := (Over.map S.hom).obj T
  have hV := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f hK
  let W := integerSiteObject B hZ hV
  let r : W ⟶ U := integerOverMap f
  let μ (i : Fin n) : U ⟶ W := integerOverMap (m i)
  have hμ (i : Fin n) : μ i ≫ r = 𝟙 _ :=
    (BigFppfOver.toScheme B integerBase hZ).map_injective (hm i)
  have hn : IsAtWorstNodalOfRelativeDimensionOne r.left.hom :=
    isAtWorstNodalOfRelativeDimensionOne_of_smoothOfRelativeDimension f
  let _ : IsProper r.left.hom := ‹IsProper f›
  let _ : GeometricallyConnected r.left.hom := ‹GeometricallyConnected f›
  let _ : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let Y := pointedOfNodal r hn μ hμ
  have adm : Y.Admissible := by
    refine pointedOfNodal_admissible r hn μ hμ ?_ ?_
    · intro i j hij
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨y,he⟩
      apply hij
      apply hinj
      change m j y = m i x at he
      exact (congrArg (m i) (Subsingleton.elim (α := ↥(Spec (.of K))) default x)).trans
        (he.symm.trans (congrArg (m j) (Subsingleton.elim (α := ↥(Spec (.of K))) y default)))
    · exact fun i u => by
        change m i u ∈ f.smoothLocus
        rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr (inferInstance : Smooth f)]
        trivial
  have smooth : IsSmoothFamily B hZ Y.curve :=
    (Space.isSmooth_yoneda_map_iff B integerBase hZ r).mpr ‹Smooth f›
  have pre := pointedOfNodal_prestable r hn μ hμ
  have hgen := pointedOfNodal_genus r hn μ hμ (fun s => (smooth_fibre_genus f s).trans hg)
  have hY : Pointed.IsSmooth g Y :=
    ⟨adm,⟨⟨smooth,Space.hasRelativeDimension_one_of_isAtWorstNodalOfRelativeDimensionOne
      B integerBase hZ pre.1⟩,pre.2⟩,hgen⟩
  let X : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.obj :=
    { base := U, x := T, y := ⟨Y,((Pointed.smooth_iff_smooth_and_stable h Y).mp hY).2⟩
      hx := rfl, hy := rfl, iso := Iso.refl _, vertical := IsHomLift.id rfl }
  let F := schemeSpaceFunctor B integerBase hZ
  let M : EtalePresentation.InputCurve X :=
    { total := W, projection := r, represents := Iso.refl _
      «over» := by
        change 𝟙 _ ≫ F.map r = F.map r ≫ F.map (𝟙 U)
        rw [F.map_id, Category.id_comp, Category.comp_id] }
  have mark (i : Fin n) : M.mark i = m i := by
    have hmark := M.model.mark_toCurve i
    change F.map (M.model.mark i) ≫ 𝟙 _ = F.map (𝟙 U) ≫ F.map (μ i) at hmark
    rw [F.map_id, Category.comp_id, Category.id_comp] at hmark
    exact congrArg (fun a : U ⟶ W => a.left.hom) (F.map_injective hmark)
  obtain ⟨l⟩ := field_lift (X := X) A.presentation (Iso.refl (Spec (.of K)))
  obtain ⟨p,a,hp,sq,ha⟩ := chart_comparison C M l hY
  exact ⟨p,a,hp,sq,fun i => (eq_whisker (mark i).symm a).trans (ha i)⟩

end Moduli.Curves.PointedBoundary.Atlas.CurveModel
end
