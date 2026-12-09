module

public import Moduli.Curves.StablePair
public import Moduli.Geometry.DeltaG
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import StacksFrontier.AlgebraicGeometry.Quot.ModuliStableCurvesOpenInCurvesDM
public import StacksFrontier.AlgebraicGeometry.Quot.ModuliStableCurvesUnconditional
public import StacksFrontier.AlgebraicGeometry.Spaces.ConstructiblePoints
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.RepresentedGroupoidRealization
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidInSpaces.BaseChangeComp
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.ProjectionTwoArrow
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.QuotientStackIso
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
public import StacksFrontier.AlgebraicGeometry.Stacks.BaseChangeAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.DeligneMumfordFibreProductPresentation
public import StacksFrontier.AlgebraicGeometry.Stacks.DeligneMumfordPresentationExistence
public import StacksFrontier.AlgebraicGeometry.Stacks.SelfIntersectionSmoothPresentation
public import StacksFrontier.AlgebraicGeometry.Stacks.SelfIntersectionGroupoidRelativeProperty
public import StacksFrontier.AlgebraicGeometry.Stacks.EtaleLocalStructureAffineChart
public import StacksFrontier.AlgebraicGeometry.Stacks.PresentationEtaleSource
public import StacksFrontier.AlgebraicGeometry.Stacks.SchemeStackSeparated
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationAbsoluteSource
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationEquivalenceInvariance
public import StacksFrontier.AlgebraicGeometry.Stacks.WellNighAffineGroupoidPresentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeEtaleComposition
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeEtalePresentation
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp

/-!
# An étale atlas of the unmarked stable-curve stack

The stack in 0E7A has small Hom types. Its objects satisfy the defining
fibre-genus predicate of `moduliStableCurvesOfGenus`. We use this identification
over the site, including after changing the base to Spec ℂ. Separatedness
(0E9A) supplies the separated diagonal used to represent the overlap by a scheme.

The closed locus on a chart carries its reduced induced structure. Its
description on test families uses 0DZZ and works for nonreduced tests too.

`complexPresentation` is the scheme presentation used by the zero-mark case.
`LocalBranches` proves smoothness and normal crossings for its boundary atlas.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TopologicalSpace

namespace Moduli.Curves.BoundaryAtlas

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g : ℕ}

section Integral

abbrev curvesAlg (B : BigFppfSite.{0}) (hZ : B.Contains integerBase) :=
  curvesAlgebraicStack B hZ (curvesFiberedCategory_isAlgebraicStack.{0, 1} B hZ)

abbrev curvesEquiv (B : BigFppfSite.{0}) (hZ : B.Contains integerBase) :=
  curvesSmallEquivalence B hZ (curvesFiberedCategory_isAlgebraicStack.{0, 1} B hZ)

/-- The witness supplied by 0E7A, with its identification on all curve families. -/
structure StableOpen (B : BigFppfSite.{0}) (hZ : B.Contains integerBase) (g : ℕ) where
  locus : Stack.OpenSubstack (curvesAlg B hZ)
  mem_iff (F : CurveFamily B hZ) :
    locus.property ((curvesEquiv B hZ).functor.obj F) ↔ IsStableCurveFamilyOfFibreGenus B hZ g F
  dm : Stack.AlgebraicStacks.IsAbsolutelyDM B integerBase hZ B.contains_terminal
    locus.toAlgebraicStack

/-- An actual stable open in the algebraic stack of curves, for the given genus. -/
def stableOpen (B : BigFppfSite.{0}) (hZ : B.Contains integerBase) (g : ℕ) :
    StableOpen B hZ g := Classical.choice (show Nonempty (StableOpen B hZ g) by
  obtain ⟨_, _, M, _, _, hmem, _, hDM, _⟩ :=
    curvesSmall.moduliStableCurves_isOpenSubstack_curvesDM.{1, 0} (B := B) (hZ := hZ) g
  exact ⟨⟨M, hmem, hDM⟩⟩)

/-- The change of model is an equivalence over the site with the official stack. -/
def StableOpen.families (M : StableOpen B hZ g) :
    StacksRepresentableCFG.EquivalenceOver (moduliStableCurvesOfGenus B hZ g).val.p
      M.locus.toAlgebraicStack.val.val.p := by
  letI := M.locus.strictlyFull
  have h : M.locus.property.inverseImage (curvesEquiv B hZ).functor =
      IsStableCurveFamilyOfFibreGenus B hZ g := funext fun F => propext (M.mem_iff F)
  let E := (curvesEquiv B hZ).congrFullSubcategory h
  refine StacksRepresentableCFG.equivalenceOverOfIsEquivalence
    (moduliStableCurvesOfGenus B hZ g).property M.locus.toAlgebraicStack.val.property
    E.functor ?_ E.isEquivalence_functor
  change (ObjectProperty.ι (IsStableCurveFamilyOfFibreGenus B hZ g) ⋙
    (curvesEquiv B hZ).functor) ⋙ (curvesAlg B hZ).val.val.p = _
  rw [Functor.assoc, curvesSmallEquivalence_functor_comp_p] ; rfl

end Integral

section ChangeOfBase

/-- The small-Hom model over the chosen base scheme, constructed by 04X7. -/
def StableOpen.over (M : StableOpen B hZ g) (S : BigFppfOver B integerBase hZ) :
    Stack.AlgebraicStacks.{0, 1} B S.left.1 S.left.2 := by
  let X := M.locus.toAlgebraicStack
  let Y := Stack.baseChange B S.left.1 integerBase S.left.2 hZ S.hom X.val.val
  have hY : Stack.IsAlgebraicStack.{0, 1} B S.left.1 S.left.2 Y :=
    Stack.isAlgebraicStack_baseChange B S.left.1 integerBase S.left.2 hZ S.hom
      X.val.val X.property
  exact ⟨⟨Y, hY.choose⟩, hY⟩

/-- The stack after base change admits a scheme atlas which is surjective and étale. -/
theorem StableOpen.over_isDM (M : StableOpen B hZ g) (S : BigFppfOver B integerBase hZ) :
    Stack.IsDeligneMumfordStack.{0, 1} B S.left.1 S.left.2 (M.over S).val.val := by
  let X := M.locus.toAlgebraicStack
  let T := Stack.schemeStack.{0, 1} B integerBase hZ S
  have hX := Stack.AlgebraicStacks.isDMOver_of_isAbsolutelyDM B integerBase hZ
    B.contains_terminal X M.dm
  have hT := Stack.isAbsolutelyDM_of_isDeligneMumfordStack.{0, 1} B integerBase hZ
    B.contains_terminal T (Stack.isDeligneMumfordStack_schemeFibredCategory B integerBase hZ S)
  have hprod := Stack.AlgebraicStacks.isDeligneMumfordStack_twoFibreProduct_of_isDM_of_dm
    B integerBase hZ (Stack.structureMorphism B integerBase hZ X)
    (Stack.structureMorphism B integerBase hZ T) hX hT
  let Z := Stack.changeBaseAlgebraicStack B S.left.1 integerBase S.left.2 hZ S.hom (M.over S)
  have hZDM : Stack.IsDeligneMumfordStack.{0, 1} B integerBase hZ Z.val.val :=
    (Stack.isDeligneMumfordStack_iff_of_equivalence B integerBase hZ
      (Stack.baseChangeProductEquivalence B S.left.1 integerBase S.left.2 hZ S.hom X.val.val)).2
      hprod
  exact Stack.isDeligneMumfordStack_of_isDMOver B S.left.1 S.left.2 (M.over S)
    (Stack.AlgebraicStacks.isDMOver_of_isDMOver_changeBase B S.left.1 integerBase S.left.2 hZ
      S.hom (M.over S) (Stack.AlgebraicStacks.isDMOver_of_isAbsolutelyDM B integerBase hZ
        B.contains_terminal Z (Stack.isAbsolutelyDM_of_isDeligneMumfordStack B integerBase hZ
          B.contains_terminal Z hZDM)))

/- The two presentations of the base change use a strict pullback and a
2-fibre product over the identity. The vertical isomorphism in the latter
is determined by the two equalities of base objects. -/
section Comparison

variable {C D A : Type*} [Category C] [Category D] [Category A]

abbrev paired (u : C ⥤ D) (p : A ⥤ D) := TwoFibreProductOver u p (𝟭 D) u p

theorem baseIso_hom (u : C ⥤ D) (p : A ⥤ D) (X : paired u p) :
    X.iso.hom = eqToHom (X.hx.trans X.hy.symm) := by
  let := X.vertical
  simpa using IsHomLift.fac' (𝟭 D) (𝟙 X.base) X.iso.hom

def forgetBaseIso (u : C ⥤ D) (p : A ⥤ D) : paired u p ⥤ StrictPullback u p :=
  StrictPullback.liftFib (TwoFibreProductOver.fst u p (𝟭 _) u p)
    (TwoFibreProductOver.snd u p (𝟭 _) u p)
    (TwoFibreProductOver.snd_comp_eq.trans TwoFibreProductOver.fst_comp_eq.symm)

theorem forgetBaseIso_equiv (u : C ⥤ D) (p : A ⥤ D) :
    (forgetBaseIso u p).IsEquivalence where
  faithful := ⟨fun h => TwoFibreProductOver.Hom.ext'
    (congrArg StrictPullback.Hom.base h) (congrArg StrictPullback.Hom.fib h)⟩
  full := by
    constructor
    intro X Y f
    change StrictPullback.Hom (u := u) (p := p)
      ⟨X.x, X.y, X.hy.trans X.hx.symm⟩ ⟨Y.x, Y.y, Y.hy.trans Y.hx.symm⟩ at f
    have hf : p.map f.fib = eqToHom (X.hy.trans X.hx.symm) ≫ u.map f.base ≫
        eqToHom (Y.hx.trans Y.hy.symm) := f.over
    refine ⟨TwoFibreProductOver.Hom.mk' f.base f.fib ?_ ?_, StrictPullback.Hom.ext rfl rfl⟩
    · simp [hf, Category.assoc]
    · simp [baseIso_hom, hf]
  essSurj := by
    constructor
    intro Y
    let X : paired u p :=
      { base := u.obj Y.base, x := Y.base, y := Y.fib, hx := rfl, hy := Y.over
        iso := eqToIso Y.over.symm
        vertical := IsHomLift.of_fac' (𝟭 D) _ _ rfl Y.over (by simp) }
    exact ⟨X, ⟨Iso.refl _⟩⟩

def changeSecond {A' : Type*} [Category A'] (u : C ⥤ D)
    (p : A ⥤ D) (q : A' ⥤ D) (k : A ⥤ A') (hk : k ⋙ q = p) [k.IsEquivalence]
    (hu : u.IsFiberedInGroupoids) (hp : p.IsFiberedInGroupoids) (hq : q.IsFiberedInGroupoids)
    (h₁ : (TwoFibreProductOver.fst u p (𝟭 _) u p).IsFiberedInGroupoids)
    (h₂ : (TwoFibreProductOver.fst u q (𝟭 _) u q).IsFiberedInGroupoids) :
    StacksRepresentableCFG.EquivalenceOver (TwoFibreProductOver.fst u p (𝟭 _) u p)
      (TwoFibreProductOver.fst u q (𝟭 _) u q) := by
  subst p
  exact StacksRepresentableCFG.equivalenceOverOfIsEquivalence h₁ h₂
    (TwoFibreProductOver.precomposeSnd (pT := u) (pℬ := 𝟭 _) u q k rfl) rfl
    (TwoFibreProductOver.isEquivalence_precomposeSnd hu hp hq rfl (Functor.comp_id _))

end Comparison

/-- Identify the small chart target with the precise first projection in `StablePair`. -/
def StableOpen.familiesOver (M : StableOpen B hZ g) (S : BigFppfOver B integerBase hZ) :
    StacksRepresentableCFG.EquivalenceOver (M.over S).val.val.p
      (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val.p := by
  let u := Over.map S.hom
  let q := M.locus.toAlgebraicStack.val.val.p
  have hq := M.locus.toAlgebraicStack.val.property
  have h₂ : (TwoFibreProductOver.fst u q (𝟭 _) u q).IsFiberedInGroupoids :=
    PresheafOfCategories.isFiberedInGroupoids_fst_overMap_of S.hom hq
      Functor.isFiberedInGroupoids_id (Functor.comp_id _) (Functor.comp_id _)
  let e := M.families
  letI : e.hom.functor.IsEquivalence := e.toEquivalence.isEquivalence_functor
  let E := changeSecond u _ q e.hom.functor e.hom.w
    (Functor.IsFiberedInGroupoids.over_map S.hom) (moduliStableCurvesOfGenus B hZ g).property hq
    (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).property h₂
  let H := StacksRepresentableCFG.equivalenceOverOfIsEquivalence h₂ (M.over S).val.property
    (forgetBaseIso u q) rfl (forgetBaseIso_equiv u q)
  exact (E.trans H).symm

end ChangeOfBase

/-- A choice of scheme covering the base-changed stable stack. -/
structure Chart (M : StableOpen B hZ g) (S : BigFppfOver B integerBase hZ) where
  U : BigFppfOver B S.left.1 S.left.2
  map : Stack.schemeFibredCategory B S.left.1 S.left.2 U ⟶ (M.over S).val
  etale : Stack.IsRelativelyEtale B S.left.1 S.left.2 map
  surj : Stack.IsSurjectiveOnObjects B S.left.1 S.left.2 (Over.forget U)
    (M.over S).val.val.p map.hom.toFunctor

/-- Extract the étale cover, with no atlas supplied by the caller. -/
def chart (M : StableOpen B hZ g) (S : BigFppfOver B integerBase hZ) : Chart M S :=
  Classical.choice (show Nonempty (Chart M S) by
    obtain ⟨U, p, he, hs⟩ := Stack.exists_etalePresentation_of_isDeligneMumfordStack
      B S.left.1 S.left.2 (𝒜 := (M.over S).val) (M.over_isDM S)
    exact ⟨⟨U, p, he, hs⟩⟩)

/-- The scheme and étale cover for the complex pair. -/
def complexChart (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (g : ℕ) :=
  chart (stableOpen B hZ g) (integerSiteObject B hZ hC)

variable {M : StableOpen B hZ g}

/-- The same classifying morphism with target the official family-valued stack. -/
def Chart.toStable (A : Chart M S) : (Stack.schemeFibredCategory B S.left.1 S.left.2 A.U).val
    ⥤ᵇ (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val :=
  A.map.hom.comp (M.familiesOver S).toBasedEquivalence.functor


/-! ## The reduced closed complement on a chart -/

attribute [local instance] Space.pointTopology

/-- Smooth-fibre locus of an official curve family, on the underlying scheme of the base. -/
def familySmoothOpen (F : CurveFamily B hZ) : F.base.left.1.Opens :=
  ⟨(Space.schemePointsHomeomorph B integerBase hZ F.base).symm ⁻¹'
      CurveFamily.smoothBaseLocus B hZ F,
    (CurveFamily.isOpen_smoothBaseLocus B hZ F).preimage
      (Space.schemePointsHomeomorph B integerBase hZ F.base).symm.continuous⟩

theorem mem_familySmoothOpen_map {F G : CurveFamily B hZ} (a : F ⟶ G) (x : F.base.left.1) :
    a.baseMap.left.hom x ∈ familySmoothOpen G ↔ x ∈ familySmoothOpen F := by
  change (Space.schemePointsHomeomorph B integerBase hZ G.base).symm
      ((BigFppfOver.toScheme B integerBase hZ).map a.baseMap x) ∈
        CurveFamily.smoothBaseLocus B hZ G ↔
    (Space.schemePointsHomeomorph B integerBase hZ F.base).symm x ∈
      CurveFamily.smoothBaseLocus B hZ F
  rw [← Space.schemePointsHomeomorph_symm_naturality B integerBase hZ a.baseMap x]
  exact Set.ext_iff.mp (CurveFamily.preimage_smoothBaseLocus B hZ a)
    ((Space.schemePointsHomeomorph B integerBase hZ F.base).symm x)

theorem forall_mem_familySmoothOpen (F : CurveFamily B hZ) :
    (∀ x : F.base.left.1, x ∈ familySmoothOpen F) ↔ IsSmoothFamily B hZ F := by
  rw [isSmoothFamily_iff_smoothBaseLocus_eq_univ, Set.eq_univ_iff_forall]
  let e := Space.schemePointsHomeomorph B integerBase hZ F.base
  refine ⟨fun h z => ?_, fun h x => h (e.symm x)⟩
  have hx := h (e z)
  change e.symm (e z) ∈ CurveFamily.smoothBaseLocus B hZ F at hx
  rw [e.symm_apply_apply z] at hx
  exact hx

/-- A scheme-valued family chart, with its actual map to the official stable stack. -/
structure FamilyChart (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (S : BigFppfOver B integerBase hZ) (g : ℕ) where
  U : BigFppfOver B S.left.1 S.left.2
  toStable : (Stack.schemeFibredCategory B S.left.1 S.left.2 U).val ⥤ᵇ
    (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val

def Chart.asFamilyChart (A : Chart M S) : FamilyChart B hZ S g := ⟨A.U, A.toStable⟩

abbrev FamilyChart.family (A : FamilyChart B hZ S g) :=
  A.toStable.toFunctor ⋙ StablePair.familyOver S g

theorem official_family_over (S : BigFppfOver B integerBase hZ) (g : ℕ) :
    StablePair.familyOver S g ⋙ curvesProjectionOver B hZ =
      (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val.p ⋙
        Over.map S.hom :=
  TwoFibreProductOver.snd_comp_eq.trans TwoFibreProductOver.fst_comp_eq.symm

theorem FamilyChart.family_over (A : FamilyChart B hZ S g) :
    A.family ⋙ curvesProjectionOver B hZ = Over.forget A.U ⋙ Over.map S.hom := by
  change (A.toStable.toFunctor ⋙ StablePair.familyOver S g) ⋙ curvesProjectionOver B hZ = _
  rw [Functor.assoc, official_family_over, ← Functor.assoc, A.toStable.w]
  rfl

/-- Transport from the base of the chosen family to the actual test scheme in the atlas. -/
def FamilyChart.testBaseIso (A : FamilyChart B hZ S g) (z : Over A.U) :
    (A.family.obj z).base.left.1 ≅ z.left.left.1 :=
  (BigFppfOver.toScheme B integerBase hZ).mapIso (eqToIso (Functor.congr_obj A.family_over z))

theorem FamilyChart.testBaseIso_naturality (A : FamilyChart B hZ S g) {z w : Over A.U} (k : z ⟶ w) :
    (A.testBaseIso z).inv ≫ (A.family.map k).baseMap.left.hom =
      k.left.left.hom ≫ (A.testBaseIso w).inv := by
  let L := BigFppfOver.toScheme B integerBase hZ
  change L.map (eqToHom (Functor.congr_obj A.family_over z).symm) ≫
      L.map ((curvesProjectionOver B hZ).map (A.family.map k)) =
    L.map ((Over.map S.hom).map k.left) ≫
      L.map (eqToHom (Functor.congr_obj A.family_over w).symm)
  rw [← L.map_comp, ← L.map_comp]
  apply congrArg L.map
  have h := Functor.congr_hom A.family_over k
  change (curvesProjectionOver B hZ).map (A.family.map k) = _ at h
  rw [h]
  simp

/-- The open on a test scheme obtained directly from its classified family. -/
def FamilyChart.testOpen (A : FamilyChart B hZ S g) (z : Over A.U) : z.left.left.1.Opens :=
  (A.testBaseIso z).inv ⁻¹ᵁ familySmoothOpen (A.family.obj z)

theorem FamilyChart.mem_testOpen_map (A : FamilyChart B hZ S g) {z w : Over A.U} (k : z ⟶ w)
    (x : z.left.left.1) : k.left.left.hom x ∈ A.testOpen w ↔ x ∈ A.testOpen z := by
  have he := congrArg (fun f : z.left.left.1 ⟶ (A.family.obj w).base.left.1 => f x)
    (A.testBaseIso_naturality k)
  change (A.testBaseIso w).inv (k.left.left.hom x) ∈ familySmoothOpen (A.family.obj w) ↔
    (A.testBaseIso z).inv x ∈ familySmoothOpen (A.family.obj z)
  rw [← show (A.family.map k).baseMap.left.hom ((A.testBaseIso z).inv x) =
    (A.testBaseIso w).inv (k.left.left.hom x) from he]
  exact mem_familySmoothOpen_map (A.family.map k) ((A.testBaseIso z).inv x)

/-- The open of the atlas corresponding to the smooth-curve stack. -/
def FamilyChart.smoothOpen (A : FamilyChart B hZ S g) : A.U.left.1.Opens := A.testOpen (Over.mk (𝟙 A.U))

/-- The reduced induced ideal on the complement of the smooth locus. -/
def FamilyChart.divisor (A : FamilyChart B hZ S g) : A.U.left.1.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal A.smoothOpen.compl

theorem FamilyChart.divisor_reduced (A : FamilyChart B hZ S g) : IsReduced A.divisor.subscheme :=
  Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _

theorem FamilyChart.outside_divisor (A : FamilyChart B hZ S g) (u : A.U.left.1) :
    u ∉ A.divisor.support ↔ u ∈ A.smoothOpen := by
  classical
  change u ∉ ((Scheme.IdealSheafData.vanishingIdeal A.smoothOpen.compl).support :
    Set A.U.left.1) ↔ _
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact not_not

theorem FamilyChart.outside_divisor_test (A : FamilyChart B hZ S g) {T : BigFppfOver B S.left.1 S.left.2}
    (a : T ⟶ A.U) (x : T.left.1) :
    a.left.hom x ∉ A.divisor.support ↔ x ∈ A.testOpen (Over.mk a) :=
  (A.outside_divisor _).trans
    (A.mem_testOpen_map (Over.homMk a (by simp) : Over.mk a ⟶ Over.mk (𝟙 A.U)) x)

/-- The smooth-complement criterion, also for nonreduced test schemes. -/
theorem FamilyChart.smoothComplement (A : FamilyChart B hZ S g) (hg : 2 ≤ g)
    {T : BigFppfOver B S.left.1 S.left.2} (a : T ⟶ A.U) :
    (∀ x : T.left.1, a.left.hom x ∉ A.divisor.support) ↔
      IsSmoothH0FamilyOfFibreGenus B hZ g (A.family.obj (Over.mk a)) := by
  let z := Over.mk a
  let e := A.testBaseIso z
  have hstable : IsStableCurveFamilyOfFibreGenus B hZ g (A.family.obj z) :=
    (A.toStable.toFunctor.obj z).y.property
  rw [StablePair.mem_smooth_iff hg hstable, ← forall_mem_familySmoothOpen]
  constructor
  · intro h y
    have hy := (A.outside_divisor_test a (e.hom y)).1 (h _)
    change e.inv (e.hom y) ∈ familySmoothOpen (A.family.obj z) at hy
    have he : e.inv (e.hom y) = y :=
      congrArg (fun k : (A.family.obj z).base.left.1 ⟶ (A.family.obj z).base.left.1 => k y)
        e.hom_inv_id
    rwa [he] at hy
  · intro h x
    exact (A.outside_divisor_test a x).2 (h (e.inv x))

/-- On an overlap a vertical identification of the two stable families identifies their
smooth loci, including at points with extra automorphisms. -/
theorem FamilyChart.mem_testOpen_iff_of_lift (A : FamilyChart B hZ S g)
    {T : BigFppfOver B S.left.1 S.left.2} {s t : T ⟶ A.U}
    (m : A.toStable.toFunctor.obj (Over.mk s) ⟶ A.toStable.toFunctor.obj (Over.mk t))
    (hm : (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val.p.IsHomLift
      (𝟙 T) m) (x : T.left.1) :
    x ∈ A.testOpen (Over.mk s) ↔ x ∈ A.testOpen (Over.mk t) := by
  let P := (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val.p
  let F := StablePair.familyOver S g
  let L := BigFppfOver.toScheme B integerBase hZ
  let _ : P.IsHomLift (𝟙 T) m := hm
  have hb := IsHomLift.fac' P (𝟙 T) m
  have hf := Functor.congr_hom (official_family_over S g) m
  change (curvesProjectionOver B hZ).map (F.map m) = _ at hf
  have h : (A.testBaseIso (Over.mk s)).inv ≫ (F.map m).baseMap.left.hom =
      (A.testBaseIso (Over.mk t)).inv := by
    change L.map (eqToHom (Functor.congr_obj A.family_over (Over.mk s)).symm) ≫
        L.map ((curvesProjectionOver B hZ).map (F.map m)) =
      L.map (eqToHom (Functor.congr_obj A.family_over (Over.mk t)).symm)
    rw [← L.map_comp]
    apply congrArg L.map
    rw [hf]
    simp only [Functor.comp_map]
    rw [hb]
    simp [eqToHom_map]
  have hx : (F.map m).baseMap.left.hom ((A.testBaseIso (Over.mk s)).inv x) =
      (A.testBaseIso (Over.mk t)).inv x :=
    congrArg (fun f : T.left.1 ⟶ (A.family.obj (Over.mk t)).base.left.1 => f x) h
  change (A.testBaseIso (Over.mk s)).inv x ∈ familySmoothOpen _ ↔
    (A.testBaseIso (Over.mk t)).inv x ∈ familySmoothOpen _
  rw [← hx]
  exact (mem_familySmoothOpen_map (F.map m) _).symm

/-- Equality of ideal sheaves on an étale overlap, using its vertical map of families. -/
theorem FamilyChart.boundary_agrees (A : FamilyChart B hZ S g)
    {T : BigFppfOver B S.left.1 S.left.2} (s t : T ⟶ A.U)
    [Etale s.left.hom] [Etale t.left.hom]
    (m : A.toStable.toFunctor.obj (Over.mk s) ⟶ A.toStable.toFunctor.obj (Over.mk t))
    (hm : (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val.p.IsHomLift
      (𝟙 T) m) :
    A.divisor.comap s.left.hom = A.divisor.comap t.left.hom := by
  let C := A.smoothOpen.compl
  let D : Closeds T.left.1 := (A.testOpen (Over.mk s)).compl
  have base {a : T ⟶ A.U} (x : T.left.1) :
      a.left.hom x ∈ A.smoothOpen ↔ x ∈ A.testOpen (Over.mk a) :=
    (A.outside_divisor _).symm.trans (A.outside_divisor_test a x)
  have hs : (D : Set T.left.1) = s.left.hom.base ⁻¹' (C : Set A.U.left.1) := by
    ext x
    exact not_congr (base (a := s) x).symm
  have ht : (D : Set T.left.1) = t.left.hom.base ⁻¹' (C : Set A.U.left.1) := by
    ext x
    exact not_congr ((A.mem_testOpen_iff_of_lift m hm x).trans (base (a := t) x).symm)
  exact (Scheme.IdealSheafData.comap_vanishingIdeal_of_etale s.left.hom C D hs).trans
    (Scheme.IdealSheafData.comap_vanishingIdeal_of_etale t.left.hom C D ht).symm

/-! ## Represent the Čech overlap by a scheme -/

/-- The stable stack over the integers is separated by 0E9A. That theorem uses the rank of
the first direct image to specify genus. The fibre-genus comparison identifies its open
substack with the one from 0E7A on every object. -/
theorem StableOpen.separated (M : StableOpen B hZ g) (hg : 2 ≤ g) :
    Stack.IsSeparatedOver B integerBase hZ M.locus.toAlgebraicStack := by
  let hP := isOpenCurvesLocus_isStableCurveFamilyOfGenus_unconditional B hZ g
  let h := curvesFiberedCategory_isAlgebraicStack.{0, 1} B hZ
  let W := curvesSmallOpenSubstack B hZ h hP
  let E := curvesEquiv B hZ
  have hW : M.locus = W := by
    apply Stack.OpenSubstack.ext
    funext x
    apply propext
    let := M.locus.strictlyFull
    let := W.strictlyFull
    let F := E.inverse.obj x
    exact (M.locus.property.prop_iff_of_iso (E.counitIso.app x)).symm.trans
      ((M.mem_iff F).trans ((isStableCurveFamilyOfFibreGenus_iff_isStableCurveFamilyOfGenus
        B hZ g F).trans ((curvesSmallOpenSubstack_property_iff B hZ h hP F).symm.trans
          (W.property.prop_iff_of_iso (E.counitIso.app x)))))
  rw [hW]
  have hs := isSeparated_moduliStableCurvesOfGenus_unconditional B hZ g hg
  simpa only [Stack.comp_structureMorphism] using hs

/-- Separatedness of the base change. An affine base suffices here, in particular Spec ℂ. -/
theorem StableOpen.over_separated (M : StableOpen B hZ g) (S : BigFppfOver B integerBase hZ)
    [IsAffine S.left.1] (hg : 2 ≤ g) : Stack.IsSeparatedOver B S.left.1 S.left.2 (M.over S) := by
  let X := M.locus.toAlgebraicStack
  let T := Stack.schemeStack.{0, 1} B integerBase hZ S
  let f := Stack.structureMorphism B integerBase hZ X
  let t := Stack.structureMorphism B integerBase hZ T
  let P := Stack.AlgebraicStacks.twoFibreProductSquare B integerBase hZ f t
  have ht : Stack.IsSeparatedOver B integerBase hZ T :=
    Stack.AlgebraicStacks.isSeparatedOver_of_isAbsolutelySeparated B integerBase hZ
      B.contains_terminal T (Stack.isAbsolutelySeparated_schemeStack_of_isAffine B integerBase
        hZ B.contains_terminal S (inferInstance : IsAffine S.left.1))
  have hp : Stack.IsSeparatedOver B integerBase hZ P.pt :=
    Stack.isSeparatedOver_of_isSeparated B integerBase hZ P.snd ht
      (Stack.AlgebraicStacks.isSeparated_baseChange B integerBase hZ f t (M.separated hg))
  let Z := Stack.changeBaseAlgebraicStack B S.left.1 integerBase S.left.2 hZ S.hom (M.over S)
  let e := Stack.baseChangeProductEquivalence B S.left.1 integerBase S.left.2 hZ S.hom X.val.val
  let k : Z ⟶ P.pt := Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom
    e.functor)
  have hk : Stack.AlgebraicStacks.IsSeparated B integerBase hZ
      (k ≫ Stack.structureMorphism B integerBase hZ P.pt) :=
    Stack.AlgebraicStacks.isSeparated_of_equivalence B integerBase hZ
      (Stack.structureMorphism B integerBase hZ P.pt) _ e.functor (Iso.refl _)
      e.equiv.isEquivalence_functor hp
  rw [Stack.comp_structureMorphism] at hk
  exact Stack.AlgebraicStacks.isSeparatedOver_of_isSeparatedOver_changeBase
    B S.left.1 integerBase S.left.2 hZ S.hom (M.over S) hk

/-- The actual two-fibre product of the chosen chart with itself. -/
abbrev Chart.overlap (A : Chart M S) :=
  Stack.SelfIntersection.relation B S.left.1 S.left.2
    (Stack.schemeFibredCategory B S.left.1 S.left.2 A.U) (M.over S).val A.map.hom

/-- The scheme representing the overlap and the identification over the site. -/
structure OverlapScheme (A : Chart M S) where
  R : BigFppfOver B S.left.1 S.left.2
  represents : StacksRepresentableCFG.EquivalenceOver A.overlap.val.p
    (presheafOfCategories (yoneda.obj R ⋙ typeToCat)).p

def Chart.overlapScheme (A : Chart M S) [IsAffine S.left.1] (hg : 2 ≤ g) : OverlapScheme A :=
  Classical.choice (show Nonempty (OverlapScheme A) by
    let X := M.over S
    let f : Stack.schemeStack.{0, 1} B S.left.1 S.left.2 A.U ⟶ X :=
      Bicategory.InducedBicategory.mkHom A.map
    have hDM := Stack.AlgebraicStacks.isDMOver_of_isAbsolutelyDM B S.left.1 S.left.2
      B.contains_terminal X (Stack.isAbsolutelyDM_of_isDeligneMumfordStack B S.left.1 S.left.2
        B.contains_terminal X (M.over_isDM S))
    have hq := Stack.AlgebraicStacks.isQuasiDM_of_isDM B S.left.1 S.left.2 hDM
    have hs := M.over_separated S hg
    obtain ⟨R, ⟨e⟩⟩ := Stack.EtaleLocalStructure.exists_representation_relation f hq
      (fun U y hy F hF he => (hs U y hy F hF he).1)
    exact ⟨⟨R, e⟩⟩)

/-! ## A scheme presentation of the pair -/

/-- Scheme data for the Čech groupoid, with its quotient identified with the official
family-valued stable stack. The maps act on sections by postcomposition. -/
structure Presentation (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (S : BigFppfOver B integerBase hZ) (g : ℕ) where
  U : BigFppfOver B S.left.1 S.left.2
  R : BigFppfOver B S.left.1 S.left.2
  s : R ⟶ U
  t : R ⟶ U
  composition : Deformation.composableArrows (yoneda.obj U) (yoneda.obj R)
    (yoneda.map s) (yoneda.map t) ⟶ yoneda.obj R
  laws : ∀ T, Nonempty (Deformation.PointwiseGroupoid ((yoneda.map s).app T)
    ((yoneda.map t).app T) fun p => composition.app T p)
  etaleSource : Etale s.left.hom
  etaleTarget : Etale t.left.hom
  presents : StacksRepresentableCFG.EquivalenceOver
    (Stack.quotientStack (Space.representedRealization s t composition laws)).p
    (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val.p

/-- Realize the Čech groupoid of the atlas by a groupoid of schemes. -/
def Chart.presentation (A : Chart M S) [IsAffine S.left.1] (hg : 2 ≤ g) :
    Presentation B hZ S g := Classical.choice (show Nonempty (Presentation B hZ S g) by
  let H := A.overlapScheme hg
  let X := M.over S
  let 𝒰 := Stack.schemeFibredCategory B S.left.1 S.left.2 A.U
  let Uₛ : AlgebraicSpaces B S.left.1 S.left.2 :=
    ⟨yoneda.obj A.U, isAlgebraicSpace_yoneda B S.left.1 S.left.2 A.U⟩
  let Rₛ : AlgebraicSpaces B S.left.1 S.left.2 :=
    ⟨yoneda.obj H.R, isAlgebraicSpace_yoneda B S.left.1 S.left.2 H.R⟩
  let eU : StacksRepresentableCFG.EquivalenceOver
      𝒰.val.p (presheafOfCategories (Uₛ.obj ⋙ typeToCat)).p :=
    PresheafOfCategories.sliceElementsEquivalenceOver A.U
  let eR : StacksRepresentableCFG.EquivalenceOver
      (Stack.SelfIntersection.relation B S.left.1 S.left.2 𝒰 X.val A.map.hom).val.p
      (presheafOfCategories (Rₛ.obj ⋙ typeToCat)).p := H.represents
  obtain ⟨e, _⟩ := Stack.SelfIntersection.exists_equivalenceOver_canonicalMap_of_isSmooth
    (f := A.map) eU eR X.property
    (Stack.isRelativelySmooth_of_isRelativelyEtale B S.left.1 S.left.2 A.map A.etale).2
    ((Stack.isSurjectiveOnObjects_iff_isRelativelySurjective.{0, 0, 1, 1}
      B S.left.1 S.left.2 A.map A.etale.1).1 A.surj)
  obtain ⟨s, t, c, law, hs, ht, hG⟩ := Stack.exists_representedGroupoid_eq_ofComposable
    B S.left.1 S.left.2 (Stack.SelfIntersection.relationSourceMap eU eR)
    (Stack.SelfIntersection.relationTargetMap eU eR)
    (Stack.SelfIntersection.compositionLaw eU eR (Stack.SelfIntersection.isFiberedInSetoids_source eU))
    (Stack.SelfIntersection.nonempty_pointwiseGroupoid eU eR
      (Stack.SelfIntersection.isFiberedInSetoids_source eU))
  have es : Etale s.left.hom := (Space.isEtale_yoneda_map_iff B S.left.1 S.left.2 s).1 (by
    rw [hs]
    exact Stack.SelfIntersection.prop_relationSource B S.left.1 S.left.2 𝒰 X.val A.map Uₛ Rₛ
      eU eR (Space.etaleMorphisms B S.left.1 S.left.2) A.etale.1 A.etale.2)
  have et : Etale t.left.hom := (Space.isEtale_yoneda_map_iff B S.left.1 S.left.2 t).1 (by
    rw [ht]
    exact Stack.SelfIntersection.prop_relationTarget B S.left.1 S.left.2 𝒰 X.val A.map Uₛ Rₛ
      eU eR (Space.etaleMorphisms B S.left.1 S.left.2) A.etale.1 A.etale.2)
  have e' : StacksRepresentableCFG.EquivalenceOver
      (Stack.quotientStack (Stack.representedGroupoid B S.left.1 S.left.2 s t c law)).p
      X.val.val.p := by
    rw [hG]
    exact e
  let i := GroupoidInAlgebraicSpaces.Iso.mk' (Space.representedRealizationHom s t c law)
    (𝟙 (yoneda.obj A.U)) (𝟙 (yoneda.obj H.R))
    (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  obtain ⟨q⟩ := Stack.nonempty_equivalenceOver_quotientStack_of_iso i
  exact ⟨⟨A.U, H.R, s, t, c, law, es, et, (q.trans e').trans (M.familiesOver S)⟩⟩)

/-- The étale scheme presentation over Spec ℂ, requiring only the site and the genus bound. -/
def complexPresentation (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (g : ℕ) (hg : 2 ≤ g) :
    Presentation B hZ (integerSiteObject B hZ hC) g := by
  letI : IsAffine (integerSiteObject B hZ hC).left.1 :=
    (inferInstance : IsAffine (Spec (CommRingCat.of ℂ)))
  exact (complexChart B hZ hC g).presentation hg

namespace Presentation

variable (P : Presentation B hZ S g)

abbrev groupoid := Space.representedGroupoidScheme P.s P.t P.composition P.laws

abbrev realization := Space.representedRealization P.s P.t P.composition P.laws

/-- Classify test families using the very quotient equivalence stored in this presentation. -/
def familyChart : FamilyChart B hZ S g where
  U := P.U
  toStable :=
    ((Stack.schemeFibredCategoryEquivalence B S.left.1 S.left.2 P.U).functor.comp
      (Stack.quotientStackProjection P.realization)).comp P.presents.toBasedEquivalence.functor

abbrev divisor := P.familyChart.divisor

theorem divisor_reduced : IsReduced P.divisor.subscheme := P.familyChart.divisor_reduced

theorem smoothComplement (hg : 2 ≤ g) (T : BigFppfOver B S.left.1 S.left.2) (a : T ⟶ P.U) :
    (∀ x : T.left.1, a.left.hom x ∉ P.divisor.support) ↔
      IsSmoothH0FamilyOfFibreGenus B hZ g
        (P.presents.hom.functor.obj
          ((Stack.quotientStackProjection P.realization).obj ⟨T, ⟨a⟩⟩)).y.obj :=
  P.familyChart.smoothComplement hg a

/-- Source and target classify isomorphic families on the scheme of arrows. Evaluating
the quotient's canonical 2-cell gives the vertical morphism on the identity section of R. -/
theorem invariant : Stacks.Groupoids.IsInvariantClosedSubscheme P.groupoid P.divisor := by
  let K := P.familyChart
  let Q := Stack.quotientStack P.realization
  let p := (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val.p
  let z : (Stack.fibredCategory B S.left.1 S.left.2 P.realization.arrows.obj).val.obj :=
    ⟨P.R, ⟨𝟙 P.R⟩⟩
  let α := Stack.quotientStackTwoArrow P.realization
  let arrow (s t : P.R ⟶ P.U) : Prop :=
    ∃ m : K.toStable.toFunctor.obj (Over.mk s) ⟶ K.toStable.toFunctor.obj (Over.mk t),
      p.IsHomLift (𝟙 P.R) m
  have h : arrow ((𝟙 P.R) ≫ P.s) ((𝟙 P.R) ≫ P.t) := by
    refine ⟨P.presents.hom.functor.map (α.app z), ?_⟩
    exact (Functor.isHomLift_map_iff_of_comp_eq Q.p p P.presents.hom.functor P.presents.hom.w
      (𝟙 P.R) (α.app z)).2 (α.isHomLift' z)
  have h' : arrow P.s P.t := by simpa only [Category.id_comp] using h
  obtain ⟨m, hm⟩ := h'
  exact (@FamilyChart.boundary_agrees B hZ S g K P.R P.s P.t
    P.etaleSource P.etaleTarget m hm).symm

/-- Supply the two remaining local geometry facts to use this presentation with the
existing boundary-complex API. The divisor, quotient, invariance and smooth complement
are fixed by the construction above. -/
def toBoundaryAtlas (hg : 2 ≤ g) (hN : IsLocallyNoetherian P.groupoid.objects.left)
    (hD : @Stacks.Divisors.IsNormalCrossingsDivisor _ hN P.divisor) :
    Moduli.CGP.DeltaG.StableCurveBoundaryAtlas B hZ S g where
  groupoid := P.groupoid
  objects_in_site := Space.contains_representedGroupoidScheme_objects P.s P.t P.composition P.laws
  arrows_in_site := Space.contains_representedGroupoidScheme_arrows P.s P.t P.composition P.laws
  pairs_in_site := Space.contains_representedGroupoidScheme_pullback P.s P.t P.composition P.laws
  locallyNoetherian := hN
  etaleSource := P.etaleSource
  etaleTarget := P.etaleTarget
  divisor := P.divisor
  normalCrossings := hD
  invariant := P.invariant
  presents := P.presents
  smoothComplement := P.smoothComplement hg

end Presentation

end Moduli.Curves.BoundaryAtlas

end
