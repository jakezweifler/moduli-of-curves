module

public import Moduli.Curves.PointedNodeSmoothing
public import Moduli.Curves.PointedFamilyBoundary
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
public import StacksFrontier.AlgebraicGeometry.Etale.NormalCrossings.Defs
public import StacksFrontier.RingTheory.RegularLocalRing.SystemOfParametersProduct

/-!
# The boundary atlas of the pointed stable-curve pair over ℂ

For zero marks we transport the unmarked scheme presentation. On a smooth
étale presentation with any number of marks, we classify lifts of the marked
special fibre and prove that the reduced nodal boundary has normal crossings.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary

universe u

section Discriminant

variable {B : BigFppfSite.{u}} {hZ : B.Contains integerBase} {n : ℕ}

attribute [local instance] Space.pointTopology

/-- The reduced singular-fibre locus on the base of a pointed family. -/
def reducedDiscriminant (X : Pointed.Family B hZ n) : X.curve.base.left.1.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (smoothOpen X).compl

theorem reducedDiscriminant_isReduced (X : Pointed.Family B hZ n) :
    IsReduced (reducedDiscriminant X).subscheme :=
  Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _

/-- On étale overlaps the reduced discriminants agree as ideal sheaves. -/
theorem reducedDiscriminant_comap {X Y : Pointed.Family B hZ n} (a : X ⟶ Y)
    [Etale a.val.baseMap.left.hom] :
    (reducedDiscriminant Y).comap a.val.baseMap.left.hom = reducedDiscriminant X := by
  apply Scheme.IdealSheafData.comap_vanishingIdeal_of_etale
  ext x
  apply not_congr
  change (Space.schemePointsHomeomorph B integerBase hZ X.curve.base).symm x ∈
    CurveFamily.smoothBaseLocus B hZ X.curve ↔
    (Space.schemePointsHomeomorph B integerBase hZ Y.curve.base).symm
      ((BigFppfOver.toScheme B integerBase hZ).map a.val.baseMap x) ∈
      CurveFamily.smoothBaseLocus B hZ Y.curve
  rw [← Space.schemePointsHomeomorph_symm_naturality B integerBase hZ a.val.baseMap x]
  exact (Set.ext_iff.mp (CurveFamily.preimage_smoothBaseLocus B hZ a.val) _).symm

end Discriminant

structure Atlas (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (S : BigFppfOver B integerBase hZ) (g n : ℕ) where
  groupoid : Stacks.Groupoids.GroupoidScheme S.left.1
  objects_in_site : B.Contains groupoid.objects.left
  arrows_in_site : B.Contains groupoid.arrows.left
  pairs_in_site : B.Contains (pullback groupoid.source groupoid.target).left
  locallyNoetherian : IsLocallyNoetherian groupoid.objects.left
  etaleSource : Etale groupoid.source.left
  etaleTarget : Etale groupoid.target.left
  divisor : groupoid.objects.left.IdealSheafData
  reduced : IsReduced divisor.subscheme
  normalCrossings : @Stacks.Divisors.IsNormalCrossingsDivisor _ locallyNoetherian divisor
  invariant : Stacks.Groupoids.IsInvariantClosedSubscheme groupoid divisor
  presents : StacksRepresentableCFG.EquivalenceOver
    (Stack.quotientStack (groupoid.realization B S.left.2 objects_in_site arrows_in_site
      pairs_in_site)).p (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p
  smoothComplement : ∀ (T : BigFppfOver B S.left.1 S.left.2)
      (a : T ⟶ Space.schemeSiteObject B S.left.2 (X := groupoid.objects) objects_in_site),
    (∀ x : T.left.1, ((BigFppfOver.toScheme B S.left.1 S.left.2).map a) x ∉ divisor.support) ↔
      Pointed.IsSmooth g (presents.hom.functor.obj
        ((Stack.quotientStackProjection (groupoid.realization B S.left.2 objects_in_site
          arrows_in_site pairs_in_site)).obj ⟨T, ⟨a⟩⟩)).y.obj

namespace Atlas

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g n : ℕ} (A : Atlas B hZ S g n)

abbrev chartSite := Space.schemeSiteObject B S.left.2 (X := A.groupoid.objects) A.objects_in_site
abbrev absoluteChart := (Over.map S.hom).obj A.chartSite

/-- Forget the divisor and keep the same presenting groupoid. -/
def presentation : EtalePresentation B hZ S g n where
  groupoid := A.groupoid
  objects_in_site := A.objects_in_site
  arrows_in_site := A.arrows_in_site
  pairs_in_site := A.pairs_in_site
  etaleSource := A.etaleSource
  etaleTarget := A.etaleTarget
  presents := A.presents

/-- Evaluate the universal pointed family at the identity of the atlas. -/
abbrev family : Pointed.Family B hZ n :=
  (A.presents.hom.functor.obj
    ((Stack.quotientStackProjection (A.groupoid.realization B S.left.2 A.objects_in_site
      A.arrows_in_site A.pairs_in_site)).obj ⟨A.chartSite, ⟨𝟙 A.chartSite⟩⟩)).y.obj

theorem family_base : A.family.curve.base = A.absoluteChart := by
  let G := A.groupoid.realization B S.left.2 A.objects_in_site A.arrows_in_site A.pairs_in_site
  let P := Stack.quotientStackProjection G
  let u : (Stack.fibredCategory B S.left.1 S.left.2 G.objects.obj).val.obj :=
    ⟨A.chartSite, ⟨𝟙 A.chartSite⟩⟩
  let z := A.presents.hom.functor.obj (P.obj u)
  calc
    A.family.curve.base = (Pointed.moduliStableCurves B hZ g n).val.p.obj z.y := rfl
    _ = z.base := z.hy
    _ = (Over.map S.hom).obj z.x := z.hx.symm
    _ = _ := congrArg (Over.map S.hom).obj
      ((Functor.congr_obj A.presents.hom.w (P.obj u)).trans (Functor.congr_obj P.w u))

abbrev branchMap :=
  letI := A.locallyNoetherian
  BoundaryComplex.normalizationToAmbient A.divisor

abbrev overlapMap :=
  letI := A.locallyNoetherian
  letI := A.etaleSource
  letI : IsLocallyNoetherian A.groupoid.arrows.left :=
    LocallyOfFiniteType.isLocallyNoetherian A.groupoid.source.left
  BoundaryComplex.normalizationToAmbient (A.divisor.comap A.groupoid.source.left)

abbrev sourceMap : BoundaryComplex.ofNormalization A.overlapMap ⟶
    BoundaryComplex.ofNormalization A.branchMap :=
  letI := A.locallyNoetherian
  letI := A.etaleSource
  letI : IsLocallyNoetherian A.groupoid.arrows.left :=
    LocallyOfFiniteType.isLocallyNoetherian A.groupoid.source.left
  BoundaryComplex.etaleChartMap A.groupoid.source.left A.divisor

abbrev targetMap : BoundaryComplex.ofNormalization A.overlapMap ⟶
    BoundaryComplex.ofNormalization A.branchMap :=
  letI := A.locallyNoetherian
  letI := A.etaleSource
  letI := A.etaleTarget
  letI : IsLocallyNoetherian A.groupoid.arrows.left :=
    LocallyOfFiniteType.isLocallyNoetherian A.groupoid.source.left
  let e := congrArg (fun D : A.groupoid.arrows.left.IdealSheafData =>
    BoundaryComplex.ofNormalization (BoundaryComplex.normalizationToAmbient D)) A.invariant.symm
  eqToHom e ≫ BoundaryComplex.etaleChartMap A.groupoid.target.left A.divisor

/-- The boundary complex of this presentation of the pointed pair. -/
def boundary : SymmetricDeltaComplex.{0} :=
  letI := A.locallyNoetherian
  letI := A.etaleSource
  letI := A.etaleTarget
  BoundaryComplex.ofEtaleGroupoid A.groupoid A.divisor A.normalCrossings A.invariant

theorem boundary_eq_coequalizer : A.boundary = coequalizer A.sourceMap A.targetMap := rfl

/-- A scheme model of the actual chart family, with its given ordered sections. -/
structure CurveModel where
  total : BigFppfOver B integerBase hZ
  projection : total ⟶ A.absoluteChart
  sectionMap : Fin n → (A.absoluteChart ⟶ total)
  section_over : ∀ i, sectionMap i ≫ projection = 𝟙 _
  represents : schemeSpace total ≅ A.family.curve.total
  over_base : represents.hom ≫ A.family.curve.toBase =
    schemeSpaceMap projection ≫ schemeSpaceMap (eqToHom A.family_base.symm)
  marks_agree : ∀ i, schemeSpaceMap (sectionMap i) ≫ represents.hom =
    schemeSpaceMap (eqToHom A.family_base.symm) ≫ A.family.mark i

namespace CurveModel

variable {A} (C : A.CurveModel)

theorem transportSection {C : Type*} [Category* C] {T X V U : C}
    (e : T ≅ X) (b : V ≅ U) (m : V ⟶ X) (f : X ⟶ V) (hm : m ≫ f = 𝟙 V) :
    (b.inv ≫ m ≫ e.inv) ≫ e.hom ≫ f ≫ b.hom = 𝟙 U := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc m f, hm, Category.id_comp, b.inv_hom_id]

theorem cancelLastIso {C : Type*} [Category* C] {W X Y Z : C}
    (f : W ⟶ X) (g : X ⟶ Y) (e : Y ≅ Z) :
    (f ≫ g ≫ e.hom) ≫ e.inv = f ≫ g := by simp

/-- A scheme representing the total space inherits both the projection and all marked sections. -/
def ofSchemeIso (T : BigFppfOver B integerBase hZ) (e : schemeSpace T ≅ A.family.curve.total) :
    A.CurveModel := by
  let F := schemeSpaceFunctor B integerBase hZ
  let b : schemeSpace A.family.curve.base ≅ schemeSpace A.absoluteChart :=
    F.mapIso (eqToIso A.family_base)
  let p : T ⟶ A.absoluteChart := F.preimage (e.hom ≫ A.family.curve.toBase ≫ b.hom)
  let s (i : Fin n) : A.absoluteChart ⟶ T := F.preimage (b.inv ≫ A.family.mark i ≫ e.inv)
  have hp : F.map p = e.hom ≫ A.family.curve.toBase ≫ b.hom := F.map_preimage _
  have hs (i : Fin n) : F.map (s i) = b.inv ≫ A.family.mark i ≫ e.inv := F.map_preimage _
  refine { total := T, projection := p, sectionMap := s, represents := e,
           section_over := ?_, over_base := ?_, marks_agree := ?_ }
  · intro i
    apply F.map_injective
    rw [F.map_comp, F.map_id, hs, hp]
    exact transportSection e b _ _ (A.family.section_comp i)
  · change e.hom ≫ A.family.curve.toBase = F.map p ≫ b.inv
    rw [hp]
    exact (cancelLastIso e.hom A.family.curve.toBase b).symm
  · intro i
    change F.map (s i) ≫ e.hom = b.inv ≫ A.family.mark i
    rw [hs]
    exact cancelLastIso b.inv (A.family.mark i) e.symm

abbrev π : C.total.left.1 ⟶ A.groupoid.objects.left :=
  (BigFppfOver.toScheme B integerBase hZ).map C.projection

abbrev mark (i : Fin n) : A.groupoid.objects.left ⟶ C.total.left.1 :=
  (BigFppfOver.toScheme B integerBase hZ).map (C.sectionMap i)

@[reassoc (attr := simp)] theorem mark_over (i : Fin n) : C.mark i ≫ C.π = 𝟙 _ := by
  let F := BigFppfOver.toScheme B integerBase hZ
  exact (F.map_comp (C.sectionMap i) C.projection).symm.trans
    ((congrArg F.map (C.section_over i)).trans (F.map_id _))

end CurveModel
end Atlas

section BoundaryParameters

open TopologicalSpace

/-- Independent branch parameters imply both the Cartier and the normal-crossings conditions. -/
theorem normalCrossings_of_boundaryParameters {X : Scheme.{u}} [IsLocallyNoetherian X]
    {D : X.IdealSheafData} (h : HasBoundaryParameters D) :
    Stacks.Divisors.IsNormalCrossingsDivisor D := by
  have hCartier : Stacks.Divisors.IsEffectiveCartierDivisor D := by
    apply isEffectiveCartierDivisor_of_stalk_regular_principal
    intro x hx
    obtain ⟨hreg, t, r, ht, hgen, _, _, heq⟩ := h x hx
    let _ := hreg
    exact ⟨(t.take r).prod, isRegular_iff_mem_nonZeroDivisors.mpr
      (IsRegularLocalRing.mem_nonZeroDivisors_prod_take_of_ofList_eq_maximalIdeal ht hgen r), heq⟩
  have hStrict : Stacks.Divisors.IsStrictNormalCrossingsDivisor D := by
    refine ⟨hCartier, fun y => ?_⟩
    have hy : D.subschemeι y ∈ D.support :=
      (Scheme.IdealSheafData.range_subschemeι (I := D)).le ⟨y, rfl⟩
    obtain ⟨hreg, t, r, ht, hgen, hr, hlen, heq⟩ := h _ hy
    refine ⟨hreg, t, r, ht, hgen, hr, hlen, ?_⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (D.subschemeι y)) isOpen_univ
    rw [← stalk_ker_eq_of_affine_target D.subschemeι y U hU hyU, D.ker_subschemeι]
    exact heq
  refine ⟨hCartier, fun y => ⟨X, 𝟙 X, inferInstance, inferInstance, ⟨D.subschemeι y, rfl⟩, ?_⟩⟩
  simpa only [Scheme.IdealSheafData.comap_id] using hStrict

end BoundaryParameters

namespace EtalePresentation

open TopologicalSpace
attribute [local instance] Space.pointTopology

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g n : ℕ} (P : EtalePresentation B hZ S g n)

theorem testBaseIso_naturality {z w : Over P.U} (k : z ⟶ w) :
    (P.testBaseIso z).inv ≫ (P.families.map k).baseMap.left.hom =
      k.left.left.hom ≫ (P.testBaseIso w).inv := by
  let L := BigFppfOver.toScheme B integerBase hZ
  change L.map (eqToHom (Functor.congr_obj P.family_over z).symm) ≫ L.map ((curvesProjectionOver B hZ).map (P.families.map k)) =
    L.map ((Over.map S.hom).map k.left) ≫ L.map (eqToHom (Functor.congr_obj P.family_over w).symm)
  rw [← L.map_comp, ← L.map_comp]
  apply congrArg L.map
  have h := Functor.congr_hom P.family_over k
  change (curvesProjectionOver B hZ).map (P.families.map k) = _ at h
  rw [h]
  simp

theorem mem_smoothOpen_of_map {X Y : Pointed.Family B hZ n} (k : X.curve ⟶ Y.curve)
    (x : X.curve.base.left.1) :
    k.baseMap.left.hom x ∈ PointedBoundary.smoothOpen Y ↔ x ∈ PointedBoundary.smoothOpen X := by
  change (Space.schemePointsHomeomorph B integerBase hZ Y.curve.base).symm
    ((BigFppfOver.toScheme B integerBase hZ).map k.baseMap x) ∈
      CurveFamily.smoothBaseLocus B hZ Y.curve ↔ _
  rw [← Space.schemePointsHomeomorph_symm_naturality B integerBase hZ k.baseMap x]
  exact Set.ext_iff.mp (CurveFamily.preimage_smoothBaseLocus B hZ k) _

theorem forall_mem_smoothOpen (X : Pointed.Family B hZ n) :
    (∀ x : X.curve.base.left.1, x ∈ PointedBoundary.smoothOpen X) ↔
      IsSmoothFamily B hZ X.curve := by
  rw [isSmoothFamily_iff_smoothBaseLocus_eq_univ, Set.eq_univ_iff_forall]
  let e := Space.schemePointsHomeomorph B integerBase hZ X.curve.base
  refine ⟨fun h z => ?_, fun h x => h (e.symm x)⟩
  have hx := h (e z)
  change e.symm (e z) ∈ CurveFamily.smoothBaseLocus B hZ X.curve at hx
  exact (congrArg (fun t => t ∈ CurveFamily.smoothBaseLocus B hZ X.curve) (e.symm_apply_apply z)).mp hx

theorem mem_testOpen_map {z w : Over P.U} (k : z ⟶ w)
    (x : z.left.left.1) : k.left.left.hom x ∈ P.testOpen w ↔ x ∈ P.testOpen z := by
  have he := congrArg (fun f : z.left.left.1 ⟶ (P.families.obj w).base.left.1 => f x)
    (P.testBaseIso_naturality k)
  change (P.testBaseIso w).inv (k.left.left.hom x) ∈ PointedBoundary.smoothOpen (P.marked w) ↔
    (P.testBaseIso z).inv x ∈ PointedBoundary.smoothOpen (P.marked z)
  rw [← show (P.families.map k).baseMap.left.hom ((P.testBaseIso z).inv x) =
    (P.testBaseIso w).inv (k.left.left.hom x) from he]
  exact mem_smoothOpen_of_map (X := P.marked z) (Y := P.marked w) (P.families.map k) _

theorem outside_divisor (u : P.U.left.1) :
    u ∉ P.divisor.support ↔ u ∈ P.smoothOpen := by
  classical
  change u ∉ ((Scheme.IdealSheafData.vanishingIdeal P.smoothOpen.compl).support :
    Set P.U.left.1) ↔ _
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact not_not

theorem outside_divisor_test {T : BigFppfOver B S.left.1 S.left.2}
    (a : T ⟶ P.U) (x : T.left.1) :
    a.left.hom x ∉ P.divisor.support ↔ x ∈ P.testOpen (Over.mk a) :=
  (P.outside_divisor _).trans
    (P.mem_testOpen_map (Over.homMk a (by simp) : Over.mk a ⟶ Over.mk (𝟙 P.U)) x)

/-- The smooth-complement criterion, also for nonreduced test schemes. -/
theorem smoothComplement (hg : DeltaGN.StableRange g n)
    {T : BigFppfOver B S.left.1 S.left.2} (a : T ⟶ P.U) :
    (∀ x : T.left.1, a.left.hom x ∉ P.divisor.support) ↔
      Pointed.IsSmooth g (P.marked (Over.mk a)) := by
  let z := Over.mk a
  let e := P.testBaseIso z
  have hstable : Pointed.IsStable g (P.marked z) :=
    (P.toStable.toFunctor.obj z).y.property
  rw [Pointed.mem_smooth_iff hg hstable, ← forall_mem_smoothOpen (P.marked z)]
  constructor
  · intro h y
    have hy := (P.outside_divisor_test a (e.hom y)).1 (h _)
    change e.inv (e.hom y) ∈ PointedBoundary.smoothOpen (P.marked z) at hy
    have he : e.inv (e.hom y) = y :=
      congrArg (fun k : (P.marked z).curve.base.left.1 ⟶ (P.marked z).curve.base.left.1 => k y)
        e.hom_inv_id
    rwa [he] at hy
  · intro h x
    exact (P.outside_divisor_test a x).2 (h (e.inv x))

/-- A vertical identification of the two stable families identifies their smooth loci. -/
theorem mem_testOpen_iff_of_lift
    {T : BigFppfOver B S.left.1 S.left.2} {s t : T ⟶ P.U}
    (m : P.toStable.toFunctor.obj (Over.mk s) ⟶ P.toStable.toFunctor.obj (Over.mk t))
    (hm : (StablePair.restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p.IsHomLift
      (𝟙 T) m) (x : T.left.1) :
    x ∈ P.testOpen (Over.mk s) ↔ x ∈ P.testOpen (Over.mk t) := by
  let proj := (StablePair.restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p
  let F := Pointed.familyOver S g n
  let L := BigFppfOver.toScheme B integerBase hZ
  let := hm
  have hb := IsHomLift.fac' proj (𝟙 T) m
  have hf := Functor.congr_hom (official_family_over S g n) m
  change (curvesProjectionOver B hZ).map (F.map m) = _ at hf
  have h : (P.testBaseIso (Over.mk s)).inv ≫ (F.map m).baseMap.left.hom =
      (P.testBaseIso (Over.mk t)).inv := by
    change L.map (eqToHom (Functor.congr_obj P.family_over (Over.mk s)).symm) ≫ L.map ((curvesProjectionOver B hZ).map (F.map m)) =
      L.map (eqToHom (Functor.congr_obj P.family_over (Over.mk t)).symm)
    rw [← L.map_comp]
    apply congrArg L.map
    rw [hf]
    simp only [Functor.comp_map]
    rw [hb]
    simp [eqToHom_map]
  have hx : (F.map m).baseMap.left.hom ((P.testBaseIso (Over.mk s)).inv x) =
      (P.testBaseIso (Over.mk t)).inv x :=
    congrArg (fun f : T.left.1 ⟶ (P.families.obj (Over.mk t)).base.left.1 => f x) h
  change (P.testBaseIso (Over.mk s)).inv x ∈ PointedBoundary.smoothOpen (P.marked (Over.mk s)) ↔
    (P.testBaseIso (Over.mk t)).inv x ∈ PointedBoundary.smoothOpen (P.marked (Over.mk t))
  rw [← hx]
  exact (mem_smoothOpen_of_map (X := P.marked (Over.mk s)) (Y := P.marked (Over.mk t)) (F.map m) _).symm

/-- Equality of ideal sheaves on an étale overlap, using its vertical map of families. -/
theorem boundary_agrees
    {T : BigFppfOver B S.left.1 S.left.2} (s t : T ⟶ P.U)
    [Etale s.left.hom] [Etale t.left.hom]
    (m : P.toStable.toFunctor.obj (Over.mk s) ⟶ P.toStable.toFunctor.obj (Over.mk t))
    (hm : (StablePair.restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p.IsHomLift
      (𝟙 T) m) :
    P.divisor.comap s.left.hom = P.divisor.comap t.left.hom := by
  let C : Closeds P.U.left.1 := P.smoothOpen.compl
  let D : Closeds T.left.1 := (P.testOpen (Over.mk s)).compl
  have base {a : T ⟶ P.U} (x : T.left.1) :
      a.left.hom x ∈ P.smoothOpen ↔ x ∈ P.testOpen (Over.mk a) :=
    (P.outside_divisor _).symm.trans (P.outside_divisor_test a x)
  have hs : (D : Set T.left.1) = s.left.hom.base ⁻¹' (C : Set P.U.left.1) := by
    ext x
    exact not_congr (base (a := s) x).symm
  have ht : (D : Set T.left.1) = t.left.hom.base ⁻¹' (C : Set P.U.left.1) := by
    ext x
    exact not_congr ((P.mem_testOpen_iff_of_lift m hm x).trans (base (a := t) x).symm)
  exact (Scheme.IdealSheafData.comap_vanishingIdeal_of_etale s.left.hom C D hs).trans
    (Scheme.IdealSheafData.comap_vanishingIdeal_of_etale t.left.hom C D ht).symm

/-- Source and target classify isomorphic families on the scheme of arrows. -/
theorem invariant : Stacks.Groupoids.IsInvariantClosedSubscheme P.groupoid P.divisor := by
  let Q := Stack.quotientStack P.realization
  let p := (StablePair.restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p
  let z : (Stack.fibredCategory B S.left.1 S.left.2 P.realization.arrows.obj).val.obj :=
    ⟨P.R, ⟨𝟙 P.R⟩⟩
  let α := Stack.quotientStackTwoArrow P.realization
  let arrow (s t : P.R ⟶ P.U) : Prop :=
    ∃ m : P.toStable.toFunctor.obj (Over.mk s) ⟶ P.toStable.toFunctor.obj (Over.mk t),
      p.IsHomLift (𝟙 P.R) m
  have h : arrow ((𝟙 P.R) ≫ P.source) ((𝟙 P.R) ≫ P.target) := by
    refine ⟨P.presents.hom.functor.map (α.app z), ?_⟩
    exact (Functor.isHomLift_map_iff_of_comp_eq Q.p p P.presents.hom.functor P.presents.hom.w
      (𝟙 P.R) (α.app z)).2 (α.isHomLift' z)
  have h' : arrow P.source P.target := by simpa only [Category.id_comp] using h
  obtain ⟨m, hm⟩ := h'
  let _ : Etale P.source.left.hom := P.etaleSource
  let _ : Etale P.target.left.hom := P.etaleTarget
  exact (P.boundary_agrees P.source P.target m hm).symm

/-- Equip the presentation with the reduced complement of the smooth locus. -/
def toAtlas (hg : DeltaGN.StableRange g n) (hN : IsLocallyNoetherian P.groupoid.objects.left)
    (hD : @Stacks.Divisors.IsNormalCrossingsDivisor _ hN P.divisor) : Atlas B hZ S g n where
  groupoid := P.groupoid
  objects_in_site := P.objects_in_site
  arrows_in_site := P.arrows_in_site
  pairs_in_site := P.pairs_in_site
  locallyNoetherian := hN
  etaleSource := P.etaleSource
  etaleTarget := P.etaleTarget
  divisor := P.divisor
  reduced := P.divisor_reduced
  normalCrossings := hD
  invariant := P.invariant
  presents := P.presents
  smoothComplement _ a := P.smoothComplement hg a

/-- Once the versal family is represented, we obtain the atlas and its scheme model. -/
theorem exists_chart_of_presentation (hg : DeltaGN.StableRange g n)
    (hN : IsLocallyNoetherian P.groupoid.objects.left)
    (hD : @Stacks.Divisors.IsNormalCrossingsDivisor _ hN P.divisor)
    (T : BigFppfOver B integerBase hZ)
    (e : schemeSpace T ≅ (P.marked (Over.mk (𝟙 P.U))).curve.total) :
    Nonempty (Σ A : Atlas B hZ S g n, A.CurveModel) := by
  let A := P.toAtlas hg hN hD
  exact ⟨⟨A, Atlas.CurveModel.ofSchemeIso (A := A) T e⟩⟩

end EtalePresentation

namespace EtalePresentation

open Moduli.Curves.PointedFamilyBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g n : ℕ}

/-- The stable pointed object classified by the identity of the atlas. -/
abbrev chartObject (P : EtalePresentation B hZ S g n) : StableObject B hZ g n :=
  (P.toStable.toFunctor.obj (Over.mk (𝟙 P.U))).y

open Stacks Moduli.Curves.LocalBranches Moduli.CGP.DeltaG

/-- Extract an étale scheme groupoid from a smooth separated DM model over the
base and an equivalence with the pointed category. Both the atlas scheme and
its scheme of arrows are obtained from the stack theorems. -/
theorem exists_smooth_presentation_of_separatedDM
    (X : Stack.AlgebraicStacks.{0, 1} B S.left.1 S.left.2)
    (dm : Stack.IsDeligneMumfordStack.{0, 1} B S.left.1 S.left.2 X.val.val)
    (sep : Stack.IsSeparatedOver B S.left.1 S.left.2 X)
    (smooth : Stack.AlgebraicStacks.IsSmooth B S.left.1 S.left.2
      (Stack.structureMorphism B S.left.1 S.left.2 X))
    (families : StacksRepresentableCFG.EquivalenceOver X.val.val.p
      (StablePair.restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p) :
    ∃ P : EtalePresentation B hZ S g n, Smooth P.groupoid.objects.hom := by
  obtain ⟨U, p, he, hsurj⟩ := Stack.exists_etalePresentation_of_isDeligneMumfordStack
    B S.left.1 S.left.2 (𝒜 := X.val) dm
  let f : Stack.schemeStack.{0, 1} B S.left.1 S.left.2 U ⟶ X :=
    Bicategory.InducedBicategory.mkHom p
  have hdm := Stack.AlgebraicStacks.isDMOver_of_isAbsolutelyDM B S.left.1 S.left.2
    B.contains_terminal X (Stack.isAbsolutelyDM_of_isDeligneMumfordStack
      B S.left.1 S.left.2 B.contains_terminal X dm)
  have hq := Stack.AlgebraicStacks.isQuasiDM_of_isDM B S.left.1 S.left.2 hdm
  obtain ⟨R, ⟨repR⟩⟩ := Stack.EtaleLocalStructure.exists_representation_relation f hq
    (fun V y hy F hF hv => (sep V y hy F hF hv).1)
  have hrel := Stack.isRelativelySmooth_of_isRelativelyEtale B S.left.1 S.left.2 p he
  have : (Stack.spaceProperty B S.left.1 S.left.2
      (fun _ _ m => Space.IsSmooth B S.left.1 S.left.2 m)).IsStableUnderBaseChange :=
    Space.isSmooth_isStableUnderBaseChange B S.left.1 S.left.2
  have : (Space.smoothMorphismProperty B S.left.1 S.left.2).IsLocalAtTarget
      (Space.Topology.fppf.precoverage.{0, 0} B S.left.1 S.left.2) :=
    Space.smooth_isLocalAtTarget_fppf B S.left.1 S.left.2
  have hf : Stack.AlgebraicStacks.IsSmooth B S.left.1 S.left.2 f :=
    Stack.hasPropertyOnSomeSmoothDiagram_of_hasRelativeProperty.{0, 1, 0} B S.left.1 S.left.2
      (fun _ _ m => Space.IsSmooth B S.left.1 S.left.2 m) X.property p hrel.1 hrel.2
  have hcomp := Stack.AlgebraicStacks.isSmooth_comp B S.left.1 S.left.2 f
    (Stack.structureMorphism B S.left.1 S.left.2 X) hf smooth
  rw [Stack.comp_structureMorphism] at hcomp
  have hU := (Stack.isSmooth_structureMorphism_schemeStack_iff.{0, 1} B S.left.1 S.left.2 U).mp hcomp
  let 𝒰 := Stack.schemeFibredCategory B S.left.1 S.left.2 U
  let Uₛ : AlgebraicSpaces B S.left.1 S.left.2 :=
    ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S.left.1 S.left.2 U⟩
  let Rₛ : AlgebraicSpaces B S.left.1 S.left.2 :=
    ⟨yoneda.obj R, isAlgebraicSpace_yoneda B S.left.1 S.left.2 R⟩
  let eU : StacksRepresentableCFG.EquivalenceOver
      𝒰.val.p (presheafOfCategories (Uₛ.obj ⋙ typeToCat)).p :=
    PresheafOfCategories.sliceElementsEquivalenceOver U
  let eR : StacksRepresentableCFG.EquivalenceOver
      (Stack.SelfIntersection.relation B S.left.1 S.left.2 𝒰 X.val p.hom).val.p
      (presheafOfCategories (Rₛ.obj ⋙ typeToCat)).p := repR
  obtain ⟨e, _⟩ := Stack.SelfIntersection.exists_equivalenceOver_canonicalMap_of_isSmooth
    (f := p) eU eR X.property
    (Stack.isRelativelySmooth_of_isRelativelyEtale B S.left.1 S.left.2 p he).2
    ((Stack.isSurjectiveOnObjects_iff_isRelativelySurjective.{0, 0, 1, 0} B S.left.1 S.left.2 p he.1).1 hsurj)
  obtain ⟨s, t, c, law, hs, ht, hG⟩ := Stack.exists_representedGroupoid_eq_ofComposable
    B S.left.1 S.left.2 (Stack.SelfIntersection.relationSourceMap eU eR)
    (Stack.SelfIntersection.relationTargetMap eU eR)
    (Stack.SelfIntersection.compositionLaw eU eR (Stack.SelfIntersection.isFiberedInSetoids_source eU))
    (Stack.SelfIntersection.nonempty_pointwiseGroupoid eU eR
      (Stack.SelfIntersection.isFiberedInSetoids_source eU))
  have es : Etale s.left.hom := (Space.isEtale_yoneda_map_iff B S.left.1 S.left.2 s).1 (by
    rw [hs]
    exact Stack.SelfIntersection.prop_relationSource B S.left.1 S.left.2 𝒰 X.val p Uₛ Rₛ
      eU eR (Space.etaleMorphisms B S.left.1 S.left.2) he.1 he.2)
  have et : Etale t.left.hom := (Space.isEtale_yoneda_map_iff B S.left.1 S.left.2 t).1 (by
    rw [ht]
    exact Stack.SelfIntersection.prop_relationTarget B S.left.1 S.left.2 𝒰 X.val p Uₛ Rₛ
      eU eR (Space.etaleMorphisms B S.left.1 S.left.2) he.1 he.2)
  have e' : StacksRepresentableCFG.EquivalenceOver
      (Stack.quotientStack (Stack.representedGroupoid B S.left.1 S.left.2 s t c law)).p
      X.val.val.p := by
    rw [hG]
    exact e
  let i := GroupoidInAlgebraicSpaces.Iso.mk' (Space.representedRealizationHom s t c law)
    (𝟙 (yoneda.obj U)) (𝟙 (yoneda.obj R))
    (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  obtain ⟨q⟩ := Stack.nonempty_equivalenceOver_quotientStack_of_iso i
  let P : EtalePresentation B hZ S g n := {
    groupoid := Space.representedGroupoidScheme s t c law
    objects_in_site := Space.contains_representedGroupoidScheme_objects s t c law
    arrows_in_site := Space.contains_representedGroupoidScheme_arrows s t c law
    pairs_in_site := Space.contains_representedGroupoidScheme_pullback s t c law
    etaleSource := es
    etaleTarget := et
    presents := (q.trans e').trans families }
  exact ⟨P, hU⟩

/-- An étale scheme groupoid lifts an object of the pointed stack together with
its specified identification over the closed fibre. -/
theorem liftStableFamily (P : EtalePresentation B hZ S g n)
    {T T' : BigFppfOver B S.left.1 S.left.2} (i : T ⟶ T')
    [IsAffine T.left.1] [IsAffine T'.left.1] (hi : Stacks.Thickenings.IsFirstOrderThickening i.left.hom) :
    LocalBranches.LiftsFamiliesAlong (Over.forget P.U)
      (StablePair.restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p
      P.toStable.toFunctor i := by
  let G := P.realization
  let _ : Etale P.source.left.hom := P.etaleSource
  let _ : Etale P.target.left.hom := P.etaleTarget
  let _ := P.etaleSource
  let _ := P.etaleTarget
  have hG : GroupoidInAlgebraicSpaces.IsSmooth B S.left.1 S.left.2 G :=
    ⟨(Space.isSmooth_yoneda_map_iff B S.left.1 S.left.2 P.source).mpr
       (inferInstanceAs (Smooth P.source.left.hom)),
     (Space.isSmooth_yoneda_map_iff B S.left.1 S.left.2 P.target).mpr
       (inferInstanceAs (Smooth P.target.left.hom))⟩
  let H := Stack.quotientStackProjectionHom G
  let up := Stack.objectSpaceLiftUp G
  let eUp := StacksRepresentableCFG.equivalenceOverOfIsEquivalence
    (Stack.fibredCategory B S.left.1 S.left.2 G.objects.obj).property
    (Stack.liftedObjectSpace G).property up.toFunctor up.w inferInstance
  let eU := (PresheafOfCategories.sliceElementsEquivalenceOver P.U).trans
    (Stack.spaceEquivalenceOver B S.left.1 S.left.2 (yoneda.obj P.U)).symm
  have hLift := LocalBranches.liftsFamilies_of_relativelySmooth H
    (Stack.QuotientAtlas.isRelativelySmooth hG) i hi
  have hSmall := LocalBranches.liftsFamilies_precomp eUp H.hom.w hLift
  have hSmallBase : (eUp.hom.functor ⋙ H.hom.toFunctor) ⋙ (Stack.quotientStack G).p =
      (Stack.fibredCategory B S.left.1 S.left.2 G.objects.obj).val.p := by
    rw [Functor.assoc, H.hom.w, eUp.hom.w]
  exact LocalBranches.liftsFamilies_postcomp P.presents
    (LocalBranches.liftsFamilies_precomp eU hSmallBase hSmall)

/-- Pulling the atlas divisor to the actual base of the classified family gives
its reduced discriminant as an ideal sheaf. -/
theorem divisor_on_family (P : EtalePresentation B hZ S g n) :
    P.divisor.comap (P.testBaseIso (Over.mk (𝟙 P.U))).hom =
      discriminant P.chartObject := by
  let e := P.testBaseIso (Over.mk (𝟙 P.U))
  apply Scheme.IdealSheafData.comap_vanishingIdeal_of_etale
  ext x
  change (x ∉ smoothFibres P.chartObject) ↔ e.inv (e.hom x) ∉ smoothFibres P.chartObject
  have he : e.inv (e.hom x) = x :=
    congrArg (fun f : (family P.chartObject).curve.base.left.1 ⟶
      (family P.chartObject).curve.base.left.1 => f x) e.hom_inv_id
  rw [he]

/-- Every point of this groupoid has a scheme model with its actual ordered marks. -/
theorem model_through (P : EtalePresentation B hZ S g n) (u : P.U.left.1) :
    ∃ (Q : Model P.chartObject) (v : Q.base.left.1),
      (Q.toBase.left.hom ≫ (P.testBaseIso (Over.mk (𝟙 P.U))).hom) v = u := by
  let e := P.testBaseIso (Over.mk (𝟙 P.U))
  obtain ⟨Q, v, hv⟩ := exists_model P.chartObject (e.inv u)
  refine ⟨Q, v, ?_⟩
  change e.hom (Q.toBase.left.hom v) = u
  rw [hv, ← Scheme.Hom.comp_apply, Iso.inv_hom_id] ; rfl

/-- In a scheme model of the atlas family, membership in the actual atlas
divisor is equivalent to having a node in the fibre. -/
theorem node_image (P : EtalePresentation B hZ S g n)
    [IsLocallyNoetherian P.U.left.1] (Q : Model P.chartObject) :
    let e := P.testBaseIso (Over.mk (𝟙 P.U))
    ((P.divisor.comap (Q.toBase.left.hom ≫ e.hom)).support : Set Q.base.left.1) =
      Set.range (LocalBranches.singularMap Q.π) := by
  let e : (family P.chartObject).curve.base.left.1 ≅ P.U.left.1 :=
    P.testBaseIso (Over.mk (𝟙 P.U))
  let _ : IsLocallyNoetherian (family P.chartObject).curve.base.left.1 :=
    @LocallyOfFiniteType.isLocallyNoetherian _ P.U.left.1 e.hom
      inferInstance ‹IsLocallyNoetherian P.U.left.1›
  change ((P.divisor.comap (Q.toBase.left.hom ≫
    (P.testBaseIso (Over.mk (𝟙 P.U))).hom)).support : Set Q.base.left.1) = _
  rw [Scheme.IdealSheafData.comap_comp, P.divisor_on_family]
  exact Q.boundary_support

/-- Lift a deformation of the whole special fibre, with every ordered section,
through the chart and the étale scheme model. The final equality fixes its special-fibre map. -/
private theorem liftCurveDeformation
    {hC : B.Contains (Spec (CommRingCat.of ℂ))}
    (P : EtalePresentation B hZ (DeltaG.complexBaseObject B hZ hC) g n)
    (Q : Model P.chartObject)
    {k : Type} [Field k] [IsAlgClosed k] (hk : B.Contains (Spec (.of k)))
    (x : Spec (.of k) ⟶ Q.base.left.1)
    (V : BigFppfOver B integerBase hZ) (v : V ⟶ (Q.fieldPointAt hk x).siteObject)
    (m : yoneda.obj V ⟶ (family P.chartObject).curve.total.obj)
    (sq : IsPullback m (yoneda.map v) (family P.chartObject).curve.toBase.hom
      (yonedaEquiv.symm (Q.fieldPointAt hk x).value))
    (q : V ⟶ Q.curve) (hcart : IsPullback q.left.hom v.left.hom Q.π x) [IsProper v.left.hom]
    (s : (Deformation.Examples.schemeDeformationCategoryProjection
      (Λ := k) (k := k) (Over.mk v.left.hom)).Fiber (tangentBase k)) :
    ∃ (a : Spec (.of (DualNumber k)) ⟶ Q.base.left.1) (b : s.1.scheme ⟶ Q.curve.left.1),
      Spec.map (CommRingCat.ofHom (NodeDiscriminant.reduction k)) ≫ a = x ∧
      IsPullback b (tangentFamilyMap s) Q.π a ∧ s.1.specialMap ≫ b = q.left.hom := by
  let S := DeltaG.complexBaseObject B hZ hC
  let U := (family P.chartObject).curve
  let toAtlas := Q.toBase.left.hom ≫ (P.testBaseIso (Over.mk (𝟙 P.U))).hom
  let L := BigFppfOver.toScheme B integerBase hZ
  let base := Over.map S.hom
  let Y := Pointed.moduliStableCurves B hZ g n
  let p := Y.val.p
  let T : BigFppfOver B S.left.1 S.left.2 := Over.mk
    (ObjectProperty.homMk ((x ≫ toAtlas) ≫ P.U.hom.hom) : B.obj hk ⟶ S.left)
  let t : T ⟶ P.U := Over.homMk (ObjectProperty.homMk (x ≫ toAtlas)) rfl
  let red := Spec.map (CommRingCat.ofHom (NodeDiscriminant.reduction k))
  let pr := Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))
  let e := tangentSpecIso s.1.base s.2
  have hA := Deformation.Examples.contains_baseSpec B hk s.1.base
  have hD : B.Contains (Spec (.of (DualNumber k))) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact e.inv hA
  let T' : BigFppfOver B S.left.1 S.left.2 := Over.mk
    (ObjectProperty.homMk (pr ≫ T.hom.hom) : B.obj hD ⟶ S.left)
  let i : T ⟶ T' := Over.homMk (ObjectProperty.homMk red) (ObjectProperty.hom_ext _ (by
    change red ≫ pr ≫ T.hom.hom = T.hom.hom
    rw [← Category.assoc, dualSpec_section, Category.id_comp]))
  let B₀ := base.obj T
  let B₁ := base.obj T'
  let _ : IsProper (Over.mk v.left.hom : Over (Spec (.of k))).hom :=
    ‹IsProper v.left.hom›
  let E := integerSiteObject B hZ (s.1.contains_scheme B hk)
  let f₀ : V ⟶ B₀ := integerOverMap v.left.hom
  let f₁ : E ⟶ B₁ := integerOverMap (tangentFamilyMap s)
  let j : V ⟶ E := integerOverMap s.1.specialMap
  let kx : B₀ ⟶ Q.base := integerOverMap x
  have hd : topologicalKrullDim V.left.1 = 1 :=
    (CurveFamily.fibre_standing_of_isPrestableCurveFamily (prestable P.chartObject) sq).2.2.1
  have hflat₀ : Flat v.left.hom :=
    MorphismProperty.of_isPullback (P := @Flat) hcart
      (AlgebraicGeometry.flat Q.nodal.1.1)
  have hfp₀ : LocallyOfFinitePresentation v.left.hom :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      hcart Q.locallyFP
  let _ : LocallyOfFinitePresentation f₀.left.hom := hfp₀
  let _ : LocallyOfFinitePresentation
      (Over.mk v.left.hom : Over (Spec (.of k))).hom := hfp₀
  let C₀ := curveFamilyOfProperFlatMorphism B hZ f₀ hflat₀
    ‹IsProper v.left.hom› hfp₀ hd.le
  let _ : Flat s.1.toBase := s.1.flat
  let _ : IsProper s.1.toBase := s.1.isProper_toBase
  let _ : LocallyOfFinitePresentation s.1.toBase :=
    s.1.locallyOfFinitePresentation_toBase
  have hflat : Flat (tangentFamilyMap s) := by rw [tangentFamilyMap_eq]; infer_instance
  have hprop : IsProper (tangentFamilyMap s) := by rw [tangentFamilyMap_eq]; infer_instance
  have hfp : LocallyOfFinitePresentation (tangentFamilyMap s) := by rw [tangentFamilyMap_eq]; infer_instance
  let C₁ := curveFamilyOfProperFlatMorphism B hZ f₁ hflat hprop hfp
    (s.1.topologicalKrullDim_scheme.trans_le hd.le)
  have sch0 : IsPullback q f₀ Q.projection kx := IsPullback.of_map_of_faithful L hcart
  have sch1 : IsPullback j f₀ f₁ (base.map i) :=
    IsPullback.of_map_of_faithful L (tangentFamilyMap_specialCartesian s)
  let toChart : C₀ ⟶ U :=
    { baseMap := kx ≫ Q.toBase
      totalMap := schemeSpaceMap q ≫ Q.toCurve
      cartesian := by
        change IsPullback _ (schemeSpaceMap f₀) _ (schemeSpaceMap (kx ≫ Q.toBase))
        rw [schemeSpaceMap_comp]
        exact (isPullback_schemeSpaceMap sch0).paste_horiz Q.square }
  let spec : C₀ ⟶ C₁ :=
    { baseMap := base.map i, totalMap := schemeSpaceMap j
      cartesian := isPullback_schemeSpaceMap sch1 }
  let σ (r : Fin n) : B₀ ⟶ V :=
    sch0.lift (kx ≫ Q.mark r) (𝟙 _) (by simp only
      [Category.assoc, Q.mark_over, Category.comp_id, Category.id_comp])
  have σq (r : Fin n) : σ r ≫ q = kx ≫ Q.mark r := sch0.lift_fst _ _ _
  have σv (r : Fin n) : σ r ≫ f₀ = 𝟙 _ := sch0.lift_snd _ _ _
  let X₀ : Pointed.Family B hZ n :=
    ⟨C₀, fun r => schemeSpaceMap (σ r), fun r => by
      change schemeSpaceMap (σ r) ≫ schemeSpaceMap f₀ = 𝟙 _
      exact ((schemeSpaceFunctor B integerBase hZ).map_comp _ _).symm.trans
        ((congrArg (schemeSpaceFunctor B integerBase hZ).map (σv r)).trans
          ((schemeSpaceFunctor B integerBase hZ).map_id _))⟩
  let chartMap : X₀ ⟶ family P.chartObject := ⟨toChart, fun r => by
    change schemeSpaceMap (σ r) ≫ schemeSpaceMap q ≫ Q.toCurve =
      schemeSpaceMap (kx ≫ Q.toBase) ≫ (family P.chartObject).mark r
    rw [← Category.assoc, ← schemeSpaceMap_comp, σq, schemeSpaceMap_comp,
      Category.assoc, Q.mark_toCurve, schemeSpaceMap_comp, Category.assoc]⟩
  have hX₀ := Pointed.stable_of_hom chartMap P.chartObject.property
  have hred := dualSpec_firstOrder k
  let : IsAffine B₀.left.1 := inferInstanceAs (IsAffine (Spec (.of k)))
  let : IsAffine B₁.left.1 := inferInstanceAs (IsAffine (Spec (.of (DualNumber k))))
  let : LocallyOfFinitePresentation f₁.left.hom := hfp
  let : IsClosedImmersion j.left.hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (tangentFamilyMap_specialCartesian s).flip hred.isThickening.1
  let ι := (base.map i).left.hom
  let σj (r : Fin n) := (σ r ≫ j).left.hom
  have lift_over (r : Fin n) : σj r ≫ f₁.left.hom = ι ≫ 𝟙 _ := by
    have hr : (σ r ≫ j) ≫ f₁ = base.map i := by
      rw [Category.assoc, sch1.w, ← Category.assoc, σv, Category.id_comp]
    exact (congrArg (fun u : B₀ ⟶ B₁ => u.left.hom) hr).trans
      (Category.comp_id ι).symm
  have marks₀ := (represented_marks_iff f₀ σ).mp hX₀.1
  have inj (x : B₀.left.1) : Function.Injective (fun r => σj r x) :=
    j.left.hom.isClosedEmbedding.injective.comp (marks₀ x).1
  have sm (r : Fin n) (x : B₀.left.1) : σj r x ∈ f₁.left.hom.smoothLocus := by
    have sq' : IsPullback j.left.hom f₀.left.hom f₁.left.hom ι :=
      tangentFamilyMap_specialCartesian s
    have hx := (marks₀ x).2 r
    rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq' (Or.inl hflat)] at hx
    exact hx
  obtain ⟨τ, hOver, restricts, smooth, distinct⟩ :=
    lift_smooth_marks f₁.left.hom ι hred (𝟙 _) σj lift_over sm inj
  let τ' (r : Fin n) : B₁ ⟶ E := integerOverMap (τ r)
  have τv (r : Fin n) : τ' r ≫ f₁ = 𝟙 B₁ := L.map_injective (hOver r)
  have specializes (r : Fin n) : base.map i ≫ τ' r = σ r ≫ j :=
    L.map_injective (restricts r)
  let X₁ : Pointed.Family B hZ n :=
    ⟨C₁, fun r => schemeSpaceMap (τ' r), fun r => by
      change schemeSpaceMap (τ' r) ≫ schemeSpaceMap f₁ = 𝟙 _
      exact ((schemeSpaceFunctor B integerBase hZ).map_comp _ _).symm.trans
        ((congrArg (schemeSpaceFunctor B integerBase hZ).map (τv r)).trans
          ((schemeSpaceFunctor B integerBase hZ).map_id _))⟩
  have hmarks : X₁.Admissible := (represented_marks_iff f₁ τ').mpr
    (fun z => ⟨distinct z, fun r => smooth r z⟩)
  let special : X₀ ⟶ X₁ := ⟨spec, fun r => by
    change schemeSpaceMap (σ r) ≫ schemeSpaceMap j =
      schemeSpaceMap (base.map i) ≫ schemeSpaceMap (τ' r)
    rw [← schemeSpaceMap_comp, ← schemeSpaceMap_comp, specializes]⟩
  let C : Y.val.obj := ⟨X₀, hX₀⟩
  let D : Y.val.obj := ⟨X₁, stable_of_thickening special hred.isThickening hX₀ hmarks⟩
  let F := P.toStable.toFunctor
  let z := Over.mk (𝟙 P.U)
  let a : C ⟶ (F.obj z).y := ObjectProperty.homMk chartMap
  let d : C ⟶ D := ObjectProperty.homMk special
  have hd' : p.IsHomLift (base.map i) d := .map d
  have hu : U.base = base.obj P.U := Functor.congr_obj P.family_over z
  have hbase : kx ≫ Q.toBase = base.map t ≫ eqToHom hu.symm := by
    apply L.map_injective
    change x ≫ Q.toBase.left.hom =
      (x ≫ (Q.toBase.left.hom ≫ (P.testBaseIso z).hom)) ≫ (P.testBaseIso z).inv
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have ha : p.IsHomLift (base.map t) a := IsHomLift.of_fac' p _ _ rfl hu (by
    change kx ≫ Q.toBase = 𝟙 _ ≫ base.map t ≫ eqToHom hu.symm
    rw [Category.id_comp, hbase])
  let : IsAffine T.left.1 := inferInstanceAs (IsAffine (Spec (.of k)))
  let : IsAffine T'.left.1 := inferInstanceAs (IsAffine (Spec (.of (DualNumber k))))
  obtain ⟨lifted, hn⟩ := classifiedFamily_of_markedLift base p Y.property t i F P.toStable.w
    (StablePair.restrictToBase S Y).property (P.liftStableFamily i hred) a d ha hd'
  have fac : spec ≫ lifted.hom.val = toChart :=
    congrArg (fun z : C ⟶ (F.obj (Over.mk (𝟙 P.U))).y => z.hom.val) hn
  have liftBase : base.map i ≫ lifted.hom.val.baseMap = kx ≫ Q.toBase := congrArg CurveFamily.Hom.baseMap fac
  have mark : schemeSpaceMap j ≫ lifted.hom.val.totalMap = schemeSpaceMap q ≫ Q.toCurve :=
    congrArg CurveFamily.Hom.totalMap fac
  let _ := Space.preservesLimitsOfShape_walkingCospan_toScheme B integerBase hZ
  obtain ⟨a', w, ha', cart, hw⟩ := represented_marked_etale_lift
    (schemeSpaceFunctor B integerBase hZ) (i := base.map i) hred Q.etaleBase liftBase
    lifted.hom.val.cartesian Q.square mark sch1.w sch0.w
  exact ⟨a'.left.hom, w.left.hom, congrArg L.map ha', cart.map L, congrArg L.map hw⟩

/-- Realize separate node-smoothing directions by arcs of this presentation.
The labelled special fibre is fixed by the classifying 2-isomorphism. -/
theorem chart_arcs {hC : B.Contains (Spec (CommRingCat.of ℂ))}
    (P : EtalePresentation B hZ (DeltaG.complexBaseObject B hZ hC) g n)
    (Q : Model P.chartObject) {k : Type} [Field k] [IsAlgClosed k]
    (hk : B.Contains (Spec (.of k))) (x : Spec (.of k) ⟶ Q.base.left.1) :
    HasMarkedCurveArcsAt Q.π x := by
  obtain ⟨V, v, m, sq, _, hp, d⟩ := Q.fibre_deformations hk x
  let := hp
  obtain ⟨q, _, cart⟩ := Q.representedAtField hk x V v m sq
  let := Q.locallyFP
  exact markedCurveArcs_of_lifting v.left.hom cart
    (IsAtWorstNodalOfRelativeDimensionOne.of_isPullback cart Q.nodal)
    (HasSeparatingFormalDeformations.curve _ d)
    (liftCurveDeformation P Q hk x V v m sq q cart)

theorem chartNoethOfSmooth {U : Scheme.{0}} (f : U ⟶ Spec (.of ℂ))
    [Smooth f] : IsLocallyNoetherian U := by
  let _ : IsLocallyNoetherian (Spec (.of ℂ)) :=
    isLocallyNoetherian_Spec.mpr inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian f

/-- First-order arcs of the atlas that smooth one chosen node at a time
give the normal-crossings divisor. Its support, the principal sheets and the
residue-field extensions used for the tangent tests are all obtained here. -/
theorem normalCrossings_of_chart_arcs
    {hC : B.Contains (Spec (CommRingCat.of ℂ))}
    (P : EtalePresentation B hZ (DeltaG.complexBaseObject B hZ hC) g n)
    [Smooth P.groupoid.objects.hom]
    (arcs : ∀ (Q : Model P.chartObject) {k : Type} [Field k] [IsAlgClosed k],
      B.Contains (Spec (.of k)) → ∀ x : Spec (.of k) ⟶ Q.base.left.1,
        LocalBranches.HasMarkedCurveArcsAt Q.π x) :
    letI : IsLocallyNoetherian (Spec (CommRingCat.of ℂ)) := isLocallyNoetherian_Spec.mpr inferInstance
    letI : IsLocallyNoetherian P.U.left.1 :=
      @chartNoethOfSmooth _ P.groupoid.objects.hom ‹Smooth P.groupoid.objects.hom›
    Stacks.Divisors.IsNormalCrossingsDivisor P.divisor := by
  let : IsLocallyNoetherian (Spec (CommRingCat.of ℂ)) := isLocallyNoetherian_Spec.mpr inferInstance
  let : IsLocallyNoetherian P.U.left.1 :=
    @chartNoethOfSmooth _ P.groupoid.objects.hom ‹Smooth P.groupoid.objects.hom›
  let := P.divisor_reduced
  apply LocalBranches.crossings_of_nodeCharts
  intro y
  obtain ⟨Q, v, hv⟩ := P.model_through (P.divisor.subschemeι y)
  let e := P.testBaseIso (Over.mk (𝟙 P.U))
  let b : Q.base.left.1 ⟶ P.U.left.1 := Q.toBase.left.hom ≫ e.hom
  let := Q.etaleBase
  let : Etale b := inferInstanceAs (Etale (Q.toBase.left.hom ≫ e.hom))
  let := Q.proper
  let := Q.locallyFP
  let _ : IsLocallyNoetherian Q.base.left.1 :=
    @LocallyOfFiniteType.isLocallyNoetherian _ P.U.left.1 b inferInstance
      ‹IsLocallyNoetherian P.U.left.1›
  obtain ⟨V, r, W, cov, dis, closed⟩ := LocalBranches.separate_nodes Q.π Q.nodal v
  let : IsLocallyNoetherian V.scheme := LocallyOfFiniteType.isLocallyNoetherian V.toBase
  have tests : LocalBranches.HasMarkedSheetTests (pullback.snd (LocalBranches.singularMap Q.π) V.toBase) W := by
    apply LocalBranches.markedSheetTests_of_arcs _ W closed
    · intro z _
      have regularAt {T X U : Scheme.{0}} (v : T ⟶ X) (a : X ⟶ U)
          (p : U ⟶ Spec (.of ℂ)) [Etale v] [Etale a] [Smooth p] (z : T) :
          IsRegularLocalRing (T.presheaf.stalk z) :=
        AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field (v ≫ a ≫ p) z
      exact @regularAt V.scheme Q.base.left.1 P.U.left.1 V.toBase b
        P.groupoid.objects.hom V.etale_toBase ‹Etale b› ‹Smooth P.groupoid.objects.hom› z
    · intro j z
      let := closed j
      exact LocalBranches.principal_on_separated_node_sheet Q.π V.toBase (W j)
        (LocalBranches.equationChart _ (IsAtWorstNodalOfRelativeDimensionOne.of_isPullback
          (IsPullback.of_hasPullback Q.π V.toBase) Q.nodal)) z
    · exact LocalBranches.separateNodeArcs_of_curveArcs Q.π
        (LocalBranches.equationChart _ Q.nodal) V.toBase
        (fun z => arcs Q (LocalBranches.chartPointField_in_site B Q.base.left.2 V.toBase z) _) W dis closed
  refine ⟨V.scheme, V.toBase ≫ b, inferInstance, ⟨V.point, (congrArg b V.map_point).trans hv⟩, ?_⟩
  apply LocalBranches.nodeParameters_of_markedSheetTests _ _ W closed _ tests
  rw [← LocalBranches.range_on_separated_chart _ _ W cov, ← P.node_image Q,
    Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] ; rfl


/-- The reduced nonsmooth-fibre locus of a smooth pointed stable chart over ℂ
is a normal-crossings divisor. -/
theorem normalCrossings {hC : B.Contains (Spec (CommRingCat.of ℂ))}
    (P : EtalePresentation B hZ (DeltaG.complexBaseObject B hZ hC) g n)
    [Smooth P.groupoid.objects.hom] :
    letI : IsLocallyNoetherian (Spec (CommRingCat.of ℂ)) := isLocallyNoetherian_Spec.mpr inferInstance
    letI : IsLocallyNoetherian P.U.left.1 :=
      @chartNoethOfSmooth _ P.groupoid.objects.hom ‹Smooth P.groupoid.objects.hom›
    Stacks.Divisors.IsNormalCrossingsDivisor P.divisor := by
  apply P.normalCrossings_of_chart_arcs
  intro Q k _ _ hk x
  exact P.chart_arcs Q hk x

/-- Equip a smooth presentation of the pointed stack with its boundary divisor. -/
def boundaryAtlas {hC : B.Contains (Spec (CommRingCat.of ℂ))}
    (P : EtalePresentation B hZ (DeltaG.complexBaseObject B hZ hC) g n)
    [Smooth P.groupoid.objects.hom] (h : DeltaGN.StableRange g n) :
    Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n := by
  letI : IsLocallyNoetherian (Spec (CommRingCat.of ℂ)) := isLocallyNoetherian_Spec.mpr inferInstance
  letI : IsLocallyNoetherian P.U.left.1 :=
    @chartNoethOfSmooth _ P.groupoid.objects.hom ‹Smooth P.groupoid.objects.hom›
  exact P.toAtlas h ‹IsLocallyNoetherian P.U.left.1› P.normalCrossings

/-- Transport the projection and each label to the scheme representing the
universal curve, and equip its base with the reduced boundary. -/
def boundaryAtlasWithCurve {hC : B.Contains (Spec (CommRingCat.of ℂ))}
    (P : EtalePresentation B hZ (DeltaG.complexBaseObject B hZ hC) g n)
    [Smooth P.groupoid.objects.hom] (h : DeltaGN.StableRange g n)
    (T : BigFppfOver B integerBase hZ)
    (e : schemeSpace T ≅ (P.marked (Over.mk (𝟙 P.U))).curve.total) :
    (P.boundaryAtlas h).CurveModel :=
  Atlas.CurveModel.ofSchemeIso (A := P.boundaryAtlas h) T e

end EtalePresentation

/-- The remaining existence question for a smooth chart is exactly the
existence of the represented presentation of the pointed stable category.
The reverse direction constructs the divisor and proves normal crossings. -/
theorem exists_smooth_boundary_atlas_iff (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (g n : ℕ) (h : DeltaGN.StableRange g n) :
    (∃ A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n,
      Smooth A.groupoid.objects.hom ∧ Nonempty A.CurveModel) ↔
    ∃ P : EtalePresentation B hZ (DeltaG.complexBaseObject B hZ hC) g n,
      Smooth P.groupoid.objects.hom ∧ ∃ T : BigFppfOver B integerBase hZ,
        Nonempty (schemeSpace T ≅ (P.marked (Over.mk (𝟙 P.U))).curve.total) := by
  constructor
  · rintro ⟨A, hs, ⟨C⟩⟩
    exact ⟨A.presentation, hs, C.total, ⟨C.represents⟩⟩
  · rintro ⟨P, hs, T, ⟨e⟩⟩
    let := hs
    exact ⟨P.boundaryAtlas h, hs, ⟨P.boundaryAtlasWithCurve h T e⟩⟩

section EmptyMarking

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase} {g : ℕ}

/-- Add the unique empty tuple of sections to an unmarked stable curve. -/
def addEmptyMarks (B : BigFppfSite.{0}) (hZ : B.Contains integerBase) (g : ℕ) :
    (moduliStableCurvesOfGenus B hZ g).val.obj ⥤ (Pointed.moduliStableCurves B hZ g 0).val.obj where
  obj X := ⟨Pointed.unmarked X.obj, (Pointed.isStable_zero _).2 X.property⟩
  map f := ObjectProperty.homMk ⟨f.hom, fun i => i.elim0⟩

instance addEmptyMarks_isEquivalence :
    (addEmptyMarks B hZ g).IsEquivalence where
  faithful := by
    constructor
    intro X Y f k h
    apply ObjectProperty.hom_ext
    exact congrArg (fun a : (addEmptyMarks B hZ g).obj X ⟶ (addEmptyMarks B hZ g).obj Y =>
      a.hom.val) h
  full := by
    constructor
    intro X Y f
    exact ⟨ObjectProperty.homMk f.hom.val, ObjectProperty.hom_ext _ (Subtype.ext rfl)⟩
  essSurj := by
    constructor
    rintro ⟨⟨F, m, hs⟩, hF⟩
    have hm : m = (fun i : Fin 0 => i.elim0) := funext fun i => i.elim0
    subst m
    exact ⟨⟨F, (Pointed.isStable_zero _).mp hF⟩, ⟨Iso.refl _⟩⟩

/-- Restriction to a base commutes with attaching the empty tuple of labels. -/
def emptyMarksOver (S : BigFppfOver B integerBase hZ) (g : ℕ) :=
  BoundaryAtlas.changeSecond (Over.map S.hom) (moduliStableCurvesOfGenus B hZ g).val.p
    (Pointed.moduliStableCurves B hZ g 0).val.p (addEmptyMarks B hZ g) rfl
    (Functor.IsFiberedInGroupoids.over_map S.hom) (moduliStableCurvesOfGenus B hZ g).property
    (Pointed.moduliStableCurves B hZ g 0).property
    (restrictToBase S (moduliStableCurvesOfGenus B hZ g)).property
    (restrictToBase S (Pointed.moduliStableCurves B hZ g 0)).property

/-- A scheme groupoid for the actual zero-mark pointed category. -/
def emptyPresentation {S : BigFppfOver B integerBase hZ}
    (P : BoundaryAtlas.Presentation B hZ S g) : EtalePresentation B hZ S g 0 where
  groupoid := P.groupoid
  objects_in_site := Space.contains_representedGroupoidScheme_objects P.s P.t P.composition P.laws
  arrows_in_site := Space.contains_representedGroupoidScheme_arrows P.s P.t P.composition P.laws
  pairs_in_site := Space.contains_representedGroupoidScheme_pullback P.s P.t P.composition P.laws
  etaleSource := P.etaleSource
  etaleTarget := P.etaleTarget
  presents := P.presents.trans (emptyMarksOver S g)

/-- A boundary atlas over ℂ with zero ordered marks. The normal-crossings
proof uses the separated node sheets and their actual smoothing directions. -/
def emptyBoundaryAtlas (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (g : ℕ) (hg : 2 ≤ g) :
    Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g 0 := by
  let P := BoundaryAtlas.complexPresentation B hZ hC g hg
  let E := emptyPresentation P
  have hE : Smooth E.groupoid.objects.hom := BoundaryAtlas.complexChart_smooth B hZ hC g hg
  exact @EtalePresentation.boundaryAtlas (B := B) (hZ := hZ) (g := g) (n := 0)
    (hC := hC) E hE (by
      change 2 < 2 * g + 0
      omega)

theorem emptyBoundaryAtlas_smooth (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (g : ℕ) (hg : 2 ≤ g) :
    Smooth (emptyBoundaryAtlas B hZ hC g hg).groupoid.objects.hom :=
  BoundaryAtlas.complexChart_smooth B hZ hC g hg

end EmptyMarking

end Moduli.Curves.PointedBoundary

end
