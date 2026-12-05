module

public import Mathlib.Basic.Complex.Basic
public import StacksFrontier.AlgebraicGeometry.Quot.ModuliSmoothCurvesOfGenus
public import StacksFrontier.AlgebraicGeometry.Quot.ModuliSmoothCurvesStable
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilyFibreGenusRank
public import StacksFrontier.AlgebraicGeometry.Quot.CurvesOpenLoci
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.SliceBaseChangeComposite
public import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality

/-!
# The smooth open in the moduli of ordered pointed stable curves

For the pointed pair, use the declarations in the Pointed namespace.
The preceding unmarked declarations keep their original types for existing callers.

For genus at least two, the inclusion sends a smooth family to the same family.
We use the fibre-genus categories of Stacks 0E82 and 0E77. Smoothness cuts out
the required open on every test family (0E0E, 0E87). The construction works
over the integers and after restriction to a scheme over the integers. In the
latter model the base projection is exactly the first projection used by
`Moduli.CGP.DeltaG.stableCurvesOver`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Moduli.Curves.StablePair

universe u

variable {B : BigFppfSite.{u}} {hZ : B.Contains integerBase} {g : ℕ}

/-- Identify the two official fibre-genus predicates on the smooth locus. -/
theorem smooth_iff_smooth_and_stable (hg : 2 ≤ g) (F : CurveFamily B hZ) :
    IsSmoothH0FamilyOfFibreGenus B hZ g F ↔
      IsSmoothFamily B hZ F ∧ IsStableCurveFamilyOfFibreGenus B hZ g F := by
  constructor
  · rintro ⟨hF, hfibre⟩
    have hrank := (F.hasFieldPointFibreGenus_iff_hasGenus_of_bijective_algebraMap_fibre
      (CurveFamily.bijective_algebraMap_fibre_of_hasUniversallyBijectiveGlobalFunctions hF.2)
      g).1 hfibre
    have hstable := isStableCurveFamilyOfGenus_of_isSmoothH0Family B hZ hg
      (fun X hpre hgen p V v q hq =>
        Space.eq_of_mem_rankLocus_of_mem_rankLocus
          (X.mem_rankLocus_firstDirectImage_of_isPullback
            (CurveFamily.bijective_algebraMap_fibre_of_hasUniversallyBijectiveGlobalFunctions
              hpre.2) p v q hq)
          (Space.mem_rankLocus_of_isFiniteLocallyFreeOfRank hgen _)) hF hrank
    exact ⟨hF.1.1, hstable.1, hfibre⟩
  · rintro ⟨hs, hstable⟩
    have hr := (isStableCurveFamilyOfFibreGenus_iff_isStableCurveFamilyOfGenus B hZ g F).1 hstable
    exact ⟨(isSmoothH0Family_and_hasGenus_of_isStableCurveFamilyOfGenus B hZ hs hr).1,
      hstable.2⟩

/-- On a stable family the source predicate is exactly smoothness of the family. -/
theorem mem_smooth_iff (hg : 2 ≤ g) {F : CurveFamily B hZ}
    (hF : IsStableCurveFamilyOfFibreGenus B hZ g F) :
    IsSmoothH0FamilyOfFibreGenus B hZ g F ↔ IsSmoothFamily B hZ F :=
  (smooth_iff_smooth_and_stable hg F).trans (and_iff_left hF)


-- The AI proof of this was bad, so I wrote two different proofs myself
theorem smooth_le_stable (hg : 2 ≤ g) :
    (IsSmoothH0FamilyOfFibreGenus B hZ g : ObjectProperty (CurveFamily B hZ)) ≤
      IsStableCurveFamilyOfFibreGenus B hZ g := by
  intro F hsm
  obtain ⟨hQ, hB⟩ := (smooth_iff_smooth_and_stable hg F).mp hsm
  exact hB

  -- My second proof
  -- rw [smooth_iff_smooth_and_stable] at hsm
  -- exact hsm.2
  -- exact hg

  -- AI proof
  -- fun F h => ((smooth_iff_smooth_and_stable hg F).1 h).2


/-- The open inclusion over the integers, as a morphism of categories fibred in groupoids. -/
def inclusion (hg : 2 ≤ g) :
    moduliSmoothCurvesOfGenus B hZ g ⟶ moduliStableCurvesOfGenus B hZ g :=
  Bicategory.InducedBicategory.mkHom
    { toFunctor := ObjectProperty.ιOfLE (smooth_le_stable hg)
      w := rfl }

/-- Forgetting stability recovers the original family functor. -/
theorem inclusion_forget (hg : 2 ≤ g) :
    (inclusion (B := B) (hZ := hZ) hg).hom.toFunctor ⋙
        (moduliStableCurvesOfGenusInclusion B hZ g).hom.toFunctor =
      (moduliSmoothCurvesOfGenusInclusion B hZ g).hom.toFunctor := rfl

/-- The morphism on the official stacks is a representable open immersion. -/
theorem inclusion_open (hg : 2 ≤ g) :
    Stack.IsOpenImmersion B integerBase hZ (inclusion hg) ∧
      Stack.IsRepresentableByAlgebraicSpaces B integerBase hZ
        (inclusion (B := B) (hZ := hZ) hg).hom := by
  apply Stack.isOpenImmersion_and_isRepresentableByAlgebraicSpaces_of_hasOpenLocus
  · exact ObjectProperty.full_ιOfLE (smooth_le_stable hg)
  · exact ObjectProperty.faithful_ιOfLE (smooth_le_stable hg)
  intro U y hy
  let forget := (moduliStableCurvesOfGenusInclusion B hZ g).hom.toFunctor
  obtain ⟨V, hV, hchar⟩ := (isOpenCurvesLocus_isSmoothFamily B hZ).exists_open_over
    U (y ⋙ forget) (by exact hy)
  refine ⟨V, hV, fun T => (hchar T).trans ?_⟩
  constructor
  · intro hs
    have hm := (mem_smooth_iff hg (y.obj T).property).2 hs
    exact ⟨{ base := (moduliStableCurvesOfGenus B hZ g).val.p.obj (y.obj T)
             x := T
             y := ⟨(y.obj T).obj, hm⟩
             hx := (Functor.congr_obj hy T).symm
             hy := rfl
             iso := Iso.refl _
             vertical := IsHomLift.id rfl }, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ((CurveFamily.isSmoothH0FamilyOfFibreGenus_of_hom
      a.iso.hom.hom a.y.property).1).1.1

/-! ## Restriction to a base scheme, including Spec ℂ -/

variable (S : BigFppfOver B integerBase hZ)

/-- Restriction to the site of the chosen base, retaining the base identification. -/
abbrev restrictToBase
    (X : CatFiberedInGroupoids.{u, u + 1, u + 1, u + 1} (BigFppfOver B integerBase hZ)) :
    CatFiberedInGroupoids.{u, u + 1, u + 1, u + 1} (BigFppfOver B S.left.1 S.left.2) :=
  ⟨BasedCategory.ofFunctor
      (TwoFibreProductOver.fst (Over.map S.hom) X.val.p (𝟭 _) (Over.map S.hom) X.val.p),
    PresheafOfCategories.isFiberedInGroupoids_fst_overMap_of S.hom X.property
      Functor.isFiberedInGroupoids_id (Functor.comp_id _) (Functor.comp_id _)⟩

/-- The map on the same two-fibre-product presentation as the boundary atlas. -/
def inclusionOver (hg : 2 ≤ g) :
    restrictToBase S (moduliSmoothCurvesOfGenus B hZ g) ⟶
      restrictToBase S (moduliStableCurvesOfGenus B hZ g) :=
  let j := (inclusion (B := B) (hZ := hZ) hg).hom
  let p := (moduliStableCurvesOfGenus B hZ g).val.p
  Bicategory.InducedBicategory.mkHom
    { toFunctor := TwoFibreProductOver.precomposeSnd (pT := Over.map S.hom)
          (pℬ := 𝟭 _) (Over.map S.hom) p j.toFunctor j.w
      w := rfl }

/-- The underlying family of a point of the restricted stable stack. -/
abbrev familyOver (g : ℕ) :
    (restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val.obj ⥤ CurveFamily B hZ :=
  let p := (moduliStableCurvesOfGenus B hZ g).val.p
  TwoFibreProductOver.snd (Over.map S.hom) p (𝟭 _) (Over.map S.hom) p ⋙
    (moduliStableCurvesOfGenusInclusion B hZ g).hom.toFunctor

/-- Over an arbitrary base the pairing with the base scheme preserves the open immersion. -/
theorem inclusionOver_open (hg : 2 ≤ g) :
    Stack.IsOpenImmersion B S.left.1 S.left.2 (inclusionOver S hg) ∧
      Stack.IsRepresentableByAlgebraicSpaces B S.left.1 S.left.2 (inclusionOver S hg).hom := by
  let M := moduliSmoothCurvesOfGenus B hZ g
  let N := moduliStableCurvesOfGenus B hZ g
  let j := (inclusion (B := B) (hZ := hZ) hg).hom
  apply Stack.isOpenImmersion_and_isRepresentableByAlgebraicSpaces_of_hasOpenLocus
  · constructor
    intro P Q f
    let v : P.y ⟶ Q.y := ObjectProperty.homMk f.b.hom
    have hv : N.val.p.IsHomLift f.hbase (j.toFunctor.map v) := f.hb
    have hl := (Functor.isHomLift_map_iff_of_comp_eq M.val.p N.val.p j.toFunctor
      j.w f.hbase v).1 hv
    exact ⟨⟨f.hbase, f.a, v, f.ha, hl, f.w⟩, TwoFibreProductOver.Hom.ext' rfl rfl⟩
  · constructor
    intro P Q f k h
    apply TwoFibreProductOver.Hom.ext'
    · have ha := congrArg TwoFibreProductOver.Hom.a h
      exact ha
    · have hb := congrArg TwoFibreProductOver.Hom.b h
      exact ObjectProperty.hom_ext _ (congrArg
        (fun φ : j.toFunctor.obj P.y ⟶ j.toFunctor.obj Q.y => φ.hom) hb)
  intro U y hy
  let p := N.val.p
  let fst := TwoFibreProductOver.fst (Over.map S.hom) p (𝟭 _) (Over.map S.hom) p
  let snd := TwoFibreProductOver.snd (Over.map S.hom) p (𝟭 _) (Over.map S.hom) p
  have hproj : snd ⋙ p = fst ⋙ Over.map S.hom :=
    TwoFibreProductOver.snd_comp_eq.trans TwoFibreProductOver.fst_comp_eq.symm
  have hy' : (y ⋙ familyOver S g) ⋙ curvesProjectionOver B hZ =
      Over.map (U.hom ≫ S.hom) := by
    change (y ⋙ snd) ⋙ p = _
    calc
      (y ⋙ snd) ⋙ p = y ⋙ (snd ⋙ p) := Functor.assoc y snd p
      _ = y ⋙ (fst ⋙ Over.map S.hom) := congrArg (fun F => y ⋙ F) hproj
      _ = (y ⋙ fst) ⋙ Over.map S.hom := (Functor.assoc y fst (Over.map S.hom)).symm
      _ = Over.map U.hom ⋙ Over.map S.hom := congrArg (fun F => F ⋙ Over.map S.hom) hy
      _ = Over.map (U.hom ≫ S.hom) := (Over.mapComp_eq U.hom S.hom).symm
  obtain ⟨V, hV, hchar⟩ := (isOpenCurvesLocus_isSmoothFamily B hZ).exists_open_over
    ((Over.map S.hom).obj U) (y ⋙ familyOver S g) hy'
  refine ⟨V, hV, fun T => (hchar T).trans ?_⟩
  constructor
  · intro hs
    let z := y.obj T
    have hm := (mem_smooth_iff hg z.y.property).2 hs
    let lift : (restrictToBase S M).val.obj :=
      { base := z.base, x := z.x, y := ⟨z.y.obj, hm⟩, hx := z.hx, hy := z.hy,
        iso := z.iso, vertical := z.vertical }
    exact ⟨{ base := z.x
             x := T
             y := lift
             hx := (Functor.congr_obj hy T).symm
             hy := rfl
             iso := Iso.refl _
             vertical := IsHomLift.id rfl }, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ((CurveFamily.isSmoothH0FamilyOfFibreGenus_of_hom
      a.iso.hom.b.hom a.y.y.property).1).1.1

/-- The open immersion of unmarked complex moduli stacks, for each genus at least two. -/
theorem inclusionComplex_isOpenImmersion {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (hg : 2 ≤ g) :
    Stack.IsOpenImmersion B (Spec (CommRingCat.of ℂ)) hC
      (inclusionOver (integerSiteObject B hZ hC) hg) :=
  (inclusionOver_open (integerSiteObject B hZ hC) hg).1

/-! ## Ordered pointed curves

The ambient category remembers the sections and all its arrows preserve their labels.
Both moduli problems impose disjointness and smoothness of the sections after base change.
On smooth geometric fibres we use the numerical stability inequality; on singular
geometric fibres we use finiteness of the label-preserving automorphism group. For zero marks we use the existing Stacks stability predicate directly.
-/

namespace Pointed

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase)

/-- A family of curves with ordered sections. Admissibility of the sections is imposed
by both moduli predicates below. -/
structure Family (n : ℕ) where
  curve : CurveFamily B hZ
  mark : Fin n → (schemeSpace curve.base ⟶ curve.total)
  section_comp : ∀ i, mark i ≫ curve.toBase = 𝟙 _

variable {B hZ} {n : ℕ}

/-- The stable range, written without subtraction of natural numbers. -/
abbrev StableRange (g n : ℕ) : Prop := 2 < 2 * g + n

namespace Family

/-- A cartesian map of curves carrying the i-th section to the i-th section. -/
def Preserves {X Y : Family B hZ n} (f : X.curve ⟶ Y.curve) : Prop :=
  ∀ i, X.mark i ≫ f.totalMap = schemeSpaceMap f.baseMap ≫ Y.mark i

theorem preserves_id (X : Family B hZ n) : Preserves (X := X) (Y := X) (𝟙 X.curve) := by
  intro i
  change X.mark i ≫ 𝟙 _ = schemeSpaceMap (𝟙 X.curve.base) ≫ X.mark i
  have hid : schemeSpaceMap (𝟙 X.curve.base) = 𝟙 _ := by
    simp [schemeSpaceMap]
    rfl
  simp [hid]

theorem preserves_comp {X Y Z : Family B hZ n} {f : X.curve ⟶ Y.curve}
    {k : Y.curve ⟶ Z.curve} (hf : Preserves (X := X) (Y := Y) f)
    (hk : Preserves (X := Y) (Y := Z) k) : Preserves (X := X) (Y := Z) (f ≫ k) := by
  intro i
  change X.mark i ≫ f.totalMap ≫ k.totalMap =
    schemeSpaceMap (f.baseMap ≫ k.baseMap) ≫ Z.mark i
  rw [← Category.assoc, hf i, Category.assoc, hk i, schemeSpaceMap_comp, Category.assoc]

instance : Category (Family B hZ n) where
  Hom X Y := { f : X.curve ⟶ Y.curve // Preserves (X := X) (Y := Y) f }
  id X := ⟨𝟙 _, preserves_id X⟩
  comp f k := ⟨f.val ≫ k.val, preserves_comp f.property k.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f k l := Subtype.ext (Category.assoc f.val k.val l.val)

/-- Forget the sections, keeping the underlying cartesian square. -/
def forget : Family B hZ n ⥤ CurveFamily B hZ where
  obj X := X.curve
  map f := f.val

/-- Pull back every section along a cartesian square of underlying curves. -/
def pullMarks {C : CurveFamily B hZ} (Y : Family B hZ n) (f : C ⟶ Y.curve) :
    Family B hZ n where
  curve := C
  mark i := f.cartesian.lift (schemeSpaceMap f.baseMap ≫ Y.mark i) (𝟙 _) (by
    rw [Category.assoc, Y.section_comp, Category.comp_id, Category.id_comp])
  section_comp i := f.cartesian.lift_snd _ _ _

def pullMarksHom {C : CurveFamily B hZ} (Y : Family B hZ n) (f : C ⟶ Y.curve) :
    Y.pullMarks f ⟶ Y := ⟨f, fun _ => f.cartesian.lift_fst _ _ _⟩

private theorem preserves_of_comp {X Y Z : Family B hZ n}
    (φ : Y ⟶ X) (ψ : Z ⟶ X) (χ : Z.curve ⟶ Y.curve) (hχ : χ ≫ φ.val = ψ.val) :
    Preserves (X := Z) (Y := Y) χ := by
  have ht : χ.totalMap ≫ φ.val.totalMap = ψ.val.totalMap :=
    congrArg (fun (a : Z.curve ⟶ X.curve) => a.totalMap) hχ
  have hb : χ.baseMap ≫ φ.val.baseMap = ψ.val.baseMap :=
    congrArg (fun (a : Z.curve ⟶ X.curve) => a.baseMap) hχ
  intro i
  apply φ.val.cartesian.hom_ext
  · rw [Category.assoc, ht, ψ.property i, Category.assoc, φ.property i,
      ← Category.assoc, ← schemeSpaceMap_comp, hb]
  · rw [Category.assoc, χ.cartesian.w, ← Category.assoc, Z.section_comp, Category.id_comp,
      Category.assoc, Y.section_comp, Category.comp_id]

abbrev projection : Family B hZ n ⥤ BigFppfOver B integerBase hZ :=
  forget ⋙ curvesProjectionOver B hZ

theorem projection_fibered : (projection (B := B) (hZ := hZ) (n := n)).IsFiberedInGroupoids where
  exists_lift f X hX := by
    obtain ⟨C, φ, hφ⟩ := (curvesFiberedCategory B hZ).property.exists_lift f X.curve hX
    refine ⟨X.pullMarks φ, X.pullMarksHom φ, ?_⟩
    exact (Functor.isHomLift_map_iff_of_comp_eq projection (curvesProjectionOver B hZ)
      forget rfl f (X.pullMarksHom φ)).1 hφ
  unique_lift φ ψ f h := by
    obtain ⟨χ, hχ, hu⟩ := (curvesFiberedCategory B hZ).property.unique_lift φ.val ψ.val f h
    refine ⟨⟨χ, preserves_of_comp φ ψ χ hχ.2⟩, ⟨hχ.1, Subtype.ext hχ.2⟩, ?_⟩
    intro k hk
    exact Subtype.ext (hu k.val ⟨hk.1, congrArg Subtype.val hk.2⟩)

/-- The image of label i above the point s of the base. -/
def markPoint (X : Family B hZ n) (s : Space.points B integerBase hZ (schemeSpace X.curve.base).obj)
    (i : Fin n) := Space.pointsMap B integerBase hZ _ (X.mark i).hom s

/-- The labels give mutually disjoint sections in the relative smooth locus. -/
def Admissible (X : Family B hZ n) : Prop :=
  ∀ s, Function.Injective (X.markPoint s) ∧
    ∀ i, Space.IsSmoothAt B integerBase hZ X.curve.toBase.hom (X.markPoint s i)

/-- Admissibility pulls back along every cartesian map; it suffices to check the
sections on the given family. -/
theorem Admissible.of_hom {X Y : Family B hZ n} (h : Admissible Y) (f : X ⟶ Y) :
    Admissible X := by
  intro s
  let t := Space.pointsMap B integerBase hZ _ (schemeSpaceMap f.val.baseMap).hom s
  have comm (i : Fin n) : Space.pointsMap B integerBase hZ _ f.val.totalMap.hom (X.markPoint s i) =
      Y.markPoint t i := by
    have w := congrArg (fun (a : schemeSpace X.curve.base ⟶ Y.curve.total) => a.hom)
      (f.property i)
    change (X.mark i).hom ≫ f.val.totalMap.hom =
      (schemeSpaceMap f.val.baseMap).hom ≫ (Y.mark i).hom at w
    exact Space.pointsMap_apply_comm B integerBase hZ w s
  obtain ⟨hd, hs⟩ := h t
  constructor
  · intro i j hij
    exact hd ((comm i).symm.trans ((congrArg _ hij).trans (comm j)))
  · intro i
    apply (Space.isSmoothAt_iff_isSmoothAt_of_isPullback B integerBase hZ f.val.cartesian
      Y.curve.flat Y.curve.finitePresentation.1 _).2
    rw [comm i]
    exact hs i

/-- Automorphisms of the pointed curve over the identity of its base. -/
abbrev VerticalAut (X : Family B hZ n) :=
  { e : X ≅ X // e.hom.val.baseMap = 𝟙 X.curve.base }

/-- Stability on geometric fibres of a prestable genus-g curve. On a smooth fibre the
degree of the pointed dualizing bundle is 2g-2+n. On a singular fibre we use the
equivalent finite-automorphism criterion, fixing each label individually.
Arrows into X are cartesian, so Y over Spec K is the actual base-changed curve. -/
def StableGeometricFibres (g : ℕ) (X : Family B hZ n) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (Y : Family B hZ n),
    (Y.curve.base.left.1 ≅ Spec (CommRingCat.of K)) → (Y ⟶ X) →
      (IsSmoothFamily B hZ Y.curve → StableRange g n) ∧
      (¬ IsSmoothFamily B hZ Y.curve → Finite (VerticalAut Y))

theorem StableGeometricFibres.of_hom {g : ℕ} {X Y : Family B hZ n}
    (h : StableGeometricFibres g Y) (f : X ⟶ Y) : StableGeometricFibres g X :=
  fun K _ _ Z e k => h K Z e (k ≫ f)

end Family

variable {g : ℕ}

/-- Smooth, proper, geometrically connected curves of fibre genus g with n ordered marks. -/
def IsSmooth (g : ℕ) (X : Family B hZ n) : Prop :=
  X.Admissible ∧ IsSmoothH0FamilyOfFibreGenus B hZ g X.curve

/-- Stability of the underlying pointed fibre. When there are no marks this uses the
upstream unmarked predicate. A positively pointed nodal curve may have unstable
underlying unmarked components. -/
def StableFibres (g : ℕ) : {n : ℕ} → Family B hZ n → Prop
  | 0, X => IsStableCurveFamilyOfFibreGenus B hZ g X.curve
  | _ + 1, X => IsPrestableCurveFamily B hZ X.curve ∧
      CurveFamily.HasFieldPointFibreGenus B hZ X.curve g ∧ X.StableGeometricFibres g

def IsStable (g : ℕ) (X : Family B hZ n) : Prop := X.Admissible ∧ StableFibres g X

/-- Add the unique empty system of marks to an unmarked family. -/
def unmarked (F : CurveFamily B hZ) : Family B hZ 0 :=
  ⟨F, Fin.elim0, fun i => i.elim0⟩

private theorem admissible_zero (X : Family B hZ 0) : X.Admissible := by
  intro s
  exact ⟨fun i => i.elim0, fun i => i.elim0⟩

@[simp] theorem isStable_zero (X : Family B hZ 0) :
    IsStable g X ↔ IsStableCurveFamilyOfFibreGenus B hZ g X.curve :=
  and_iff_right (admissible_zero X)

@[simp] theorem isSmooth_zero (X : Family B hZ 0) :
    IsSmooth g X ↔ IsSmoothH0FamilyOfFibreGenus B hZ g X.curve :=
  and_iff_right (admissible_zero X)

private theorem stableGeometricFibres_of_smooth (hgn : StableRange g n)
    {X : Family B hZ n} (hs : IsSmoothH0FamilyOfFibreGenus B hZ g X.curve) :
    X.StableGeometricFibres g := by
  intro K _ _ Y e f
  have hy := CurveFamily.isSmoothH0FamilyOfFibreGenus_of_hom f.val hs
  exact ⟨fun _ => hgn, fun hsing => (hsing hy.1.1.1).elim⟩

theorem smooth_iff_smooth_and_stable (hgn : StableRange g n) (X : Family B hZ n) :
    IsSmooth g X ↔ IsSmoothFamily B hZ X.curve ∧ IsStable g X := by
  cases n with
  | zero =>
    rw [isSmooth_zero, isStable_zero]
    apply Moduli.Curves.StablePair.smooth_iff_smooth_and_stable
    unfold StableRange at hgn
    omega
  | succ n =>
    constructor
    · rintro ⟨hm, hs, hgen⟩
      exact ⟨hs.1.1, hm, ⟨Space.isAtWorstNodalOfRelativeDimensionOne_of_isSmooth
        B integerBase hZ hs.1.1 hs.1.2, hs.2⟩, hgen,
        stableGeometricFibres_of_smooth (X := X) hgn ⟨hs, hgen⟩⟩
    · rintro ⟨hs, hm, hpre, hgen, _⟩
      exact ⟨hm, ⟨⟨hs, Space.hasRelativeDimension_one_of_isAtWorstNodalOfRelativeDimensionOne
        B integerBase hZ hpre.1⟩, hpre.2⟩, hgen⟩

theorem mem_smooth_iff (hgn : StableRange g n) {X : Family B hZ n} (hX : IsStable g X) :
    IsSmooth g X ↔ IsSmoothFamily B hZ X.curve :=
  (smooth_iff_smooth_and_stable hgn X).trans (and_iff_left hX)

theorem smooth_of_hom {X Y : Family B hZ n} (f : X ⟶ Y) (hY : IsSmooth g Y) :
    IsSmooth g X :=
  ⟨hY.1.of_hom f, CurveFamily.isSmoothH0FamilyOfFibreGenus_of_hom f.val hY.2⟩

theorem stable_of_hom {X Y : Family B hZ n} (f : X ⟶ Y) (hY : IsStable g Y) :
    IsStable g X := by
  refine ⟨hY.1.of_hom f, ?_⟩
  cases n with
  | zero => exact CurveFamily.isStableCurveFamilyOfFibreGenus_of_hom B hZ f.val hY.2
  | succ n =>
    obtain ⟨hpre, hgen, haut⟩ := hY.2
    exact ⟨CurveFamily.isPrestableCurveFamily_of_hom f.val hpre,
      CurveFamily.hasFieldPointFibreGenus_of_hom f.val hgen, haut.of_hom f⟩

/-- Restrict pointed families to a condition inherited by cartesian pullback. -/
def subcategory (P : ObjectProperty (Family B hZ n))
    (hP : ∀ {X Y : Family B hZ n}, (X ⟶ Y) → P Y → P X) :
    CatFiberedInGroupoids.{u, u+1, u+1, u+1} (BigFppfOver B integerBase hZ) :=
  ⟨BasedCategory.ofFunctor (P.ι ⋙ Family.projection), {
    exists_lift := by
      intro V U f X hx
      obtain ⟨Y, φ, hφ⟩ := Family.projection_fibered.exists_lift f X.obj hx
      refine ⟨⟨Y, hP φ X.property⟩, ObjectProperty.homMk φ, ?_⟩
      cases hφ
      exact Functor.IsHomLift.map _
    unique_lift := by
      intro X Y Z φ ψ f h
      obtain ⟨χ, hχ, hu⟩ := Family.projection_fibered.unique_lift φ.hom ψ.hom f h
      refine ⟨ObjectProperty.homMk χ, ⟨hχ.1, ObjectProperty.hom_ext _ hχ.2⟩, ?_⟩
      intro k hk
      exact ObjectProperty.hom_ext _ (hu k.hom ⟨hk.1, congrArg (fun a => a.hom) hk.2⟩)
    }⟩

variable (B hZ)

/-- The category fibred in groupoids of smooth ordered n-pointed curves of genus g. -/
def moduliSmoothCurves (g n : ℕ) := subcategory (B := B) (hZ := hZ) (n := n) (IsSmooth g)
  (fun f h => smooth_of_hom f h)

/-- The category fibred in groupoids of stable ordered n-pointed curves of genus g. -/
def moduliStableCurves (g n : ℕ) := subcategory (B := B) (hZ := hZ) (n := n) (IsStable g)
  (fun f h => stable_of_hom f h)

variable {B hZ}

theorem smooth_le_stable (hgn : StableRange g n) :
    (IsSmooth g : ObjectProperty (Family B hZ n)) ≤ IsStable g :=
  fun X hX => ((smooth_iff_smooth_and_stable hgn X).mp hX).2

/-- The inclusion retains both the underlying family and all its ordered sections. -/
def inclusion (hgn : StableRange g n) :
    moduliSmoothCurves B hZ g n ⟶ moduliStableCurves B hZ g n :=
  Bicategory.InducedBicategory.mkHom
    { toFunctor := ObjectProperty.ιOfLE (smooth_le_stable hgn)
      w := rfl }

/-- The pointed smooth-locus inclusion is a representable open immersion. -/
theorem inclusion_open (hgn : StableRange g n) :
    Stack.IsOpenImmersion B integerBase hZ (inclusion hgn) ∧
      Stack.IsRepresentableByAlgebraicSpaces B integerBase hZ
        (inclusion (B := B) (hZ := hZ) hgn).hom := by
  apply Stack.isOpenImmersion_and_isRepresentableByAlgebraicSpaces_of_hasOpenLocus
  · exact ObjectProperty.full_ιOfLE (smooth_le_stable hgn)
  · exact ObjectProperty.faithful_ιOfLE (smooth_le_stable hgn)
  intro U y hy
  let forget := ObjectProperty.ι (IsStable g : ObjectProperty (Family B hZ n)) ⋙ Family.forget
  obtain ⟨V, hV, hchar⟩ := (isOpenCurvesLocus_isSmoothFamily B hZ).exists_open_over
    U (y ⋙ forget) (by exact hy)
  refine ⟨V, hV, fun T => (hchar T).trans ?_⟩
  constructor
  · intro hs
    have hm := (mem_smooth_iff hgn (y.obj T).property).2 hs
    exact ⟨{ base := (moduliStableCurves B hZ g n).val.p.obj (y.obj T)
             x := T
             y := ⟨(y.obj T).obj, hm⟩
             hx := (Functor.congr_obj hy T).symm
             hy := rfl
             iso := Iso.refl _
             vertical := IsHomLift.id rfl }, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ((CurveFamily.isSmoothH0FamilyOfFibreGenus_of_hom
      a.iso.hom.hom.val a.y.property.2).1).1.1

/-! ## Restriction to a base scheme, including Spec ℂ -/

variable (S : BigFppfOver B integerBase hZ)

/-- The labelled family, including its sections, after restriction to the base. -/
abbrev markedFamilyOver (g n : ℕ) :
    (restrictToBase S (moduliStableCurves B hZ g n)).val.obj ⥤ Family B hZ n :=
  let p := (moduliStableCurves B hZ g n).val.p
  TwoFibreProductOver.snd (Over.map S.hom) p (𝟭 _) (Over.map S.hom) p ⋙
    ObjectProperty.ι (IsStable g : ObjectProperty (Family B hZ n))

/-- The map on the same two-fibre-product presentation as the boundary atlas. -/
def inclusionOver (hgn : StableRange g n) :
    restrictToBase S (moduliSmoothCurves B hZ g n) ⟶
      restrictToBase S (moduliStableCurves B hZ g n) :=
  let j := (inclusion (B := B) (hZ := hZ) hgn).hom
  let p := (moduliStableCurves B hZ g n).val.p
  Bicategory.InducedBicategory.mkHom
    { toFunctor := TwoFibreProductOver.precomposeSnd (pT := Over.map S.hom)
          (pℬ := 𝟭 _) (Over.map S.hom) p j.toFunctor j.w
      w := rfl }

/-- The underlying unmarked curve of a point of the restricted pointed stable category. -/
abbrev familyOver (g n : ℕ) :
    (restrictToBase S (moduliStableCurves B hZ g n)).val.obj ⥤ CurveFamily B hZ :=
  markedFamilyOver S g n ⋙ Family.forget

/-- Over an arbitrary base the pairing with the base scheme preserves the open immersion. -/
theorem inclusionOver_open (hgn : StableRange g n) :
    Stack.IsOpenImmersion B S.left.1 S.left.2 (inclusionOver S hgn) ∧
      Stack.IsRepresentableByAlgebraicSpaces B S.left.1 S.left.2 (inclusionOver S hgn).hom := by
  let M := moduliSmoothCurves B hZ g n
  let N := moduliStableCurves B hZ g n
  let j := (inclusion (B := B) (hZ := hZ) hgn).hom
  apply Stack.isOpenImmersion_and_isRepresentableByAlgebraicSpaces_of_hasOpenLocus
  · constructor
    intro P Q f
    let v : P.y ⟶ Q.y := ObjectProperty.homMk f.b.hom
    have hv : N.val.p.IsHomLift f.hbase (j.toFunctor.map v) := f.hb
    have hl := (Functor.isHomLift_map_iff_of_comp_eq M.val.p N.val.p j.toFunctor
      j.w f.hbase v).1 hv
    exact ⟨⟨f.hbase, f.a, v, f.ha, hl, f.w⟩, TwoFibreProductOver.Hom.ext' rfl rfl⟩
  · constructor
    intro P Q f k h
    apply TwoFibreProductOver.Hom.ext'
    · have ha := congrArg TwoFibreProductOver.Hom.a h
      exact ha
    · have hb := congrArg TwoFibreProductOver.Hom.b h
      exact ObjectProperty.hom_ext _ (congrArg
        (fun φ : j.toFunctor.obj P.y ⟶ j.toFunctor.obj Q.y => φ.hom) hb)
  intro U y hy
  let p := N.val.p
  let fst := TwoFibreProductOver.fst (Over.map S.hom) p (𝟭 _) (Over.map S.hom) p
  let snd := TwoFibreProductOver.snd (Over.map S.hom) p (𝟭 _) (Over.map S.hom) p
  have hproj : snd ⋙ p = fst ⋙ Over.map S.hom :=
    TwoFibreProductOver.snd_comp_eq.trans TwoFibreProductOver.fst_comp_eq.symm
  have hy' : (y ⋙ familyOver S g n) ⋙ curvesProjectionOver B hZ =
      Over.map (U.hom ≫ S.hom) := by
    change (y ⋙ snd) ⋙ p = _
    calc
      (y ⋙ snd) ⋙ p = y ⋙ (snd ⋙ p) := Functor.assoc y snd p
      _ = y ⋙ (fst ⋙ Over.map S.hom) := congrArg (fun F => y ⋙ F) hproj
      _ = (y ⋙ fst) ⋙ Over.map S.hom := (Functor.assoc y fst (Over.map S.hom)).symm
      _ = Over.map U.hom ⋙ Over.map S.hom := congrArg (fun F => F ⋙ Over.map S.hom) hy
      _ = Over.map (U.hom ≫ S.hom) := (Over.mapComp_eq U.hom S.hom).symm
  obtain ⟨V, hV, hchar⟩ := (isOpenCurvesLocus_isSmoothFamily B hZ).exists_open_over
    ((Over.map S.hom).obj U) (y ⋙ familyOver S g n) hy'
  refine ⟨V, hV, fun T => (hchar T).trans ?_⟩
  constructor
  · intro hs
    let z := y.obj T
    have hm := (mem_smooth_iff hgn z.y.property).2 hs
    let lift : (restrictToBase S M).val.obj :=
      { base := z.base, x := z.x, y := ⟨z.y.obj, hm⟩, hx := z.hx, hy := z.hy,
        iso := z.iso, vertical := z.vertical }
    exact ⟨{ base := z.x
             x := T
             y := lift
             hx := (Functor.congr_obj hy T).symm
             hy := rfl
             iso := Iso.refl _
             vertical := IsHomLift.id rfl }, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ((CurveFamily.isSmoothH0FamilyOfFibreGenus_of_hom
      a.iso.hom.b.hom.val a.y.y.property.2).1).1.1

/-- The open immersion of pointed complex moduli in the stable range. -/
theorem inclusionComplex_isOpenImmersion {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (hgn : StableRange g n) :
    Stack.IsOpenImmersion B (Spec (CommRingCat.of ℂ)) hC
      (inclusionOver (integerSiteObject B hZ hC) hgn) :=
  (inclusionOver_open (integerSiteObject B hZ hC) hgn).1

end Pointed

end Moduli.Curves.StablePair

end
