module

public import Moduli.Curves.StablePair
public import Moduli.Curves.LocalBranches
public import StacksFrontier.AlgebraicGeometry.LiftInvertible.NilpotentUnits
public import StacksFrontier.AlgebraicGeometry.Scheme.ReductionMap
public import StacksFrontier.AlgebraicGeometry.Quot.StableCurvesSmoothOverSpecZ
public import StacksFrontier.AlgebraicGeometry.Quot.CurvesPrestableSubstack

/-!
# Node incidence for families of ordered pointed stable curves

Fix an object of the pointed stable-curve category. We construct étale-local
scheme models with all its sections. The reduced discriminant pulls back to the
union of the images of the node sheets. Each sheet has a principal ideal at every
point on it. This calculation works for families whose underlying unmarked curve
is unstable, and for nonversal families.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Moduli.Curves.StablePair Moduli.Curves.LocalBranches Moduli.CGP Stacks

namespace Moduli.Curves.PointedFamilyBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase} {g n : ℕ}

attribute [local instance] Space.pointTopology

abbrev StableObject (B : BigFppfSite.{0}) (hZ : B.Contains integerBase) (g n : ℕ) :=
  (Pointed.moduliStableCurves B hZ g n).val.obj

variable (X : StableObject B hZ g n)

abbrev family : Pointed.Family B hZ n := X.obj

theorem prestable : IsPrestableCurveFamily B hZ (family X).curve := by
  cases n with
  | zero => exact ((Pointed.isStable_zero _).mp X.property).1.1
  | succ n => exact X.property.2.1

theorem fibreGenus : CurveFamily.HasFieldPointFibreGenus B hZ (family X).curve g := by
  cases n with
  | zero => exact ((Pointed.isStable_zero _).mp X.property).2
  | succ n => exact X.property.2.2.1

/-- The base open on which every point of the fibre is smooth. -/
def smoothFibres : (family X).curve.base.left.1.Opens :=
  ⟨(Space.schemePointsHomeomorph B integerBase hZ (family X).curve.base).symm ⁻¹'
      CurveFamily.smoothBaseLocus B hZ (family X).curve,
    (CurveFamily.isOpen_smoothBaseLocus B hZ (family X).curve).preimage
      (Space.schemePointsHomeomorph B integerBase hZ (family X).curve.base).symm.continuous⟩

def discriminant : (family X).curve.base.left.1.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (smoothFibres X).compl

theorem outside_discriminant (x : (family X).curve.base.left.1) :
    x ∉ (discriminant X).support ↔ x ∈ smoothFibres X := by
  classical
  change x ∉ ((Scheme.IdealSheafData.vanishingIdeal (smoothFibres X).compl).support :
    Set (family X).curve.base.left.1) ↔ _
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact not_not

/-- A scheme pullback of the actual family after an étale change on its base. -/
structure Model where
  base : BigFppfOver B integerBase hZ
  curve : BigFppfOver B integerBase hZ
  toBase : base ⟶ (family X).curve.base
  projection : curve ⟶ base
  toCurve : schemeSpace curve ⟶ (family X).curve.total
  square : IsPullback toCurve (schemeSpaceMap projection) (family X).curve.toBase
    (schemeSpaceMap toBase)
  etaleBase : Etale toBase.left.hom

/-- Construct such a model through every specified point. -/
theorem exists_model (x : (family X).curve.base.left.1) :
    ∃ Q : Model X, x ∈ Set.range Q.toBase.left.hom := by
  obtain ⟨V, C, φ, q, p, het, hx, sq⟩ :=
    C1590Private.hasEtaleLocalSchemeCharts B hZ (family X).curve x
  exact ⟨⟨V, C, φ, q, p, sq, het⟩, hx⟩

namespace Model

variable {X} (Q : Model X)

abbrev π := Q.projection.left.hom

/-- The marked section is the unique map to the pullback with the prescribed
two projections. Full faithfulness recovers it as a map of schemes in the site. -/
def mark (i : Fin n) : Q.base ⟶ Q.curve :=
  (schemeSpaceFunctor B integerBase hZ).preimage
    (Q.square.lift (W := schemeSpace Q.base)
      (schemeSpaceMap Q.toBase ≫ (family X).mark i) (𝟙 _) (by
        rw [Category.assoc, (family X).section_comp, Category.comp_id, Category.id_comp]))

theorem mark_toCurve (i : Fin n) :
    schemeSpaceMap (Q.mark i) ≫ Q.toCurve = schemeSpaceMap Q.toBase ≫ (family X).mark i := by
  let F := schemeSpaceFunctor B integerBase hZ
  change F.map (F.preimage _) ≫ Q.toCurve = _
  erw [F.map_preimage]
  exact Q.square.lift_fst _ _ _

@[reassoc (attr := simp)] theorem mark_over (i : Fin n) :
    Q.mark i ≫ Q.projection = 𝟙 Q.base := by
  let F := schemeSpaceFunctor B integerBase hZ
  apply F.map_injective
  rw [F.map_comp, F.map_id]
  change F.map (F.preimage _) ≫ schemeSpaceMap Q.projection = _
  erw [F.map_preimage]
  exact Q.square.lift_snd _ _ _

theorem proper : IsProper Q.π :=
  (family X).curve.isProper_toScheme_map_of_isPullback_schemeSpaceMap Q.square

theorem nodal : IsAtWorstNodalOfRelativeDimensionOne Q.π :=
  (Space.holdsOnEveryEtaleChart_yoneda_map_iff B integerBase hZ
    isAtWorstNodalOfRelativeDimensionOne_isEtaleLocalOnSourceAndTarget Q.projection).1
      ((Space.isAtWorstNodalOfRelativeDimensionOne_isStableUnderBaseChange B integerBase hZ).of_isPullback
        Q.square (prestable X).1)

theorem locallyFP : LocallyOfFinitePresentation Q.π :=
  (family X).curve.locallyOfFinitePresentation_toScheme_map_of_isPullback Q.square

/-- Compare the algebraic-space definition of a smooth fibre with the scheme
smooth locus of its model, including at nonclosed base points. -/
theorem smooth_iff (v : Q.base.left.1) :
    letI := Q.locallyFP
    Q.toBase.left.hom v ∈ smoothFibres X ↔
      ∀ x : Q.curve.left.1, Q.π x = v → x ∈ Q.π.smoothLocus := by
  let _ := Q.locallyFP
  let _ : LocallyOfFinitePresentation
      ((BigFppfOver.toScheme B integerBase hZ).map Q.projection) := Q.locallyFP
  let F := (family X).curve
  let m := F.homOfIsPullback B hZ Q.toBase Q.toCurve (schemeSpaceMap Q.projection) Q.square
  let ez := Space.schemePointsHomeomorph B integerBase hZ Q.curve
  let ev := Space.schemePointsHomeomorph B integerBase hZ Q.base
  change (Space.schemePointsHomeomorph B integerBase hZ F.base).symm
    ((BigFppfOver.toScheme B integerBase hZ).map Q.toBase v) ∈ CurveFamily.smoothBaseLocus B hZ F ↔ _
  rw [← Space.schemePointsHomeomorph_symm_naturality B integerBase hZ Q.toBase]
  refine (Set.ext_iff.mp (CurveFamily.preimage_smoothBaseLocus B hZ m) (ev.symm v)).trans ?_
  change (∀ x : Space.points B integerBase hZ (yoneda.obj Q.curve),
    Space.pointsMap B integerBase hZ _ (yoneda.map Q.projection) x = ev.symm v →
    Space.IsSmoothAt B integerBase hZ (yoneda.map Q.projection) x) ↔ _
  constructor
  · intro hs x hx
    have hp := hs (ez.symm x) ((Space.schemePointsHomeomorph_symm_naturality B integerBase hZ
      Q.projection x).trans (congrArg ev.symm hx))
    have hm := (Space.isSmoothAt_yoneda_map_iff B integerBase hZ Q.projection (ez.symm x)).mp hp
    change ez (ez.symm x) ∈ Q.π.smoothLocus at hm
    simpa only [Homeomorph.apply_symm_apply] using hm
  · intro hs x hx
    apply (Space.isSmoothAt_yoneda_map_iff B integerBase hZ Q.projection x).mpr
    apply hs (ez x)
    apply ev.symm.injective
    refine (Space.schemePointsHomeomorph_symm_naturality B integerBase hZ
      Q.projection (ez x)).symm.trans ?_
    change Space.pointsMap B integerBase hZ _ (yoneda.map Q.projection) (ez.symm (ez x)) = _
    simpa only [Homeomorph.symm_apply_apply] using hx

theorem boundary_support [IsLocallyNoetherian (family X).curve.base.left.1] :
    (((discriminant X).comap Q.toBase.left.hom).support : Set Q.base.left.1) =
      Set.range (singularMap Q.π) := by
  classical
  let _ := Q.locallyFP
  let _ := Q.etaleBase
  let _ : IsLocallyNoetherian Q.base.left.1 :=
    LocallyOfFiniteType.isLocallyNoetherian Q.toBase.left.hom
  rw [Scheme.IdealSheafData.support_comap]
  ext v
  change Q.toBase.left.hom v ∈ (discriminant X).support ↔ _
  rw [mem_range_iff Q.π Q.nodal v]
  have hs := (outside_discriminant X (Q.toBase.left.hom v)).trans (Q.smooth_iff v)
  simpa only [not_not, not_forall, Classical.not_imp, exists_prop] using not_congr hs

/-- The image of the relative node scheme is closed on the base model. -/
def nodeImage [IsLocallyNoetherian (family X).curve.base.left.1] : Closeds Q.base.left.1 :=
  ⟨Set.range (singularMap Q.π), by
    rw [← Q.boundary_support]
    exact ((discriminant X).comap Q.toBase.left.hom).support.isClosed⟩

/-- Equality of ideal sheaves with the reduced closed image of the incidence.
Multiplicities of the incidence itself can change under a nonversal base change. -/
theorem boundary_ideal [IsLocallyNoetherian (family X).curve.base.left.1] :
    (discriminant X).comap Q.toBase.left.hom = Scheme.IdealSheafData.vanishingIdeal Q.nodeImage := by
  let _ := Q.etaleBase
  apply Scheme.IdealSheafData.comap_vanishingIdeal_of_etale
  change Set.range (singularMap Q.π) = Q.toBase.left.hom.base ⁻¹'
    ((smoothFibres X).compl : Set (family X).curve.base.left.1)
  rw [← Q.boundary_support, Scheme.IdealSheafData.support_comap]
  unfold discriminant
  rw [TopologicalSpace.Closeds.coe_preimage, Scheme.IdealSheafData.coe_support_vanishingIdeal]

/-- The separated branches cover the actual boundary and their local defining
ideals are principal. Transversality would additionally assert independence of
the smoothing directions; that assertion fails for general base changes. -/
theorem boundary_sheets [IsLocallyNoetherian (family X).curve.base.left.1] (v : Q.base.left.1) :
    ∃ (V : EtaleNeighborhood Q.base.left.1 v) (r : ℕ)
      (W : Fin r → (pullback (singularMap Q.π) V.toBase).Opens),
      sSup (Set.range W) = ⊤ ∧ Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      (∀ i, IsClosedImmersion ((W i).ι ≫ pullback.snd (singularMap Q.π) V.toBase)) ∧
      ((((discriminant X).comap (V.toBase ≫ Q.toBase.left.hom)).support : Set V.scheme) =
        ⋃ i, Set.range ((W i).ι ≫ pullback.snd (singularMap Q.π) V.toBase)) ∧
      ∀ i (y : (W i).toScheme),
        (RingHom.ker (((W i).ι ≫ pullback.snd (singularMap Q.π) V.toBase).stalkMap y).hom).IsPrincipal := by
  let _ := Q.proper
  let _ := Q.locallyFP
  let _ := Q.etaleBase
  let _ : IsLocallyNoetherian Q.base.left.1 :=
    LocallyOfFiniteType.isLocallyNoetherian Q.toBase.left.hom
  obtain ⟨V, r, W, hW, hd, hc⟩ := separate_nodes Q.π Q.nodal v
  let _ : IsLocallyNoetherian V.scheme := LocallyOfFiniteType.isLocallyNoetherian V.toBase
  refine ⟨V, r, W, hW, hd, hc, ?_, ?_⟩
  · rw [← range_on_separated_chart _ _ W hW, ← Q.boundary_support,
      Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] ; rfl
  · intro i y
    let _ := hc i
    exact principal_on_separated_node_sheet Q.π V.toBase (W i)
      (equationChart _ (IsAtWorstNodalOfRelativeDimensionOne.of_isPullback
        (IsPullback.of_hasPullback Q.π V.toBase) Q.nodal)) y

/-- A geometric point of the chosen model viewed on the original family. -/
def fieldPointAt {k : Type} [Field k] (hk : B.Contains (Spec (.of k)))
    (x : Spec (.of k) ⟶ Q.base.left.1) :
    Space.FieldValuedPoint B integerBase hZ (schemeSpace (family X).curve.base).obj :=
  let p := x ≫ Q.toBase.left.hom
  { carrier := k
    contained := hk
    toBase := p ≫ (family X).curve.base.hom.hom
    value := Over.homMk (⟨p⟩ : B.obj hk ⟶ (family X).curve.base.left)
      (ObjectProperty.hom_ext _ rfl) }

/-- On the actual geometric fibre, each node has a first-order deformation
in which precisely the other nodes persist. The scheme is tied to the pointed
family by the displayed cartesian square. -/
theorem fibre_deformations {k : Type} [Field k] [IsAlgClosed k]
    (hk : B.Contains (Spec (.of k))) (x : Spec (.of k) ⟶ Q.base.left.1) :
    let z := Q.fieldPointAt hk x
    ∃ (V : BigFppfOver B integerBase hZ) (v : V ⟶ z.siteObject)
      (m : yoneda.obj V ⟶ (family X).curve.total.obj),
      IsPullback m (yoneda.map v) (family X).curve.toBase.hom (yonedaEquiv.symm z.value) ∧
      genus v.left.hom = g ∧ ∃ hp : IsProper v.left.hom,
        letI := hp
        HasSeparatingFormalDeformations v.left.hom := by
  let z := Q.fieldPointAt hk x
  let _ : IsAlgClosed z.carrier := inferInstanceAs (IsAlgClosed k)
  obtain ⟨V, v, m, sq, hgen⟩ := fibreGenus X z
  have standing := CurveFamily.fibre_standing_of_isPrestableCurveFamily (prestable X) sq
  let _ : IsProper v.left.hom := standing.1
  have hn : IsAtWorstNodalOfRelativeDimensionOne v.left.hom := by
    apply (Space.holdsOnEveryEtaleChart_yoneda_map_iff B integerBase hZ
      isAtWorstNodalOfRelativeDimensionOne_isEtaleLocalOnSourceAndTarget v).1
    exact (Space.isAtWorstNodalOfRelativeDimensionOne_isStableUnderBaseChange B integerBase hZ).of_isPullback
      (CurveFamily.isPullback_schemeSpace_of_isPullback_yoneda sq) (prestable X).1
  exact ⟨V, v, m, sq, hgen, standing.1,
    hasSeparatingFormalDeformations_of_nodal v.left.hom hn standing.2.2.1 standing.2.2.2⟩

/-- Compare a field-valued fibre with the chosen scheme model. -/
theorem representedAtField {k : Type} [Field k] (hk : B.Contains (Spec (.of k)))
    (x : Spec (.of k) ⟶ Q.base.left.1) (V : BigFppfOver B integerBase hZ)
    (v : V ⟶ (Q.fieldPointAt hk x).siteObject) (m : yoneda.obj V ⟶ (family X).curve.total.obj)
    (sq : IsPullback m (yoneda.map v) (family X).curve.toBase.hom
      (yonedaEquiv.symm (Q.fieldPointAt hk x).value)) :
    ∃ q : V ⟶ Q.curve, schemeSpaceMap q ≫ Q.toCurve = ObjectProperty.homMk m ∧
      IsPullback q.left.hom v.left.hom Q.π x := by
  let z := Q.fieldPointAt hk x
  let a : z.siteObject ⟶ Q.base := Over.homMk (⟨x⟩ : z.siteObject.left ⟶ Q.base.left)
    (ObjectProperty.hom_ext _ (specULiftZIsTerminal.hom_ext _ _))
  have ha : a ≫ Q.toBase = z.value := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    rfl
  obtain ⟨q, hq, h⟩ := represented_fibre_square (schemeSpaceFunctor B integerBase hZ)
    (CurveFamily.isPullback_schemeSpace_of_isPullback_yoneda sq) Q.square a ha
  let _ := Space.preservesLimitsOfShape_walkingCospan_toScheme B integerBase hZ
  exact ⟨q, hq, h.map (BigFppfOver.toScheme B integerBase hZ)⟩

end Model

section LiftMarks

universe u

/-- Lift ordered markings of a scheme curve across an affine square-zero
thickening, into the relative smooth locus. The original maps only need to
pass through the smooth locus along the special fibre. Disjointness on points
persists because the thickening is surjective on underlying points. -/
theorem lift_smooth_marks {C S T T' : Scheme.{u}} (p : C ⟶ S)
    [LocallyOfFinitePresentation p] [IsAffine T] [IsAffine T']
    (i : T ⟶ T') (hi : Stacks.Thickenings.IsFirstOrderThickening i)
    (b : T' ⟶ S) {n : ℕ} (a : Fin n → (T ⟶ C))
    (hOver : ∀ j, a j ≫ p = i ≫ b)
    (smoothAt : ∀ j (x : T), a j x ∈ p.smoothLocus)
    (distinct : ∀ x : T, Function.Injective (fun j => a j x)) :
    ∃ l : Fin n → (T' ⟶ C),
      (∀ j, l j ≫ p = b) ∧ (∀ j, i ≫ l j = a j) ∧
      (∀ j (x : T'), l j x ∈ p.smoothLocus) ∧
      ∀ x : T', Function.Injective (fun j => l j x) := by
  classical
  let U := p.smoothLocus
  let v := U.ι ≫ p
  have hv : Smooth v := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    change (U.ι ≫ p).smoothLocus = ⊤
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    apply top_unique
    intro x _
    exact x.property
  let := hv
  have hr (j : Fin n) : Set.range (a j) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    exact smoothAt j x
  let a' (j : Fin n) := IsOpenImmersion.lift U.ι (a j) (hr j)
  have ha (j : Fin n) : a' j ≫ U.ι = a j := IsOpenImmersion.lift_fac _ _ _
  have lift (j : Fin n) : ∃ l : T' ⟶ U.toScheme, l ≫ v = b ∧ i ≫ l = a' j := by
    apply Stacks.Smooth.formallySmoothScheme_of_smooth v
      (inferInstanceAs (IsAffine T)) (inferInstanceAs (IsAffine T')) i hi (a' j) b
    change a' j ≫ U.ι ≫ p = i ≫ b
    rw [← Category.assoc, ha, hOver]
  choose l hl hla using lift
  have specializes (j : Fin n) : i ≫ l j ≫ U.ι = a j := by
    rw [← Category.assoc, hla, ha]
  refine ⟨fun j => l j ≫ U.ι, fun j => ?_, specializes, fun j z => ?_, ?_⟩
  · rw [Category.assoc]
    exact hl j
  · exact (l j z).property
  · intro z
    obtain ⟨x, rfl⟩ := hi.isThickening.2 z
    intro j k h
    apply distinct x
    change (i ≫ l j ≫ U.ι) x = (i ≫ l k ≫ U.ι) x at h
    rwa [specializes, specializes] at h

end LiftMarks

section StabilityAcrossThickening

/-- Express the marking condition for a represented projection using points of schemes. -/
theorem represented_marks_iff {V U : BigFppfOver B integerBase hZ} (p : V ⟶ U)
    [LocallyOfFinitePresentation p.left.hom] (σ : Fin n → (U ⟶ V)) :
    (∀ x : Space.points B integerBase hZ (yoneda.obj U),
      Function.Injective (fun r => Space.pointsMap B integerBase hZ _ (yoneda.map (σ r)) x) ∧
      ∀ r, Space.IsSmoothAt B integerBase hZ (yoneda.map p)
        (Space.pointsMap B integerBase hZ _ (yoneda.map (σ r)) x)) ↔
    ∀ x : U.left.1, Function.Injective (fun r => (σ r).left.hom x) ∧
      ∀ r, (σ r).left.hom x ∈ p.left.hom.smoothLocus := by
  let _ : LocallyOfFinitePresentation ((BigFppfOver.toScheme B integerBase hZ).map p) :=
    inferInstanceAs (LocallyOfFinitePresentation p.left.hom)
  let eu := Space.schemePointsHomeomorph B integerBase hZ U
  let ev := Space.schemePointsHomeomorph B integerBase hZ V
  have nat (r : Fin n) (x : U.left.1) :
      Space.pointsMap B integerBase hZ _ (yoneda.map (σ r)) (eu.symm x) =
        ev.symm ((σ r).left.hom x) :=
    Space.schemePointsHomeomorph_symm_naturality B integerBase hZ (σ r) x
  constructor
  · intro h x
    obtain ⟨inj, hs⟩ := h (eu.symm x)
    constructor
    · intro r s heq
      apply inj
      exact (nat r x).trans ((congrArg ev.symm heq).trans (nat s x).symm)
    · intro r
      have hr := hs r
      rw [nat] at hr
      have hsm := (Space.isSmoothAt_yoneda_map_iff B integerBase hZ p _).mp hr
      change ev (ev.symm ((σ r).left.hom x)) ∈ p.left.hom.smoothLocus at hsm
      simpa only [Homeomorph.apply_symm_apply] using hsm
  · intro h z
    obtain ⟨x, rfl⟩ := eu.symm.surjective z
    obtain ⟨inj, hs⟩ := h x
    constructor
    · intro r s heq
      apply inj
      apply ev.symm.injective
      simpa only [nat] using heq
    · intro r
      rw [nat]
      apply (Space.isSmoothAt_yoneda_map_iff B integerBase hZ p _).mpr
      change ev (ev.symm ((σ r).left.hom x)) ∈ p.left.hom.smoothLocus
      simpa only [Homeomorph.apply_symm_apply] using hs r

/-- An open condition on families descends along a map surjective on base points. -/
private theorem of_surjective_base {H : CurveFamily B hZ → Prop}
    (hH : IsOpenCurvesLocus B hZ H) {F G : CurveFamily B hZ} (m : F ⟶ G)
    (hm : Function.Surjective m.baseMap.left.hom) (hF : H F) : H G := by
  obtain ⟨W, hW, test⟩ := hH G
  have ht := (Space.factorsThrough_openSubspace_iff_points B integerBase hZ
    (schemeSpace G.base).2 (schemeSpace F.base).2 W hW (schemeSpaceMap m.baseMap).hom).mp
      ((test F m).mp hF)
  apply (test G (𝟙 G)).mpr
  apply (Space.factorsThrough_openSubspace_iff_points B integerBase hZ
    (schemeSpace G.base).2 (schemeSpace G.base).2 W hW _).mpr
  intro y _
  let e := Space.schemePointsHomeomorph B integerBase hZ G.base
  obtain ⟨z, hz⟩ := hm (e y)
  apply ht
  refine ⟨(Space.schemePointsHomeomorph B integerBase hZ F.base).symm z, ?_⟩
  exact (Space.schemePointsHomeomorph_symm_naturality B integerBase hZ m.baseMap z).trans
    ((congrArg e.symm hz).trans (e.symm_apply_apply y))

/-- Stability ascends across a thickening once the lifted sections have been
checked smooth and disjoint. Every geometric field test factors through the
closed subscheme because its source is reduced. -/
theorem stable_of_thickening {X Y : Pointed.Family B hZ n} (a : X ⟶ Y)
    (hi : Stacks.Thickenings.IsThickening a.val.baseMap.left.hom)
    (hX : Pointed.IsStable g X) (marks : Y.Admissible) : Pointed.IsStable g Y := by
  cases n with
  | zero =>
    exact (Pointed.isStable_zero Y).2
      (of_surjective_base (isOpenCurvesLocus_isStableCurveFamilyOfFibreGenus B hZ g)
        a.val hi.2 ((Pointed.isStable_zero X).1 hX))
  | succ n =>
    have openLocus : IsOpenCurvesLocus B hZ (fun C =>
        IsPrestableCurveFamily B hZ C ∧ CurveFamily.HasFieldPointFibreGenus B hZ C g) :=
      (C1590Private.isOpenCurvesLocus_and_hasFibresOfGenus
        (isOpenCurvesLocus_isPrestableCurveFamily B hZ) (fun _ h => h)
        (C1590Private.prestableGenusLociOpen_of (C1590Private.hasEtaleLocalSchemeCharts B hZ)) g).of_iff
          fun _ => Iff.rfl
    obtain ⟨hp, hg⟩ := of_surjective_base openLocus a.val hi.2 ⟨hX.2.1, hX.2.2.1⟩
    refine ⟨marks, hp, hg, ?_⟩
    intro K _ _ Z e b
    let i := a.val.baseMap.left.hom
    let f := b.val.baseMap.left.hom
    let : IsClosedImmersion i := hi.1
    let : IsReduced Z.curve.base.left.1 := isReduced_of_isOpenImmersion e.hom
    have ker_le : i.ker ≤ f.ker :=
      (Stacks.LiftInvertible.ker_le_nilradical_of_surjective i hi.2).trans
        (AlgebraicGeometry.nilradical_le_ker_of_isReduced f)
    let l : Z.curve.base ⟶ X.curve.base := integerOverMap (IsClosedImmersion.lift i f ker_le)
    have fac : l ≫ a.val.baseMap = b.val.baseMap :=
      (BigFppfOver.toScheme B integerBase hZ).map_injective (IsClosedImmersion.lift_fac i f ker_le)
    obtain ⟨c, _, _⟩ := Pointed.Family.projection_fibered.unique_lift a b l fac
    exact hX.2.2.2 K Z e c

end StabilityAcrossThickening

end Moduli.Curves.PointedFamilyBoundary

end
