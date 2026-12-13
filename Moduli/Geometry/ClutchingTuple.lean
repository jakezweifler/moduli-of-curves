module

public import Moduli.Geometry.BoundaryFibre
public import Moduli.Geometry.ClutchingAtlas
public import StacksFrontier.AlgebraicGeometry.Scheme.Reduction
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

/-!
# Marked nodes of a chart family give a continuous map to ordered branches

The incidence scheme is reduced, so we first work on the reduction of the
base. This leaves the space of points unchanged. Distinctness is tested by
the coordinate morphisms on residue fields, even when different geometric
branches lie over the same point of the normalization.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP Topology
open Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary

/-- Sections selecting pairwise distinct singular points in a family.
Extra singular points are allowed. -/
structure NodeSections {Y T : Scheme.{0}} (p : Y ⟶ T) [LocallyOfFinitePresentation p]
    (m : ℕ) where
  node : Fin m → (T ⟶ Y)
  «over» : ∀ i, node i ≫ p = 𝟙 T
  singular : ∀ i x, node i x ∉ p.smoothLocus
  distinct : ∀ x, Function.Injective (fun i => node i x)

namespace NodeSections

open BoundaryComplex

variable {Y T X U D : Scheme.{0}} {p : Y ⟶ T} [LocallyOfFinitePresentation p]
  {π : X ⟶ U} {ν : D ⟶ U} {q : Y ⟶ X} {u : T ⟶ U} {m : ℕ}

set_option maxHeartbeats 1200000 in
/-- An actual lift to the fibre power, with the chosen nodes as its coordinates. -/
theorem exists_power (s : NodeSections p m) (N : NodeNormalization π ν)
    (sq : IsPullback q p π u) (hπ : Flat π) :
    ∃ w : T.reduction ⟶ Power ν m,
      w ≫ base ν m = T.reductionι ≫ u ∧
      (∀ i, w ≫ coord ν i ≫ N.node = T.reductionι ≫ s.node i ≫ q) ∧
      ∀ t : T.reduction, Function.Injective
        (fun i : Fin m => (Power ν m).fromSpecResidueField (w t) ≫ coord ν i) := by
  letI : LocallyOfFinitePresentation π := N.lfp
  let a (i : Fin m) := T.reductionι ≫ s.node i ≫ q
  let j := (nodalIdeal π).subschemeι
  have range (i : Fin m) : Set.range (a i) ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    rw [show Set.range j = (π.smoothLocus : Set X)ᶜ from
      Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _]
    have hn := s.singular i (T.reductionι t)
    rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (Or.inl hπ)] at hn
    exact hn
  let d (i : Fin m) := IsClosedImmersion.liftOfReduced j (a i) (range i) ≫ N.identifies.inv
  have hd (i : Fin m) : d i ≫ N.node = a i := by
    simp only [d, NodeNormalization.node, Category.assoc, Iso.inv_hom_id_assoc]
    exact IsClosedImmersion.liftOfReduced_fac _ _ (range i)
  have hdν (i : Fin m) : d i ≫ ν = T.reductionι ≫ u := by
    rw [← N.node_over, ← Category.assoc, hd]
    unfold a
    rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc (s.node i) p u,
      s.over, Category.id_comp]
  let w : T.reduction ⟶ Power ν m := WidePullback.lift (T.reductionι ≫ u) d hdν
  have co (i : Fin m) : w ≫ coord ν i = d i := WidePullback.lift_π ..
  have cn (i : Fin m) : w ≫ coord ν i ≫ N.node = T.reductionι ≫ s.node i ≫ q := by
    rw [← Category.assoc, co, hd]
  refine ⟨w, WidePullback.lift_base .., cn, ?_⟩
  intro t i k hik
  have e := congrArg (fun f => Spec.map (w.residueFieldMap t) ≫ f ≫ N.node) hik
  have eq : T.reduction.fromSpecResidueField t ≫ T.reductionι ≫ s.node i ≫ q =
      T.reduction.fromSpecResidueField t ≫ T.reductionι ≫ s.node k ≫ q := by
    simpa only [Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
      cn] using e
  have nodes : T.reduction.fromSpecResidueField t ≫ T.reductionι ≫ s.node i =
      T.reduction.fromSpecResidueField t ≫ T.reductionι ≫ s.node k := by
    apply sq.hom_ext
    · simpa only [Category.assoc] using eq
    · simp only [Category.assoc, s.over]
  apply s.distinct (T.reductionι t)
  simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using
    congrArg (fun f : Spec (T.reduction.residueField t) ⟶ Y => f default) nodes

/-- Pull the chosen singular sections along a cartesian diagram.
Flatness is only needed for the original family. -/
def changeBase [LocallyOfFinitePresentation π] (s : NodeSections π m)
    (sq : IsPullback q p π u) (hπ : Flat π) : NodeSections p m := by
  let t (i : Fin m) := sq.lift (u ≫ s.node i) (𝟙 T)
    (by rw [Category.assoc, s.over, Category.comp_id, Category.id_comp])
  have fst (i : Fin m) : t i ≫ q = u ≫ s.node i := sq.lift_fst _ _ _
  have pt (i : Fin m) (x : T) : q (t i x) = s.node i (u x) := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun f : T ⟶ X => f x) (fst i)
  refine ⟨t, fun i => sq.lift_snd _ _ _, ?_, ?_⟩
  · intro i x
    rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (Or.inl hπ)]
    change q (t i x) ∉ π.smoothLocus
    rw [pt]
    exact s.singular i (u x)
  · intro x i j hij
    apply s.distinct (u x)
    exact (pt i x).symm.trans ((congrArg q hij).trans (pt j x))

end NodeSections

namespace Atlas.CurveModel

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)

open BoundaryComplex PointedFamilyBoundary LocalBranches

set_option maxHeartbeats 1200000 in
/-- Read the selected singular sections in a pullback of the atlas family as
a continuous map to ordered branches. The equations describe all coordinates
on the reduction, without a reducedness assumption on the base. -/
theorem exists_tuple_of_nodeSections (I : Labelsᵒᵖ)
    {Y T : Scheme.{0}} {p : Y ⟶ T} [LocallyOfFinitePresentation p]
    {u : T ⟶ A.groupoid.objects.left} {q : Y ⟶ C.total.left.1}
    (sq : IsPullback q p C.π u) (s : NodeSections p I.unop.card) :
    ∃ (f : C(T, A.Tuple I)) (w : T.reduction ⟶ Power A.branchMap I.unop.card),
      (∀ t : T.reduction, (f (T.reductionι t)).val = w t) ∧
      w ≫ base A.branchMap I.unop.card = T.reductionι ≫ u ∧
      ∀ i, w ≫ coord A.branchMap i ≫ (C.nodeNormalization h).node =
        T.reductionι ≫ s.node i ≫ q := by
  have hπ : Flat C.π := flat (globalNodeModel C).nodal.1.1
  obtain ⟨w, hb, hc, hi⟩ := s.exists_power (C.nodeNormalization h) sq hπ
  let e : T.reduction ≃ₜ T := (show IsHomeomorph T.reductionι from
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨T.reductionι.isClosedEmbedding.isEmbedding, T.surjective_reductionι⟩).homeomorph
  let F : C(T.reduction, A.Tuple I) :=
    ⟨fun t => ⟨w t, hi t⟩, w.continuous.subtype_mk _⟩
  refine ⟨F.comp ⟨e.symm, e.symm.continuous⟩, w, ?_, hb, hc⟩
  intro t
  change w (e.symm (e t)) = w t
  rw [e.symm_apply_apply]

end Atlas.CurveModel

namespace EtalePresentation

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {S : BigFppfOver B integerBase hZ} {g n : ℕ}

/-- A scheme representative of the input family on its actual base. -/
structure InputCurve
    (X : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.obj) where
  total : BigFppfOver B integerBase hZ
  projection : total ⟶ (Over.map S.hom).obj X.x
  represents : schemeSpace total ≅ X.y.obj.curve.total
  «over» : represents.hom ≫ X.y.obj.curve.toBase =
    schemeSpaceMap projection ≫ schemeSpaceMap (eqToHom (X.hy.trans X.hx.symm).symm)

variable {X : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.obj}

abbrev InputCurve.π (M : InputCurve X) : M.total.left.1 ⟶ X.x.left.1 :=
  M.projection.left.hom

/-- The scheme representative is a model in the sense of the family boundary. -/
def InputCurve.model (M : InputCurve X) : PointedFamilyBoundary.Model X.y where
  base := (Over.map S.hom).obj X.x
  curve := M.total
  toBase := eqToHom (X.hy.trans X.hx.symm).symm
  projection := M.projection
  toCurve := M.represents.hom
  square := by
    let F := schemeSpaceFunctor B integerBase hZ
    let b : (Over.map S.hom).obj X.x ≅ X.y.obj.curve.base :=
      eqToIso (X.hy.trans X.hx.symm).symm
    have sq := @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _
      M.represents.isIso_hom (F.mapIso b).isIso_hom
      (show CommSq M.represents.hom (F.map M.projection) X.y.obj.curve.toBase
        (F.map b.hom) from ⟨M.over⟩)
    exact sq
  etaleBase := by
    change Etale ((BigFppfOver.toScheme B integerBase hZ).map
      (eqToHom (X.hy.trans X.hx.symm).symm))
    infer_instance

instance InputCurve.locallyFP (M : InputCurve X) : LocallyOfFinitePresentation M.π :=
  M.model.locallyFP

/-- The original marked sections in the chosen scheme representative. -/
abbrev InputCurve.mark (M : InputCurve X) (i : Fin n) : X.x.left.1 ⟶ M.total.left.1 :=
  (M.model.mark i).left.hom

private theorem family_map_over
    {D V W : Type*} [Category* D] [Category* V] [Category* W]
    {G : D ⥤ W} {p : D ⥤ V} (F : V ⥤ W) (e : G = p ⋙ F)
    {x y : D} {R T : V} {k : R ⟶ T} (m : x ⟶ y) (hm : p.IsHomLift k m)
    (hs : G.obj x = F.obj R) (ht : G.obj y = F.obj T) :
    eqToHom hs.symm ≫ G.map m = F.map k ≫ eqToHom ht.symm := by
  subst G
  change eqToHom hs.symm ≫ F.map (p.map m) = F.map k ≫ eqToHom ht.symm
  rw [IsHomLift.fac' p k m]
  simp [eqToHom_map]

private theorem mark_comparison {D E : Type*} [Category* D] [Category* E] (F : D ⥤ E)
    {T V U S Y : D} {L X : E} (b : T ⟶ S) (bx : V ⟶ U)
    (a : S ⟶ U) (k : T ⟶ V) (w : b ≫ a = k ≫ bx)
    (f : L ⟶ X) (e : F.obj Y ≅ X) (μ : F.obj S ⟶ L)
    (μ' : F.obj U ⟶ X) (m : V ⟶ Y)
    (hf : μ ≫ f = F.map a ≫ μ') (hm : F.map m ≫ e.hom = F.map bx ≫ μ') :
    (F.map b ≫ μ) ≫ f ≫ e.inv = F.map k ≫ F.map m := by
  rw [← Category.assoc, e.comp_inv_eq, Category.assoc, hf,
    ← Category.assoc (F.map b) (F.map a), ← F.map_comp, w, F.map_comp,
    Category.assoc, Category.assoc, hm]

private theorem compare_representatives {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) [F.Full] [F.Faithful] {P Y Z T V U : D}
    (a : P ⟶ Y) (b : P ⟶ T) (p : Y ⟶ V) (k : T ⟶ V) (π : Z ⟶ U) (u : T ⟶ U)
    (rep : IsPullback (F.map a) (F.map b) (F.map p) (F.map k))
    {L : E} (l : L ⟶ F.obj Y) (r : L ⟶ F.obj T) (q : L ⟶ F.obj Z)
    (left : IsPullback l r (F.map p) (F.map k))
    (right : IsPullback q r (F.map π) (F.map u))
    {n : ℕ} (m : Fin n → (V ⟶ Y)) (m' : Fin n → (U ⟶ Z))
    (μ : Fin n → (F.obj T ⟶ L)) (hμ : ∀ i, μ i ≫ r = 𝟙 _)
    (hl : ∀ i, μ i ≫ l = F.map k ≫ F.map (m i))
    (hq : ∀ i, μ i ≫ q = F.map u ≫ F.map (m' i)) :
    ∃ (v : P ⟶ Z) (t : Fin n → (T ⟶ P)), IsPullback v b π u ∧
      (∀ i, t i ≫ b = 𝟙 _) ∧ (∀ i, t i ≫ a = k ≫ m i) ∧
      (∀ i, t i ≫ v = u ≫ m' i) := by
  let e := rep.isoIsPullback _ _ left
  have ea : e.hom ≫ l = F.map a := rep.isoIsPullback_hom_fst _ _ left
  have eb : e.hom ≫ r = F.map b := rep.isoIsPullback_hom_snd _ _ left
  let v := F.preimage (e.hom ≫ q)
  have hv : F.map v = e.hom ≫ q := F.map_preimage _
  let t (i : Fin n) := F.preimage (μ i ≫ e.inv)
  have ht (i : Fin n) : F.map (t i) = μ i ≫ e.inv := F.map_preimage _
  refine ⟨v, t, IsPullback.of_map_of_faithful F ?_, ?_, ?_, ?_⟩
  · apply right.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simpa only [Iso.refl_hom, Category.comp_id] using hv.symm
    · simpa only [Iso.refl_hom, Category.comp_id] using eb
    · simp
    · simp
  · intro i
    apply F.map_injective
    simpa only [Functor.map_comp, F.map_id, ht, ← eb, Category.assoc,
      Iso.inv_hom_id_assoc] using hμ i
  · intro i
    apply F.map_injective
    simpa only [Functor.map_comp, ht, ← ea, Category.assoc,
      Iso.inv_hom_id_assoc] using hl i
  · intro i
    apply F.map_injective
    simpa only [Functor.map_comp, ht, hv, Category.assoc,
      Iso.inv_hom_id_assoc] using hq i

set_option maxHeartbeats 6000000 in
/-- A lift to the atlas identifies the base change of the input family
with the base change of the atlas curve. Both squares are cartesian. -/
theorem InputCurve.exists_common_pullback (M : InputCurve X)
    {A : Atlas B hZ S g n} (C : A.CurveModel)
    {V : BigFppfOver B S.left.1 S.left.2} {k : V ⟶ X.x}
    (l : A.presentation.Lift X k) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ V.left.1) (a : Y ⟶ M.total.left.1)
      (q : Y ⟶ C.total.left.1) (m : Fin n → (V.left.1 ⟶ Y)),
      IsPullback a p M.π k.left.hom ∧ IsPullback q p C.π l.chart.left.hom ∧
      (∀ i, m i ≫ p = 𝟙 _) ∧ (∀ i, m i ≫ a = k.left.hom ≫ M.mark i) ∧
      (∀ i, m i ≫ q = l.chart.left.hom ≫ C.mark i) := by
  let P := A.presentation
  let z : Over P.U := Over.mk l.chart
  let c : z ⟶ Over.mk (𝟙 P.U) := Over.homMk l.chart (Category.comp_id _)
  let J := Over.map S.hom
  let K := Pointed.markedFamilyOver S g n
  let F := schemeSpaceFunctor B integerBase hZ
  let L := P.marked z
  let b : J.obj V ≅ L.curve.base := eqToIso (Functor.congr_obj P.family_over z).symm
  let bx : J.obj X.x ≅ X.y.obj.curve.base := eqToIso (X.hy.trans X.hx.symm).symm
  let bu : A.absoluteChart ≅ A.family.curve.base := eqToIso A.family_base.symm
  let e := F.mapIso b
  let r := L.curve.toBase ≫ e.inv
  let f : L ⟶ X.y.obj := K.map l.map
  let t : L ⟶ A.family := K.map (P.toStable.map c)
  have hc : (Over.forget P.U).IsHomLift l.chart c :=
    (inferInstance : (Over.forget P.U).IsHomLift ((Over.forget P.U).map c) c)
  have hc' : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p.IsHomLift
      l.chart (P.toStable.map c) := (Functor.isHomLift_map_iff_of_comp_eq
        (Over.forget P.U) _ P.toStable.toFunctor P.toStable.w l.chart c).2 hc
  have wf : b.hom ≫ f.val.baseMap = J.map k ≫ bx.hom :=
    family_map_over J (official_family_over S g n) l.map l.over
      (Functor.congr_obj P.family_over z) (X.hy.trans X.hx.symm)
  have wt : b.hom ≫ t.val.baseMap = J.map l.chart ≫ bu.hom :=
    family_map_over J (official_family_over S g n) (P.toStable.map c) hc'
      (Functor.congr_obj P.family_over z) A.family_base
  have left : IsPullback (f.val.totalMap ≫ M.represents.inv) r
      (F.map M.projection) (F.map (J.map k)) := by
    apply f.val.cartesian.of_iso' (Iso.refl _) M.represents e (F.mapIso bx)
    · exact (Category.id_comp f.val.totalMap).trans (M.represents.comp_inv_eq.mp rfl)
    · exact (Category.id_comp L.curve.toBase).trans (e.comp_inv_eq.mp rfl)
    · exact M.over
    · exact (F.map_comp _ _).symm.trans ((congrArg F.map wf).trans (F.map_comp _ _))
  have right : IsPullback (t.val.totalMap ≫ C.represents.inv) r
      (F.map C.projection) (F.map (J.map l.chart)) := by
    apply t.val.cartesian.of_iso' (Iso.refl _) C.represents e (F.mapIso bu)
    · exact (Category.id_comp t.val.totalMap).trans (C.represents.comp_inv_eq.mp rfl)
    · exact (Category.id_comp L.curve.toBase).trans (e.comp_inv_eq.mp rfl)
    · exact C.over_base
    · exact (F.map_comp _ _).symm.trans ((congrArg F.map wt).trans (F.map_comp _ _))
  let a := pullback.fst M.projection (J.map k)
  let d := pullback.snd M.projection (J.map k)
  have rep : IsPullback (F.map a) (F.map d) (F.map M.projection) (F.map (J.map k)) :=
    isPullback_schemeSpaceMap_iff.mpr (IsPullback.of_hasPullback M.projection (J.map k))
  let μ (i : Fin n) := e.hom ≫ L.mark i
  have hμ (i : Fin n) : μ i ≫ r = 𝟙 _ := by
    have hsec : L.mark i ≫ r = e.inv :=
      (Category.assoc (L.mark i) L.curve.toBase e.inv).symm.trans
        ((eq_whisker (L.section_comp i) e.inv).trans (Category.id_comp e.inv))
    exact (Category.assoc e.hom (L.mark i) r).trans
      ((whisker_eq e.hom hsec).trans e.hom_inv_id)
  have hleft (i : Fin n) : μ i ≫ f.val.totalMap ≫ M.represents.inv =
      F.map (J.map k) ≫ F.map (M.model.mark i) :=
    mark_comparison F b.hom bx.hom f.val.baseMap (J.map k) wf f.val.totalMap
      M.represents (L.mark i) (X.y.obj.mark i) (M.model.mark i) (f.property i)
      (M.model.mark_toCurve i)
  have hright (i : Fin n) : μ i ≫ t.val.totalMap ≫ C.represents.inv =
      F.map (J.map l.chart) ≫ F.map (C.sectionMap i) :=
    mark_comparison F b.hom bu.hom t.val.baseMap (J.map l.chart) wt t.val.totalMap
      C.represents (L.mark i) (A.family.mark i) (C.sectionMap i) (t.property i)
      (C.marks_agree i)
  obtain ⟨q, m, hq, hm, hl, hr⟩ := compare_representatives F a d M.projection
    (J.map k) C.projection (J.map l.chart) rep _ r _ left right
    M.model.mark C.sectionMap μ hμ hleft hright
  let H := BigFppfOver.toScheme B integerBase hZ
  let _ := Space.preservesLimitsOfShape_walkingCospan_toScheme B integerBase hZ
  refine ⟨H.obj (pullback M.projection (J.map k)), H.map d, H.map a, H.map q,
    fun i => H.map (m i), (IsPullback.of_hasPullback M.projection (J.map k)).map H,
    hq.map H, ?_, ?_, ?_⟩
  · intro i
    exact (H.map_comp _ _).symm.trans ((congrArg H.map (hm i)).trans (H.map_id _))
  · intro i
    exact (H.map_comp _ _).symm.trans ((congrArg H.map (hl i)).trans (H.map_comp _ _))
  · intro i
    exact (H.map_comp _ _).symm.trans ((congrArg H.map (hr i)).trans (H.map_comp _ _))

end EtalePresentation

namespace EtalePresentation.InputCurve

open BoundaryComplex

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  {X : (restrictToBase (DeltaG.complexBaseObject B hZ hC)
    (Pointed.moduliStableCurves B hZ g n)).val.obj}

/-- On a member of the covering family we retain both cartesian squares,
the chosen sections, and all the equations identifying the tuple. -/
structure LocalTuple (M : InputCurve X) (C : A.CurveModel) (h : DeltaGN.StableRange g n)
    (I : Labelsᵒᵖ) (s : NodeSections M.π I.unop.card)
    {V : BigFppfOver B (Spec (CommRingCat.of ℂ)) hC} {k : V ⟶ X.x}
    (l : A.presentation.Lift X k) where
  curve : Scheme.{0}
  projection : curve ⟶ V.left.1
  toInput : curve ⟶ M.total.left.1
  toChart : curve ⟶ C.total.left.1
  input_square : IsPullback toInput projection M.π k.left.hom
  chart_square : IsPullback toChart projection C.π l.chart.left.hom
  mark : Fin n → (V.left.1 ⟶ curve)
  mark_over : ∀ i, mark i ≫ projection = 𝟙 _
  mark_input : ∀ i, mark i ≫ toInput = k.left.hom ≫ M.mark i
  mark_chart : ∀ i, mark i ≫ toChart = l.chart.left.hom ≫ C.mark i
  node : Fin I.unop.card → (V.left.1 ⟶ curve)
  node_over : ∀ i, node i ≫ projection = 𝟙 _
  node_input : ∀ i, node i ≫ toInput = k.left.hom ≫ s.node i
  tuple : C(V.left.1, A.Tuple I)
  power : V.left.1.reduction ⟶ Power A.branchMap I.unop.card
  points : ∀ t : V.left.1.reduction, (tuple (V.left.1.reductionι t)).val = power t
  base_eq : power ≫ base A.branchMap I.unop.card = V.left.1.reductionι ≫ l.chart.left.hom
  coord_eq : ∀ i, power ≫ coord A.branchMap i ≫ (C.nodeNormalization h).node =
    V.left.1.reductionι ≫ node i ≫ toChart

set_option maxHeartbeats 4000000 in
/-- The marked nodes of an input family define a local tuple on every atlas lift. -/
theorem exists_localTuple (M : InputCurve X) (C : A.CurveModel)
    (h : DeltaGN.StableRange g n) (I : Labelsᵒᵖ) (s : NodeSections M.π I.unop.card)
    {V : BigFppfOver B (Spec (CommRingCat.of ℂ)) hC} {k : V ⟶ X.x}
    (l : A.presentation.Lift X k) : Nonempty (M.LocalTuple C h I s l) := by
  obtain ⟨Y, p, a, q, m, left, right, hm, hl, hr⟩ := M.exists_common_pullback C l
  letI : LocallyOfFinitePresentation p :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) left M.locallyFP
  have hp : Flat M.π := AlgebraicGeometry.flat M.model.nodal.1.1
  let t := s.changeBase left hp
  obtain ⟨f, w, hf, hb, hc⟩ := C.exists_tuple_of_nodeSections h I right t
  exact ⟨⟨Y, p, a, q, left, right, m, hm, hl, hr, t.node, t.over,
    fun i => left.lift_fst _ _ _, f, w, hf, hb, hc⟩⟩

set_option maxHeartbeats 4000000 in
/-- The actual cover and its maps to the ordered-branch space. -/
theorem exists_tuple_cover (M : InputCurve X) (C : A.CurveModel)
    (h : DeltaGN.StableRange g n) (I : Labelsᵒᵖ) (s : NodeSections M.π I.unop.card) :
    ∃ E : PreZeroHypercover.{1} X.x,
      BigFppfOver.IsCovering B (Spec (CommRingCat.of ℂ)) hC ⟨X.x, E⟩ ∧
      (∀ i, IsOpenMap (B.inclusion.map (E.f i).left)) ∧
      (∀ x : X.x.left.1, ∃ i, x ∈ Set.range (B.inclusion.map (E.f i).left)) ∧
      ∀ i, ∃ l : A.presentation.Lift X (E.f i), Nonempty (M.LocalTuple C h I s l) := by
  obtain ⟨E, hE, ho, hs, hl⟩ := A.presentation.exists_open_cover X
  refine ⟨E, hE, ho, hs, ?_⟩
  intro i
  obtain ⟨l⟩ := hl i
  exact ⟨l, M.exists_localTuple C h I s l⟩

end EtalePresentation.InputCurve
end Moduli.Curves.PointedBoundary

end
