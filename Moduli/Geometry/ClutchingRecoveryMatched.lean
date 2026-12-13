module

public import Moduli.Geometry.ClutchingRecoveryFrames
public import Moduli.Geometry.ClutchingRecoveryData
public import Moduli.Geometry.ClutchingRecoveryAtlas
import all Moduli.Geometry.ClutchingTuple
import StacksFrontier.AlgebraicGeometry.Quot.CurvesH01

/-!
# From a pointed isomorphism to an actual matched tuple

Use the common pointed curve to give two maps to the chart in the
stable stack. The universal arrow comparison gives an actual arrow
and a common family over the arrow scheme. We keep the map from the
original common curve, so each chosen node section still has its two
prescribed images in the chart.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.StablePair Moduli.Curves.LocalBranches
open BoundaryComplex

namespace Moduli.Curves.PointedBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {g n : ℕ}

namespace Atlas.CurveModel

section Factor

variable {S : BigFppfOver B integerBase hZ} {A : Atlas B hZ S g n}

set_option maxHeartbeats 5000000 in
private theorem factor_pointed {W : BigFppfOver B S.left.1 S.left.2}
    (s t : W ⟶ A.chartSite)
    (X : Pointed.Family B hZ n) (hx : X.curve.base = (Over.map S.hom).obj W)
    (a b : X ⟶ A.family)
    (ha : eqToHom hx.symm ≫ a.val.baseMap =
      (Over.map S.hom).map s ≫ eqToHom A.family_base.symm)
    (hb : eqToHom hx.symm ≫ b.val.baseMap =
      (Over.map S.hom).map t ≫ eqToHom A.family_base.symm) :
    let P := A.presentation
    let J := Over.map S.hom
    ∃ (Z : Pointed.Family B hZ n) (j : W ⟶ P.R) (qs qt : Z ⟶ A.family) (d : X ⟶ Z)
      (e : J.obj P.R ≅ Z.curve.base),
      e.hom ≫ qs.val.baseMap = J.map P.source ≫ eqToHom A.family_base.symm ∧
      e.hom ≫ qt.val.baseMap = J.map P.target ≫ eqToHom A.family_base.symm ∧
      eqToHom hx.symm ≫ d.val.baseMap = J.map j ≫ e.hom ∧
      j ≫ P.source = s ∧ j ≫ P.target = t ∧ d ≫ qs = a ∧ d ≫ qt = b := by
  let P := A.presentation
  let J := Over.map S.hom
  let Y := restrictToBase S (Pointed.moduliStableCurves B hZ g n)
  let K := Pointed.markedFamilyOver S g n
  have hX := Pointed.stable_of_hom a P.chartObject.property
  let x : Y.val.obj :=
    { base := J.obj W, x := W, y := ⟨X,hX⟩, hx := rfl, hy := hx
      iso := eqToIso hx.symm
      vertical := IsHomLift.of_fac' (𝟭 _) (𝟙 (J.obj W)) (eqToHom hx.symm) rfl hx
        (by simp) }
  let c := P.toStable.obj (Over.mk (𝟙 P.U))
  have hc : c.x = P.U := P.toStable.w_obj (Over.mk (𝟙 P.U))
  have mk (u : W ⟶ P.U) (f : X ⟶ A.family)
      (hf : eqToHom hx.symm ≫ f.val.baseMap = J.map u ≫ eqToHom A.family_base.symm) :
      ∃ m : x ⟶ c, Y.val.p.IsHomLift u m ∧ K.map m = f := by
    let u' : W ⟶ c.x := u ≫ eqToHom hc.symm
    let v : x.y ⟶ c.y := ObjectProperty.homMk f
    have hv : c.iso.hom = eqToHom (c.hx.trans c.hy.symm) := by
      have := c.vertical
      have eq := IsHomLift.fac' (𝟭 _) (𝟙 c.base) c.iso.hom
      simpa only [Functor.id_map,Category.id_comp,eqToHom_trans] using eq
    let m : x ⟶ c := TwoFibreProductOver.Hom.mk' (P := x) (Q := c) u' v
      (by
        change eqToHom hx.symm ≫ f.val.baseMap ≫ eqToHom c.hy =
          eqToHom (rfl : J.obj W = J.obj W) ≫ J.map u' ≫ eqToHom c.hx
        rw [← Category.assoc, hf]
        simp only [u',Functor.map_comp,eqToHom_map,Category.assoc,
          eqToHom_refl,Category.id_comp,eqToHom_trans]
        exact congrArg (J.map u ≫ ·) (eqToHom_trans _ _))
      (by
        change J.map u' ≫ c.iso.hom = eqToHom hx.symm ≫ f.val.baseMap
        rw [hv, hf]
        simp only [u',Functor.map_comp,eqToHom_map,Category.assoc,eqToHom_trans]
        rfl)
    refine ⟨m, IsHomLift.of_fac' Y.val.p u m rfl hc ?_, rfl⟩
    change u' = eqToHom (rfl : W = W) ≫ u ≫ eqToHom hc.symm
    simp only [u',eqToHom_refl,Category.id_comp]
  obtain ⟨m,hm,ma⟩ := mk s a ha
  obtain ⟨l,hl,lb⟩ := mk t b hb
  obtain ⟨Z,j,qs,qt,d,hs,ht,hd,js,jt,ds,dt⟩ := P.factor_comparison s t m l hm hl
  have hZ' : (K.obj Z).curve.base = J.obj P.R :=
    (Z.hy.trans Z.hx.symm).trans (congrArg J.obj (IsHomLift.domain_eq Y.val.p P.source qs))
  refine ⟨K.obj Z,j,K.map qs,K.map qt,K.map d,eqToIso hZ'.symm,?_,?_,?_,js,jt,?_,?_⟩
  · exact EtalePresentation.family_map_over J (EtalePresentation.official_family_over S g n)
      qs hs hZ' A.family_base
  · exact EtalePresentation.family_map_over J (EtalePresentation.official_family_over S g n)
      qt ht hZ' A.family_base
  · exact EtalePresentation.family_map_over J (EtalePresentation.official_family_over S g n)
      d hd hx hZ'
  · exact (K.map_comp d qs).symm.trans ((congrArg K.map ds).trans ma)
  · exact (K.map_comp d qt).symm.trans ((congrArg K.map dt).trans lb)

/-- Descend a comparison into a chosen pullback representing the
source fibre. The same representative also gives the target square. -/
private theorem transfer_comparison {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) [F.Full] [F.Faithful] {X U R T V W : D}
    (a : T ⟶ X) (r : T ⟶ R) (π : X ⟶ U) (s t : R ⟶ U)
    (rep : IsPullback (F.map a) (F.map r) (F.map π) (F.map s))
    {Y : E} (qs qt : Y ⟶ F.obj X) (ρ : Y ⟶ F.obj R)
    (hs : IsPullback qs ρ (F.map π) (F.map s))
    (ht : IsPullback qt ρ (F.map π) (F.map t))
    (d : F.obj V ⟶ Y) (j : W ⟶ R) (v : V ⟶ W) (f g : V ⟶ X)
    (hv : d ≫ ρ = F.map v ≫ F.map j) (hf : d ≫ qs = F.map f) (hg : d ≫ qt = F.map g) :
    ∃ (b : T ⟶ X) (k : V ⟶ T), IsPullback b r π t ∧ k ≫ r = v ≫ j ∧
      k ≫ a = f ∧ k ≫ b = g := by
  let e := rep.isoIsPullback _ _ hs
  have ea : e.hom ≫ qs = F.map a := rep.isoIsPullback_hom_fst _ _ hs
  have er : e.hom ≫ ρ = F.map r := rep.isoIsPullback_hom_snd _ _ hs
  let b := F.preimage (e.hom ≫ qt)
  let k := F.preimage (d ≫ e.inv)
  have eb : F.map b = e.hom ≫ qt := F.map_preimage _
  have ek : F.map k = d ≫ e.inv := F.map_preimage _
  refine ⟨b,k,IsPullback.of_map_of_faithful F ?_,?_,?_,?_⟩
  · apply ht.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simpa only [Iso.refl_hom, Category.comp_id] using eb.symm
    · simpa only [Iso.refl_hom, Category.comp_id] using er
    · simp
    · simp
  · apply F.map_injective
    simpa only [Functor.map_comp,ek,← er,Category.assoc,Iso.inv_hom_id_assoc] using hv
  · apply F.map_injective
    simpa only [Functor.map_comp,ek,← ea,Category.assoc,Iso.inv_hom_id_assoc] using hf
  · apply F.map_injective
    simpa only [Functor.map_comp,ek,eb,Category.assoc,Iso.inv_hom_id_assoc] using hg

set_option maxHeartbeats 5000000 in
private theorem factor_site (C : A.CurveModel) {W : BigFppfOver B S.left.1 S.left.2}
    (s t : W ⟶ A.chartSite) {V : BigFppfOver B integerBase hZ}
    (v : V ⟶ (Over.map S.hom).obj W) (f g : V ⟶ C.total)
    (hf : IsPullback f v C.projection ((Over.map S.hom).map s))
    (hg : IsPullback g v C.projection ((Over.map S.hom).map t))
    (μ : Fin n → ((Over.map S.hom).obj W ⟶ V))
    (hμ : ∀ i, μ i ≫ v = 𝟙 _)
    (mf : ∀ i, μ i ≫ f = (Over.map S.hom).map s ≫ C.sectionMap i)
    (mg : ∀ i, μ i ≫ g = (Over.map S.hom).map t ≫ C.sectionMap i) :
    let P := A.presentation
    let J := Over.map S.hom
    ∃ (j : W ⟶ P.R), j ≫ P.source = s ∧ j ≫ P.target = t ∧
      ∃ (Z : BigFppfOver B integerBase hZ) (ρ : Z ⟶ J.obj P.R)
        (qs qt : Z ⟶ C.total) (k : V ⟶ Z),
        IsPullback qs ρ C.projection (J.map P.source) ∧
        IsPullback qt ρ C.projection (J.map P.target) ∧
        k ≫ ρ = v ≫ J.map j ∧ k ≫ qs = f ∧ k ≫ qt = g := by
  let P := A.presentation
  let J := Over.map S.hom
  let F := schemeSpaceFunctor B integerBase hZ
  let bu : A.absoluteChart ≅ A.family.curve.base := eqToIso A.family_base.symm
  have chart := @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _
    C.represents.isIso_hom (F.mapIso bu).isIso_hom
    (show CommSq C.represents.hom (F.map C.projection) A.family.curve.toBase
      (F.map bu.hom) from ⟨C.over_base⟩)
  have sq (u : W ⟶ P.U) (w : V ⟶ C.total)
      (hw : IsPullback w v C.projection (J.map u)) :
      IsPullback (F.map w ≫ C.represents.hom) (F.map v) A.family.curve.toBase
        (F.map (J.map u ≫ bu.hom)) := by
    exact Eq.mpr (congrArg (IsPullback (F.map w ≫ C.represents.hom)
      (F.map v) A.family.curve.toBase) (F.map_comp (J.map u) bu.hom))
      ((isPullback_schemeSpaceMap hw).paste_horiz chart)
  let X₀ := A.family.curve.ofIsPullback B hZ (J.map s ≫ bu.hom) _ _ (sq s f hf)
  let X : Pointed.Family B hZ n :=
    ⟨X₀,fun i => F.map (μ i),fun i =>
      (F.map_comp (μ i) v).symm.trans ((congrArg F.map (hμ i)).trans (F.map_id _))⟩
  let cmp (u : W ⟶ P.U) (w : V ⟶ C.total)
      (hw : IsPullback w v C.projection (J.map u))
      (mw : ∀ i, μ i ≫ w = J.map u ≫ C.sectionMap i) : X ⟶ A.family :=
    ⟨⟨J.map u ≫ bu.hom,F.map w ≫ C.represents.hom,sq u w hw⟩,fun i => by
      change F.map (μ i) ≫ F.map w ≫ C.represents.hom =
        F.map (J.map u ≫ bu.hom) ≫ A.family.mark i
      have hmark : F.map (C.sectionMap i) ≫ C.represents.hom =
          F.map bu.hom ≫ A.family.mark i := C.marks_agree i
      have hμw : F.map (μ i) ≫ F.map w = F.map (J.map u) ≫ F.map (C.sectionMap i) :=
        (F.map_comp _ _).symm.trans ((congrArg F.map (mw i)).trans (F.map_comp _ _))
      calc
        _ = (F.map (μ i) ≫ F.map w) ≫ C.represents.hom := (Category.assoc _ _ _).symm
        _ = (F.map (J.map u) ≫ F.map (C.sectionMap i)) ≫ C.represents.hom :=
          congrArg (· ≫ C.represents.hom) hμw
        _ = F.map (J.map u) ≫ F.map bu.hom ≫ A.family.mark i :=
          (Category.assoc _ _ _).trans (congrArg (F.map (J.map u) ≫ ·) hmark)
        _ = _ := (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ A.family.mark i) (F.map_comp _ _).symm)⟩
  obtain ⟨Z,j,qs,qt,d,b,hs,ht,hd,js,jt,ds,dt⟩ := factor_pointed (A := A) s t X rfl
    (cmp s f hf mf) (cmp t g hg mg) (Category.id_comp _) (Category.id_comp _)
  let e := F.mapIso b
  let ρ := Z.curve.toBase ≫ e.inv
  let q (a : Z ⟶ A.family) := a.val.totalMap ≫ C.represents.inv
  have square (a : Z ⟶ A.family) (i : P.R ⟶ P.U)
      (w : b.hom ≫ a.val.baseMap = J.map i ≫ bu.hom) :
      IsPullback (q a) ρ (F.map C.projection) (F.map (J.map i)) := by
    apply a.val.cartesian.of_iso' (Iso.refl _) C.represents e (F.mapIso bu)
    · exact (Category.id_comp a.val.totalMap).trans (C.represents.comp_inv_eq.mp rfl)
    · exact (Category.id_comp Z.curve.toBase).trans (e.comp_inv_eq.mp rfl)
    · exact C.over_base
    · exact (F.map_comp _ _).symm.trans ((congrArg F.map w).trans (F.map_comp _ _))
  have hv : d.val.totalMap ≫ ρ = F.map v ≫ F.map (J.map j) := by
    have db : d.val.baseMap = J.map j ≫ b.hom := (Category.id_comp _).symm.trans hd
    have db' : F.map d.val.baseMap = F.map (J.map j) ≫ e.hom :=
      (congrArg F.map db).trans (F.map_comp _ _)
    have dw : d.val.totalMap ≫ Z.curve.toBase = F.map v ≫ F.map d.val.baseMap :=
      d.val.cartesian.w
    change d.val.totalMap ≫ Z.curve.toBase ≫ e.inv = _
    exact (Category.assoc _ _ _).symm.trans (e.comp_inv_eq.mpr
      (dw.trans ((congrArg (F.map v ≫ ·) db').trans (Category.assoc _ _ _).symm)))
  have df : d.val.totalMap ≫ q qs = F.map f :=
    (Category.assoc _ _ _).symm.trans
      (C.represents.comp_inv_eq.mpr (congrArg (fun a : X ⟶ A.family => a.val.totalMap) ds))
  have dg : d.val.totalMap ≫ q qt = F.map g :=
    (Category.assoc _ _ _).symm.trans
      (C.represents.comp_inv_eq.mpr (congrArg (fun a : X ⟶ A.family => a.val.totalMap) dt))
  let a := pullback.fst C.projection (J.map P.source)
  let r := pullback.snd C.projection (J.map P.source)
  have rep : IsPullback (F.map a) (F.map r) (F.map C.projection) (F.map (J.map P.source)) :=
    isPullback_schemeSpaceMap_iff.mpr (IsPullback.of_hasPullback C.projection (J.map P.source))
  obtain ⟨a',k,cart,kr,ka,ka'⟩ := transfer_comparison F a r C.projection
    (J.map P.source) (J.map P.target) rep (q qs) (q qt) ρ (square qs P.source hs)
      (square qt P.target ht) d.val.totalMap (J.map j) v f g hv df dg
  exact ⟨j,js,jt,_,r,a,a',k,IsPullback.of_hasPullback _ _,cart,kr,ka,ka'⟩

end Factor

variable {hC : B.Contains (Spec (CommRingCat.of ℂ))}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  {I : Labelsᵒᵖ}

set_option maxHeartbeats 4000000 in
private theorem factor_scheme (C : A.CurveModel)
    {W Y : Scheme.{0}} (hw : B.Contains W)
    (s t : W ⟶ A.groupoid.objects.left)
    (st : s ≫ A.groupoid.objects.hom = t ≫ A.groupoid.objects.hom)
    (v : Y ⟶ W) (a b : Y ⟶ C.total.left.1)
    (ha : IsPullback a v C.π s) (hb : IsPullback b v C.π t)
    (hm : ∀ i : Fin n, ∃ l : W ⟶ Y, l ≫ v = 𝟙 _ ∧
      l ≫ a = s ≫ C.mark i ∧ l ≫ b = t ≫ C.mark i) :
    ∃ j : W ⟶ A.groupoid.arrows.left,
      j ≫ A.groupoid.source.left = s ∧ j ≫ A.groupoid.target.left = t ∧
      ∃ (Z : Scheme.{0}) (ρ : Z ⟶ A.groupoid.arrows.left)
        (qs qt : Z ⟶ C.total.left.1) (k : Y ⟶ Z),
        IsPullback qs ρ C.π A.groupoid.source.left ∧
        IsPullback qt ρ C.π A.groupoid.target.left ∧
        k ≫ ρ = v ≫ j ∧ k ≫ qs = a ∧ k ≫ qt = b := by
  let S := DeltaG.complexBaseObject B hZ hC
  let J := Over.map S.hom
  let H := BigFppfOver.toScheme B integerBase hZ
  let _ := Space.preservesLimitsOfShape_walkingCospan_toScheme B integerBase hZ
  let T : BigFppfOver B S.left.1 S.left.2 :=
    Over.mk (ObjectProperty.homMk (s ≫ A.groupoid.objects.hom) : B.obj hw ⟶ S.left)
  let f : T ⟶ A.chartSite := Over.homMk (ObjectProperty.homMk s) rfl
  let g' : T ⟶ A.chartSite :=
    Over.homMk (ObjectProperty.homMk t) (ObjectProperty.hom_ext _ st.symm)
  let hv : IsProper v := MorphismProperty.of_isPullback (P := @IsProper) ha
    C.globalNodeModel.proper
  have hy : B.Contains Y := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact v hw
  let V := integerSiteObject B hZ hy
  let v' : V ⟶ J.obj T := integerOverMap v
  let a' : V ⟶ C.total := integerOverMap a
  let b' : V ⟶ C.total := integerOverMap b
  choose m h0 h1 h2 using hm
  let μ (i : Fin n) : J.obj T ⟶ V := integerOverMap (m i)
  obtain ⟨j,js,jt,Z,ρ,qs,qt,k,hs,ht,kr,ks,kt⟩ := factor_site C f g' v' a' b'
    (IsPullback.of_map_of_faithful H ha) (IsPullback.of_map_of_faithful H hb)
    μ (fun i => H.map_injective (h0 i)) (fun i => H.map_injective (h1 i))
      (fun i => H.map_injective (h2 i))
  exact ⟨j.left.hom,congrArg (BigFppfOver.toScheme B S.left.1 S.left.2).map js,
    congrArg (BigFppfOver.toScheme B S.left.1 S.left.2).map jt,
    H.obj Z,H.map ρ,H.map qs,H.map qt,H.map k,hs.map H,ht.map H,
    congrArg H.map kr,congrArg H.map ks,congrArg H.map kt⟩

variable (C : A.CurveModel) (h : DeltaGN.StableRange g n)

def testCurve {k : ℕ} {W : Scheme.{0}} (u : W ⟶ Power A.branchMap k) : TestCurve W n k where
  X := C.total.left.1
  S := A.groupoid.objects.left
  π := C.π
  atBase := u ≫ base A.branchMap k
  leg i := (u ≫ base A.branchMap k) ≫ C.mark i
  node i := u ≫ coord A.branchMap i ≫ (C.nodeNormalization h).node

theorem testCurve_along {k : ℕ} {W T : Scheme.{0}} (u : W ⟶ Power A.branchMap k) (j : T ⟶ W) :
    (C.testCurve h u).along j = C.testCurve h (j ≫ u) := by
  simp only [TestCurve.along,testCurve,Category.assoc]

set_option maxHeartbeats 2000000 in
theorem matched_of_related {W : Scheme.{0}} {x y : A.Tuple I}
    (hw : B.Contains W) (w : W) (u v : W ⟶ Power A.branchMap I.unop.card)
    (hu : u w = x.val) (hv : v w = y.val)
    (eq : (u ≫ base A.branchMap I.unop.card) ≫ A.groupoid.objects.hom =
      (v ≫ base A.branchMap I.unop.card) ≫ A.groupoid.objects.hom)
    (rel : (C.testCurve h u).Related (C.testCurve h v)) : C.Matched h x y := by
  obtain ⟨Y,r,a,b,ha,hb,hm,hn⟩ := rel
  obtain ⟨j,js,jt,Z,ρ,qs,qt,k,hs,ht,kr,ks,kt⟩ :=
    factor_scheme C hw _ _ eq r a b ha hb hm
  refine ⟨W,w,j,u,v,hu,hv,js.symm,jt.symm,Z,ρ,qs,qt,hs,ht,?_⟩
  intro i
  obtain ⟨l,hl,la,lb⟩ := hn i
  exact ⟨l ≫ k, by rw [Category.assoc, kr, ← Category.assoc, hl, Category.id_comp],
    by rw [Category.assoc, ks]; exact la, by rw [Category.assoc, kt]; exact lb⟩

end Atlas.CurveModel
end Moduli.Curves.PointedBoundary
end
