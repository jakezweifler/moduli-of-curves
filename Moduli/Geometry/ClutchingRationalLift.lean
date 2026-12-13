module

public import Moduli.Geometry.ClutchingLifts
public import Moduli.Geometry.ClutchingVertexConnected
public import Moduli.Geometry.BoundaryGraph
import Moduli.Curves.LocalBranches

/-!
# Comparing a lifted atlas fibre with the pinched curve

Lift the geometric point of the *ordered branch power* through the local
tuple map. This puts both fibres over the chosen tuple field, even at
nonclosed points. Retaining the map to the power, rather than just the
map to the chart, keeps each selected section in its prescribed position.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.LocalBranches Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary

section Squares

variable {Y T R Z U E : Scheme.{0}}
  {a : Y ⟶ Z} {p : Y ⟶ T} {q : Z ⟶ U} {u : T ⟶ U}
  {j : R ⟶ Z} {f : R ⟶ E} {v : E ⟶ U}

/-- Restrict a cartesian chart comparison to any field point on the test scheme. -/
private theorem restrict_chart (chart : IsPullback a p q u)
    (fib : IsPullback j f q v) (c : E ⟶ T) (hc : c ≫ u = v) :
    ∃ m : R ⟶ Y, IsPullback m f p c ∧ m ≫ a = j := by
  have h : j ≫ q = (f ≫ c) ≫ u := by rw [fib.w, Category.assoc, hc]
  let m := chart.lift j (f ≫ c) h
  have ha : m ≫ a = j := chart.lift_fst ..
  have hp : m ≫ p = f ≫ c := chart.lift_snd ..
  refine ⟨m,IsPullback.of_right ?_ hp chart,ha⟩
  rw [ha,hc]
  exact fib

private theorem restrict_section (chart : IsPullback a p q u)
    {c : E ⟶ T} {m : R ⟶ Y} (sm : IsPullback m f p c) (ha : m ≫ a = j)
    (s : E ⟶ R) (t : T ⟶ Y) (hs : s ≫ f = 𝟙 _) (ht : t ≫ p = 𝟙 _)
    (he : s ≫ j = c ≫ t ≫ a) : s ≫ m = c ≫ t := by
  apply chart.hom_ext
  · rw [Category.assoc, ha, Category.assoc c t, he]
  · rw [Category.assoc, sm.w, ← Category.assoc, hs, Category.id_comp,
      Category.assoc, ht, Category.comp_id]

end Squares

open Atlas BoundaryComplex

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  {I : Labelsᵒᵖ}

namespace EtalePresentation.InputCurve.LocalTuple

variable {X : (restrictToBase (DeltaG.complexBaseObject B hZ hC)
      (Pointed.moduliStableCurves B hZ g n)).val.obj}
    {M : InputCurve X} {C : A.CurveModel} {h : DeltaGN.StableRange g n}
    {s : NodeSections M.π I.unop.card}
    {V : BigFppfOver B (Spec (CommRingCat.of ℂ)) hC} {k : V ⟶ X.x}
    {l : A.presentation.Lift X k}
    (L : M.LocalTuple C h I s l)

set_option maxHeartbeats 1200000 in
/-- The finite type condition is on the test scheme of this lift. There is
no assumption on the type of the target atlas. -/
theorem power_finiteType (ft : LocallyOfFiniteType V.hom.hom) :
    LocallyOfFiniteType L.power := by
  let d := A.groupoid.objects.hom
  let r := base A.branchMap I.unop.card
  have chart : l.chart.left.hom ≫ d = V.hom.hom :=
    congrArg (fun a => a.hom) (Over.w l.chart)
  have eq : L.power ≫ r ≫ d = V.left.1.reductionι ≫ V.hom.hom := by
    rw [← Category.assoc]
    exact (eq_whisker L.base_eq d).trans
      ((Category.assoc ..).trans (whisker_eq _ chart))
  let _ : LocallyOfFiniteType (L.power ≫ r ≫ d) := by
    rw [eq]
    exact @locallyOfFiniteType_comp _ _ _ V.left.1.reductionι V.hom.hom inferInstance ft
  exact locallyOfFiniteType_of_comp L.power (r ≫ d)

set_option maxHeartbeats 3000000 in
/-- Compare the fibre at any lifted tuple with a fibre of the input family.
The comparison preserves both the original markings and the chosen nodes. -/
theorem fibreComparison (ft : LocallyOfFiniteType V.hom.hom) (t : V.left.1) :
    let x := L.tuple t
    ∃ (b : Spec (.of (TupleField x)) ⟶ X.x.left.1) (j : C.fibre x ⟶ M.total.left.1),
      IsPullback j (C.fibreMap x) M.π b ∧
      (∀ i, C.fibreMark x i ≫ j = b ≫ M.mark i) ∧
      (∀ i, C.fibreNode (C.nodeNormalization h) x i ≫ j = b ≫ s.node i) := by
  let x := L.tuple t
  let _ : LocallyOfFiniteType L.power := L.power_finiteType ft
  have hit : tuplePoint x default ∈ Set.range L.power := by
    obtain ⟨r, hr⟩ := V.left.1.surjective_reductionι t
    refine ⟨r, ?_⟩
    have hx : tuplePoint x default = x.val :=
      Scheme.fromSpecResidueField_apply (X := Power A.branchMap I.unop.card) x.val _
    exact (L.points r).symm.trans ((congrArg (fun u => (L.tuple u).val) hr).trans hx.symm)
  obtain ⟨d,hd⟩ := lift_geometricPoint_of_mem_range L.power (tuplePoint x) hit
  let c := d ≫ V.left.1.reductionι
  have hc : c ≫ l.chart.left.hom = basePoint x := by
    change (d ≫ V.left.1.reductionι) ≫ l.chart.left.hom = tuplePoint x ≫ base A.branchMap I.unop.card
    erw [Category.assoc, ← L.base_eq, ← Category.assoc, hd]; rfl
  let f := C.fibreMap x
  let j := pullback.snd (basePoint x) C.π
  have fib : IsPullback j f C.π (basePoint x) :=
    (IsPullback.of_hasPullback (basePoint x) C.π).flip
  obtain ⟨m,sm,hm⟩ := restrict_chart L.chart_square fib c hc
  refine ⟨c ≫ k.left.hom, m ≫ L.toInput, sm.paste_horiz L.input_square, ?_, ?_⟩
  · intro i
    have hj : C.fibreMark x i ≫ j = basePoint x ≫ C.mark i := pullback.lift_snd ..
    have he : C.fibreMark x i ≫ j = c ≫ L.mark i ≫ L.toChart := by
      erw [hj, L.mark_chart, ← Category.assoc, hc]; rfl
    have hm' := restrict_section L.chart_square sm hm (C.fibreMark x i) (L.mark i)
      (C.fibreMark_over x i) (L.mark_over i) he
    rw [← Category.assoc, hm', Category.assoc, L.mark_input, Category.assoc c k.left.hom]
  · intro i
    let N := C.nodeNormalization h
    have he : C.fibreNode N x i ≫ j = c ≫ L.node i ≫ L.toChart := by
      have hj : C.fibreNode N x i ≫ j = (tuplePoint x ≫ coord A.branchMap i) ≫ N.node :=
        pullback.lift_snd ..
      rw [hj, Category.assoc, ← hd, Category.assoc, L.coord_eq]
      exact (Category.assoc d V.left.1.reductionι _).symm
    have hm' := restrict_section L.chart_square sm hm (C.fibreNode N x i) (L.node i)
      (C.fibreNode_over N x i) (L.node_over i) he
    rw [← Category.assoc, hm', Category.assoc, L.node_input, Category.assoc c k.left.hom]

end EtalePresentation.InputCurve.LocalTuple

namespace StablePinching

variable {M : DeltaGN.Marked g n I.unop.card} (F : StablePinching B hZ hC M)
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)

set_option maxHeartbeats 1400000 in
theorem neighbourhood_finiteType
    (ft : ∀ i, LocallyOfFiniteType (F.P.atlas i).groupoid.objects.hom)
    (t : F.P.product) :
    LocallyOfFiniteType (F.neighbourhood C h t).U.hom.hom := by
  let N := F.neighbourhood C h t
  have pf : LocallyOfFiniteType (WidePullback.base F.P.baseMap) :=
    VertexModels.widePullback_locallyOfFiniteType F.P.baseMap (fun i =>
      @locallyOfFiniteType_comp _ _ _ (F.P.locus i).ι _ inferInstance (ft i))
  have e : N.π.left.hom ≫ F.Q.base.hom.hom = N.U.hom.hom :=
    congrArg (fun a => a.hom) (Over.w N.π)
  let _ : LocallyOfFinitePresentation N.π.left.hom := N.lfp
  change LocallyOfFiniteType N.U.hom.hom
  rw [← e]
  exact @locallyOfFiniteType_comp _ _ _ N.π.left.hom F.Q.base.hom.hom inferInstance pf

set_option maxHeartbeats 2000000 in
/-- Any chosen lift has a geometric realization over its tuple field on
the pinched family, with its labels in precisely the indicated order. -/
theorem lift_fibre
    (ft : ∀ i, LocallyOfFiniteType (F.P.atlas i).groupoid.objects.hom)
    (w : (F.lifts C h).space) :
    let x := (F.lifts C h).value w
    ∃ (b : Spec (.of (TupleField x)) ⟶ F.P.product)
      (j : C.fibre x ⟶ F.P.components.curve F.Q.affine),
      IsPullback j (C.fibreMap x) (F.P.family F.Q.affine) b ∧
      (∀ i, C.fibreMark x i ≫ j = b ≫ F.P.components.gluedMark F.Q.affine i) ∧
      (∀ i, C.fibreNode (C.nodeNormalization h) x i ≫ j =
        b ≫ F.P.components.node F.Q.affine (M.label i)) := by
  obtain ⟨t,u⟩ := w
  let N := F.neighbourhood C h t
  obtain ⟨b,j,sq,hm,hn⟩ := N.localTuple.fibreComparison
    (F.neighbourhood_finiteType C h ft t) u
  refine ⟨b,j,sq,?_,hn⟩
  intro i
  exact (hm i).trans (whisker_eq b (F.Q.input_mark F.stable i))

end StablePinching
end Moduli.Curves.PointedBoundary

end
