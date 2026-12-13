module

public import Moduli.Geometry.ClutchingRecoveryMatched
public import Moduli.Geometry.ClutchingVertexArrows
public import Moduli.Geometry.ClutchingJacobson

/-!
# From geometric comparisons to closed recovery

The chosen atlas lifts live on different schemes. When their points lie
over the same product point we pull the two tests to a common scheme,
using the surjectivity of the map from the scheme pullback to the set
pullback. The vertex-arrow case uses the same argument twice.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.StablePair Moduli.Curves.LocalBranches
open BoundaryComplex

namespace Moduli.Curves.PointedBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  {I : Labelsᵒᵖ} {M : DeltaGN.Marked g n I.unop.card}

variable (C : A.CurveModel) (h : DeltaGN.StableRange g n)
  (F : StablePinching B hZ hC M)

namespace StablePinching

def testCurve {W : Scheme.{0}} (p : W ⟶ F.P.product) : TestCurve W n I.unop.card where
  X := F.P.components.curve F.Q.affine
  S := F.P.product
  π := F.P.family F.Q.affine
  atBase := p
  leg i := p ≫ F.P.components.gluedMark F.Q.affine i
  node i := p ≫ F.P.components.node F.Q.affine (M.label i)

theorem testCurve_along {W T : Scheme.{0}} (p : W ⟶ F.P.product) (j : T ⟶ W) :
    (F.testCurve p).along j = F.testCurve (j ≫ p) := by
  simp only [TestCurve.along, testCurve, Category.assoc]

end StablePinching

/-- The same tuple and product point can be realized in one test. -/
def Realized (x : A.Tuple I) (p : F.P.product) : Prop :=
  ∃ W : Scheme.{0}, B.Contains W ∧
    ∃ (w : W) (u : W ⟶ Power A.branchMap I.unop.card) (a : W ⟶ F.P.product),
      u w = x.val ∧ a w = p ∧
      (u ≫ base A.branchMap I.unop.card) ≫ A.groupoid.objects.hom =
        a ≫ WidePullback.base F.P.baseMap ∧
      (C.testCurve h u).Related (F.testCurve a)

set_option maxHeartbeats 3000000 in
/-- Retain the actual cartesian squares of a lift when passing to the
reduction used in its tuple. -/
theorem StablePinching.realized_lift (w : (F.lifts C h).space) :
    Realized C h F ((F.lifts C h).value w) ((F.lifts C h).project w) := by
  obtain ⟨t,w⟩ := w
  let H := F.neighbourhood C h t
  let L := H.localTuple
  let V := H.U.left.1
  let j := V.reductionι
  obtain ⟨s,hs⟩ := V.surjective_reductionι w
  have mem : B.Contains V.reduction :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact V.reductionι H.U.left.2
  refine ⟨V.reduction, mem, s, L.power, j ≫ H.π.left.hom, ?_, ?_, ?_, ?_⟩
  · exact (L.points s).symm.trans (congrArg (fun x => (L.tuple x).val) hs)
  · exact congrArg H.π.left.hom hs
  · have hc : H.lift.chart.left.hom ≫ A.groupoid.objects.hom = H.U.hom.hom :=
      congrArg B.inclusion.map (Over.w H.lift.chart)
    have hp : H.π.left.hom ≫ WidePullback.base F.P.baseMap = H.U.hom.hom :=
      congrArg B.inclusion.map (Over.w H.π)
    rw [L.base_eq]
    exact ((Category.assoc j _ _).trans (whisker_eq j hc)).trans
      ((Category.assoc j _ _).trans (whisker_eq j hp)).symm
  · let d := pullback.fst L.projection j
    let r := pullback.snd L.projection j
    have sq := IsPullback.of_hasPullback L.projection j
    have lift (l : V ⟶ L.curve) (hl : l ≫ L.projection = 𝟙 _) :
        ∃ m : V.reduction ⟶ pullback L.projection j,
          m ≫ r = 𝟙 _ ∧ m ≫ d = j ≫ l :=
      ⟨sq.lift (j ≫ l) (𝟙 _) (by rw [Category.assoc, hl, Category.comp_id, Category.id_comp]),
        sq.lift_snd .., sq.lift_fst ..⟩
    refine ⟨_,r,d ≫ L.toChart,d ≫ L.toInput,?_,sq.paste_horiz L.input_square,?_,?_⟩
    · change IsPullback _ _ C.π (L.power ≫ base A.branchMap _)
      rw [L.base_eq]
      exact sq.paste_horiz L.chart_square
    · intro i
      obtain ⟨m,hr,hd⟩ := lift (L.mark i) (L.mark_over i)
      refine ⟨m,hr,?_,?_⟩
      · change m ≫ d ≫ L.toChart = (L.power ≫ base A.branchMap _) ≫ C.mark i
        rw [← Category.assoc, hd, Category.assoc, L.mark_chart, L.base_eq]
        exact (Category.assoc j _ _).symm
      · change m ≫ d ≫ L.toInput =
          (j ≫ H.π.left.hom) ≫ F.P.components.gluedMark F.Q.affine i
        rw [← Category.assoc, hd, Category.assoc, L.mark_input, Category.assoc]
        exact whisker_eq j (whisker_eq H.π.left.hom (F.Q.input_mark F.stable i))
    · intro i
      obtain ⟨m,hr,hd⟩ := lift (L.node i) (L.node_over i)
      refine ⟨m,hr,?_,?_⟩
      · change m ≫ d ≫ L.toChart = L.power ≫ coord A.branchMap i ≫ (C.nodeNormalization h).node
        rw [← Category.assoc, hd, Category.assoc, L.coord_eq]
      · change m ≫ d ≫ L.toInput = (j ≫ H.π.left.hom) ≫ F.nodes.node i
        rw [← Category.assoc, hd, Category.assoc, L.node_input]
        exact (Category.assoc j _ _).symm

private theorem common_test {V W T : Scheme.{0}} (hZ : B.Contains integerBase)
    (hV : B.Contains V) (hW : B.Contains W) (hT : B.Contains T)
    (a : V ⟶ T) (b : W ⟶ T) (v : V) (w : W) (he : a v = b w) :
    ∃ D : Scheme.{0}, B.Contains D ∧ ∃ (d : D) (i : D ⟶ V) (j : D ⟶ W),
      i d = v ∧ j d = w ∧ i ≫ a = j ≫ b := by
  let H := BigFppfOver.toScheme B integerBase hZ
  let _ := Space.preservesLimitsOfShape_walkingCospan_toScheme B integerBase hZ
  let f : integerSiteObject B hZ hV ⟶ integerSiteObject B hZ hT := integerOverMap a
  let g : integerSiteObject B hZ hW ⟶ integerSiteObject B hZ hT := integerOverMap b
  have sq := (IsPullback.of_hasPullback f g).map H
  obtain ⟨d,hi,hj⟩ := Scheme.exists_preimage_of_isPullback sq v w he
  exact ⟨H.obj (pullback f g), (pullback f g).left.2, d,
    H.map (pullback.fst f g), H.map (pullback.snd f g), hi, hj, sq.w⟩

namespace Realized

variable {C h F} {x y : A.Tuple I} {p : F.P.product}

set_option maxHeartbeats 1600000 in
theorem matched (hx : Realized C h F x p) (hy : Realized C h F y p) :
    C.Matched h x y := by
  obtain ⟨V,hV,v,u,a,hu,ha,eu,hu'⟩ := hx
  obtain ⟨W,hW,w,t,b,ht,hb,et,ht'⟩ := hy
  obtain ⟨D,hD,d,i,j,hi,hj,eq⟩ := common_test hZ hV hW F.P.product_mem a b v w (ha.trans hb.symm)
  have left := hu'.along i
  have right := ht'.along j
  rw [C.testCurve_along, F.testCurve_along, eq] at left
  rw [C.testCurve_along, F.testCurve_along] at right
  refine C.matched_of_related h hD d (i ≫ u) (j ≫ t)
    ((congrArg u hi).trans hu) ((congrArg t hj).trans ht) ?_ (left.trans right.symm)
  rw [Category.assoc i u, Category.assoc j t, Category.assoc i, Category.assoc j,
    eu, et, ← Category.assoc, eq, Category.assoc]

set_option maxHeartbeats 1600000 in
theorem change_product (hx : Realized C h F x p) {T : Scheme.{0}} (hT : B.Contains T)
    (t : T) (b c : T ⟶ F.P.product) (ht : p = b t)
    (bc : b ≫ WidePullback.base F.P.baseMap = c ≫ WidePullback.base F.P.baseMap)
    (rel : (F.testCurve b).Related (F.testCurve c)) : Realized C h F x (c t) := by
  obtain ⟨V,hV,v,u,a,hu,ha,eu,hu'⟩ := hx
  obtain ⟨D,hD,d,i,j,hi,hj,eq⟩ := common_test hZ hV hT F.P.product_mem a b v t (ha.trans ht)
  have left := hu'.along i
  have right := rel.along j
  rw [C.testCurve_along, F.testCurve_along, eq] at left
  rw [F.testCurve_along, F.testCurve_along] at right
  refine ⟨D,hD,d,i ≫ u,j ≫ c,(congrArg u hi).trans hu,congrArg c hj,?_,left.trans right⟩
  rw [Category.assoc i u, Category.assoc, eu, ← Category.assoc, eq, Category.assoc,
    bc, Category.assoc]

end Realized

namespace Atlas.CurveModel

set_option maxHeartbeats 2000000 in
/-- Recovery over a single tuple supplies one matched lift of that tuple. -/
theorem RecoveryAt.matched {C : A.CurveModel} {h : DeltaGN.StableRange g n}
    {F : StablePinching B hZ hC M} {x : A.Tuple I} (hx : C.RecoveryAt h F x) :
    ∃ w : (F.lifts C h).space, C.Matched h x ((F.lifts C h).value w) := by
  obtain ⟨W,hW,t,u,p,hu,eq,rel⟩ := hx
  obtain ⟨w,hw⟩ := (F.lifts C h).onto (p t)
  have lift := F.realized_lift C h w
  rw [hw] at lift
  have test : Realized C h F x (p t) := ⟨W,hW,t,u,p,hu,rfl,eq,rel⟩
  exact ⟨w, test.matched lift⟩

set_option maxHeartbeats 2000000 in
theorem matched_over_arrow (ft : ∀ i, LocallyOfFiniteType (F.P.atlas i).groupoid.objects.hom)
    (z : F.P.arrows.space) (hz : IsClosed ({z} : Set F.P.arrows.space))
    (u v : (F.lifts C h).space) (hu : (F.lifts C h).project u = F.P.arrows.source z)
    (hv : (F.lifts C h).project v = F.P.arrows.target z) :
    C.Matched h ((F.lifts C h).value u) ((F.lifts C h).value v) := by
  obtain ⟨a,ha,_⟩ := F.P.exists_complex_arrow ft z hz
  let s := a ≫ F.P.arrows.source
  let t := a ≫ F.P.arrows.target
  have eq : s ≫ WidePullback.base F.P.baseMap = t ≫ WidePullback.base F.P.baseMap := by
    simp only [s,t,Category.assoc,DeltaGN.SmoothStrata.ProductChart.Arrows.source,
      DeltaGN.SmoothStrata.ProductChart.Arrows.target,WidePullback.lift_base]
  have rel : (F.testCurve s).Related (F.testCurve t) := by
    obtain ⟨Y,r,b,c,hb,hc,hm,hn⟩ := F.P.compatibleAt_complex F.Q.affine a
    exact ⟨Y,r,b,c,hb,hc,hm,fun i => hn (M.label i)⟩
  have hs : (F.lifts C h).project u = s default :=
    hu.trans (congrArg F.P.arrows.source ha.symm)
  have ht : (F.lifts C h).project v = t default :=
    hv.trans (congrArg F.P.arrows.target ha.symm)
  have left := (F.realized_lift C h u).change_product hC default s t hs eq rel
  have right := F.realized_lift C h v
  rw [ht] at right
  exact left.matched right

/-- It is enough to recover the pointed curve itself, with identified
node sections. The comparison of any two chosen lifts and the Jacobson
property of the vertex arrow scheme then follow. -/
theorem closedRecovery_of_models (I : Labelsᵒᵖ)
    (models : ∀ y : A.Tuple I, IsClosed ({y} : Set (A.Tuple I)) →
      (C.markedGraph h I y).FullyLabelled →
      ∃ F : StablePinching B hZ hC (C.markedGraph h I y),
        (∀ v, LocallyOfFiniteType (F.P.atlas v).groupoid.objects.hom) ∧
        ∀ x : A.Tuple I, IsClosed ({x} : Set (A.Tuple I)) →
          (C.markedGraph h I x).FullyLabelled →
          DeltaGN.Marked.Splitting (C.markedGraph h I x) (C.markedGraph h I y) →
          C.RecoveryAt h F x) :
    C.ClosedRecovery h I := by
  intro y hy fy
  obtain ⟨F,ft,recover⟩ := models y hy fy
  exact ⟨F,F.P.arrows_jacobson ft,fun x hx fx split => (recover x hx fx split).matched,
    C.matched_over_arrow h F ft⟩

end Atlas.CurveModel
end Moduli.Curves.PointedBoundary
end
