module

public import Moduli.Geometry.ClutchingJacobson
public import StacksFrontier.AlgebraicGeometry.Stacks.QuotientStackShrinkHoms
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothGroupoidQuotientAtlas
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismCancellation
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalPropertyAtlasBridges
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocusSchemeStack

/-!
# Independence of the smoothness of the chart

An étale presentation includes an equivalence with the moduli category.
Use it to map each chart onto the small quotient of the other presentation.
The two maps to this common stack are smooth surjections. Smoothness of one
object scheme over the base therefore implies smoothness of the other.

Only one presentation at each required genus and arity needs a smooth
object scheme. It need not carry a universal curve model or its divisor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP

namespace Moduli.Curves.PointedBoundary

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 60000

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g n : ℕ}

namespace EtalePresentation

variable (P Q : EtalePresentation B hZ S g n)

/-- The projection of this chart can be read over the quotient of any
other presentation of the same moduli problem. -/
private theorem quotient_chart :
    ∃ (f : Stack.schemeFibredCategory B S.left.1 S.left.2 P.U ⟶
        Stack.smallQuotientStackCFG Q.realization)
      (hf : Stack.IsRelativelySmooth B S.left.1 S.left.2 f),
      Stack.HasRelativeProperty.{0, 0, 1, 0} B S.left.1 S.left.2
        (Space.surjectiveMorphismProperty B S.left.1 S.left.2) f hf.1 := by
  let G := P.realization
  let _ : Etale P.source.left.hom := P.etaleSource
  let _ : Etale P.target.left.hom := P.etaleTarget
  have hG : GroupoidInAlgebraicSpaces.IsSmooth B S.left.1 S.left.2 G :=
    ⟨(Space.isSmooth_yoneda_map_iff B S.left.1 S.left.2 P.source).mpr
      (inferInstanceAs (Smooth P.source.left.hom)),
     (Space.isSmooth_yoneda_map_iff B S.left.1 S.left.2 P.target).mpr
      (inferInstanceAs (Smooth P.target.left.hom))⟩
  let H := Stack.quotientStackProjectionHom G
  let up := Stack.objectSpaceLiftUp G
  let eU := (PresheafOfCategories.sliceElementsEquivalenceOver P.U).trans
    (Stack.spaceEquivalenceOver B S.left.1 S.left.2 (yoneda.obj P.U)).symm
  let e₀ : BasedCategory.Equivalence (Stack.schemeFibredCategory B S.left.1 S.left.2 P.U).val
      (Stack.fibredCategory B S.left.1 S.left.2 G.objects.obj).val := eU.toBasedEquivalence
  let e₁ : BasedCategory.Equivalence (Stack.quotientStack G)
      (Stack.smallQuotientStackCFG Q.realization).val :=
    ((P.presents.trans Q.presents.symm).trans
      (Stack.smallQuotientStackEquivalenceOver Q.realization)).toBasedEquivalence
  let a := e₀.functor.comp up
  let F := a.comp H.hom
  let f : Stack.schemeFibredCategory B S.left.1 S.left.2 P.U ⟶
      Stack.smallQuotientStackCFG Q.realization :=
    Bicategory.InducedBicategory.mkHom (F.comp e₁.functor)
  let : a.toFunctor.IsEquivalence := by
    let : e₀.functor.toFunctor.IsEquivalence := e₀.equiv.isEquivalence_functor
    let : up.toFunctor.IsEquivalence :=
      inferInstanceAs (Stack.objectSpaceLiftUp G).toFunctor.IsEquivalence
    exact inferInstanceAs (Functor.IsEquivalence (e₀.functor.toFunctor ⋙ up.toFunctor))
  let : e₁.inverse.toFunctor.IsEquivalence := e₁.equiv.isEquivalence_inverse
  let α : a.comp H.hom ≅ f.hom.comp e₁.inverse :=
    BasedNatIso.mkNatIso
      (Functor.isoWhiskerLeft F.toFunctor
        (BasedFunctor.toFunctorIso e₁.functor e₁.inverse e₁.unitIso).symm)
      (fun z => e₁.unitIso.inv.isHomLift (F.w_obj z))
  have hf := Stack.isRelativelySmooth_of_equivalences B S.left.1 S.left.2
    f H a e₁.inverse α (Stack.QuotientAtlas.isRelativelySmooth hG)
  exact ⟨f, hf, Stack.hasRelativeProperty_of_equivalences.{0, 0, 1, 1, 1, 0} B S.left.1 S.left.2
    (Space.surjectiveMorphismProperty B S.left.1 S.left.2)
    f H a e₁.inverse α (Stack.representable_quotientStackProjectionHom G) hf.1
    (Stack.QuotientAtlas.isRelativelySurjective (G := G))⟩

/-- The small quotient presents the same moduli problem without enlarging
the universe of the arrows. Its diagonal is transported from the quotient. -/
private theorem quotient_algebraic :
    Stack.IsAlgebraicStack.{0, 1} B S.left.1 S.left.2
      (Stack.smallQuotientStackCFG Q.realization).val := by
  let G := Q.realization
  let X := Stack.quotientStackCFG B S.left.1 S.left.2 G
  let Y := Stack.smallQuotientStackCFG G
  have diag : Stack.HasRepresentableDiagonal B S.left.1 S.left.2 X :=
    Stack.hasRepresentableDiagonal_quotientStack G
  have rep : Stack.IsRepresentableFromSchemes B S.left.1 S.left.2 X :=
    (Stack.isAlgebraicSpaceIsomPresheaf_iff_isRepresentableFromSchemes B S.left.1 S.left.2 X).mp
      ((Stack.hasRepresentableDiagonal_iff_isAlgebraicSpaceIsomPresheaf B S.left.1 S.left.2 X).mp
        diag)
  have rep' : Stack.IsRepresentableFromSchemes B S.left.1 S.left.2 Y :=
    Stack.isRepresentableFromSchemes_of_equivalenceOver B S.left.1 S.left.2
      (𝒳 := X) (𝒴 := Y) (Stack.smallQuotientStackEquivalence G).symm rep
  have diag' : Stack.HasRepresentableDiagonal B S.left.1 S.left.2 Y :=
    (Stack.hasRepresentableDiagonal_iff_isAlgebraicSpaceIsomPresheaf B S.left.1 S.left.2 Y).mpr
      ((Stack.isAlgebraicSpaceIsomPresheaf_iff_isRepresentableFromSchemes
        B S.left.1 S.left.2 Y).mpr rep')
  have st := Stack.isStack_smallQuotientStackCFG G
  obtain ⟨f,hf,surj⟩ := Q.quotient_chart Q
  exact ⟨Y.property, ⟨st, st.isStackInGroupoids Y.property⟩, diag',
    Q.U, f.hom, hf.1, fun V y hy F hF he =>
      ⟨surj V y hy F hF he, hf.2 V y hy F hF he⟩⟩

/-- Smoothness of the object scheme is independent of the chosen étale
presentation of the same moduli category. -/
theorem smooth_of_presentation (hQ : Smooth Q.groupoid.objects.hom) :
    Smooth P.groupoid.objects.hom := by
  let X : Stack.AlgebraicStacks.{0, 1} B S.left.1 S.left.2 :=
    ⟨Stack.smallQuotientStackCFG Q.realization, Q.quotient_algebraic⟩
  let b := Stack.structureMorphism B S.left.1 S.left.2 X
  obtain ⟨q,hq,surj⟩ := Q.quotient_chart Q
  let a : Stack.schemeStack.{0, 1} B S.left.1 S.left.2 Q.U ⟶ X :=
    Bicategory.InducedBicategory.mkHom q
  have hb : Stack.AlgebraicStacks.IsSmooth B S.left.1 S.left.2 b := by
    refine Stack.AlgebraicStacks.isSmooth_of_comp_surjective_of_isRelativelySmooth
      B S.left.1 S.left.2 a b hq
      ((Stack.pointsMap_surjective_iff_isRelativelySurjective.{0, 1, 0} B S.left.1 S.left.2
        a hq.1).mpr surj) ?_
    dsimp only [b]
    rw [Stack.comp_structureMorphism]
    exact (Stack.isSmooth_structureMorphism_schemeStack_iff.{0, 1}
      B S.left.1 S.left.2 Q.U).mpr hQ
  obtain ⟨p,hp,_⟩ := P.quotient_chart Q
  let c : Stack.schemeStack.{0, 1} B S.left.1 S.left.2 P.U ⟶ X :=
    Bicategory.InducedBicategory.mkHom p
  have : (Stack.spaceProperty B S.left.1 S.left.2
      (fun _ _ m => Space.IsSmooth B S.left.1 S.left.2 m)).IsStableUnderBaseChange :=
    Space.isSmooth_isStableUnderBaseChange B S.left.1 S.left.2
  have : (Space.smoothMorphismProperty B S.left.1 S.left.2).IsLocalAtTarget
      (Space.Topology.fppf.precoverage.{0, 0} B S.left.1 S.left.2) :=
    Space.smooth_isLocalAtTarget_fppf B S.left.1 S.left.2
  have hc : Stack.AlgebraicStacks.IsSmooth B S.left.1 S.left.2 c :=
    Stack.hasPropertyOnSomeSmoothDiagram_of_hasRelativeProperty.{0, 1, 0}
      B S.left.1 S.left.2 (fun _ _ m => Space.IsSmooth B S.left.1 S.left.2 m)
      X.property c.hom hp.1 hp.2
  have h := Stack.AlgebraicStacks.isSmooth_comp B S.left.1 S.left.2 c
    (Stack.structureMorphism B S.left.1 S.left.2 X) hc hb
  rw [Stack.comp_structureMorphism] at h
  exact (Stack.isSmooth_structureMorphism_schemeStack_iff.{0, 1}
    B S.left.1 S.left.2 P.U).mp h

end EtalePresentation

variable {hC : B.Contains (Spec (CommRingCat.of ℂ))}

/-- Some presentation has smooth object scheme. There is no condition on
its choice of universal curve. -/
def HasSmoothPresentation (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (g n : ℕ) : Prop :=
  ∃ Q : EtalePresentation B hZ (DeltaG.complexBaseObject B hZ hC) g n,
    Smooth Q.groupoid.objects.hom

theorem hasSmoothPresentation_zero (h : DeltaGN.StableRange g 0) :
    HasSmoothPresentation B hZ hC g 0 := by
  obtain ⟨Q,hQ,_⟩ := exists_presentation_with_scheme_curve_zero B hZ hC g h
  exact ⟨Q,hQ⟩

namespace Atlas

variable (A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n)

theorem smooth_of_presentation (H : HasSmoothPresentation B hZ hC g n) :
    Smooth A.groupoid.objects.hom := by
  obtain ⟨Q,hQ⟩ := H
  exact A.presentation.smooth_of_presentation Q hQ

theorem locallyOfFiniteType_of_presentation (H : HasSmoothPresentation B hZ hC g n) :
    LocallyOfFiniteType A.groupoid.objects.hom := by
  let _ : Smooth A.groupoid.objects.hom := A.smooth_of_presentation H
  infer_instance

theorem locallyOfFiniteType_zero
    (A₀ : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g 0)
    (h : DeltaGN.StableRange g 0) : LocallyOfFiniteType A₀.groupoid.objects.hom :=
  A₀.locallyOfFiniteType_of_presentation (hasSmoothPresentation_zero h)

namespace CurveModel

variable {A} (C : A.CurveModel) (h : DeltaGN.StableRange g n)

include C h in
theorem jacobson_tuple_of_presentation (I : Labelsᵒᵖ)
    (H : HasSmoothPresentation B hZ hC g n) : JacobsonSpace (A.Tuple I) :=
  C.jacobson_tuple h I (A.locallyOfFiniteType_of_presentation H)

end CurveModel
end Atlas

namespace VertexModels

variable {G : DeltaGN.StableGraph g n} (P : VertexModels B hZ hC G)

/-- The zero-mark case is automatic, so the required presentations are
only those for the positive vertex arities of this particular graph. -/
theorem locallyOfFiniteType_of_presentations
    (H : ∀ v, 0 < G.arity v →
      HasSmoothPresentation B hZ hC (G.graph.weight v) (G.arity v)) :
    ∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom := by
  intro v
  apply (P.atlas v).locallyOfFiniteType_of_presentation
  have h : DeltaGN.StableRange (G.graph.weight v) (G.arity v) := G.stable_vertex v
  rcases Nat.eq_zero_or_pos (G.arity v) with e | hpos
  · rw [e] at h ⊢
    exact hasSmoothPresentation_zero h
  · exact H v hpos

theorem arrows_jacobson_of_presentations
    (H : ∀ v, 0 < G.arity v →
      HasSmoothPresentation B hZ hC (G.graph.weight v) (G.arity v)) :
    JacobsonSpace P.arrows.space :=
  P.arrows_jacobson (P.locallyOfFiniteType_of_presentations H)

end VertexModels
end Moduli.Curves.PointedBoundary

end
