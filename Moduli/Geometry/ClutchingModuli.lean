module

public import Moduli.Geometry.ClutchingModels
public import Moduli.Geometry.ClutchingSingular
public import Moduli.Geometry.ClutchingVertexConnected
public import Moduli.Geometry.ClutchingClassifying
public import Moduli.Geometry.ClutchingPointed
public import Moduli.Geometry.ClutchingStability
public import Moduli.Geometry.ClutchingTuple

/-!
# The pointed object and the ordered nodes of a pinching

The total space here is the Ferrand pushout itself. Both the map to the
base and the markings in the stack object are the images of the concrete
scheme morphisms. The hypotheses on the pinching distinguish the remaining
relative geometry from the constructions in the big fppf site.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.StablePair Moduli.Curves.Clutching

namespace Moduli.Curves.PointedBoundary.VertexModels

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n k : ℕ}
    {G : DeltaGN.StableGraph g n} {P : VertexModels B hZ hC G}

/-- The geometric hypotheses for the
scheme pinching. The base and the curve are fixed by the vertex charts. -/
structure PinchingData (P : VertexModels B hZ hC G) where
  affine : P.components.AffinePairs
  noetherian : IsLocallyNoetherian P.product
  nodal : IsAtWorstNodalOfRelativeDimensionOne (P.family affine)

namespace PinchingData

variable (Q : PinchingData P)

theorem curve_mem : B.Contains (P.components.curve Q.affine) := by
  let _ := Q.noetherian
  let _ : IsProper (P.family Q.affine) := P.components.proper_toBase Q.affine
  exact Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (P.family Q.affine) P.product_mem

abbrev base (_Q : PinchingData P) : BigFppfOver B (Spec (.of ℂ)) hC :=
  Over.mk (ObjectProperty.homMk (WidePullback.base P.baseMap) : B.obj P.product_mem ⟶ B.obj hC)

abbrev absoluteBase : BigFppfOver B integerBase hZ :=
  (Over.map (DeltaG.complexBaseObject B hZ hC).hom).obj Q.base

abbrev total : BigFppfOver B integerBase hZ := integerSiteObject B hZ Q.curve_mem

def projection : Q.total ⟶ Q.absoluteBase :=
  Over.homMk (ObjectProperty.homMk (P.family Q.affine))
    (ObjectProperty.hom_ext _ (specULiftZIsTerminal.hom_ext _ _))

def sectionMap (i : Fin n) : Q.absoluteBase ⟶ Q.total :=
  Over.homMk (ObjectProperty.homMk (P.components.gluedMark Q.affine i))
    (ObjectProperty.hom_ext _ (specULiftZIsTerminal.hom_ext _ _))

theorem section_over (i : Fin n) : Q.sectionMap i ≫ Q.projection = 𝟙 Q.absoluteBase := by
  apply Over.OverMorphism.ext
  exact ObjectProperty.hom_ext _ (P.components.mark_over Q.affine i)

theorem proper : IsProper Q.projection.left.hom := by
  let _ := Q.noetherian
  exact P.components.proper_toBase Q.affine

/-- The curve together with precisely the n surviving markings. -/
def pointed : Pointed.Family B hZ n :=
  let _ := Q.proper
  pointedOfNodal Q.projection Q.nodal Q.sectionMap Q.section_over

theorem admissible : Q.pointed.Admissible := by
  let _ := Q.proper
  refine pointedOfNodal_admissible Q.projection Q.nodal Q.sectionMap Q.section_over
    (P.components.marks_disjoint Q.affine) ?_
  let _ : LocallyOfFinitePresentation (P.family Q.affine) :=
    locallyOfFinitePresentation Q.nodal.1.1
  exact fun i t => P.components.gluedMark_smooth Q.affine P.smooth i t

theorem prestable :
    IsPrestableCurveFamily B hZ Q.pointed.curve := by
  let _ := Q.proper
  let _ : GeometricallyConnected Q.projection.left.hom :=
    P.family_connected Q.affine
  exact pointedOfNodal_prestable Q.projection Q.nodal Q.sectionMap Q.section_over

theorem fibreGenus (hg : ∀ s, genus ((P.family Q.affine).fiberToSpecResidueField s) = g) :
    CurveFamily.HasFieldPointFibreGenus B hZ Q.pointed.curve g := by
  let _ := Q.proper
  exact pointedOfNodal_genus Q.projection Q.nodal Q.sectionMap Q.section_over hg

/-- The geometric stability predicate has a separate zero-mark definition.
Admissibility has been proved uniformly in the number of markings. -/
theorem stable (hs : Pointed.StableFibres g Q.pointed) : Pointed.IsStable g Q.pointed :=
  ⟨Q.admissible, hs⟩

/-- For zero markings the project uses the original unpointed predicate.
Its fibre condition is applied to the scheme pullback itself. -/
theorem stable_zero {G : DeltaGN.StableGraph g 0}
    {P : VertexModels B hZ hC G} (Q : PinchingData P)
    (hg : ∀ s, genus ((P.family Q.affine).fiberToSpecResidueField s) = g)
    (hf : ∀ p : Space.FieldValuedPoint B integerBase hZ (schemeSpace Q.absoluteBase).obj,
      HasGenusTwoNoRationalTailNoRationalBridge p.carrier
        ((BigFppfOver.toScheme B integerBase hZ).map
          (pullback.snd Q.projection (show p.siteObject ⟶ Q.absoluteBase from p.value)))) :
    Pointed.IsStable g Q.pointed := by
  refine Q.stable ⟨⟨Q.prestable, ?_⟩, Q.fibreGenus hg⟩
  intro p
  let a : p.siteObject ⟶ Q.absoluteBase := p.value
  have e : yonedaEquiv.symm p.value = yoneda.map a :=
    yonedaEquiv.symm_apply_eq.mpr (yonedaEquiv_yoneda_map _).symm
  refine ⟨pullback Q.projection a, pullback.snd Q.projection a,
    yoneda.map (pullback.fst Q.projection a), ?_, hf p⟩
  rw [e]
  exact Functor.map_isPullback yoneda (IsPullback.of_hasPullback Q.projection a)

theorem stable_succ {m : ℕ} {G : DeltaGN.StableGraph g (m+1)}
    {P : VertexModels B hZ hC G} (Q : PinchingData P) (hr : DeltaGN.StableRange g (m+1))
    (hg : ∀ s, genus ((P.family Q.affine).fiberToSpecResidueField s) = g)
    (hf : ∀ (K : Type) [Field K] [IsAlgClosed K] (Z : Pointed.Family B hZ (m+1))
      (b : Z.curve.base.left.1 ≅ Spec (.of K)), (Z ⟶ Q.pointed) →
      ¬ IsSmoothFamily B hZ Z.curve → Nonempty (NormalizedFibre Z b)) :
    Pointed.IsStable g Q.pointed :=
  stable_of_normalized_fibres Q.pointed Q.admissible hr Q.prestable (Q.fibreGenus hg) hf

variable (hs : Pointed.IsStable g Q.pointed)

/-- The value of the clutching construction on the universal product chart,
as an object of the pointed stable-curve category over the complex base. -/
def object : (restrictToBase (DeltaG.complexBaseObject B hZ hC)
    (Pointed.moduliStableCurves B hZ g n)).val.obj where
  base := Q.absoluteBase
  x := Q.base
  y := ⟨Q.pointed, hs⟩
  hx := rfl
  hy := rfl
  iso := Iso.refl _
  vertical := IsHomLift.id rfl

/-- The clutching morphism from the represented product chart, evaluated on
all test schemes by cartesian pullback of the stable object. -/
def clutching : BasedCategory.ofFunctor (Over.forget Q.base) ⥤ᵇ
    (restrictToBase (DeltaG.complexBaseObject B hZ hC)
      (Pointed.moduliStableCurves B hZ g n)).val :=
  classifying (Q.object hs)

/-- Evaluation at the identity has the given pinched family as its fibre. -/
def clutchingIdentityIso : (Q.clutching hs).obj (Over.mk (𝟙 Q.base)) ≅ Q.object hs :=
  classifyingIdentityIso (Q.object hs)

/-- A universal family on this chart is represented by the original pushout. -/
def input : EtalePresentation.InputCurve (Q.object hs) where
  total := Q.total
  projection := Q.projection
  represents := Iso.refl _
  «over» := by
    change 𝟙 _ ≫ schemeSpaceMap Q.projection =
      schemeSpaceMap Q.projection ≫ schemeSpaceMap (𝟙 Q.absoluteBase)
    have e : schemeSpaceMap (𝟙 Q.absoluteBase) = 𝟙 _ :=
      (schemeSpaceFunctor B integerBase hZ).map_id _
    rw [e, Category.id_comp, Category.comp_id]

/-- Inverse images of the stack markings under this representation recover
exactly the original unpaired sections. -/
theorem input_mark (i : Fin n) :
    (Q.input hs).mark i = P.components.gluedMark Q.affine i := by
  have h := (Q.input hs).model.mark_toCurve i
  change schemeSpaceMap ((Q.input hs).model.mark i) ≫ 𝟙 _ =
    schemeSpaceMap (𝟙 Q.absoluteBase) ≫ schemeSpaceMap (Q.sectionMap i) at h
  have hi : schemeSpaceMap (𝟙 Q.absoluteBase) = 𝟙 _ :=
    (schemeSpaceFunctor B integerBase hZ).map_id _
  rw [hi, Category.comp_id, Category.id_comp] at h
  have e : (Q.input hs).model.mark i = Q.sectionMap i :=
    (schemeSpaceFunctor B integerBase hZ).map_injective h
  exact congrArg (fun f : Q.absoluteBase ⟶ Q.total => f.left.hom) e

/-- The statement to check at the glued points. Smoothness everywhere
else follows from the isomorphism away from the flags. -/
def SingularNodes : Prop :=
  let _ : LocallyOfFinitePresentation (P.family Q.affine) :=
    locallyOfFinitePresentation Q.nodal.1.1
  ∀ e (t : P.product), P.components.node Q.affine e t ∉ (P.family Q.affine).smoothLocus

theorem singular : Q.SingularNodes := by
  let _ : LocallyOfFinitePresentation (P.components.toBase Q.affine) :=
    locallyOfFinitePresentation Q.nodal.1.1
  exact P.components.node_singular Q.affine P.smooth_one Q.nodal

def orderedNodes (hn : Q.SingularNodes) (label : Fin k ↪ G.graph.Edge) :
    NodeSections (Q.input hs).π k where
  node i := P.components.node Q.affine (label i)
  «over» i := P.components.node_over Q.affine (label i)
  singular i t := hn (label i) t
  distinct t := by
    intro i j e
    by_contra ne
    exact Set.disjoint_left.mp (P.components.ordered_nodes Q.affine label ne)
      ⟨t, e⟩ ⟨t, rfl⟩

/-- A full labelling selects every singular point, including those on loops. -/
theorem exhaust (hn : Q.SingularNodes) (label : Fin k ↪ G.graph.Edge)
    (full : Function.Surjective label) {x : (Q.input hs).total.left.1}
    (hx : x ∉ (Q.input hs).π.smoothLocus) :
    ∃! i, (Q.orderedNodes hs hn label).node i ((Q.input hs).π x) = x := by
  let _ : LocallyOfFinitePresentation (P.components.toBase Q.affine) :=
    (Q.input hs).locallyFP
  obtain ⟨e, he, hu⟩ := P.components.singular_is_node Q.affine P.smooth (x := x) hx
  obtain ⟨i, rfl⟩ := full e
  exact ⟨i, he, fun j hj => label.injective (hu (label j) hj)⟩

end PinchingData
end Moduli.Curves.PointedBoundary.VertexModels
end
