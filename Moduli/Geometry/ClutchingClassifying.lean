module

public import Moduli.Curves.StablePair
public import StacksFrontier.CategoryTheory.TwoYoneda.Basic

/-!
# The classifying morphism of a stable pointed family

The 2-Yoneda construction (Stacks 004B) sends a family over T to a functor
on all schemes over T. Its comparison maps are strongly cartesian and commute
with change of test scheme. The comparison at the identity recovers the
original family by an isomorphism in the fibre.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary

-- The family in the fibre and the object of the total category agree definitionally.
set_option backward.isDefEq.respectTransparency false

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {S : BigFppfOver B integerBase hZ} {g n : ℕ}
    (X : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.obj)

/-- The morphism from the represented base of X to the pointed stable stack. -/
def classifying :
    BasedCategory.ofFunctor (Over.forget X.x) ⥤ᵇ
      (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val :=
  let Y := restrictToBase S (Pointed.moduliStableCurves B hZ g n)
  Functor.TwoYoneda.liftBased Y.val.p Y.property X.x ⟨X, rfl⟩

theorem classifying_over :
    (classifying X).toFunctor ⋙
      (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p = Over.forget X.x :=
  (classifying X).w

/-- The cartesian comparison from the family over the test scheme to X. -/
def classifyingMap (a : Over X.x) : (classifying X).obj a ⟶ X :=
  let Y := restrictToBase S (Pointed.moduliStableCurves B hZ g n)
  (Functor.TwoYoneda.chosenLift Y.val.p Y.property X.x ⟨X, rfl⟩ a).φ

theorem classifyingMap_cartesian (a : Over X.x) :
    (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p.IsStronglyCartesian
      a.hom (classifyingMap X a) :=
  let Y := restrictToBase S (Pointed.moduliStableCurves B hZ g n)
  (Functor.TwoYoneda.chosenLift Y.val.p Y.property X.x ⟨X, rfl⟩ a).isStronglyCartesian

theorem classifyingMap_over (a : Over X.x) :
    (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p.IsHomLift
      a.hom (classifyingMap X a) :=
  (classifyingMap_cartesian X a).toIsHomLift

@[reassoc (attr := simp)]
theorem classifyingMap_naturality {a b : Over X.x} (m : a ⟶ b) :
    (classifying X).map m ≫ classifyingMap X b = classifyingMap X a := by
  let p := (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p
  have := classifyingMap_cartesian X b
  have := classifyingMap_over X a
  exact Functor.IsStronglyCartesian.fac p b.hom (classifyingMap X b)
    (Over.w m).symm (classifyingMap X a)

/-- The transition arrow is characterized by its base and the two comparison maps. -/
theorem classifyingMap_unique {a b : Over X.x} (m : a ⟶ b)
    (t : (classifying X).obj a ⟶ (classifying X).obj b)
    (ht : (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p.IsHomLift m.left t)
    (w : t ≫ classifyingMap X b = classifyingMap X a) :
    t = (classifying X).map m := by
  let p := (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p
  have := classifyingMap_cartesian X b
  have := classifyingMap_over X a
  exact Functor.IsStronglyCartesian.map_uniq p b.hom (classifyingMap X b)
    (Over.w m).symm (classifyingMap X a) t w

/-- Evaluating at the identity returns the original object up to a vertical isomorphism. -/
def classifyingIdentityIso : (classifying X).obj (Over.mk (𝟙 X.x)) ≅ X := by
  let p := (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p
  let a : Over X.x := Over.mk (𝟙 X.x)
  have hc : p.IsStronglyCartesian (𝟙 X.x) (classifyingMap X a) :=
    classifyingMap_cartesian X a
  have hi : IsIso (classifyingMap X a) :=
    Functor.IsStronglyCartesian.isIso_of_base_isIso p (𝟙 X.x) (classifyingMap X a)
  exact asIso (classifyingMap X a)

theorem classifyingIdentityIso_over :
    (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p.IsHomLift
      (𝟙 X.x) (classifyingIdentityIso X).hom :=
  classifyingMap_over X (Over.mk (𝟙 X.x))

end Moduli.Curves.PointedBoundary

end
