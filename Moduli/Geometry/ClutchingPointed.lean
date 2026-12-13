module

public import Moduli.Curves.StablePair
public import StacksFrontier.AlgebraicGeometry.Quot.StableReduction.PrestableMinimalModel
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Properties
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtYoneda
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints

/-!
# From a nodal scheme with sections to a pointed family

For the scheme produced by clutching, the dimension bound is on the fibres.
The total space may have dimension greater than one. Good sections, geometric
connectedness, and the arithmetic genera enter separately.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Moduli.Curves.StablePair

namespace Moduli.Curves.Clutching

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {T U : BigFppfOver B integerBase hZ} {n : ℕ}
  (f : T ⟶ U) [IsProper f.left.hom]
  (nodal : IsAtWorstNodalOfRelativeDimensionOne f.left.hom)
  (m : Fin n → (U ⟶ T)) (section_eq : ∀ i, m i ≫ f = 𝟙 U)

include nodal in
/-- The syntomic dimension clause in nodality already gives the required bound.
This step does not require geometric connectedness. -/
theorem nodal_fibre_bound (x : T.left.1) :
    topologicalKrullDimAt (f.left.hom.fiber (f.left.hom x)) (f.left.hom.asFiber x) ≤ 1 := by
  simpa using (nodal.1.2 x).le

/-- The proper, flat family of algebraic spaces represented by the scheme morphism. -/
def curveOfNodal : CurveFamily B hZ :=
  curveFamilyOfFiberDimensionLE B hZ f (flat nodal.1.1)
    (inferInstanceAs (IsProper f.left.hom)) (locallyOfFinitePresentation nodal.1.1)
    (nodal_fibre_bound f nodal)

/-- The labelled sections become sections of the represented family. -/
def pointedOfNodal : Pointed.Family B hZ n where
  curve := curveOfNodal f nodal
  mark i := schemeSpaceMap (m i)
  section_comp i := by
    let L := schemeSpaceFunctor B integerBase hZ
    change L.map (m i) ≫ L.map f = 𝟙 _
    rw [← L.map_comp, section_eq i, L.map_id]

/-- Disjoint smooth scheme sections are admissible in the pointed moduli category. -/
theorem pointedOfNodal_admissible
    (hd : Pairwise fun i j => Disjoint (Set.range (m i).left.hom) (Set.range (m j).left.hom))
    (hs :
      letI : LocallyOfFinitePresentation f.left.hom := locallyOfFinitePresentation nodal.1.1
      ∀ i (u : U.left.1), (m i).left.hom u ∈ f.left.hom.smoothLocus) :
    (pointedOfNodal f nodal m section_eq).Admissible := by
  letI : LocallyOfFinitePresentation ((BigFppfOver.toScheme B integerBase hZ).map f) :=
    locallyOfFinitePresentation nodal.1.1
  intro s
  let u := Space.pointsToScheme B integerBase hZ U s
  let y (i : Fin n) := Space.pointsMap B integerBase hZ (yoneda.obj U) (yoneda.map (m i)) s
  have hy (i) : Space.pointsToScheme B integerBase hZ T (y i) = (m i).left.hom u :=
    Space.pointsToScheme_pointsMap B integerBase hZ (m i) s
  constructor
  · intro i j he
    change y i = y j at he
    by_contra hn
    have e : (m i).left.hom u = (m j).left.hom u :=
      (hy i).symm.trans ((congrArg (Space.pointsToScheme B integerBase hZ T) he).trans (hy j))
    exact Set.disjoint_left.mp (hd hn) ⟨u,rfl⟩ ⟨u,e.symm⟩
  · intro i
    apply (Space.isSmoothAt_yoneda_map_iff B integerBase hZ f (y i)).mpr
    rw [hy i]
    exact hs i u

/-- Nodal fibres that are geometrically connected satisfy the universal
global-functions condition in the definition of prestability. -/
theorem pointedOfNodal_prestable [GeometricallyConnected f.left.hom] :
    IsPrestableCurveFamily B hZ (pointedOfNodal f nodal m section_eq).curve := by
  letI : GeometricallyConnected ((BigFppfOver.toScheme B integerBase hZ).map f) :=
    inferInstanceAs (GeometricallyConnected f.left.hom)
  exact isPrestableCurveFamily_curveFamilyOfFiberDimensionLE_of_isAtWorstNodal f
    (flat nodal.1.1) (inferInstanceAs (IsProper f.left.hom))
    (locallyOfFinitePresentation nodal.1.1) (nodal_fibre_bound f nodal) nodal

/-- It suffices to compute the genus on the scheme fibres over residue fields.
For a general field-valued point we use the represented pullback of the given family. -/
theorem pointedOfNodal_genus {g : ℕ}
    (hg : ∀ s, genus (f.left.hom.fiberToSpecResidueField s) = g) :
    CurveFamily.HasFieldPointFibreGenus B hZ (pointedOfNodal f nodal m section_eq).curve g := by
  intro p
  let a : p.siteObject ⟶ U := p.value
  have valEq : yonedaEquiv.symm p.value = yoneda.map a :=
    yonedaEquiv.symm_apply_eq.mpr (yonedaEquiv_yoneda_map _).symm
  have cart : IsPullback (yoneda.map (pullback.fst f a)) (yoneda.map (pullback.snd f a))
      (yoneda.map f) (yonedaEquiv.symm p.value) := by
    exact Eq.mp (congrArg (fun u => IsPullback (yoneda.map (pullback.fst f a))
      (yoneda.map (pullback.snd f a)) (yoneda.map f) u) valEq.symm)
      (Functor.map_isPullback yoneda (IsPullback.of_hasPullback f a))
  refine ⟨pullback f a, pullback.snd f a, yoneda.map (pullback.fst f a), cart, ?_⟩
  exact genus_eq_of_isPullback_curveFamilyOfFiberDimensionLE f
    (flat nodal.1.1) (inferInstanceAs (IsProper f.left.hom))
    (locallyOfFinitePresentation nodal.1.1) (nodal_fibre_bound f nodal) hg (p := p) cart

end Moduli.Curves.Clutching

end
