module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.EtaleBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Diagonal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.UniversalHomeomorphism
public import StacksFrontier.Topology.Dimension.Krull
public import StacksFrontier.AlgebraicGeometry.NormalProperModel.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.AutomaticProperties
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.IntegralBirational
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
public import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Reduced
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.EtaleNormalization
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpaceYoneda
public import StacksFrontier.RingTheory.NormalCrossingsChart.RegularQuotientDescent
public import Moduli.Curves.NodeDiscriminant
public import Moduli.Geometry.FibreIncidence
public import Moduli.Curves.BoundaryAtlas
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.CurveFamilyEtaleSchemeChartsProof
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothAlgebraicStackBaseChange
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocusChangeOfBase
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyInvariance
public import StacksFrontier.CategoryTheory.TwoFibreProduct.Swap
public import StacksFrontier.AlgebraicGeometry.Spaces.FactorThroughOpenSubspace
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtYoneda
public import StacksFrontier.AlgebraicGeometry.Smooth.SmoothFormallySmoothTag
public import StacksFrontier.AlgebraicGeometry.Curves.NodeBranchResidues
public import StacksFrontier.AlgebraicGeometry.Curves.NodalCurveComponents
public import StacksFrontier.AlgebraicGeometry.Curves.NodalSingularitiesCharacterization
public import StacksFrontier.AlgebraicGeometry.Curves.NodalChartIsNodal
public import StacksFrontier.AlgebraicGeometry.Curves.NodalEtaleLocalStructureAssembly
public import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyCriterion
public import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyBaseChange
public import StacksFrontier.AlgebraicGeometry.Curves.NodalLocality
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.ChartStrictHenselization
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.LocalPresentation
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.TotalFractionRing
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.EtaleLocalStructure.DisjointDecomposition
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedSubschemeSmoothPullback
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.AlgebraicGeometry.Size.FiniteType
public import StacksFrontier.AlgebraicGeometry.Size.Cutoff
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.GenericPointsSize
public import StacksFrontier.AlgebraicGeometry.Spaces.FieldExtensionDescent.AlgebraicClosureSite
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.AlgebraicGeometry.Quot.PrestableCurveFamilyFibres
public import StacksFrontier.AlgebraicGeometry.Stacks.FormallySmoothOnObjectsLifting
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Fibrewise
public import StacksFrontier.AlgebraicGeometry.Stacks.GroupoidLift.SpaceFormallySmooth
public import StacksFrontier.AlgebraicGeometry.Stacks.QuotientStackShrinkHoms
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothGroupoidQuotientAtlas
public import StacksFrontier.Deformation.Artin.Predeformation.Transport
public import StacksFrontier.Deformation.Artin.Versality.SmoothPredeformation
public import StacksFrontier.Deformation.Examples.Geometric.CurveIsolatedSingularities
public import StacksFrontier.Deformation.Examples.Geometric.CurvesDeformationThickening
public import StacksFrontier.Deformation.Examples.Geometric.Rings
public import StacksFrontier.Deformation.Examples.Geometric.Localization
public import StacksFrontier.Deformation.Examples.Geometric.Completion
public import StacksFrontier.Deformation.Examples.Geometric.RingDeformationTransport
public import StacksFrontier.Examples.Deformations.Schemes.LocalRing
public import StacksFrontier.RingTheory.Henselian.Pair.NilpotentFactorization
public import StacksFrontier.Deformation.Examples.Geometric.Henselization
public import StacksFrontier.Deformation.Smooth.Pi
public import StacksFrontier.Deformation.TangentSpace.Functor
public import StacksFrontier.Deformation.Examples.Geometric.SchemesCofibered
public import StacksFrontier.Deformation.Examples.Geometric.SchemesDeformationCategory
public import StacksFrontier.Deformation.LiftsOfObjects.Smoothness.Criterion
public import StacksFrontier.RingTheory.CompleteIntersection.BaseChange
public import StacksFrontier.RingTheory.NodalChart.Differentials
public import StacksFrontier.RingTheory.AdicCompletion.KerEval
public import StacksFrontier.RingTheory.NodalChart.CompleteLocalBase
public import StacksFrontier.RingTheory.ColimitPresentation.FinitePresentation
public import StacksFrontier.RingTheory.Etale.Lifting

/-!
# Nodes of the stable family and branches of its discriminant

The incidence scheme of a nodal family is its relative singular subscheme over
the base. It commutes with base change. For a proper nodal family it is finite
unramified, and splits étale locally as disjoint closed immersions (04HJ).
Over a field it has the reduced scheme structure used by `FibreIncidence`.
In the standard node chart its coordinate ring is the base modulo the
smoothing parameter (0CBY).

For the project atlas, `GeometricLift.dualGraphFibre` constructs the vertices,
edges and two flags of each edge from the actual fibre of the Stacks stable
curve. `GeometricLift.smooth_deformation_to_nodes` applies 0DZP to precisely
those edges. Independent tangent tests on the atlas yield the normal-crossings
equation, normality of the total incidence and the dense locus with one node.
Consequently the normalization of the reduced boundary has one geometric point
for each node, including self-nodes. The marked lift to the universal family
uses the quotient atlas.

The final section constructs the unmarked boundary atlas from these local
equations and proves that its geometric fibre graph is connected.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Moduli.CGP Moduli.CGP.DeltaG

attribute [local instance] Space.pointTopology

universe u v w v₁ w₁ v₂ w₂ v₃ w₃

namespace Moduli.Curves.LocalBranches

/-- The finite incidence morphism whose geometric fibre enumerates nodes. -/
abbrev singularMap {C U : Scheme.{u}} (f : C ⟶ U) :=
  (relativeSingularIdeal f).subschemeι ≫ f

/-- In the standard nodal equation, the first Fitting ideal of the relative
differentials is exactly the coordinate ideal used in `NodeDiscriminant.equiv`. -/
theorem fitting_eq_coordinateIdeal {R : Type u} [CommRing R] (t : R) :
    haveI : Algebra.FinitePresentation R (Stacks.nodalChartRing R t) :=
      (Stacks.nodalPresentation R t).finitePresentation_of_isFinite
    _root_.fittingIdeal (R := Stacks.nodalChartRing R t)
      (M := KaehlerDifferential R (Stacks.nodalChartRing R t)) (1 : ℤ) =
        NodeDiscriminant.coordinateIdeal t := by
  exact Stacks.fittingIdeal_kaehlerDifferential_nodalChartRing t (AlgEquiv.refl : _ ≃ₐ[R] _)

section Standard

open Stacks Moduli.Curves.NodeDiscriminant

variable {R : Type u} [CommRing R] (t : R)

abbrev nodeFamily := Spec.map (CommRingCat.ofHom (algebraMap R (nodalChartRing R t)))

abbrev originInChart := Spec.map (CommRingCat.ofHom (atOrigin t).toRingHom)

/-- The point `x=y=0` over `V(t)`, as a closed immersion of schemes,
has exactly the relative Fitting ideal of the universal nodal chart. -/
theorem origin_kernel : (originInChart t).ker = relativeSingularIdeal (nodeFamily t) := by
  let A := nodalChartRing R t
  let e := specSectionsRingEquiv A
  have hker : RingHom.ker (atOrigin t).toRingHom = coordinateIdeal t := by
    ext a
    change atOrigin t a = 0 ↔ _
    rw [← Ideal.Quotient.eq_zero_iff_mem (I := coordinateIdeal t)]
    change (equiv t) (Ideal.Quotient.mk _ a) = 0 ↔ _
    rw [map_eq_zero_iff _ (equiv t).injective]
  have hnatural (a : Γ(Spec (.of A), ⊤)) :
      specSectionsRingEquiv (DivisorRing t) ((originInChart t).appTop a) = atOrigin t (e a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (atOrigin t).toRingHom))) a
  have hon (i : Fin 2) :
      nodalSectionsAlgEquiv t (nodalGen _ _ i) = e.symm (nodalGen R t i) := by
    change e.symm (nodalChartRingCongr (specSectionsRingEquiv R)
      ((specSectionsRingEquiv R).apply_symm_apply t) (nodalGen _ _ i)) = _
    rw [nodalChartRingCongr_nodalGen]
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.ker_of_isAffine]
  change Scheme.IdealSheafData.equivOfIsAffine (X := Spec (.of A))
      (Scheme.IdealSheafData.equivOfIsAffine.symm _) = _
  refine (Scheme.IdealSheafData.equivOfIsAffine (X := Spec (.of A))).apply_symm_apply _ |>.trans ?_
  rw [ideal_relativeSingularIdeal_specMap_nodalChartRing, hon, hon]
  have hspan : Ideal.span {e.symm (nodalGen R t 0), e.symm (nodalGen R t 1)} =
      (coordinateIdeal t).comap e := by
    refine Eq.trans ?_ (Ideal.map_symm (I := coordinateIdeal t) e)
    simp only [coordinateIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  rw [hspan, ← hker]
  ext a
  change (originInChart t).appTop a = 0 ↔ atOrigin t (e a) = 0
  rw [← hnatural, map_eq_zero_iff _ (specSectionsRingEquiv (DivisorRing t)).injective]

/-- Scheme-level identification over the base, valid for arbitrary coefficient
rings and with nilpotents retained. -/
theorem standard_incidence :
    ∃ e : (relativeSingularIdeal (nodeFamily t)).subscheme ≅ Spec (.of (DivisorRing t)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))) =
        singularMap (nodeFamily t) := by
  let φ := originInChart t
  let _ : IsClosedImmersion φ := IsClosedImmersion.spec_of_surjective _
    (show Function.Surjective (atOrigin t) from fun z =>
      ⟨algebraMap R _ ((Ideal.Quotient.mk_surjective z).choose),
        (AlgHom.commutes _ _).trans (Ideal.Quotient.mk_surjective z).choose_spec⟩)
  have hcomp : φ ≫ nodeFamily t = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (atOrigin t).comp_algebraMap
  rw [← hcomp]
  change ∃ e : (relativeSingularIdeal (nodeFamily t)).subscheme ≅ _, e.hom ≫ φ ≫ nodeFamily t =
    (relativeSingularIdeal (nodeFamily t)).subschemeι ≫ nodeFamily t
  rw [← origin_kernel]
  refine ⟨(asIso φ.toImage).symm, ?_⟩
  change inv φ.toImage ≫ φ ≫ nodeFamily t = φ.imageι ≫ nodeFamily t
  apply (IsIso.inv_comp_eq φ.toImage).2
  simp

end Standard

section UniversalParameter

open Stacks Stacks.NodalEtaleLocalStructure NodeDiscriminant

/-- The zero locus of a single base parameter as a closed subscheme. -/
abbrev parameterDivisor {R : Type u} [CommRing R] (t : R) :
    Spec (.of (DivisorRing t)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))

/-- The nodal chart over the polynomial ring with parameter X is the universal
integer-coefficient model in 0CBY. The map on bases is literally the identity. -/
theorem parameterMap_variable (R : Type u) [CommRing R] :
    nodalParameterMap (Polynomial.C : R →+* Polynomial R) Polynomial.X = 𝟙 _ := by
  unfold nodalParameterMap
  have h : Polynomial.eval₂RingHom (Polynomial.C : R →+* Polynomial R) Polynomial.X =
      RingHom.id (Polynomial R) := by
    apply Polynomial.ringHom_ext <;> simp
  simp [h]

/-- Cartesian comparison of the two presentations of the universal family.
In particular the map of total spaces is an isomorphism. -/
theorem universal_node_chart (R : Type u) [CommRing R] :
    IsPullback (Spec.map (CommRingCat.ofHom
      (chartClassify (Polynomial.C : R →+* Polynomial R) Polynomial.X)))
      (nodeFamily (Polynomial.X : Polynomial R)) (standardNodalFamily R) (𝟙 _) := by
  simpa only [parameterMap_variable] using
    isPullback_specMap_chartClassify (Polynomial.C : R →+* Polynomial R) Polynomial.X

end UniversalParameter

section NodeDeformation

open Stacks Deformation Deformation.Examples

/-- Over any Artinian test algebra the equation (xy=t) is an object of the
Stacks category of deformations of its special fibre. Its quotient map on
coefficients and its map on both branch coordinates define a pushout of rings.
For a dual-number test with (t=c\varepsilon) the special-fibre parameter is zero. -/
def nodeDeformation {k : Type u} [Field k] (D : ArtinianLocalAlgCat.{u,u,u} k k)
    (ρ : D ⟶ residueFieldBase k k) (t : D) :
    ringDeformationCategory (Λ := k) (k := k) (nodalChartRing k (ρ.hom t)) := by
  let X : FlatAlgebraCategory k k :=
    { base := D
      fiber := nodalChartRing D t
      flat := by let _ := syntomic_nodalChartRing t; infer_instance }
  let r : D →+* k := ρ.hom.toRingHom
  let g := CommRingCat.ofHom (algebraMap D (nodalChartRing D t))
  let h := CommRingCat.ofHom r
  let m := CommRingCat.ofHom (nodalChartMap r t)
  let s := CommRingCat.ofHom (algebraMap k (nodalChartRing k (r t)))
  have square : IsPushout g h m s := by
    have hp : IsPullback m.op s.op g.op h.op :=
      IsPullback.of_map_of_faithful Scheme.Spec
        (NodalEtaleLocalStructure.isPullback_specMap_nodalChartMap r t)
    exact hp.flip.unop
  let a : X ⟶ residueFieldAlgebra (Λ := k) (k := k) (nodalChartRing k (ρ.hom t)) :=
    { base := ρ, map := m, cartesian := square }
  exact Over.mk a

/-- The dual-number base with the residue-field identification required by Stacks.
Using `k` itself for the one-dimensional module avoids changing its carrier. -/
abbrev tangentBase (k : Type u) [Field k] :=
  (squareZeroExtensionArtinian k k).obj (FGModuleCat.of k k)

def tangentAug (k : Type u) [Field k] : tangentBase k ⟶ residueFieldBase k k :=
  (isTerminal_residueFieldBase (Λ := k) (k := k)).from _

theorem tangentAug_apply {k : Type u} [Field k] (a : tangentBase k) :
    (tangentAug k).hom a = a.fst := by
  have h := (tangentAug k).residue_comm a
  rw [residueFieldBase_residueEquiv_residue] at h
  exact h.trans (squareZeroExtensionArtinian_residue k k (FGModuleCat.of k k) a)

/-- The first-order family `xy = cε`, marked with the *same* split special
fibre `k[x,y]/(xy)` for every scalar, as an object of the deformation category. -/
def dualNodeDeformation {k : Type u} [Field k] (c : k) :
    ringDeformationCategory (Λ := k) (k := k) (nodalChartRing k 0) := by
  let t : tangentBase k := TrivSqZeroExt.inr c
  let X := nodeDeformation (tangentBase k) (tangentAug k) t
  have ht : (tangentAug k).hom t = 0 := tangentAug_apply t
  let m := X.hom ≫ eqToHom (congrArg
    (fun z => residueFieldAlgebra (Λ := k) (k := k) (nodalChartRing k z)) ht)
  exact Over.mk m

/-- The closed point at the crossing. -/
abbrev nodeOrigin (k : Type u) [Field k] : nodalChartRing k 0 →ₐ[k] k :=
  nodalLift (fun _ => 0) (by simp)

def nodeOriginPrime (k : Type u) [Field k] : PrimeSpectrum (nodalChartRing k 0) :=
  ⟨RingHom.ker (nodeOrigin k).toRingHom, RingHom.ker_isPrime _⟩

/-- The actual local ring of the affine split node at its origin, with flat
deformations over the dual numbers obtained by localization, including the
trivial deformation (`c=0`) and a smoothing (`c=1`). -/
def localNodeDeformation {k : Type u} [Field k] (c : k) :
    ringDeformationCategory (Λ := k) (k := k)
      (Localization.AtPrime (nodeOriginPrime k).asIdeal) :=
  localizedDeformation _ (dualNodeDeformation c)

/-- An étale neighbourhood of the special fibre of a flat deformation lifts
to an étale neighbourhood of its total space, over the same Artinian base.
Both equalities state compatibility with the chosen markings. -/
theorem exists_etale_deformation {k P E : Type u} [Field k] [CommRing P] [CommRing E]
    [Algebra k P] [Algebra k E] [Algebra P E] [IsScalarTower k P E] [Algebra.Etale P E]
    (X : ringDeformationCategory (Λ := k) (k := k) P) :
    ∃ (Y : ringDeformationCategory (Λ := k) (k := k) E) (i : X.left.fiber →+* Y.left.fiber)
      (e : X.left.base = Y.left.base), i.Etale ∧
      Y.hom.map.hom.comp i = (algebraMap P E).comp X.hom.map.hom ∧
      i.comp (algebraMap X.left.base X.left.fiber) =
        (algebraMap Y.left.base Y.left.fiber).comp (eqToHom e).hom.toRingHom := by
  let A := X.left.fiber
  let m := X.hom.map.hom
  let _ : Algebra A P := m.toAlgebra
  let _ : Algebra A E := ((algebraMap P E).comp m).toAlgebra
  let _ : IsScalarTower A P E := .of_algebraMap_eq fun _ => rfl
  obtain ⟨T, hT, aT, et, ψ, onto, hker⟩ := etale_lift_along_surjection A P E
    (deformationSpecialFiberMap_surjective X)
  let i := algebraMap A T
  let _ : Algebra X.left.base T := (i.comp (algebraMap X.left.base A)).toAlgebra
  let _ : IsScalarTower X.left.base A T := .of_algebraMap_eq fun _ => rfl
  let Y₀ : FlatAlgebraCategory k k :=
    { base := X.left.base, fiber := T, flat := Module.Flat.trans X.left.base A T }
  let s := CommRingCat.ofHom (algebraMap P E)
  have hcomm : X.hom.map ≫ s = CommRingCat.ofHom i ≫ CommRingCat.ofHom ψ.toRingHom := by
    ext a
    exact (ψ.commutes a).symm
  have hp := Stacks.ColimitPresentation.FiniteStage.isPushout_of_surjective
    X.hom.map (CommRingCat.ofHom i) s (CommRingCat.ofHom ψ.toRingHom) hcomm
    (deformationSpecialFiberMap_surjective X) onto hker
  have hk : (residueFieldAlgebra (Λ := k) (k := k) P).structureMap ≫ s =
      (residueFieldAlgebra (Λ := k) (k := k) E).structureMap := by
    ext z
    exact (IsScalarTower.algebraMap_apply k P E z).symm
  let mY : Y₀ ⟶ residueFieldAlgebra (Λ := k) (k := k) E :=
    { base := X.hom.base, map := CommRingCat.ofHom ψ.toRingHom, cartesian := by
        have h := X.hom.cartesian.paste_horiz hp.flip
        rw [hk] at h
        exact h }
  have hi : i.Etale := (RingHom.etale_algebraMap (R := A) (S := T)).mpr et
  refine ⟨Over.mk mY, i, rfl, hi, ?_, ?_⟩
  · exact DFunLike.ext _ _ ψ.commutes
  · rfl

end NodeDeformation

section TangentSections

open Deformation Deformation.Examples NodeDiscriminant

/-- The two conventional models of the dual numbers have the same
coordinates, with the right scalar action written on opposite sides. -/
def dualToArtin (k : Type u) [Field k] : DualNumber k ≃+* (tangentBase k) where
  toFun a := ⟨a.fst, a.snd⟩
  invFun a := ⟨a.fst, a.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · rfl
    · change a.fst * b.snd + a.snd * b.fst = a.fst * b.snd + b.fst * a.snd
      rw [mul_comm a.snd b.fst]

@[simp] theorem tangentAug_dualToArtin {k : Type u} [Field k] (x : DualNumber k) :
    (tangentAug k).hom (dualToArtin k x) = reduction k x :=
  tangentAug_apply _

abbrev pointedLocalBase (k P : Type u) [Field k] [CommRing P] [Algebra k P] :=
  (Over.forget (residueFieldAlgebra (Λ := k) (k := k) P)) ⋙ FlatAlgebraCategory.projection

/-- Test for a marked section on the tangent fibre of the local deformation
category. Its structural map uses the fixed identification with the dual numbers. -/
def TangentSection {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    (q : P →+* k) (X : (pointedLocalBase k P).Fiber (tangentBase k)) : Prop :=
  HasPointedSection (k := k) ((X.1.left.structureMap.hom.comp (eqToHom X.2.symm).hom.toRingHom).comp (dualToArtin k).toRingHom)
    (q.comp X.1.hom.map.hom)

/-- A vertical morphism of marked deformations pulls a section back on rings.
The pushout square supplies the compatibility over the dual numbers. -/
theorem tangentSection_of_vertical {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    (q : P →+* k) {X Y : (pointedLocalBase k P).Fiber (tangentBase k)}
    (f : X ⟶ Y) : TangentSection q Y → TangentSection q X := by
  rintro ⟨a, hbase, hres⟩
  let F := f.val.left
  let _ := f.property
  have hf : F.base = eqToHom X.2 ≫ 𝟙 (tangentBase k) ≫ eqToHom Y.2.symm :=
    IsHomLift.fac' (pointedLocalBase k P) (𝟙 _) f.val
  have htri : eqToHom X.2.symm ≫ F.base = eqToHom Y.2.symm := by rw [hf]; simp
  refine ⟨a.comp F.map.hom, ?_, ?_⟩
  · apply RingHom.ext
    intro c
    have hb := congrArg (fun m : CommRingCat.of X.1.left.base ⟶ CommRingCat.of Y.1.left.fiber =>
      m ((eqToHom X.2.symm).hom (dualToArtin k c))) F.cartesian.w
    have ht := congrArg (fun m : tangentBase k ⟶ Y.1.left.base => m.hom (dualToArtin k c)) htri
    change a (F.map (X.1.left.structureMap ((eqToHom X.2.symm).hom (dualToArtin k c)))) = c
    change _ = Y.1.left.structureMap (F.base.hom ((eqToHom X.2.symm).hom (dualToArtin k c))) at hb
    exact (congrArg a hb).trans ((congrArg (fun t => a (Y.1.left.structureMap t)) ht).trans
      (RingHom.congr_fun hbase c))
  · ext c
    exact (RingHom.congr_fun hres (F.map c)).trans
      (congrArg q (deformationMorphism_map_comm f.val c))

/-- Equality of tangent classes preserves the existence of a section at the
specified point. This is the use of equality of classes in the 0DZP argument. -/
theorem tangentSection_congr {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    (q : P →+* k) (hF : IsCofiberedInGroupoids (pointedLocalBase k P)) (X Y : (pointedLocalBase k P).Fiber (tangentBase k))
    (h : classOf (BasedCategory.ofFunctor (pointedLocalBase k P)) hF X =
      classOf (BasedCategory.ofFunctor (pointedLocalBase k P)) hF Y) :
    TangentSection q X ↔ TangentSection q Y := by
  obtain ⟨e⟩ := (classOf_eq_iff_nonempty_iso (𝓕 := BasedCategory.ofFunctor (pointedLocalBase k P)) hF X Y).mp h
  exact ⟨tangentSection_of_vertical q e.inv, tangentSection_of_vertical q e.hom⟩

end TangentSections

section CompleteNode

open IsLocalRing Stacks Stacks.NodalChart Deformation Deformation.Examples

/-- The two-variable power-series presentation of a split node. -/
abbrev CompletedSplitNode (k : Type u) [Field k] :=
  MvPowerSeries (Fin 2) k ⧸ Ideal.span
    {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1}

/-- The ideal used in completing the split nodal chart is the kernel of
evaluation at its origin. -/
theorem origin_eq_kernel (k : Type u) [Field k] :
    chartOrigin (maximalIdeal k) (0 : k) = (nodeOriginPrime k).asIdeal := by
  apply (chartOrigin_isMaximal (I := maximalIdeal k) (h := (0 : k)) (Ideal.zero_mem _)).eq_of_le
    (nodeOriginPrime k).isPrime.ne_top
  rw [chartOrigin_eq, maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact nodalLift_nodalGen _ _ _

/-- Complete the affine split node at its actual closed point. This identifies
the marking of the completed deformation with the standard formal singularity. -/
def completedOriginEquiv (k : Type u) [Field k] :
    let P := Localization.AtPrime (nodeOriginPrime k).asIdeal
    AdicCompletion (R := P) (maximalIdeal P) P ≃ₐ[k] CompletedSplitNode k := by
  let _ : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  let _ := chartOrigin_isMaximal (I := maximalIdeal k) (h := (0 : k)) (Ideal.zero_mem _)
  have h := exists_ringEquiv_adicCompletion_localization_chartOrigin_of_isAdicComplete
    k (0 : k) (Ideal.zero_mem _)
  let P := Localization.AtPrime (chartOrigin (maximalIdeal k) (0 : k))
  have model : Nonempty (AdicCompletion (R := P) (maximalIdeal P) P ≃ₐ[k] CompletedSplitNode k) := by
    obtain ⟨e, he⟩ := h
    have q : Ideal.span {((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1 - MvPowerSeries.C 0)} = Ideal.span
          {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1} := by simp
    let f : AdicCompletion (R := P) (maximalIdeal P) P ≃ₐ[k] _ := AlgEquiv.ofRingEquiv
      (f := e) fun x => he x
    exact ⟨f.trans (Ideal.quotientEquivAlgOfEq k q)⟩
  have liftModel (p : PrimeSpectrum (nodalChartRing k 0))
      (hp : p = ⟨chartOrigin (maximalIdeal k) 0, inferInstance⟩) :
      let L := Localization.AtPrime p.asIdeal
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃ₐ[k] CompletedSplitNode k) := by
    subst p
    exact model
  exact Classical.choice (liftModel (nodeOriginPrime k) (PrimeSpectrum.ext (origin_eq_kernel k).symm))

/-- Change the marking of a flat deformation through an algebra isomorphism.
The underlying flat family and its map to the Artinian base are preserved. -/
def changeNodeMarking {k P O : Type u} [Field k] [CommRing P] [CommRing O]
    [Algebra k P] [Algebra k O] (e : P ≃ₐ[k] O)
    (X : ringDeformationCategory (Λ := k) (k := k) P) :
    ringDeformationCategory (Λ := k) (k := k) O := by
  let E := e.toRingEquiv.toCommRingCatIso
  letI : IsIso E.hom := E.isIso_hom
  let m : residueFieldAlgebra (Λ := k) (k := k) P ⟶ residueFieldAlgebra (Λ := k) (k := k) O :=
    { base := 𝟙 _
      map := E.hom
      cartesian := by
        change IsPushout (CommRingCat.ofHom (algebraMap k P)) (𝟙 (CommRingCat.of k))
          E.hom (CommRingCat.ofHom (algebraMap k O))
        apply IsPushout.of_vert_isIso
        constructor
        ext a
        exact e.commutes a }
  exact Over.mk (X.hom ≫ m)

/-- Completion of one marked flat deformation at the inverse image of the
maximal ideal of its special fibre (0DYV). -/
def completeLocalMarking {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    [IsLocalRing P] [IsNoetherianRing P] (X : ringDeformationCategory (Λ := k) (k := k) P) :
    ringDeformationCategory (Λ := k) (k := k) (AdicCompletion (R := P) (maximalIdeal P) P) :=
  (adicCompletionFunctor (Λ := k) (k := k) P (maximalIdeal P)).functor.toFunctor.obj X

theorem completeLocalMarking_base {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    [IsLocalRing P] [IsNoetherianRing P] (X : ringDeformationCategory (Λ := k) (k := k) P) :
    (completeLocalMarking X).left.base = X.left.base :=
  Functor.congr_obj (adicCompletionFunctor (Λ := k) (k := k) P (maximalIdeal P)).functor.w X

/-- The completed first-order class with coefficient c in an arbitrarily
presented split completed local ring. Changing coordinates transports its
special-fibre marking through an actual algebra isomorphism. -/
def formalNodeDeformation {k O : Type u} [Field k] [CommRing O] [Algebra k O]
    (e : O ≃ₐ[k] CompletedSplitNode k) (c : k) :
    ringDeformationCategory (Λ := k) (k := k) O :=
  let P := Localization.AtPrime (nodeOriginPrime k).asIdeal
  letI : IsNoetherianRing (nodalChartRing k (0 : k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin 2) k ⧸ Ideal.span {nodalEquation k 0}))
  let change := (completedOriginEquiv k).trans e.symm
  changeNodeMarking change (completeLocalMarking (P := P) (localNodeDeformation c))

/-- The transported formal smoothing is a deformation over the *same*
dual-number base, so it is eligible for the tangent-space functor. -/
theorem formalNodeDeformation_base {k O : Type u} [Field k] [CommRing O] [Algebra k O]
    (e : O ≃ₐ[k] CompletedSplitNode k) (c : k) :
    (formalNodeDeformation e c).left.base = tangentBase k := by
  let P := Localization.AtPrime (nodeOriginPrime k).asIdeal
  let _ : IsNoetherianRing (nodalChartRing k (0 : k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin 2) k ⧸ Ideal.span {nodalEquation k 0}))
  change (completeLocalMarking (P := P) (localNodeDeformation c)).left.base = _
  exact (completeLocalMarking_base (P := P) (localNodeDeformation c)).trans rfl

end CompleteNode

section FormalSections

open NodeDiscriminant Stacks

variable {R T : Type u} [CommRing R] [CommRing T]

/-- A map annihilating the square of the ideal extends to the completion
by taking the second quotient. No assumption of completeness on T is needed. -/
def extendAtOrderTwo (J : Ideal R) (p : R →+* T) (h : J ^ 2 ≤ RingHom.ker p) :
    AdicCompletion J R →+* T :=
  (Ideal.Quotient.lift (J ^ 2) p h).comp (AdicCompletion.evalₐ J 2).toRingHom

@[simp] theorem extendAtOrderTwo_apply {J : Ideal R} (p : R →+* T) (h : J ^ 2 ≤ RingHom.ker p)
    (r : R) : extendAtOrderTwo J p h (algebraMap R (AdicCompletion J R) r) = p r := by
  change Ideal.Quotient.lift (J ^ 2) p h ((AdicCompletion.evalₐ J 2) (algebraMap R _ r)) = p r
  rw [AlgHom.commutes]
  rfl

/-- The pointed residue map on the completion at the given point. -/
def completedPoint {k : Type u} [CommRing k] (q : R →+* k) :
    AdicCompletion (RingHom.ker q) R →+* k :=
  extendAtOrderTwo (RingHom.ker q) q (Ideal.pow_le_self (by decide))

/-- Infinitesimal pointed sections of a first-order family are unchanged on
completing at the marked point. Every such section kills the square of the
point ideal, so it extends by the same second quotient as its reduction. -/
theorem hasPointedSection_completion {k : Type u} [CommRing k] (b : DualNumber k →+* R)
    (q : R →+* k) :
    HasPointedSection ((algebraMap R (AdicCompletion (RingHom.ker q) R)).comp b)
      (completedPoint q) ↔ HasPointedSection b q := by
  let J := RingHom.ker q
  let i := algebraMap R (AdicCompletion J R)
  constructor
  · rintro ⟨p, hp, hr⟩
    refine ⟨p.comp i, hp, ?_⟩
    ext r
    exact (RingHom.congr_fun hr (i r)).trans (extendAtOrderTwo_apply q _ r)
  · rintro ⟨p, hp, hr⟩
    have hJ : J ^ 2 ≤ RingHom.ker p := by
      rw [pow_two]
      apply Ideal.mul_le.mpr
      intro a ha b hb
      have ha' : (p a).fst = 0 := (RingHom.congr_fun hr a).trans ha
      have hb' : (p b).fst = 0 := (RingHom.congr_fun hr b).trans hb
      change p (a * b) = 0
      rw [map_mul]
      apply TrivSqZeroExt.ext
      · simp only [TrivSqZeroExt.fst_mul, ha', zero_mul, TrivSqZeroExt.fst_zero]
      · simp only [DualNumber.snd_mul, ha', hb', zero_mul, mul_zero, add_zero, TrivSqZeroExt.snd_zero]
    let P := extendAtOrderTwo J p hJ
    refine ⟨P, ?_, ?_⟩
    · apply RingHom.ext
      intro r
      exact (extendAtOrderTwo_apply (J := J) p hJ (b r)).trans (RingHom.congr_fun hp r)
    · ext z
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((AdicCompletion.evalₐ J 2) z)
      change reduction k (Ideal.Quotient.lift (J ^ 2) p hJ ((AdicCompletion.evalₐ J 2) z)) =
        Ideal.Quotient.lift (J ^ 2) q (Ideal.pow_le_self (by decide)) ((AdicCompletion.evalₐ J 2) z)
      rw [← ha]
      exact RingHom.congr_fun hr a

/-- Isomorphic marked deformations detect the same pointed sections. Both
triangles are needed: being isomorphic just as unmarked rings is insufficient. -/
theorem hasPointedSection_iso {k : Type u} [CommRing k] {b : DualNumber k →+* R}
    {b' : DualNumber k →+* T} {q : R →+* k} {q' : T →+* k} (e : R ≃+* T)
    (overBase : e.toRingHom.comp b = b') (overPoint : q'.comp e.toRingHom = q) :
    HasPointedSection b q ↔ HasPointedSection b' q' := by
  constructor
  · rintro ⟨p, hp, hr⟩
    refine ⟨p.comp e.symm.toRingHom, ?_, ?_⟩
    · apply RingHom.ext
      intro a
      change p (e.symm (b' a)) = _
      rw [← RingHom.congr_fun overBase a]
      exact (congrArg p (e.symm_apply_apply _)).trans (RingHom.congr_fun hp a)
    · apply RingHom.ext
      intro a
      exact (RingHom.congr_fun hr (e.symm a)).trans
        ((RingHom.congr_fun overPoint (e.symm a)).symm.trans
          (congrArg q' (e.apply_symm_apply a)))
  · rintro ⟨p, hp, hr⟩
    refine ⟨p.comp e.toRingHom, ?_, ?_⟩
    · apply RingHom.ext
      intro a
      exact (congrArg p (RingHom.congr_fun overBase a)).trans (RingHom.congr_fun hp a)
    · apply RingHom.ext
      intro a
      exact (RingHom.congr_fun hr (e a)).trans (RingHom.congr_fun overPoint a)

/-- The actual completed pointed local test for an étale chart of xy=cε. This
also applies to the localization of that chart at its marked point. -/
theorem completed_etale_node_has_section_iff {k E : Type u} [Field k] [CommRing E] (c : k)
    [Algebra (nodalChartRing (DualNumber k) (TrivSqZeroExt.inr c)) E]
    [Algebra.FormallyEtale (nodalChartRing (DualNumber k) (TrivSqZeroExt.inr c)) E]
    (q : E →+* k)
    (hbase : (q.comp (algebraMap _ E)).comp (algebraMap (DualNumber k)
      (nodalChartRing (DualNumber k) (TrivSqZeroExt.inr c))) = reduction k)
    (horigin : ∀ i, q (algebraMap _ E (nodalGen (DualNumber k) (TrivSqZeroExt.inr c) i)) = 0) :
    let A := nodalChartRing (DualNumber k) (TrivSqZeroExt.inr c)
    let ι := algebraMap E (AdicCompletion (RingHom.ker q) E)
    HasPointedSection (ι.comp ((algebraMap A E).comp (algebraMap (DualNumber k) A)))
      (completedPoint q) ↔ c = 0 :=
  (hasPointedSection_completion _ _).trans (hasPointedSection_etale_node c q hbase horigin)

section MarkedNodeClass

open Deformation Deformation.Examples

/-- Transporting the value of the parameter preserves each of the two
branch coordinates of the marked special fibre. -/
theorem markingTransport_coordinate {k : Type u} [Field k] {a b : k} (e : a = b) (i : Fin 2) :
    (eqToHom (congrArg (fun z => residueFieldAlgebra (Λ := k) (k := k) (nodalChartRing k z)) e)).map
      (nodalGen k a i) = nodalGen k b i := by
  subst b
  rfl

theorem dualNode_reduction_coordinate {k : Type u} [Field k] (c : k) (i : Fin 2) :
    (dualNodeDeformation c).hom.map (nodalGen (tangentBase k) (TrivSqZeroExt.inr c) i) =
      nodalGen k 0 i := by
  let t : tangentBase k := TrivSqZeroExt.inr c
  have ht : (tangentAug k).hom t = 0 := tangentAug_apply t
  let tr := eqToHom (congrArg (fun z => residueFieldAlgebra (Λ := k) (k := k) (nodalChartRing k z)) ht)
  change tr.map (nodalChartMap (tangentAug k).hom.toRingHom t (nodalGen (tangentBase k) t i)) = _
  rw [nodalChartMap_nodalGen]
  exact markingTransport_coordinate ht i

/-- Inside the Stacks deformation category itself, the class of xy=cε
has a pointed section at the split node if and only if c vanishes. -/
theorem tangentSection_dualNode {k : Type u} [Field k] (c : k) :
    TangentSection (nodeOrigin k).toRingHom ⟨dualNodeDeformation c, rfl⟩ ↔ c = 0 := by
  let D := tangentBase k
  let t : D := TrivSqZeroExt.inr c
  let X := dualNodeDeformation c
  let q : nodalChartRing D t →+* k := (nodeOrigin k).toRingHom.comp X.hom.map.hom
  let g := dualToArtin k
  let E := nodalChartRingCongr g (h := (TrivSqZeroExt.inr c : DualNumber k))
    (h' := t) (show g (TrivSqZeroExt.inr c) = t from rfl)
  let A := nodalChartRing (DualNumber k) (TrivSqZeroExt.inr c)
  have base : E.toRingHom.comp (algebraMap (DualNumber k) A) =
      (algebraMap D (nodalChartRing D t)).comp g.toRingHom :=
    RingHom.ext fun a => nodalChartRingCongr_algebraMap g (show g (TrivSqZeroExt.inr c) = t from rfl) a
  change HasPointedSection ((algebraMap D (nodalChartRing D t)).comp g.toRingHom) q ↔ c = 0
  refine (hasPointedSection_iso (q := q.comp E.toRingHom) (q' := q) E base rfl).symm.trans ?_
  have hq (a : D) : q (algebraMap D (nodalChartRing D t) a) = (tangentAug k).hom a := by
    have H := congrArg (fun f : CommRingCat.of D ⟶ CommRingCat.of (nodalChartRing k 0) => f a) X.hom.cartesian.w
    have eqBase : X.hom.base = tangentAug k := (isTerminal_residueFieldBase (Λ := k) (k := k)).hom_ext _ _
    change X.hom.map (algebraMap D (nodalChartRing D t) a) = algebraMap k (nodalChartRing k 0) (X.hom.base.hom a) at H
    exact (congrArg (nodeOrigin k) H).trans ((nodeOrigin k).commutes _ |>.trans
      (congrArg (fun m : D ⟶ residueFieldBase k k => m.hom a) eqBase))
  have hb : ((q.comp E.toRingHom).comp (algebraMap A A)).comp
      (algebraMap (DualNumber k) A) = reduction k := by
    apply RingHom.ext
    intro a
    change q (E (algebraMap (DualNumber k) A a)) = reduction k a
    exact (congrArg q (nodalChartRingCongr_algebraMap g (show g (TrivSqZeroExt.inr c) = t from rfl) a)).trans
      ((hq (g a)).trans (tangentAug_dualToArtin a))
  have hor (i : Fin 2) : (q.comp E.toRingHom)
      (algebraMap A A (nodalGen (DualNumber k) (TrivSqZeroExt.inr c) i)) = 0 := by
    change q (E (nodalGen (DualNumber k) (TrivSqZeroExt.inr c) i)) = 0
    rw [show E (nodalGen (DualNumber k) (TrivSqZeroExt.inr c) i) =
      nodalGen D t i from nodalChartRingCongr_nodalGen g (show g (TrivSqZeroExt.inr c) = t from rfl) i]
    exact (congrArg (nodeOrigin k) (dualNode_reduction_coordinate c i)).trans (show nodeOrigin k (nodalGen k 0 i) = 0 from nodalLift_nodalGen _ _ i)
  exact hasPointedSection_etale_node c (q.comp E.toRingHom) hb hor

/-- The same marked-section test after localizing a deformation and its
special fibre. The marking on the localization specifies the residue map. -/
theorem tangentSection_localized {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    (S : Submonoid P) (q : Localization S →+* k)
    (X : (pointedLocalBase k P).Fiber (tangentBase k)) :
    TangentSection q ⟨localizedDeformation S X.1, X.2⟩ ↔
      TangentSection (q.comp (algebraMap P (Localization S))) X := by
  let T := S.comap X.1.hom.map.hom
  let L := Localization T
  let j := algebraMap X.1.left.fiber L
  let b := (X.1.left.structureMap.hom.comp (eqToHom X.2.symm).hom.toRingHom).comp (dualToArtin k).toRingHom
  let r := q.comp (fiberLocalizationMap S X.1.hom.map.hom)
  have h := hasPointedSection_etale (E := L) b r
  have hf : r.comp j = (q.comp (algebraMap P (Localization S))).comp X.1.hom.map.hom :=
    RingHom.ext fun a => congrArg q (fiberLocalizationMap_algebraMap S X.1.hom.map.hom a)
  have hb : j.comp b = (((localizedDeformation S X.1).left.structureMap.hom.comp
      (eqToHom X.2.symm).hom.toRingHom).comp (dualToArtin k).toRingHom) := by
    apply RingHom.ext
    intro a
    exact (IsScalarTower.algebraMap_apply X.1.left.base X.1.left.fiber L _).symm
  exact (congrArg (fun f => HasPointedSection f r) hb).to_iff.symm.trans
    (h.trans ((congrArg (HasPointedSection b) hf).to_iff))

/-- Residue map at the origin of the localization of the split node. -/
def localNodeOrigin (k : Type u) [Field k] :
    Localization.AtPrime (nodeOriginPrime k).asIdeal →+* k :=
  IsLocalization.lift (M := (nodeOriginPrime k).asIdeal.primeCompl)
    (g := (nodeOrigin k).toRingHom) (fun a => isUnit_iff_ne_zero.mpr a.property)

@[simp] theorem localNodeOrigin_algebraMap (k : Type u) [Field k] :
    (localNodeOrigin k).comp (algebraMap _ _) = (nodeOrigin k).toRingHom :=
  RingHom.ext fun _ => IsLocalization.lift_eq _ _

theorem tangentSection_localNode {k : Type u} [Field k] (c : k) :
    TangentSection (localNodeOrigin k) ⟨localNodeDeformation c, rfl⟩ ↔ c = 0 := by
  have h := tangentSection_localized (nodeOriginPrime k).asIdeal.primeCompl
    (localNodeOrigin k) ⟨dualNodeDeformation c, rfl⟩
  exact h.trans ((congrArg (fun q => TangentSection q ⟨dualNodeDeformation c, rfl⟩)
    (localNodeOrigin_algebraMap k)).to_iff.trans (tangentSection_dualNode c))

open IsLocalRing


/-- On an adic completion a map to the residue field that kills the point
ideal is determined by its restriction to the original algebra. -/
theorem completionPoint_ext {R K : Type u} [CommRing R] [CommRing K] (J : Ideal R)
    (hfg : J.FG) (p q : AdicCompletion J R →+* K)
    (agree : p.comp (algebraMap R _) = q.comp (algebraMap R _))
    (kill : J ≤ RingHom.ker (p.comp (algebraMap R _))) : p = q := by
  let H := AdicCompletion J R
  let j := algebraMap R H
  let e := (AdicCompletion.evalₐ J 1).toRingHom
  have ker : RingHom.ker e = J.map j := by simpa only [pow_one] using AdicCompletion.ker_evalₐ_eq_map_pow J hfg 1
  have kp : RingHom.ker e ≤ RingHom.ker p := by
    rw [ker, Ideal.map_le_iff_le_comap]
    exact kill
  have kq : RingHom.ker e ≤ RingHom.ker q := by
    rw [ker, Ideal.map_le_iff_le_comap]
    change J ≤ RingHom.ker (q.comp (algebraMap R _))
    rw [← agree]
    exact kill
  apply RingHom.ext
  intro y
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e y)
  have hy : y - j x ∈ RingHom.ker e := by
    change e (y - j x) = 0
    rw [map_sub, sub_eq_zero]
    exact hx.symm.trans ((AdicCompletion.evalₐ J 1).commutes x).symm
  have ep : p y = p (j x) := sub_eq_zero.mp ((map_sub p y (j x)).symm.trans (kp hy))
  have eq : q y = q (j x) := sub_eq_zero.mp ((map_sub q y (j x)).symm.trans (kq hy))
  exact ep.trans ((RingHom.congr_fun agree x).trans eq.symm)

/-- Noetherianity of the total algebra in a flat Artinian deformation of
a Noetherian algebra. Its nilpotent kernel is the image of the maximal ideal
of the Artinian base. -/
theorem noetherian_deformation {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    [IsNoetherianRing P] (X : ringDeformationCategory (Λ := k) (k := k) P) :
    IsNoetherianRing X.left.fiber := by
  let A := X.left.base
  let s := algebraMap A X.left.fiber
  let m := X.hom.map.hom
  have e : RingHom.ker m = (maximalIdeal A).map s := by
    apply le_antisymm (deformationSpecialFiber_ker_le_map_maximalIdeal X)
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    have H := congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of P => f r) X.hom.cartesian.w
    change m (s r) = algebraMap k P (X.hom.base.hom r) at H
    have zero : X.hom.base.hom r = 0 := by
      by_contra hn
      have hu := (@isUnit_iff_ne_zero k (inferInstance : GroupWithZero k) (X.hom.base.hom r)).mpr hn
      exact mem_nonunits_iff.mp hr (isUnit_of_map_unit X.hom.base.hom.toRingHom r hu)
    exact H.trans ((congrArg (algebraMap k P) zero).trans (map_zero _))
  have nil := (isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance
  obtain ⟨n, hn⟩ := nil
  let _ : IsNoetherianRing (residueFieldAlgebra (Λ := k) (k := k) P).fiber := inferInstanceAs (IsNoetherianRing P)
  exact isNoetherianRing_of_surjective_fg_nilpotent_ker m (deformationSpecialFiberMap_surjective X)
    (e ▸ (Ideal.fg_of_isNoetherianRing _).map s) ⟨n, by rw [e, ← Ideal.map_pow, hn]; simp⟩



/-- The completion functor on marked deformations preserves and reflects
liftability of the chosen rational point across the dual numbers. -/
theorem tangentSection_completed {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    [IsNoetherianRing P] (q : P →+* k) (X : (pointedLocalBase k P).Fiber (tangentBase k)) :
    let F := adicCompletionFunctor (Λ := k) (k := k) P (RingHom.ker q)
    TangentSection (completedPoint q) ⟨F.functor.obj X.1, (F.functor.w_obj X.1).trans X.2⟩ ↔
      TangentSection q X := by
  let J := RingHom.ker q
  let F := adicCompletionFunctor (Λ := k) (k := k) P J
  let Y : (pointedLocalBase k (AdicCompletion J P)).Fiber (tangentBase k) :=
    ⟨F.functor.obj X.1, (F.functor.w_obj X.1).trans X.2⟩
  let r := q.comp X.1.hom.map.hom
  let E := F.fiberEquiv X.1
  let j := algebraMap X.1.left.fiber (AdicCompletion (RingHom.ker r) X.1.left.fiber)
  let b := (X.1.left.structureMap.hom.comp (eqToHom X.2.symm).hom.toRingHom).comp (dualToArtin k).toRingHom
  let bY := (Y.1.left.structureMap.hom.comp (eqToHom Y.2.symm).hom.toRingHom).comp (dualToArtin k).toRingHom
  let qY := (completedPoint q).comp Y.1.hom.map.hom
  have hb : E.toRingHom.comp bY = j.comp b := by
    apply RingHom.ext
    intro a
    have tri : eqToHom Y.2.symm ≫ eqToHom (F.functor.w_obj X.1) = eqToHom X.2.symm := eqToHom_trans _ _
    have ht := congrArg (fun m : tangentBase k ⟶ X.1.left.base => m.hom (dualToArtin k a)) tri
    have ha := isBaseCompatible_adicCompletionFunctor (Λ := k) (k := k) P J X.1
      ((eqToHom Y.2.symm).hom (dualToArtin k a))
    exact ha.trans ((congrArg (algebraMap X.1.left.base _) ht).trans
      (IsScalarTower.algebraMap_apply X.1.left.base X.1.left.fiber _ _))
  let _ := noetherian_deformation X.1
  have hp : completedPoint r = qY.comp E.symm.toRingHom := by
    apply completionPoint_ext (RingHom.ker r) (Ideal.fg_of_isNoetherianRing _)
    · apply RingHom.ext
      intro a
      change completedPoint r (j a) = completedPoint q (Y.1.hom.map (E.symm (j a)))
      rw [show Y.1.hom.map (E.symm (j a)) = algebraMap P (AdicCompletion J P) (X.1.hom.map a) from F.special_comm X.1 a]
      exact (extendAtOrderTwo_apply r _ a).trans (extendAtOrderTwo_apply q _ (X.1.hom.map a)).symm
    · intro x hx
      change completedPoint r (j x) = 0
      exact (extendAtOrderTwo_apply (J := RingHom.ker r) r (Ideal.pow_le_self (by decide)) x).trans hx
  have hq : (completedPoint r).comp E.toRingHom = qY := by
    apply RingHom.ext
    intro a
    exact (RingHom.congr_fun hp (E a)).trans (congrArg qY (E.symm_apply_apply a))
  exact (hasPointedSection_iso E hb hq).trans (hasPointedSection_completion b r)


/-- Extend the marked point to the completion at an ideal known to be its kernel. -/
def completedPointAt {k P : Type u} [Field k] [CommRing P] (J : Ideal P) (q : P →+* k)
    (hJ : J = RingHom.ker q) : AdicCompletion J P →+* k := by
  subst J
  exact completedPoint q

theorem tangentSection_completedAt {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    [IsNoetherianRing P] (J : Ideal P) (q : P →+* k) (hJ : J = RingHom.ker q)
    (X : (pointedLocalBase k P).Fiber (tangentBase k)) :
    let F := adicCompletionFunctor (Λ := k) (k := k) P J
    TangentSection (completedPointAt J q hJ) ⟨F.functor.obj X.1, (F.functor.w_obj X.1).trans X.2⟩ ↔
      TangentSection q X := by
  subst J
  exact tangentSection_completed q X

/-- Marking transport sends the rational point through the inverse of the
coordinate isomorphism; the total flat algebra itself is unchanged. -/
theorem tangentSection_changeMarking {k P O : Type u} [Field k] [CommRing P] [CommRing O]
    [Algebra k P] [Algebra k O] (e : P ≃ₐ[k] O) (q : P →+* k)
    (X : (pointedLocalBase k P).Fiber (tangentBase k)) :
    TangentSection (q.comp e.symm.toRingHom) ⟨changeNodeMarking e X.1, X.2⟩ ↔ TangentSection q X := by
  let b := (X.1.left.structureMap.hom.comp (eqToHom X.2.symm).hom.toRingHom).comp (dualToArtin k).toRingHom
  change HasPointedSection b ((q.comp e.symm.toRingHom).comp (changeNodeMarking e X.1).hom.map.hom) ↔ _
  have h : (q.comp e.symm.toRingHom).comp (changeNodeMarking e X.1).hom.map.hom = q.comp X.1.hom.map.hom := by
    apply RingHom.ext
    intro x
    exact congrArg q (e.symm_apply_apply (X.1.hom.map x))
  exact (congrArg (HasPointedSection b) h).to_iff

theorem localNodeOrigin_kernel (k : Type u) [Field k] :
    maximalIdeal _ = RingHom.ker (localNodeOrigin k) := by
  let P := Localization.AtPrime (nodeOriginPrime k).asIdeal
  apply Eq.symm
  apply IsLocalRing.eq_maximalIdeal
  refine RingHom.ker_isMaximal_of_surjective (localNodeOrigin k) ?_
  intro a
  refine ⟨algebraMap _ P (algebraMap k (nodalChartRing k 0) a), ?_⟩
  exact (RingHom.congr_fun (localNodeOrigin_algebraMap k) _).trans ((nodeOrigin k).commutes a)

/-- The point on any chosen completed presentation of the split node. -/
def formalNodeOrigin {k O : Type u} [Field k] [CommRing O] [Algebra k O]
    (e : O ≃ₐ[k] CompletedSplitNode k) : O →+* k :=
  (completedPointAt _ (localNodeOrigin k) (localNodeOrigin_kernel k)).comp
    ((completedOriginEquiv k).trans e.symm).symm.toRingHom

theorem tangentSection_completeLocal {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    [IsLocalRing P] [IsNoetherianRing P] (q : P →+* k) (hq : maximalIdeal P = RingHom.ker q)
    (X : (pointedLocalBase k P).Fiber (tangentBase k)) :
    TangentSection (completedPointAt _ q hq)
      ⟨completeLocalMarking (k := k) (P := P) X.1, (completeLocalMarking_base (k := k) (P := P) X.1).trans X.2⟩ ↔ TangentSection q X :=
  tangentSection_completedAt (maximalIdeal P) q hq X

/-- Complete and transfer the special-fibre marking in a single step. -/
theorem tangentSection_complete_change {k P O : Type u} [Field k] [CommRing P] [Algebra k P]
    [CommRing O] [Algebra k O] [IsLocalRing P] [IsNoetherianRing P]
    (e : AdicCompletion (maximalIdeal P) P ≃ₐ[k] O) (q : P →+* k)
    (hq : maximalIdeal P = RingHom.ker q) (X : (pointedLocalBase k P).Fiber (tangentBase k)) :
    TangentSection ((completedPointAt _ q hq).comp e.symm.toRingHom)
      ⟨changeNodeMarking e (completeLocalMarking (P := P) X.1),
        (completeLocalMarking_base (P := P) X.1).trans X.2⟩ ↔ TangentSection q X :=
  (tangentSection_changeMarking e (completedPointAt _ q hq)
    ⟨completeLocalMarking (P := P) X.1, (completeLocalMarking_base (P := P) X.1).trans X.2⟩).trans
    (tangentSection_completeLocal q hq X)

set_option maxHeartbeats 350000 in
/-- For the completed deformation in the very tangent fibre of 0DZP, a
section through the marked node exists exactly when the smoothing coefficient
vanishes. The test survives arbitrary choices of formal coordinates. -/
theorem tangentSection_formalNode {k O : Type u} [Field k] [CommRing O] [Algebra k O]
    (e : O ≃ₐ[k] CompletedSplitNode k) (c : k) :
    TangentSection (formalNodeOrigin e) ⟨formalNodeDeformation e c, formalNodeDeformation_base e c⟩ ↔
      c = 0 := by
  let P := Localization.AtPrime (nodeOriginPrime k).asIdeal
  let _ : IsNoetherianRing (nodalChartRing k (0 : k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin 2) k ⧸ Ideal.span {nodalEquation k 0}))
  let X : (pointedLocalBase k P).Fiber (tangentBase k) := ⟨localNodeDeformation c, rfl⟩
  have h := tangentSection_complete_change (k := k) (P := P) (O := O)
    ((completedOriginEquiv k).trans e.symm) (localNodeOrigin k) (localNodeOrigin_kernel k) X
  exact h.trans (tangentSection_localNode c)



/-- Extract the actual tuple of tangent objects, with its prescribed marking
at every coordinate, from surjectivity of the chain of three differentials. -/
theorem exists_prescribed_tangent_tuple {k : Type u} [Field k]
    {A : BasedCategory.{v,w} (ArtinianLocalAlgCat.{u,u,u} k k)}
    {B : BasedCategory.{v₁,w₁} (ArtinianLocalAlgCat.{u,u,u} k k)}
    {C : BasedCategory.{v₂,w₂} (ArtinianLocalAlgCat.{u,u,u} k k)}
    {D : BasedCategory.{v₃,w₃} (ArtinianLocalAlgCat.{u,u,u} k k)}
    (a : IsCofiberedInGroupoids A.p) (b : IsCofiberedInGroupoids B.p)
    (c : IsCofiberedInGroupoids C.p) (d : IsCofiberedInGroupoids D.p)
    (F : BasedFunctor A B) (G : BasedFunctor B C) (H : BasedFunctor C D)
    (hf : Function.Surjective (differential a b F))
    (hg : Function.Surjective (differential b c G))
    (hh : Function.Surjective (differential c d H))
    (Y : D.p.Fiber (tangentBase k)) :
    ∃ X : A.p.Fiber (tangentBase k),
      Nonempty ((fiberFunctor H (tangentBase k)).obj
        ((fiberFunctor G (tangentBase k)).obj ((fiberFunctor F (tangentBase k)).obj X)) ≅ Y) := by
  obtain ⟨z, hz⟩ := (hh.comp (hg.comp hf)) (classOf D d Y)
  obtain ⟨X, rfl⟩ := classOf_surjective A a (tangentBase k) z
  refine ⟨X, (classOf_eq_iff_nonempty_iso d _ _).mp ?_⟩
  change differential c d H (differential b c G (differential a b F (classOf A a X))) = _ at hz
  change mapIsomorphismClasses c d H (tangentBase k) (mapIsomorphismClasses b c G (tangentBase k)
    (mapIsomorphismClasses a b F (tangentBase k) (classOf A a X))) = _ at hz
  rwa [mapIsomorphismClasses_classOf, mapIsomorphismClasses_classOf, mapIsomorphismClasses_classOf] at hz

/-- A tuple isomorphism preserves the ability to lift each *individual*
specified node through the first-order family. -/
theorem tangentSection_product_iso {k ι : Type u} [Field k]
    (O : ι → Type u) [∀ i, CommRing (O i)] [∀ i, Algebra k (O i)]
    (X Y : (piBasedCategory fun i => BasedCategory.ofFunctor (pointedLocalBase k (O i))).p.Fiber (tangentBase k))
    (e : X ≅ Y) (i : ι) (q : O i →+* k) :
    let F := piProj (fun i => BasedCategory.ofFunctor (pointedLocalBase k (O i))) i
    TangentSection q ((fiberFunctor F (tangentBase k)).obj X) ↔
      TangentSection q ((fiberFunctor F (tangentBase k)).obj Y) := by
  let F := piProj (fun i => BasedCategory.ofFunctor (pointedLocalBase k (O i))) i
  let f := (fiberFunctor F (tangentBase k)).mapIso e
  exact ⟨tangentSection_of_vertical q f.inv, tangentSection_of_vertical q f.hom⟩


/-- Marked sections over a first-order base survive henselization at any
ideal contained in the marked point. The reduction of the lifted section
is forced to be the specified point by the henselian-pair universal property. -/
theorem hasPointedSection_henselization {k R : Type u} [Field k] [CommRing R]
    (J : Ideal R) (b : DualNumber k →+* R) (q : (henselization R J : Type u) →+* k)
    (hj : J ≤ RingHom.ker (q.comp (algebraMap R (henselization R J : Type u)))) :
    let j := algebraMap R (henselization R J : Type u)
    HasPointedSection (j.comp b) q ↔ HasPointedSection b (q.comp j) := by
  let H := (henselization R J : Type u)
  let j := algebraMap R H
  let ρ := reduction k
  constructor
  · rintro ⟨l, hb, hr⟩
    exact ⟨l.comp j, hb, congrArg (·.comp j) hr⟩
  · rintro ⟨l, hb, hr⟩
    let D := DualNumber k
    let L := RingHom.ker ρ
    have hnil : L ≤ nilradical D := by
      intro a ha
      apply mem_nilradical.mpr
      refine ⟨2, ?_⟩
      have ha' := Ideal.pow_mem_pow ha 2
      change a ^ 2 ∈ L ^ 2 at ha'
      rw [show L ^ 2 = ⊥ from TrivSqZeroExt.kerIdeal_sq k k] at ha'
      exact ha'
    have hL : HenselianPair D L := henselianPair_of_le_nilradical L hnil
    have hin : J ≤ L.comap l := by
      intro a ha
      exact (RingHom.congr_fun hr a).trans (hj ha)
    obtain ⟨w, ⟨hw, -⟩, _⟩ := henselization_universalProperty R J D inferInstance L hL l hin
    refine ⟨w, (congrArg (·.comp b) hw).trans hb, ?_⟩
    have hbot : HenselianPair k ⊥ := henselianPair_of_le_nilradical _ bot_le
    have hzero : J ≤ (⊥ : Ideal k).comap (q.comp j) := hj
    obtain ⟨l', hl', hu⟩ := henselization_universalProperty R J k inferInstance ⊥ hbot (q.comp j) hzero
    have ur : (ρ.comp w).comp j = q.comp j := (congrArg ρ.comp hw).trans hr
    have agrees (v : H →+* k) (e : v.comp j = q.comp j) : v = l' := by
      apply hu v
      refine ⟨e, ?_⟩
      rw [Ideal.map_le_iff_le_comap]
      intro t ht
      exact (RingHom.congr_fun e t).trans (hj ht)
    exact (agrees _ ur).trans (agrees q rfl).symm

attribute [local instance 100] henselizationAlgebra

/-- The henselization functor used as the middle arrow in Stacks 0DZP
preserves and reflects each specified marked-section test. -/
theorem tangentSection_henselized {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    (J : Ideal P) (q : (henselization P J : Type u) →+* k)
    (hj : J ≤ RingHom.ker (q.comp (algebraMap P (henselization P J : Type u))))
    (X : (pointedLocalBase k P).Fiber (tangentBase k)) :
    let F := henselizationFunctor (Λ := k) (k := k) J
    TangentSection q ⟨F.functor.obj X.1, (F.functor.w_obj X.1).trans X.2⟩ ↔
      TangentSection (q.comp (algebraMap P (henselization P J : Type u))) X := by
  let F := henselizationFunctor (Λ := k) (k := k) J
  let Y : (pointedLocalBase k (henselization P J : Type u)).Fiber (tangentBase k) :=
    ⟨F.functor.obj X.1, (F.functor.w_obj X.1).trans X.2⟩
  let T := J.comap X.1.hom.map.hom
  let H := (henselization X.1.left.fiber T : Type u)
  let j := algebraMap X.1.left.fiber H
  let E := F.henselizationEquiv X.1
  let i := F.henselizationMap X.1
  let b := (X.1.left.structureMap.hom.comp (eqToHom X.2.symm).hom.toRingHom).comp (dualToArtin k).toRingHom
  let bY := (Y.1.left.structureMap.hom.comp (eqToHom Y.2.symm).hom.toRingHom).comp (dualToArtin k).toRingHom
  let qY := q.comp Y.1.hom.map.hom
  have hb : E.toRingHom.comp (j.comp b) = bY := by
    apply RingHom.ext
    intro a
    have h₁ := F.henselizationEquiv_algebraMap X.1 (b a)
    have h₂ := F.base_comm X.1 ((eqToHom X.2.symm).hom (dualToArtin k a))
    have ht : eqToHom X.2.symm ≫ eqToHom (F.functor.w_obj X.1).symm = eqToHom Y.2.symm :=
      eqToHom_trans _ _
    have hcast {x y : ArtinianLocalAlgCat k k} (h : x = y) (t : x) :
        cast (congrArg ArtinianLocalAlgCat.carrier h) t = (eqToHom h).hom t := by subst y; rfl
    have ht' := congrArg (fun m : tangentBase k ⟶ Y.1.left.base => m.hom (dualToArtin k a)) ht
    have hb' := hcast (x := X.1.left.base) (y := Y.1.left.base) (F.functor.w_obj X.1).symm
      ((eqToHom X.2.symm).hom (dualToArtin k a))
    exact h₁.trans (h₂.trans (congrArg (algebraMap Y.1.left.base Y.1.left.fiber) (hb'.trans ht')))
  have hq : (qY.comp E.toRingHom).comp j =
      (q.comp (algebraMap P (henselization P J : Type u))).comp X.1.hom.map.hom := by
    apply RingHom.ext
    intro a
    exact (congrArg qY (F.henselizationEquiv_algebraMap X.1 a)).trans
      (congrArg q (F.specialFiber_comm X.1 a))
  have kill : T ≤ RingHom.ker ((qY.comp E.toRingHom).comp j) := by
    rw [hq]
    intro x hx
    exact hj hx
  exact (hasPointedSection_iso E hb rfl).symm.trans
    ((hasPointedSection_henselization T b (qY.comp E.toRingHom) kill).trans
      (congrArg (HasPointedSection b) hq).to_iff)


/-- Changing the identified special fibre along the ring-equivalence functor
of 0DZP pulls the marked residue map back along that same equivalence. -/
theorem tangentSection_ringTransport {k R S : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (e : R ≃+* S)
    (he : ∀ a : k, e (algebraMap k R a) = algebraMap k S a) (q : S →+* k)
    (X : (pointedLocalBase k R).Fiber (tangentBase k)) :
    let F := ringDeformationTransport (Λ := k) e he
    TangentSection q ((fiberFunctor F (tangentBase k)).obj X) ↔
      TangentSection (q.comp e.toRingHom) X := Iff.rfl

/-- On a local algebra with rational residue point the residue map fixing
the ground field is unique. This makes the marking independent of a choice
of split formal coordinates. -/
theorem rationalPoint_unique {k R : Type u} [Field k] [CommRing R] [IsLocalRing R]
    [Algebra k R] (p q : R →+* k) (hp : ∀ x, p (algebraMap k R x) = x)
    (hq : ∀ x, q (algebraMap k R x) = x) : p = q := by
  have surj (f : R →+* k) (h : ∀ x, f (algebraMap k R x) = x) : Function.Surjective f :=
    fun x => ⟨algebraMap k R x, h x⟩
  have ker (f : R →+* k) (h : ∀ x, f (algebraMap k R x) = x) : RingHom.ker f = maximalIdeal R :=
    IsLocalRing.ker_eq_maximalIdeal f (surj f h)
  apply RingHom.ext
  intro x
  have hd : x - algebraMap k R (p x) ∈ RingHom.ker p := by
    change p (x - algebraMap k R (p x)) = 0
    rw [map_sub, hp, sub_self]
  rw [ker p hp, ← ker q hq] at hd
  change q (x - algebraMap k R (p x)) = 0 at hd
  rw [map_sub, hq, sub_eq_zero] at hd
  exact hd.symm

theorem completedPointAt_algebraMap {k P : Type u} [Field k] [CommRing P] (J : Ideal P)
    (q : P →+* k) (hJ : J = RingHom.ker q) :
    (completedPointAt J q hJ).comp (algebraMap P (AdicCompletion J P)) = q := by
  subst J
  apply RingHom.ext
  intro a
  exact extendAtOrderTwo_apply (J := RingHom.ker q) q (Ideal.pow_le_self (by decide)) a

/-- An existing marking on the completed stalk can be used directly, as
long as the ideal of completion is the kernel of its restriction. -/
theorem tangentSection_completion_residue {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    [IsNoetherianRing P] (J : Ideal P) (q : AdicCompletion J P →+* k)
    (hJ : J = RingHom.ker (q.comp (algebraMap P (AdicCompletion J P))))
    (X : (pointedLocalBase k P).Fiber (tangentBase k)) :
    let F := adicCompletionFunctor (Λ := k) (k := k) P J
    TangentSection q ⟨F.functor.obj X.1, (F.functor.w_obj X.1).trans X.2⟩ ↔
      TangentSection (q.comp (algebraMap P _)) X := by
  let r := q.comp (algebraMap P (AdicCompletion J P))
  have e : completedPointAt J r hJ = q := by
    apply completionPoint_ext J (Ideal.fg_of_isNoetherianRing _)
    · exact completedPointAt_algebraMap J r hJ
    · rw [completedPointAt_algebraMap J r hJ]
      exact hJ.le
  exact ((congrArg (fun z => TangentSection z _) e).to_iff.symm).trans (tangentSection_completedAt J r hJ X)

theorem completedPointAt_ground {k P : Type u} [Field k] [CommRing P] [Algebra k P]
    (J : Ideal P) (q : P →+* k) (hJ : J = RingHom.ker q) (a : k) :
    (completedPointAt J q hJ) (algebraMap k (AdicCompletion J P) a) = q (algebraMap k P a) :=
  (congrArg (completedPointAt J q hJ) (IsScalarTower.algebraMap_apply k P (AdicCompletion J P) a)).trans
    (RingHom.congr_fun (completedPointAt_algebraMap J q hJ) (algebraMap k P a))

/-- Evaluation at the closed point of the completed localized chart fixes scalars. -/
theorem completedOrigin_ground (k : Type u) [Field k] (a : k) :
    completedPointAt (P := Localization.AtPrime (nodeOriginPrime k).asIdeal) _
      (localNodeOrigin k) (localNodeOrigin_kernel k)
      (algebraMap k (AdicCompletion (R := Localization.AtPrime (nodeOriginPrime k).asIdeal)
        (maximalIdeal (Localization.AtPrime (nodeOriginPrime k).asIdeal))
        (Localization.AtPrime (nodeOriginPrime k).asIdeal)) a) = a := by
  have h := completedPointAt_ground (k := k) (P := Localization.AtPrime (nodeOriginPrime k).asIdeal)
    (maximalIdeal (Localization.AtPrime (nodeOriginPrime k).asIdeal)) (localNodeOrigin k) (localNodeOrigin_kernel k) a
  have t := IsScalarTower.algebraMap_apply k (nodalChartRing k 0) (Localization.AtPrime (nodeOriginPrime k).asIdeal) a
  exact h.trans ((congrArg (localNodeOrigin k) t).trans ((RingHom.congr_fun (localNodeOrigin_algebraMap k) _).trans ((nodeOrigin k).commutes a)))

/-- The closed point in any split formal coordinates fixes scalars. -/
theorem formalNodeOrigin_ground {k O : Type u} [Field k] [CommRing O] [Algebra k O]
    (e : O ≃ₐ[k] CompletedSplitNode k) (a : k) : formalNodeOrigin e (algebraMap k O a) = a := by
  let E := ((completedOriginEquiv k).trans e.symm).symm
  let q := completedPointAt (P := Localization.AtPrime (nodeOriginPrime k).asIdeal) _ (localNodeOrigin k) (localNodeOrigin_kernel k)
  exact (congrArg q (E.commutes a)).trans (completedOrigin_ground k a)

/-- The maximal ideal extended to the henselization is the kernel of its
rational point, provided its restriction fixes the ground field. -/
theorem henselianPoint_kernel {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    (q : (henselization R (maximalIdeal R) : Type u) →+* k)
    (hq : ∀ a, q (algebraMap R _ (algebraMap k R a)) = a) :
    (maximalIdeal R).map (algebraMap R _) = RingHom.ker q := by
  let m := maximalIdeal R
  let H := (henselization R m : Type u)
  let j := algebraMap R H
  let J := m.map j
  have hj : RingHom.ker (q.comp j) = m := IsLocalRing.ker_eq_maximalIdeal _ (fun a => ⟨algebraMap k R a, hq a⟩)
  have hle : J ≤ RingHom.ker q := Ideal.map_le_iff_le_comap.mpr hj.ge
  let e : ResidueField R ≃+* H ⧸ J := RingEquiv.ofBijective _ (bijective_quotientMap_henselization R m)
  have hfield : IsField (H ⧸ J) := @MulEquiv.isField (H ⧸ J) (ResidueField R) _ _ (Field.toIsField (ResidueField R)) e.symm.toMulEquiv
  have hmax := (Ideal.Quotient.maximal_ideal_iff_isField_quotient J).mpr hfield
  exact hmax.eq_of_le (RingHom.ker_ne_top q) hle

/-- Following a marked point through the henselization, completion and
specified change of coordinates preserves its lifts over the dual numbers. -/
theorem tangentSection_on_local_chain {k P W : Type u} [Field k] [CommRing P] [Algebra k P]
    [IsLocalRing P] [CommRing W] [Algebra k W]
    (q : W →+* k) (hq : ∀ a, q (algebraMap k W a) = a)
    (p : P →+* k) (hp : ∀ a, p (algebraMap k P a) = a)
    (X : (pointedLocalBase k P).Fiber (tangentBase k)) :
    let J := maximalIdeal P
    let H := (henselization P J : Type u)
    let j := algebraMap P H
    let M := J.map j
    ∀ (_ : IsNoetherianRing H) (e : AdicCompletion M H ≃+* W)
      (he : ∀ a : k, e (algebraMap k (AdicCompletion M H) a) = algebraMap k W a),
      let T := henselizationFunctor (Λ := k) (k := k) J
      let F := adicCompletionFunctor (Λ := k) (k := k) H M
      let E := ringDeformationTransport (Λ := k) e he
      TangentSection q ((fiberFunctor E (tangentBase k)).obj ((fiberFunctor F.functor (tangentBase k)).obj
        ((fiberFunctor T.functor (tangentBase k)).obj X))) ↔ TangentSection p X := by
  intro J H j M hNoether e he
  let _ : IsNoetherianRing H := hNoether
  let D := AdicCompletion M H
  let z := algebraMap H D
  let qD := q.comp e.toRingHom
  let qH := qD.comp z
  let qP := qH.comp j
  have hP (a : k) : qP (algebraMap k P a) = a := by
    have h₁ : j (algebraMap k P a) = algebraMap k H a := rfl
    have h₂ : z (algebraMap k H a) = algebraMap k D a :=
      (IsScalarTower.algebraMap_apply k H D a).symm
    exact (congrArg (qH) h₁).trans ((congrArg qD h₂).trans ((congrArg q (he a)).trans (hq a)))
  have hM : M = RingHom.ker qH := henselianPoint_kernel qH hP
  have hJ : J ≤ RingHom.ker qP := (IsLocalRing.ker_eq_maximalIdeal qP
    (fun a => ⟨algebraMap k P a, hP a⟩)).ge
  have same := rationalPoint_unique qP p hP hp
  exact (tangentSection_ringTransport e he q _).trans
    ((tangentSection_completion_residue M qD hM _).trans
      ((tangentSection_henselized J qH hJ X).trans ((congrArg (fun a => TangentSection a X) same).to_iff)))

section SimultaneousFormal
variable {k ι : Type u} [Field k]
    (O : ι → Type u) [∀ i, CommRing (O i)] [∀ i, Algebra k (O i)]
local notation "D" => piBasedCategory fun i => BasedCategory.ofFunctor (pointedLocalBase k (O i))

/-- Prescribe a completed first-order smoothing at every marked node. -/
def formalNodeTuple (e : ∀ i, O i ≃ₐ[k] CompletedSplitNode k) (c : ι → k) :
    (D).p.Fiber (tangentBase k) :=
  ⟨⟨tangentBase k, fun i => formalNodeDeformation (e i) (c i),
    fun i => formalNodeDeformation_base (e i) (c i)⟩, rfl⟩

/-- A fibre of the simultaneous formal tuple has a marked section precisely
at the indices at which the chosen coefficient is zero. -/
theorem tangentSection_formalTuple (e : ∀ i, O i ≃ₐ[k] CompletedSplitNode k) (c : ι → k) (i : ι) :
    let F := piProj (fun i => BasedCategory.ofFunctor (pointedLocalBase k (O i))) i
    TangentSection (formalNodeOrigin (e i)) ((fiberFunctor F (tangentBase k)).obj (formalNodeTuple O e c)) ↔ c i = 0 :=
  tangentSection_formalNode (e i) (c i)

/-- Surjectivity of the three maps on deformation classes produces an actual
object over the dual numbers with all the individual marked-section tests
simultaneously. No quotient, normalization of the discriminant or atlas is
needed to state this consequence. -/
theorem exists_object_with_formal_sections
    {A : BasedCategory.{v,w} (ArtinianLocalAlgCat.{u,u,u} k k)}
    {B : BasedCategory.{v₁,w₁} (ArtinianLocalAlgCat.{u,u,u} k k)}
    {C : BasedCategory.{v₂,w₂} (ArtinianLocalAlgCat.{u,u,u} k k)}
    (a : IsCofiberedInGroupoids A.p) (b : IsCofiberedInGroupoids B.p)
    (c : IsCofiberedInGroupoids C.p) (d : IsCofiberedInGroupoids (D).p)
    (F : BasedFunctor A B) (G : BasedFunctor B C) (H : BasedFunctor C D)
    (hf : Function.Surjective (differential a b F)) (hg : Function.Surjective (differential b c G))
    (hh : Function.Surjective (differential c d H))
    (e : ∀ i, O i ≃ₐ[k] CompletedSplitNode k) (t : ι → k) :
    ∃ x : A.p.Fiber (tangentBase k), ∀ i,
      let L := piProj (fun i => BasedCategory.ofFunctor (pointedLocalBase k (O i))) i
      TangentSection (formalNodeOrigin (e i)) ((fiberFunctor L (tangentBase k)).obj
        ((fiberFunctor H (tangentBase k)).obj ((fiberFunctor G (tangentBase k)).obj
          ((fiberFunctor F (tangentBase k)).obj x)))) ↔ t i = 0 := by
  obtain ⟨x, ⟨m⟩⟩ := exists_prescribed_tangent_tuple a b c d F G H hf hg hh (formalNodeTuple O e t)
  refine ⟨x, fun i => ?_⟩
  exact (tangentSection_product_iso O _ _ m i (formalNodeOrigin (e i))).trans (tangentSection_formalTuple O e t i)

end SimultaneousFormal
end MarkedNodeClass

end FormalSections

/-- Formation of the entire incidence scheme is cartesian, including its map to the base. -/
theorem singularMap_pullback {C' C U' U : Scheme.{u}} {f : C ⟶ U} [LocallyOfFiniteType f]
    {f' : C' ⟶ U'} {q : C' ⟶ C} {b : U' ⟶ U} (h : IsPullback q f' f b) :
    ∃ j, IsPullback j (singularMap f') (singularMap f) b := by
  have hI := relativeSingularIdeal_comap_of_isPullback q f' f b h
  have hp : ∃ j, IsPullback j (((relativeSingularIdeal f).comap q).subschemeι ≫ f')
      (singularMap f) b :=
    ⟨_, (isPullback_comap_subschemeι (relativeSingularIdeal f) q).paste_vert h⟩
  rwa [hI] at hp

/-- Properness of the curve prevents extra nodes from escaping the local charts. -/
theorem finite_singularMap {C U : Scheme.{u}} (f : C ⟶ U) [IsProper f]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) : IsFinite (singularMap f) := by
  let : Unramified (singularMap f) := hf.2
  let : LocallyQuasiFinite (singularMap f) := locallyQuasiFinite_of_unramified _
  exact IsFinite.of_isProper_of_locallyQuasiFinite (singularMap f)

/-- The *total* incidence of a proper nodal curve separates into closed
immersions on an étale neighbourhood; their images may meet in the base. -/
theorem separate_nodes {C U : Scheme.{u}} (f : C ⟶ U) [IsProper f]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) (u : U) :
    ∃ (V : EtaleNeighborhood U u) (n : ℕ)
      (W : Fin n → (pullback (singularMap f) V.toBase).Opens),
      sSup (Set.range W) = ⊤ ∧ Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      ∀ i, IsClosedImmersion ((W i).ι ≫ pullback.snd (singularMap f) V.toBase) := by
  let _ := finite_singularMap f hf
  let _ : Unramified (singularMap f) := hf.2
  exact exists_etaleNeighborhood_disjoint_closed_decomposition_of_finite_unramified
    (singularMap f) u

/-- At each point of the incidence, 0CBY supplies the étale diagram comparing
the actual curve with the pullback of the universal equation over ℤ[a]. -/
def equationChart {C U : Scheme.{u}} (f : C ⟶ U) (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    (z : (relativeSingularIdeal f).subscheme) :
    Stacks.NodalEtaleLocalStructure.StandardNodalDiagram f ((relativeSingularIdeal f).subschemeι z) :=
  Classical.choice (Stacks.NodalEtaleLocalStructure.nonempty_standardNodalDiagram_of_mem_relativeSingular
    f hf ⟨z, rfl⟩)

/-- In the étale diagram supplied by 0CBY the two constructions of the
relative singular subscheme give the same *ideal sheaf*. Thus any computation
of the incidence of the universal equation pulls back to the actual curve. -/
theorem equationChart_singularIdeal {C S : Scheme.{u}} {f : C ⟶ S} [LocallyOfFiniteType f]
    {x : C} (d : Stacks.NodalEtaleLocalStructure.StandardNodalDiagram f x) :
    (relativeSingularIdeal f).comap d.toSource =
      ((relativeSingularIdeal (Stacks.NodalEtaleLocalStructure.standardNodalFamily
        (ULift.{u} ℤ))).comap d.classifyW).comap d.toModel := by
  let _ := d.etale_toSource
  let _ := d.etale_toModel
  let _ := d.etale_toBase
  let _ : LocallyOfFiniteType d.familyW :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) d.isPullback_model inferInstance
  let _ : LocallyOfFiniteType d.familyU := by rw [← d.comm_model]; infer_instance
  rw [relativeSingularIdeal_comap_of_isPullback _ _ _ _ d.isPullback_model,
    relativeSingularIdeal_comap_etale f, relativeSingularIdeal_comap_etale d.familyW,
    d.comm_left, relativeSingularIdeal_comp_etale_base, d.comm_model]

section DiscriminantChart

open Stacks Stacks.NodalEtaleLocalStructure NodeDiscriminant

/-- The discriminant of the universal model over Z[a] is the zero section
with its full quotient scheme structure. -/
theorem universal_discriminant (R : Type u) [CommRing R] :
    let t : Polynomial R := Polynomial.X
    ∃ e : (relativeSingularIdeal (standardNodalFamily R)).subscheme ≅ Spec (.of (DivisorRing t)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))) =
        singularMap (standardNodalFamily R) := by
  let t : Polynomial R := Polynomial.X
  obtain ⟨j, hj⟩ := singularMap_pullback (universal_node_chart R)
  let _ := hj.isIso_fst_of_isIso
  obtain ⟨e, he⟩ := standard_incidence t
  refine ⟨(asIso j).symm ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Category.assoc, he]
  apply (IsIso.inv_comp_eq j).mpr
  simpa only [Category.comp_id] using hj.w.symm

/-- A single 0CBY diagram for the actual curve induces a pointed neighbourhood
of its node incidence which is étale over the parameter divisor a=0 on the
étale base V. This identifies more than the vanishing set of the parameter. -/
theorem incidence_etale_over_parameter {C S : Scheme.{u}} {f : C ⟶ S} [LocallyOfFiniteType f]
    {x : C} (d : StandardNodalDiagram f x) :
    let Z := ULift.{u} ℤ
    let zeroSection := parameterDivisor (Polynomial.X : Polynomial Z)
    let L := (relativeSingularIdeal f).comap d.toSource
    ∃ j : L.subscheme ⟶ pullback zeroSection d.classifyV,
      Etale j ∧ j ≫ pullback.snd zeroSection d.classifyV = L.subschemeι ≫ d.familyU := by
  let Z := ULift.{u} ℤ
  let z := parameterDivisor (Polynomial.X : Polynomial Z)
  let Φ := standardNodalFamily Z
  let _ := d.etale_toModel
  let _ : LocallyOfFiniteType d.familyW :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) d.isPullback_model inferInstance
  obtain ⟨e, he⟩ := universal_discriminant Z
  have hz : IsPullback e.hom (singularMap Φ) z (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa only [Category.comp_id] using he⟩
  obtain ⟨w, hw⟩ := singularMap_pullback d.isPullback_model
  have hb : IsPullback (w ≫ e.hom) (singularMap d.familyW) z d.classifyV := by
    exact (Category.comp_id d.classifyV) ▸ (hw.paste_horiz hz)
  let I := relativeSingularIdeal d.familyW
  have hL : (relativeSingularIdeal f).comap d.toSource = I.comap d.toModel := by
    rw [equationChart_singularIdeal d,
      relativeSingularIdeal_comap_of_isPullback _ _ _ _ d.isPullback_model]
  have h : ∃ j : (I.comap d.toModel).subscheme ⟶ pullback z d.classifyV,
      Etale j ∧ j ≫ pullback.snd z d.classifyV = (I.comap d.toModel).subschemeι ≫ d.familyU := by
    let hpb := isPullback_comap_subschemeι I d.toModel
    let a := Scheme.IdealSheafData.subschemeMap _ _ d.toModel (I.le_map_comap d.toModel)
    let _ : Etale a := MorphismProperty.of_isPullback (P := @Etale) hpb.flip d.etale_toModel
    refine ⟨a ≫ hb.isoPullback.hom, inferInstance, ?_⟩
    rw [Category.assoc, hb.isoPullback_hom_snd]
    change a ≫ I.subschemeι ≫ d.familyW = _
    rw [← Category.assoc, hpb.w, Category.assoc, d.comm_model]
  rwa [hL]

/-- The map from the singular locus of the étale source to the incidence
after extending the base to the very same parameter chart. -/
theorem incidence_etale_over_nodes {C S : Scheme.{u}} {f : C ⟶ S} [LocallyOfFiniteType f]
    {x : C} (d : StandardNodalDiagram f x) :
    let L := (relativeSingularIdeal f).comap d.toSource
    ∃ j : L.subscheme ⟶ pullback (singularMap f) d.toBase, Etale j ∧
      j ≫ pullback.snd (singularMap f) d.toBase = L.subschemeι ≫ d.familyU ∧
      j ≫ pullback.fst (singularMap f) d.toBase ≫ (relativeSingularIdeal f).subschemeι =
        L.subschemeι ≫ d.toSource := by
  let I := relativeSingularIdeal f
  let L := I.comap d.toSource
  let p := L.subschemeMap I d.toSource (I.le_map_comap d.toSource)
  have hpb := isPullback_comap_subschemeι I d.toSource
  let _ := d.etale_toBase
  let _ : Etale p := MorphismProperty.of_isPullback (P := @Etale) hpb.flip d.etale_toSource
  have h : p ≫ singularMap f = (L.subschemeι ≫ d.familyU) ≫ d.toBase := by
    change p ≫ I.subschemeι ≫ f = _
    rw [← Category.assoc, hpb.w, Category.assoc, d.comm_left, Category.assoc]
  let j := pullback.lift p (L.subschemeι ≫ d.familyU) h
  have : Etale (j ≫ pullback.fst (singularMap f) d.toBase) := by
    simpa only [j, pullback.lift_fst] using (inferInstanceAs (Etale p))
  exact ⟨j, Etale.of_comp j (pullback.fst (singularMap f) d.toBase), pullback.lift_snd _ _ _,
    (pullback.lift_fst_assoc _ _ _ _).trans hpb.w⟩

/-- The pointed source in the comparison really lies over the originally
specified node, including when its residue field has been extended. -/
def incidenceChartPoint {C S : Scheme.{u}} {f : C ⟶ S} [LocallyOfFiniteType f]
    (z : (relativeSingularIdeal f).subscheme)
    (d : StandardNodalDiagram f ((relativeSingularIdeal f).subschemeι z)) :
    ((relativeSingularIdeal f).comap d.toSource).subscheme := by
  refine ⟨d.pt, ?_⟩
  change d.pt ∈ (((relativeSingularIdeal f).comap d.toSource).support : Set _)
  rw [Scheme.IdealSheafData.support_comap]
  change d.toSource.base d.pt ∈ (relativeSingularIdeal f).support
  rw [d.pt_mem]
  exact z.property

/-- A common flat pointed chart identifies the kernels on the *same base*
stalk. The equality is scheme-theoretic, even for rings with nilpotents. -/
theorem kernel_eq_on_common_flat_chart {V N Z T : Scheme.{u}} (n : N ⟶ V) (p : Z ⟶ V)
    (a : T ⟶ N) (b : T ⟶ Z) [Flat a] [Flat b] (h : a ≫ n = b ≫ p) (t : T) :
    RingHom.ker (n.stalkMap (a t)).hom =
      (RingHom.ker (p.stalkMap (b t)).hom).comap
        (V.presheaf.stalkCongr (.of_eq (congrArg (fun f : T ⟶ V => f t) h))).hom.hom := by
  let e := V.presheaf.stalkCongr (.of_eq (congrArg (fun f : T ⟶ V => f t) h))
  have w := Scheme.Hom.stalkMap_congr_hom (a ≫ n) (b ≫ p) h t
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at w
  ext r
  change (n.stalkMap (a t)) r = 0 ↔ (p.stalkMap (b t)) (e.hom r) = 0
  have hr : a.stalkMap t (n.stalkMap (a t) r) = b.stalkMap t (p.stalkMap (b t) (e.hom r)) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom w) r
  constructor
  · intro h0
    apply b.stalkMap_injective_of_flat t
    rw [← hr, h0]
    exact (map_zero (a.stalkMap t).hom).trans (map_zero (b.stalkMap t).hom).symm
  · intro h0
    apply a.stalkMap_injective_of_flat t
    rw [hr, h0]
    exact (map_zero (b.stalkMap t).hom).trans (map_zero (a.stalkMap t).hom).symm

/-- At the chosen node the étale-separated incidence germ and the zero
scheme of the 0CBY smoothing parameter have identical defining ideals after
transport to the common base stalk. -/
theorem nodeGerm_eq_parameterGerm {C S : Scheme.{u}} {f : C ⟶ S} [LocallyOfFiniteType f]
    (z : (relativeSingularIdeal f).subscheme)
    (d : StandardNodalDiagram f ((relativeSingularIdeal f).subschemeι z)) :
    let R := Polynomial (ULift.{u} ℤ)
    let p := pullback.snd (parameterDivisor (Polynomial.X : R)) d.classifyV
    let n := pullback.snd (singularMap f) d.toBase
    let y := incidenceChartPoint z d
    ∃ (i : ((relativeSingularIdeal f).comap d.toSource).subscheme ⟶ _)
      (j : ((relativeSingularIdeal f).comap d.toSource).subscheme ⟶ _)
      (h : i ≫ n = j ≫ p), Etale i ∧ Etale j ∧
        (i ≫ pullback.fst (singularMap f) d.toBase ≫ (relativeSingularIdeal f).subschemeι) y =
          (relativeSingularIdeal f).subschemeι z ∧
        RingHom.ker (n.stalkMap (i y)).hom =
          (RingHom.ker (p.stalkMap (j y)).hom).comap
            (d.V.presheaf.stalkCongr (.of_eq (show n (i y) = p (j y) from
              congrArg (fun m => m y) h))).hom.hom := by
  obtain ⟨i, hi, hin, hix⟩ := incidence_etale_over_nodes d
  obtain ⟨j, hj, hjp⟩ := incidence_etale_over_parameter d
  let y := incidenceChartPoint z d
  have h := hin.trans hjp.symm
  refine ⟨i, j, h, hi, hj, ?_, kernel_eq_on_common_flat_chart _ _ i j h y⟩
  rw [hix]
  exact d.pt_mem

end DiscriminantChart

section PrincipalSheets

open Stacks Stacks.Divisors Stacks.NodalEtaleLocalStructure NodeDiscriminant

theorem principal_of_local_flat_map {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.Flat R S]
    (J : Ideal R) (hJ : J.FG) (hp : (J.map (algebraMap R S)).IsPrincipal) : J.IsPrincipal := by
  have hd := Stacks.CompleteIntersection.BaseChange.spanFinrank_map_of_flat_of_isLocalHom (A' := S) J hJ
  by_cases h : J.map (algebraMap R S) = ⊥
  · have hz : J.spanFinrank = 0 := by rw [← hd, h, Submodule.spanFinrank_bot]
    rw [(Submodule.spanFinrank_eq_zero_iff_eq_bot hJ).mp hz]
    infer_instance
  · exact ((Submodule.spanFinrank_eq_one_iff J).mp (hd.symm.trans
      ((Submodule.spanFinrank_eq_one_iff _).mpr ⟨hp, h⟩))).1

/-- Stalks of the ideal of the standard parameter divisor, including those
away from its vanishing locus, are generated by the image of the parameter. -/
theorem parameterDivisor_principal {R : Type u} [CommRing R] (t : R) (x : Spec (.of R)) :
    (AlgebraicGeometry.IdealSheafData.stalk (parameterDivisor t).ker x).IsPrincipal := by
  let X := Spec (.of R)
  let i := parameterDivisor t
  let e := specSectionsRingEquiv R
  let m := Ideal.Quotient.mk (Ideal.span {t})
  have hnat (a : Γ(X, ⊤)) : specSectionsRingEquiv (DivisorRing t) (i.appTop a) = m (e a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom m))) a
  have hg : i.ker.ideal ⟨⊤, isAffineOpen_top X⟩ = (Ideal.span {t}).comap e := by
    ext a
    rw [Scheme.Hom.ker_apply]
    change i.appTop a = 0 ↔ e a ∈ Ideal.span {t}
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hnat, map_eq_zero_iff _ (specSectionsRingEquiv (DivisorRing t)).injective]
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ i.ker x ⟨⊤, isAffineOpen_top X⟩ trivial, hg,
    ← Ideal.map_symm, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  infer_instance

theorem ker_snd_closed {W V S : Scheme.{u}} (s : W ⟶ S) [IsClosedImmersion s] (b : V ⟶ S) :
    (pullback.snd s b).ker = s.ker.comap b := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion s b,
    ← Scheme.Hom.ker_comp_of_isIso (pullbackSymmetry s b).hom, pullbackSymmetry_hom_comp_fst]

theorem kernel_principal_of_closed_baseChange {W V S : Scheme.{u}} [IsLocallyNoetherian S]
    (s : W ⟶ S) [IsClosedImmersion s] (b : V ⟶ S) [Flat b] (x : ↥(pullback s b))
    (h : (RingHom.ker ((pullback.snd s b).stalkMap x).hom).IsPrincipal) :
    (RingHom.ker (s.stalkMap ((pullback.fst s b) x)).hom).IsPrincipal := by
  let y := (pullback.snd s b) x
  have hh : s ((pullback.fst s b) x) = b y := congrArg (fun f : pullback s b ⟶ S => f x) pullback.condition
  obtain ⟨O, hO⟩ := exists_affineOpens_mem (s ((pullback.fst s b) x))
  rw [← AlgebraicGeometry.stalk_ker_eq_of_affine_target s _ O.1 O.2 hO, hh]
  obtain ⟨O', hO'⟩ := exists_affineOpens_mem y
  rw [← AlgebraicGeometry.stalk_ker_eq_of_affine_target (pullback.snd s b) x O'.1 O'.2 hO',
    ker_snd_closed, AlgebraicGeometry.stalk_comap] at h
  let _ := (b.stalkMap y).hom.toAlgebra
  let _ : IsLocalHom (algebraMap (S.presheaf.stalk (b y)) (V.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (b.stalkMap y).hom)
  let _ : Module.Flat (S.presheaf.stalk (b y)) (V.presheaf.stalk y) :=
    (Flat.iff_flat_stalkMap b).mp inferInstance y
  exact principal_of_local_flat_map (S := V.presheaf.stalk y) _ (Ideal.fg_of_isNoetherianRing _) h

theorem pullback_parameter_kernel_principal {R : Type u} [CommRing R] (t : R)
    {V : Scheme.{u}} (b : V ⟶ Spec (.of R)) (y : ↥(pullback (parameterDivisor t) b)) :
    (RingHom.ker ((pullback.snd (parameterDivisor t) b).stalkMap y).hom).IsPrincipal := by
  let i := parameterDivisor t
  let _ : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let s := pullback.snd i b
  obtain ⟨O, hO⟩ := exists_affineOpens_mem (s y)
  rw [← AlgebraicGeometry.stalk_ker_eq_of_affine_target s y O.1 O.2 hO, ker_snd_closed,
    AlgebraicGeometry.stalk_comap]
  obtain ⟨a, ha⟩ := (parameterDivisor_principal t (b (s y))).principal
  rw [ha, Ideal.map_span, Set.image_singleton]
  infer_instance

end PrincipalSheets

section SheetEquations

open Stacks Stacks.NodalEtaleLocalStructure

/-- On a locally Noetherian base, an étale sheet of a nodal family's
incidence which is closed in the base has a principal ideal at its marked
point. The equation descends from the parameter in the 0CBY diagram. -/
theorem nodeSheet_principal_of_diagram {C S W : Scheme.{u}} (f : C ⟶ S)
    [LocallyOfFiniteType f] [IsLocallyNoetherian S]
    (a : W ⟶ (relativeSingularIdeal f).subscheme) [Etale a]
    [IsClosedImmersion (a ≫ singularMap f)] (y : W)
    (d : StandardNodalDiagram f ((relativeSingularIdeal f).subschemeι (a y))) :
    (RingHom.ker ((a ≫ singularMap f).stalkMap y).hom).IsPrincipal := by
  let n := singularMap f
  let s := a ≫ n
  let b := d.toBase
  let _ := d.etale_toBase
  let t := incidenceChartPoint (a y) d
  obtain ⟨i, hi, hiV, hiC⟩ := incidence_etale_over_nodes d
  obtain ⟨j, hj, hjV⟩ := incidence_etale_over_parameter d
  let α := i ≫ pullback.fst n b
  have hα : α t = a y := by
    apply (relativeSingularIdeal f).subschemeι.isClosedEmbedding.injective
    exact (congrArg (fun m => m t) hiC).trans d.pt_mem
  obtain ⟨q, hqt, hqy⟩ := Scheme.Pullback.exists_preimage_pullback (f := α) (g := a) t y hα
  let v := pullback.fst α a ≫ i ≫ pullback.snd n b
  let w := pullback.snd α a
  have hw : w ≫ s = v ≫ b := by
    change w ≫ a ≫ n = (pullback.fst α a ≫ i ≫ pullback.snd n b) ≫ b
    rw [Category.assoc, Category.assoc, ← pullback.condition]
    simpa only [w, α, Category.assoc] using congrArg (· ≫ n) (pullback.condition (f := α) (g := a)).symm
  let m := pullback.lift w v hw
  let p := pullback.snd (parameterDivisor (Polynomial.X : Polynomial (ULift.{u} ℤ))) d.classifyV
  let k := pullback.fst α a ≫ j
  let _ : Etale α := inferInstanceAs (Etale (i ≫ pullback.fst n b))
  have hmw : Etale (m ≫ pullback.fst s b) := by
    simpa only [m, pullback.lift_fst] using (inferInstanceAs (Etale w))
  let _ : Etale m := Etale.of_comp m (pullback.fst s b)
  let _ : Etale k := inferInstanceAs (Etale (pullback.fst α a ≫ j))
  have hc : m ≫ pullback.snd s b = k ≫ p := by
    rw [show m ≫ pullback.snd s b = v from pullback.lift_snd _ _ _, show k = _ from rfl,
      Category.assoc, show j ≫ p = _ from hjV]
    exact congrArg (pullback.fst α a ≫ ·) hiV
  have heq := kernel_eq_on_common_flat_chart (pullback.snd s b) p m k hc q
  have hp := pullback_parameter_kernel_principal (Polynomial.X : Polynomial (ULift.{u} ℤ)) d.classifyV (k q)
  have hm : (RingHom.ker ((pullback.snd s b).stalkMap (m q)).hom).IsPrincipal := by
    have transport {L M : CommRingCat.{u}} (e : L ≅ M) (J : Ideal M) (hJ : J.IsPrincipal) :
        (J.comap e.hom.hom).IsPrincipal := by
      change (J.comap e.commRingCatIsoToRingEquiv).IsPrincipal
      rw [← Ideal.map_symm]
      obtain ⟨a, ha⟩ := hJ.principal
      rw [ha, Ideal.map_span, Set.image_singleton]
      infer_instance
    rw [heq]
    exact transport _ _ hp
  have hy : (pullback.fst s b) (m q) = y :=
    (congrArg (fun t => t q) (pullback.lift_fst w v hw)).trans hqy
  have H := kernel_principal_of_closed_baseChange s b (m q) hm
  rwa [hy] at H

/-- Principality on a separated sheet of the *base-changed* incidence.
The chart on the pulled-back curve is only used to obtain the local 0CBY
diagram. No normality, smoothing-independence or Cartier hypothesis is used. -/
theorem principal_on_separated_node_sheet {C S V : Scheme.{u}} (f : C ⟶ S) [LocallyOfFiniteType f]
    (b : V ⟶ S) [IsLocallyNoetherian V]
    (W : (pullback (singularMap f) b).Opens) [hc : IsClosedImmersion (W.ι ≫ pullback.snd (singularMap f) b)]
    (charts : ∀ z : (relativeSingularIdeal (pullback.snd f b)).subscheme,
      StandardNodalDiagram (pullback.snd f b) ((relativeSingularIdeal (pullback.snd f b)).subschemeι z))
    (y : W.toScheme) : (RingHom.ker ((W.ι ≫ pullback.snd (singularMap f) b).stalkMap y).hom).IsPrincipal := by
  let f' := pullback.snd f b
  obtain ⟨j, sq⟩ := singularMap_pullback (IsPullback.of_hasPullback f b)
  let a := W.ι ≫ sq.isoPullback.inv
  let _ : Etale a := inferInstanceAs (Etale (W.ι ≫ sq.isoPullback.inv))
  have h : a ≫ singularMap f' = W.ι ≫ pullback.snd (singularMap f) b := by
    exact (Category.assoc _ _ _).trans (congrArg (W.ι ≫ ·)
      ((Iso.inv_comp_eq sq.isoPullback).mpr sq.isoPullback_hom_snd.symm))
  have _ : IsClosedImmersion (a ≫ singularMap f') := h ▸ hc
  have H := nodeSheet_principal_of_diagram f' a y (charts (a y))
  rwa [h] at H

end SheetEquations

section Persistence

open Stacks Stacks.NodalEtaleLocalStructure NodeDiscriminant

/-- A specified point in the special fibre extends through this family over
the given infinitesimal base map. -/
def PointPersists {N V T T' : Scheme.{u}} (f : N ⟶ V) (i : T ⟶ T') (v : T' ⟶ V)
    (x : T ⟶ N) : Prop :=
  ∃ y : T' ⟶ N, i ≫ y = x ∧ y ≫ f = v

/-- Replacing the source by an étale pointed chart does not affect
persistence, with the special marking fixed. -/
theorem pointPersists_etale {N V W T T' : Scheme.{u}} (f : N ⟶ V) (e : W ⟶ N)
    [Etale e] [hT : IsAffine T] [hT' : IsAffine T'] (i : T ⟶ T')
    (hi : Stacks.Thickenings.IsFirstOrderThickening i) (v : T' ⟶ V) (x : T ⟶ W) :
    PointPersists (e ≫ f) i v x ↔ PointPersists f i v (x ≫ e) := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y ≫ e, (Category.assoc _ _ _).symm.trans (by rw [hy]), (Category.assoc _ _ _).trans h⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨w, hw, hw'⟩ := Stacks.Smooth.formallySmoothScheme_of_smooth e hT hT' i hi x y hy.symm
    exact ⟨w, hw', by rw [← Category.assoc, hw, h]⟩

/-- An affine test factors through V(t) precisely when the pullback of t is
zero in its ring, even for a nonreduced test. -/
theorem factors_parameterDivisor_iff {R A : Type u} [CommRing R] [CommRing A]
    (t : R) (m : Spec (.of A) ⟶ Spec (.of R)) :
    (∃ j : Spec (.of A) ⟶ Spec (.of (DivisorRing t)), j ≫ parameterDivisor t = m) ↔
      (Spec.preimage m) t = 0 := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective m
  rw [Spec.preimage_map]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective j
    have h : CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})) ≫ ψ = φ :=
      Spec.map_injective ((Spec.map_comp _ _).trans hj)
    rw [← h]
    change ψ (Ideal.Quotient.mk _ t) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t))]
    exact map_zero ψ.hom
  · intro ht
    let J := Ideal.span {t}
    have hJ : J ≤ RingHom.ker φ.hom := (Ideal.span_singleton_le_iff_mem _).mpr ht
    let ψ := Ideal.Quotient.lift J φ.hom (fun _ ha => hJ ha)
    refine ⟨Spec.map (CommRingCat.ofHom ψ), ?_⟩
    rw [show Spec.map (CommRingCat.ofHom ψ) ≫ parameterDivisor t =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ CommRingCat.ofHom ψ) from
      (Spec.map_comp _ _).symm]
    rfl

/-- A prescribed special point of a base-changed closed parameter divisor
lifts exactly when the parameter vanishes throughout the thicker test. -/
theorem pointPersists_parameter_iff {R A : Type u} [CommRing R] [CommRing A]
    {T V : Scheme.{u}} (t : R) (c : V ⟶ Spec (.of R)) (i : T ⟶ Spec (.of A))
    (v : Spec (.of A) ⟶ V) (x : T ⟶ pullback (parameterDivisor t) c)
    (hx : i ≫ v = x ≫ pullback.snd (parameterDivisor t) c) :
    PointPersists (pullback.snd (parameterDivisor t) c) i v x ↔ (Spec.preimage (v ≫ c)) t = 0 := by
  let p := parameterDivisor t
  have : IsClosedImmersion p := IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mk_surjective)
  constructor
  · rintro ⟨y, _, hy⟩
    apply (factors_parameterDivisor_iff t _).mp
    exact ⟨y ≫ pullback.fst p c, by rw [Category.assoc, pullback.condition, ← Category.assoc, hy]⟩
  · intro h
    obtain ⟨j, hj⟩ := (factors_parameterDivisor_iff t _).mpr h
    refine ⟨pullback.lift j v hj, ?_, pullback.lift_snd _ _ _⟩
    apply (cancel_mono (pullback.snd p c)).mp
    rw [Category.assoc, pullback.lift_snd, hx]

/-- Persistence of an individually marked node on the *actual* incidence
scheme is detected by the 0CBY smoothing parameter. The equivalence applies
to every affine first-order test on that chart, including dual numbers. -/
theorem node_persists_iff_parameter_zero {C S : Scheme.{u}} {f : C ⟶ S} [LocallyOfFiniteType f]
    {z : C} (d : StandardNodalDiagram f z) {T : Scheme.{u}} [IsAffine T] {A : Type u} [CommRing A]
    (i : T ⟶ Spec (.of A)) (hi : Stacks.Thickenings.IsFirstOrderThickening i)
    (v : Spec (.of A) ⟶ d.V)
    (x : T ⟶ ((relativeSingularIdeal f).comap d.toSource).subscheme)
    (hx : i ≫ v = x ≫ ((relativeSingularIdeal f).comap d.toSource).subschemeι ≫ d.familyU) :
    ∃ j : ((relativeSingularIdeal f).comap d.toSource).subscheme ⟶ pullback (singularMap f) d.toBase,
      Etale j ∧ j ≫ pullback.snd (singularMap f) d.toBase =
        ((relativeSingularIdeal f).comap d.toSource).subschemeι ≫ d.familyU ∧
      j ≫ pullback.fst (singularMap f) d.toBase ≫ (relativeSingularIdeal f).subschemeι =
        ((relativeSingularIdeal f).comap d.toSource).subschemeι ≫ d.toSource ∧
      (PointPersists (pullback.snd (singularMap f) d.toBase) i v (x ≫ j) ↔
        (Spec.preimage (v ≫ d.classifyV)) Polynomial.X = 0) := by
  obtain ⟨j, hj, h₁, hsrc⟩ := incidence_etale_over_nodes d
  obtain ⟨k, hk, h₂⟩ := incidence_etale_over_parameter d
  let t := (Polynomial.X : Polynomial (ULift.{u} ℤ))
  let p := pullback.snd (parameterDivisor t) d.classifyV
  let n := pullback.snd (singularMap f) d.toBase
  have hs : j ≫ n = k ≫ p := h₁.trans h₂.symm
  have hx' : i ≫ v = (x ≫ k) ≫ p := by rw [Category.assoc, h₂, hx]
  refine ⟨j, hj, h₁, hsrc, ?_⟩
  calc
    PointPersists n i v (x ≫ j) ↔ PointPersists (j ≫ n) i v x :=
      (pointPersists_etale n j i hi v x).symm
    _ ↔ PointPersists (k ≫ p) i v x := by rw [hs]
    _ ↔ PointPersists p i v (x ≫ k) := pointPersists_etale p k i hi v x
    _ ↔ _ := pointPersists_parameter_iff t d.classifyV i v (x ≫ k) hx'

end Persistence

section InfinitesimalPoint

open Stacks Moduli.Curves.NodeDiscriminant Stacks.NodalEtaleLocalStructure

/-- The inclusion of the incidence in the total nodal curve carries both
coordinates to zero, with its scheme structure. -/
theorem standard_incidence_origin {R : Type u} [CommRing R] (t : R) :
    ∃ e : (relativeSingularIdeal (nodeFamily t)).subscheme ≅ Spec (.of (DivisorRing t)),
      e.hom ≫ originInChart t = (relativeSingularIdeal (nodeFamily t)).subschemeι := by
  let φ := originInChart t
  let _ : IsClosedImmersion φ := IsClosedImmersion.spec_of_surjective _
    (show Function.Surjective (atOrigin t) from fun z =>
      ⟨algebraMap R _ ((Ideal.Quotient.mk_surjective z).choose),
        (AlgHom.commutes _ _).trans (Ideal.Quotient.mk_surjective z).choose_spec⟩)
  rw [← origin_kernel]
  refine ⟨(asIso φ.toImage).symm, ?_⟩
  apply (IsIso.inv_comp_eq φ.toImage).mpr
  exact φ.toImage_imageι.symm

/-- In a square-zero thickening a section through the marked crossing of
xy=t exists exactly when the parameter vanishes. This concerns a section
of the whole curve, so it is intrinsic to the marked curve deformation. -/
theorem curvePoint_standard_iff {R A k : Type u} [CommRing R] [CommRing A] [CommRing k]
    (t : R) (ρ : A →+* k) (hsq : (RingHom.ker ρ)^2 = ⊥)
    (v : Spec (.of A) ⟶ Spec (.of R))
    (x : Spec (.of k) ⟶ (relativeSingularIdeal (nodeFamily t)).subscheme)
    (hx : Spec.map (CommRingCat.ofHom ρ) ≫ v = x ≫ singularMap (nodeFamily t)) :
    PointPersists (nodeFamily t) (Spec.map (CommRingCat.ofHom ρ)) v
      (x ≫ (relativeSingularIdeal (nodeFamily t)).subschemeι) ↔ (Spec.preimage v) t = 0 := by
  obtain ⟨e, he⟩ := standard_incidence_origin t
  let i := Spec.map (CommRingCat.ofHom ρ)
  let b := x ≫ e.hom
  have hb : b ≫ originInChart t = x ≫ (relativeSingularIdeal (nodeFamily t)).subschemeι := by
    rw [Category.assoc, he]
  have hcomp : originInChart t ≫ nodeFamily t = parameterDivisor t := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (atOrigin t).comp_algebraMap
  have hbase : i ≫ v = b ≫ parameterDivisor t := by
    rw [← hcomp, ← Category.assoc, hb, Category.assoc]
    exact hx
  constructor
  · rintro ⟨w, hw, hv⟩
    let W := (Spec.preimage w).hom
    let ψ := (Spec.preimage b).hom
    have eqρ : ρ.comp W = ψ.comp (atOrigin t).toRingHom := by
      have hh : Spec.map (Spec.preimage w ≫ CommRingCat.ofHom ρ) =
          Spec.map (CommRingCat.ofHom (atOrigin t).toRingHom ≫ Spec.preimage b) := by
        simpa only [Spec.map_comp, Spec.map_preimage] using hw.trans hb.symm
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)
    have hz (j : Fin 2) : W (nodalGen R t j) ∈ RingHom.ker ρ := by
      change ρ (W (nodalGen R t j)) = 0
      exact (RingHom.congr_fun eqρ _).trans ((congrArg ψ
        (nodalLift_nodalGen (R := R) (h := t) (fun _ => (0 : DivisorRing t)) _ j)).trans (map_zero ψ))
    have hp : W (nodalGen R t 0) * W (nodalGen R t 1) = 0 := by
      have hm := Ideal.mul_mem_mul (hz 0) (hz 1)
      rwa [← pow_two, hsq, Ideal.mem_bot] at hm
    have hv' : (Spec.preimage v).hom = W.comp (algebraMap R _) := by
      refine congrArg CommRingCat.Hom.hom (Spec.map_injective ?_)
      change Spec.map (Spec.preimage v) =
        Spec.map (CommRingCat.ofHom (algebraMap R _) ≫ Spec.preimage w)
      simpa only [Spec.map_comp, Spec.map_preimage] using hv.symm
    change (Spec.preimage v).hom t = 0
    rw [hv']
    change W (algebraMap R _ t) = 0
    rw [← nodalGen_zero_mul_nodalGen_one, map_mul, hp]
  · intro h
    obtain ⟨d, hd⟩ := (factors_parameterDivisor_iff t v).mpr h
    let _ : IsClosedImmersion (parameterDivisor t) := IsClosedImmersion.spec_of_surjective _
      (Ideal.Quotient.mk_surjective)
    have hbase' : i ≫ d = b := (cancel_mono (parameterDivisor t)).mp (by
      rw [Category.assoc, hd, hbase])
    exact ⟨d ≫ originInChart t, by rw [← Category.assoc, hbase', hb],
      by rw [Category.assoc, hcomp, hd]⟩

end InfinitesimalPoint

section PointedCharts

open Stacks Stacks.NodalEtaleLocalStructure NodeDiscriminant

/-- Pullback of a family preserves the lifting problem for a particular
point when the map of the thicker base has already been specified. -/
theorem pointPersists_pullback {X' X V' V T T' : Scheme.{u}} {a : X' ⟶ X} {p : X' ⟶ V'}
    {f : X ⟶ V} {b : V' ⟶ V} (sq : IsPullback a p f b)
    (i : T ⟶ T') (v : T' ⟶ V') (x : T ⟶ X') (hx : i ≫ v = x ≫ p) :
    PointPersists p i v x ↔ PointPersists f i (v ≫ b) (x ≫ a) := by
  constructor
  · rintro ⟨y, h, hy⟩
    exact ⟨y ≫ a, by rw [← Category.assoc, h], by rw [Category.assoc, sq.w, ← Category.assoc, hy]⟩
  · rintro ⟨y, h, hy⟩
    refine ⟨sq.lift y v hy, sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
    · rw [Category.assoc, sq.lift_fst, h]
    · rw [Category.assoc, sq.lift_snd, hx]

/-- Change of the two affine presentations of the universal nodal family
preserves the specified point of the singular subscheme in the total curve. -/
theorem curvePoint_universal_iff {R A k : Type u} [CommRing R] [CommRing A] [CommRing k]
    (ρ : A →+* k) (hsq : (RingHom.ker ρ)^2 = ⊥)
    (v : Spec (.of A) ⟶ Spec (.of (Polynomial R)))
    (x : Spec (.of k) ⟶ (relativeSingularIdeal (standardNodalFamily R)).subscheme)
    (hx : Spec.map (CommRingCat.ofHom ρ) ≫ v = x ≫ singularMap (standardNodalFamily R)) :
    PointPersists (standardNodalFamily R) (Spec.map (CommRingCat.ofHom ρ)) v
      (x ≫ (relativeSingularIdeal (standardNodalFamily R)).subschemeι) ↔
      (Spec.preimage v) Polynomial.X = 0 := by
  let t : Polynomial R := Polynomial.X
  let u := Spec.map (CommRingCat.ofHom (chartClassify (Polynomial.C : R →+* Polynomial R) t))
  let F := standardNodalFamily R
  let s := nodeFamily t
  have sq : IsPullback u s F (𝟙 _) := universal_node_chart R
  let _ := sq.isIso_fst_of_isIso
  have hI : (relativeSingularIdeal F).comap u = relativeSingularIdeal s :=
    relativeSingularIdeal_comap_of_isPullback _ _ _ _ sq
  obtain ⟨j, hj⟩ : ∃ j, IsPullback j (relativeSingularIdeal s).subschemeι
      (relativeSingularIdeal F).subschemeι u := by
    rw [← hI]
    exact ⟨_, isPullback_comap_subschemeι _ u⟩
  let _ := hj.isIso_fst_of_isIso
  let w := x ≫ inv j
  have hx' : (w ≫ (relativeSingularIdeal s).subschemeι) ≫ u =
      x ≫ (relativeSingularIdeal F).subschemeι := by
    change ((x ≫ inv j) ≫ _) ≫ u = _
    rw [Category.assoc, Category.assoc, ← hj.w, IsIso.inv_hom_id_assoc]
  have hh' : Spec.map (CommRingCat.ofHom ρ) ≫ v = w ≫ singularMap s := by
    change _ = w ≫ (relativeSingularIdeal s).subschemeι ≫ s
    have hs : u ≫ F = s := sq.w.trans (Category.comp_id _)
    calc
      _ = (x ≫ (relativeSingularIdeal F).subschemeι) ≫ F :=
        hx.trans (Category.assoc _ _ _).symm
      _ = ((w ≫ (relativeSingularIdeal s).subschemeι) ≫ u) ≫ F :=
        congrArg (· ≫ F) hx'.symm
      _ = _ := by simp only [Category.assoc, hs]
  have h := pointPersists_pullback sq (Spec.map (CommRingCat.ofHom ρ)) v
    (w ≫ (relativeSingularIdeal s).subschemeι) (hh'.trans (Category.assoc _ _ _).symm)
  rw [hx', Category.comp_id] at h
  exact h.symm.trans (curvePoint_standard_iff t ρ hsq v w hh')

/-- A point through a specified node of the total curve extends on a
first-order test exactly when its smoothing parameter vanishes. -/
theorem curvePoint_chart_iff {C S : Scheme.{u}} {f : C ⟶ S} [LocallyOfFiniteType f]
    {z : C} (d : StandardNodalDiagram f z) {A k : Type u} [CommRing A] [CommRing k]
    (ρ : A →+* k) (hsq : (RingHom.ker ρ)^2 = ⊥)
    (hi : Stacks.Thickenings.IsFirstOrderThickening (Spec.map (CommRingCat.ofHom ρ)))
    (v : Spec (.of A) ⟶ d.V)
    (x : Spec (.of k) ⟶ ((relativeSingularIdeal f).comap d.toSource).subscheme)
    (hx : Spec.map (CommRingCat.ofHom ρ) ≫ v =
      x ≫ ((relativeSingularIdeal f).comap d.toSource).subschemeι ≫ d.familyU) :
    PointPersists d.familyU (Spec.map (CommRingCat.ofHom ρ)) v
      (x ≫ ((relativeSingularIdeal f).comap d.toSource).subschemeι) ↔
      (Spec.preimage (v ≫ d.classifyV)) Polynomial.X = 0 := by
  let F := standardNodalFamily (ULift.{u} ℤ)
  let J := relativeSingularIdeal F
  let L := (relativeSingularIdeal f).comap d.toSource
  have hL : L = (J.comap d.classifyW).comap d.toModel := equationChart_singularIdeal d
  obtain ⟨e, he⟩ : ∃ e : L.subscheme ⟶ J.subscheme,
      e ≫ J.subschemeι = L.subschemeι ≫ d.toModel ≫ d.classifyW := by
    rw [hL]
    let s₁ := isPullback_comap_subschemeι (J.comap d.classifyW) d.toModel
    let s₂ := isPullback_comap_subschemeι J d.classifyW
    exact ⟨_, (s₁.paste_horiz s₂).w⟩
  let y := x ≫ L.subschemeι
  let i := Spec.map (CommRingCat.ofHom ρ)
  have hh : i ≫ v = y ≫ d.familyU := hx.trans (Category.assoc _ _ _).symm
  have hW : i ≫ v = (y ≫ d.toModel) ≫ d.familyW := by rw [Category.assoc, d.comm_model, hh]
  let _ := d.etale_toModel
  have e₁ := pointPersists_etale d.familyW d.toModel i hi v y
  rw [d.comm_model] at e₁
  have e₂ := pointPersists_pullback d.isPullback_model i v (y ≫ d.toModel) hW
  have hpt : (y ≫ d.toModel) ≫ d.classifyW = (x ≫ e) ≫ J.subschemeι := by
    simp only [y, Category.assoc, he]
  have hspecial : i ≫ (v ≫ d.classifyV) = (x ≫ e) ≫ singularMap F := by
    change _ = (x ≫ e) ≫ J.subschemeι ≫ F
    calc
      _ = ((y ≫ d.toModel) ≫ d.familyW) ≫ d.classifyV :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ d.classifyV) hW)
      _ = ((y ≫ d.toModel) ≫ d.classifyW) ≫ F := by
        simp only [Category.assoc, d.isPullback_model.w, F]
      _ = _ := (congrArg (· ≫ F) hpt).trans (Category.assoc _ _ _)
  rw [hpt] at e₂
  exact e₁.trans (e₂.trans (curvePoint_universal_iff ρ hsq _ _ hspecial))

/-- The same test on the original family: lifting the point of the *curve*
over a square-zero thickening is equivalent to lifting the corresponding
point of its relative singular scheme. Both detect vanishing of the same
node parameter. The two special points are required to agree in the curve. -/
theorem curvePoint_persists_iff_node_persists {C S : Scheme.{u}} {f : C ⟶ S} [LocallyOfFiniteType f]
    {z : C} (d : StandardNodalDiagram f z) {A k : Type u} [CommRing A] [CommRing k]
    (ρ : A →+* k) (hsq : (RingHom.ker ρ)^2 = ⊥)
    (hi : Stacks.Thickenings.IsFirstOrderThickening (Spec.map (CommRingCat.ofHom ρ)))
    (v : Spec (.of A) ⟶ d.V)
    (x : Spec (.of k) ⟶ ((relativeSingularIdeal f).comap d.toSource).subscheme)
    (hx : Spec.map (CommRingCat.ofHom ρ) ≫ v =
      x ≫ ((relativeSingularIdeal f).comap d.toSource).subschemeι ≫ d.familyU) :
    ∃ j : ((relativeSingularIdeal f).comap d.toSource).subscheme ⟶ pullback (singularMap f) d.toBase,
      Etale j ∧ j ≫ pullback.snd (singularMap f) d.toBase =
        ((relativeSingularIdeal f).comap d.toSource).subschemeι ≫ d.familyU ∧
      j ≫ pullback.fst (singularMap f) d.toBase ≫ (relativeSingularIdeal f).subschemeι =
        ((relativeSingularIdeal f).comap d.toSource).subschemeι ≫ d.toSource ∧
      (PointPersists f (Spec.map (CommRingCat.ofHom ρ)) (v ≫ d.toBase)
          ((x ≫ ((relativeSingularIdeal f).comap d.toSource).subschemeι) ≫ d.toSource) ↔
        PointPersists (pullback.snd (singularMap f) d.toBase)
          (Spec.map (CommRingCat.ofHom ρ)) v (x ≫ j)) := by
  let a := pullback.lift d.toSource d.familyU d.comm_left
  let y := x ≫ ((relativeSingularIdeal f).comap d.toSource).subschemeι
  let i := Spec.map (CommRingCat.ofHom ρ)
  let _ := d.etale_toBase
  have : Etale (a ≫ pullback.fst f d.toBase) := by
    simpa only [a, pullback.lift_fst] using d.etale_toSource
  let _ := Etale.of_comp a (pullback.fst f d.toBase)
  have t₁ := pointPersists_etale (pullback.snd f d.toBase) a i hi v y
  rw [show a ≫ pullback.snd f d.toBase = d.familyU from pullback.lift_snd _ _ _] at t₁
  have hh : i ≫ v = (y ≫ a) ≫ pullback.snd f d.toBase := by
    rw [Category.assoc, show a ≫ pullback.snd f d.toBase = d.familyU from pullback.lift_snd _ _ _]
    exact hx.trans (Category.assoc _ _ _).symm
  have t₂ := pointPersists_pullback (IsPullback.of_hasPullback f d.toBase) i v (y ≫ a) hh
  have hy : (y ≫ a) ≫ pullback.fst f d.toBase = y ≫ d.toSource :=
    (Category.assoc _ _ _).trans (congrArg (y ≫ ·) (pullback.lift_fst _ _ _))
  rw [hy] at t₂
  obtain ⟨j, hj, hV, hc, hparam⟩ := node_persists_iff_parameter_zero d i hi v x hx
  exact ⟨j, hj, hV, hc, ((t₁.trans t₂).symm.trans (curvePoint_chart_iff d ρ hsq hi v x hx)).trans hparam.symm⟩

section StalkArc

open IsLocalRing

/-- An arc with a specified geometric special point induces a stalk homomorphism
with exactly that residue-field marking. The second identity identifies its
effect on arbitrary sections, so node equations can be evaluated on this arc. -/
theorem stalkMap_of_pointed_arc {V : Scheme.{u}} {A k : Type u} [CommRing A] [IsLocalRing A]
    [Field k] (ρ : A →+* k) [IsLocalHom ρ] (z : V) (σ : V.residueField z →+* k)
    (v : Spec (.of A) ⟶ V) (h : Spec.map (CommRingCat.ofHom ρ) ≫ v =
      Spec.map (CommRingCat.ofHom σ) ≫ V.fromSpecResidueField z) :
    ∃ w : V.presheaf.stalk z →+* A, ρ.comp w = σ.comp (residue _) ∧
      Spec.map (CommRingCat.ofHom w) ≫ V.fromSpecStalk z = v := by
  have hz : v (closedPoint A) = z := by
    have H := congrArg (fun f : Spec (.of k) ⟶ V => f (closedPoint k)) h
    change v (Spec.map (CommRingCat.ofHom ρ) (closedPoint k)) = V.fromSpecResidueField z _ at H
    have hρ : Spec.map (CommRingCat.ofHom ρ) (closedPoint k) = closedPoint A := IsLocalRing.comap_closedPoint ρ
    rw [hρ, Scheme.fromSpecResidueField_apply] at H
    exact H
  subst z
  let w := Scheme.stalkClosedPointTo v
  have hw := Scheme.Spec_stalkClosedPointTo_fromSpecStalk v
  refine ⟨w.hom, ?_, hw⟩
  apply_fun (fun m : V.presheaf.stalk (v (closedPoint A)) →+* k =>
    Spec.map (CommRingCat.ofHom m)) using
      (fun _ _ he => congrArg CommRingCat.Hom.hom (Spec.map_injective he))
  apply (cancel_mono (V.fromSpecStalk (v (closedPoint A)))).mp
  change Spec.map (w ≫ CommRingCat.ofHom ρ) ≫ _ =
    Spec.map (V.residue _ ≫ CommRingCat.ofHom σ) ≫ _
  let Z := V.fromSpecStalk (v (closedPoint A))
  let m := V.residue (v (closedPoint A))
  calc
    _ = Spec.map (CommRingCat.ofHom ρ) ≫ (Spec.map w ≫ Z) :=
      (congrArg (· ≫ Z) (Spec.map_comp w (CommRingCat.ofHom ρ))).trans (Category.assoc _ _ _)
    _ = Spec.map (CommRingCat.ofHom ρ) ≫ v := congrArg (Spec.map (CommRingCat.ofHom ρ) ≫ ·) hw
    _ = Spec.map (CommRingCat.ofHom σ) ≫ (Spec.map m ≫ Z) := h
    _ = _ := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Z) (Spec.map_comp m (CommRingCat.ofHom σ)).symm)

/-- A section of a dual-number family through a specified field point is
equivalent to a section of the local algebra lifting that particular residue
map. Neither direction changes the identification of the closed point. -/
theorem pointPersists_iff_stalkSection {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of (DualNumber k))) (x : Spec (.of k) ⟶ Y) :
    let z := x (closedPoint k)
    PointPersists f (Spec.map (CommRingCat.ofHom (reduction k))) (𝟙 _) x ↔
      HasPointedSection (Spec.preimage (Y.fromSpecStalk z ≫ f)).hom
        (Scheme.stalkClosedPointTo x).hom := by
  let D := DualNumber k
  let ρ := reduction k
  let _ : IsLocalRing D := ⟨fun hb => by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg TrivSqZeroExt.fst hb) with h | h
    · exact Or.inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h)
    · exact Or.inr (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h)⟩
  let _ : IsLocalHom ρ := ⟨fun _ h => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h⟩
  let z := x (closedPoint k)
  let Z := Y.fromSpecStalk z
  let q := Scheme.stalkClosedPointTo x
  let b := Spec.preimage (Z ≫ f)
  have hq : Spec.map q ≫ Z = x := Scheme.Spec_stalkClosedPointTo_fromSpecStalk x
  constructor
  · rintro ⟨v, hr, hv⟩
    let σ := Y.descResidueField q
    have H := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k Y x
    obtain ⟨w, _, hw⟩ := stalkMap_of_pointed_arc ρ z σ.hom v (hr.trans H.symm)
    refine ⟨w, ?_, ?_⟩
    · apply_fun (fun a : D →+* D => Spec.map (CommRingCat.ofHom a))
        using (fun _ _ h => congrArg CommRingCat.Hom.hom (Spec.map_injective h))
      change Spec.map (b ≫ CommRingCat.ofHom w) = Spec.map (𝟙 _)
      rw [Spec.map_comp b (CommRingCat.ofHom w), Spec.map_id]
      change Spec.map (CommRingCat.ofHom w) ≫ Spec.map (Spec.preimage (Z ≫ f)) = _
      rw [Spec.map_preimage, ← Category.assoc]
      exact (congrArg (· ≫ f) hw).trans hv
    · apply_fun (fun a : Y.presheaf.stalk z →+* k => Spec.map (CommRingCat.ofHom a))
        using (fun _ _ h => congrArg CommRingCat.Hom.hom (Spec.map_injective h))
      apply (cancel_mono Z).mp
      change Spec.map (CommRingCat.ofHom w ≫ CommRingCat.ofHom ρ) ≫ Z = Spec.map q ≫ Z
      rw [Spec.map_comp_assoc, hw, hr, hq]
  · rintro ⟨w, hw, hr⟩
    refine ⟨Spec.map (CommRingCat.ofHom w) ≫ Z, ?_, ?_⟩
    · rw [← Spec.map_comp_assoc]
      exact (congrArg (fun a : Y.presheaf.stalk z →+* k => Spec.map (CommRingCat.ofHom a) ≫ Z) hr).trans hq
    · rw [Category.assoc, ← Spec.map_preimage (Z ≫ f), ← Spec.map_comp]
      exact (congrArg (fun a : D →+* D => Spec.map (CommRingCat.ofHom a)) hw).trans (Spec.map_id _)

open Deformation Deformation.Examples

/-- Residue maps of a marked point are functorial on the total curve. -/
theorem markedStalk_comp {k : Type u} [Field k] {X Y : Scheme.{u}}
    (x : Spec (.of k) ⟶ X) (f : X ⟶ Y) :
    Scheme.stalkClosedPointTo (x ≫ f) = f.stalkMap (x (closedPoint k)) ≫ Scheme.stalkClosedPointTo x :=
  Scheme.stalkClosedPointTo_comp x f

/-- The ring map underlying a section test agrees with the structure map on
the stalk, including the change from standard to Artinian dual numbers. -/
theorem stalkArc_base {R D : Type u} [CommRing R] [CommRing D] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) (z : Y) (b : D →+* R) :
    (Spec.preimage (Y.fromSpecStalk z ≫ f ≫ Spec.map (CommRingCat.ofHom b))).hom =
      ((f.stalkMap z).hom.comp (StructureSheaf.toStalk R (f z)).hom).comp b := by
  apply congrArg CommRingCat.Hom.hom
  apply Spec.map_injective
  rw [Spec.map_preimage]
  change _ = Spec.map (CommRingCat.ofHom b ≫ StructureSheaf.toStalk R (f z) ≫ f.stalkMap z)
  let m := StructureSheaf.toStalk R (f z)
  let n := f.stalkMap z
  let β := CommRingCat.ofHom b
  have comp : Spec.map (m ≫ n) = Y.fromSpecStalk z ≫ f := (Spec.map_comp m n).trans
    ((congrArg (Spec.map n ≫ ·) (Spec.fromSpecStalk_eq' (CommRingCat.of R) (f z)).symm).trans
      (Scheme.SpecMap_stalkMap_fromSpecStalk f (x := z)))
  exact (Category.assoc (Y.fromSpecStalk z) f (Spec.map β)).symm.trans
    ((congrArg (· ≫ Spec.map β) comp.symm).trans (Spec.map_comp β (m ≫ n)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- A marked rational point on the actual scheme curve lifts in a global
deformation if and only if it lifts in the stalk deformation selected by
the first functor of 0DZP. This identifies the structural and residue maps,
including the specified identification of the special fibre. -/
theorem pointPersists_iff_stalkDeformation {k : Type u} [Field k] (X : Over (Spec (.of k)))
    (s : (schemeDeformationCategoryProjection (Λ := k) X).Fiber (tangentBase k))
    (x : Spec (.of k) ⟶ X.left) :
    let z := x (closedPoint k)
    let b := (eqToHom s.2.symm).hom.toRingHom.comp (dualToArtin k).toRingHom
    let f := s.1.toBase ≫ Spec.map (CommRingCat.ofHom b)
    letI : Algebra k (X.left.presheaf.stalk z) :=
      ((X.hom.stalkMap z).hom.comp (StructureSheaf.toStalk k (X.hom z)).hom).toAlgebra
    PointPersists f (Spec.map (CommRingCat.ofHom (reduction k))) (𝟙 _) (x ≫ s.1.specialMap) ↔
      TangentSection (k := k) (P := X.left.presheaf.stalk z) (Scheme.stalkClosedPointTo x).hom
        ⟨stalkDeformation (Λ := k) X z s.1, s.2⟩ := by
  let z := x (closedPoint k)
  let b := (eqToHom s.2.symm).hom.toRingHom.comp (dualToArtin k).toRingHom
  let f := s.1.toBase ≫ Spec.map (CommRingCat.ofHom b)
  refine (pointPersists_iff_stalkSection f (x ≫ s.1.specialMap)).trans ?_
  let a := (s.1.toBase.stalkMap (s.1.specialMap z)).hom.comp
    (StructureSheaf.toStalk s.1.base (s.1.toBase (s.1.specialMap z))).hom
  let r := (Scheme.stalkClosedPointTo x).hom.comp (s.1.specialMap.stalkMap z).hom
  have hb : (Spec.preimage (s.1.scheme.fromSpecStalk (s.1.specialMap z) ≫ f)).hom = a.comp b :=
    stalkArc_base s.1.toBase (s.1.specialMap z) b
  have hr : (Scheme.stalkClosedPointTo (x ≫ s.1.specialMap)).hom = r :=
    congrArg CommRingCat.Hom.hom (markedStalk_comp x s.1.specialMap)
  exact (congrArg₂ (fun d t => HasPointedSection (k := k) d t) hb hr).to_iff

/-- A section over the ground field induces a residue map on the stalk
that fixes the specified ground-field algebra structure. -/
theorem markedStalk_ground {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (x : Spec (.of k) ⟶ Y) (hx : x ≫ f = 𝟙 _) (a : k) :
    let z := x (closedPoint k)
    (Scheme.stalkClosedPointTo x) ((f.stalkMap z) ((StructureSheaf.toStalk k (f z)) a)) = a := by
  let z := x (closedPoint k)
  let b := StructureSheaf.toStalk k (f z) ≫ f.stalkMap z
  let r := Scheme.stalkClosedPointTo x
  have hb : Spec.map b = Y.fromSpecStalk z ≫ f := (Spec.map_comp _ _).trans
    ((congrArg (Spec.map (f.stalkMap z) ≫ ·) (Spec.fromSpecStalk_eq' (CommRingCat.of k) (f z)).symm).trans
      (Scheme.SpecMap_stalkMap_fromSpecStalk f (x := z)))
  have h : b ≫ r = 𝟙 (CommRingCat.of k) := by
    apply Spec.map_injective
    exact (Spec.map_comp b r).trans ((congrArg (Spec.map r ≫ ·) hb).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk x)).trans
        (hx.trans (Spec.map_id _).symm))))
  exact congrArg (fun m : CommRingCat.of k ⟶ CommRingCat.of k => m a) h

end StalkArc

end PointedCharts


/-- Pointwise form of the image of the incidence in the base of a nodal family. -/
theorem mem_range_iff {C U : Scheme.{u}} [IsLocallyNoetherian U] (f : C ⟶ U)
    [LocallyOfFinitePresentation f] (hf : IsAtWorstNodalOfRelativeDimensionOne f) (u : U) :
    u ∈ Set.range (singularMap f) ↔ ∃ x : C, f x = u ∧ x ∉ f.smoothLocus := by
  let _ : Flat f := flat hf.1.1
  have hdim := (relativeDimension_iff_forall_topologicalKrullDimAt f 1).mpr hf.1.2
  have h (x : C) : x ∈ Set.range (relativeSingularIdeal f).subschemeι ↔ x ∉ f.smoothLocus :=
    (mem_fittingIdeal_relativeDifferentials_iff_not_smoothAt f 1 hdim x).trans
      (not_congr ⟨fun hx => Scheme.Hom.mem_smoothLocus.mpr
        (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f x hx),
        fun hx => InfinitesimalLifting.formallySmooth_stalkMap_smoothAt f x
          (Scheme.Hom.mem_smoothLocus.mp hx)⟩)
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl, (h _).mp ⟨z, rfl⟩⟩
  · rintro ⟨x, hx, hs⟩
    obtain ⟨z, rfl⟩ := (h x).mpr hs
    exact ⟨z, hx⟩

/-- On a separating neighbourhood, the inverse image of the whole discriminant
is exactly the union of the images of the separated sheets. -/
theorem range_on_separated_chart {N U V : Scheme.{u}} (f : N ⟶ U) (p : V ⟶ U)
    {n : ℕ} (W : Fin n → (pullback f p).Opens) (hcover : sSup (Set.range W) = ⊤) :
    p ⁻¹' Set.range f = ⋃ i, Set.range ((W i).ι ≫ pullback.snd f p) := by
  rw [← Scheme.Pullback.range_snd]
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    have hz : z ∈ sSup (Set.range W) := hcover ▸ (show z ∈ (⊤ : (pullback f p).Opens) from trivial)
    rw [sSup_range, Opens.mem_iSup] at hz
    obtain ⟨i, hi⟩ := hz
    exact Set.mem_iUnion.mpr ⟨i, ⟨⟨z, hi⟩, rfl⟩⟩
  · intro hx
    obtain ⟨i, z, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨(W i).ι z, rfl⟩

/-- A field point in the image of a closed immersion lifts uniquely as a
morphism of schemes, with its specified residue-field homomorphism. -/
theorem lift_fieldPoint {k : Type u} [Field k] {W U : Scheme.{u}} (c : W ⟶ U)
    [IsClosedImmersion c] (v : Spec (.of k) ⟶ U) (hv : v default ∈ Set.range c) :
    ∃! s : Spec (.of k) ⟶ W, s ≫ c = v := by
  let f := pullback.fst v c
  let _ : Surjective f := ⟨fun z => by
    change z ∈ Set.range (pullback.fst v c)
    rw [Scheme.Pullback.range_fst]
    simpa only [Set.mem_preimage, Subsingleton.elim z default] using hv⟩
  let _ : IsIso f := isIso_of_isClosedImmersion_of_surjective f
  refine ⟨inv f ≫ pullback.snd v c, ?_, ?_⟩
  · change (inv f ≫ pullback.snd v c) ≫ c = v
    rw [Category.assoc, ← pullback.condition]
    exact IsIso.inv_hom_id_assoc f v
  · intro t ht
    apply (cancel_mono c).mp
    rw [ht, Category.assoc, ← pullback.condition]
    exact (IsIso.inv_hom_id_assoc f v).symm

/-- A geometric point of the separated node incidence is labelled by precisely
one sheet through the base point. A label whose image misses the point is
excluded from the source of the equivalence. -/
def sheetsOverPoint {k : Type u} [Field k] {N V : Scheme.{u}} (π : N ⟶ V)
    {ι : Type*} (W : ι → N.Opens) (hcover : sSup (Set.range W) = ⊤)
    (hdisjoint : Pairwise fun i j => Disjoint (W i) (W j))
    (hclosed : ∀ i, IsClosedImmersion ((W i).ι ≫ π)) (v : Spec (.of k) ⟶ V) :
    {i : ι // v default ∈ Set.range ((W i).ι ≫ π)} ≃
      {s : Spec (.of k) ⟶ N // s ≫ π = v} := by
  classical
  let J := {i : ι // v default ∈ Set.range ((W i).ι ≫ π)}
  let lift (i : J) := (lift_fieldPoint ((W i.val).ι ≫ π) v i.property).exists.choose
  have fac (i : J) : lift i ≫ (W i.val).ι ≫ π = v :=
    (lift_fieldPoint ((W i.val).ι ≫ π) v i.property).exists.choose_spec
  let sectionOf (i : J) : {s : Spec (.of k) ⟶ N // s ≫ π = v} :=
    ⟨lift i ≫ (W i.val).ι, (Category.assoc _ _ _).trans (fac i)⟩
  have mem (i : J) : (sectionOf i).val default ∈ W i.val := (lift i default).property
  apply Equiv.ofBijective sectionOf
  constructor
  · intro i j h
    apply Subtype.ext
    by_contra hij
    have hboth : (sectionOf i).val default ∈ W i.val ⊓ W j.val := ⟨mem i, h ▸ mem j⟩
    rw [(hdisjoint hij).eq_bot] at hboth
    exact hboth
  · intro s
    have hs : s.val default ∈ sSup (Set.range W) :=
      hcover ▸ (show s.val default ∈ (⊤ : N.Opens) from trivial)
    rw [sSup_range, Opens.mem_iSup] at hs
    obtain ⟨j, hj⟩ := hs
    have hov := congrArg (fun m : Spec (.of k) ⟶ V => m default) s.property
    let i : J := ⟨j, ⟨⟨s.val default, hj⟩, hov⟩⟩
    have hr : Set.range s.val ⊆ Set.range (W j).ι := by
      rw [(W j).range_ι]
      rintro z ⟨t, rfl⟩
      change s.val t ∈ W j
      rw [Subsingleton.elim t default]
      exact hj
    let b := IsOpenImmersion.lift (W j).ι s.val hr
    have hb : b ≫ (W j).ι = s.val := IsOpenImmersion.lift_fac _ _ _
    have he : lift i = b := by
      apply (cancel_mono ((W j).ι ≫ π)).mp
      rw [← Category.assoc b, hb, s.property]
      exact fac i
    exact ⟨i, Subtype.ext ((congrArg (fun z => z ≫ (W j).ι) he).trans hb)⟩

section Fibre
variable {k : Type} [Field k] {C : Scheme.{0}} (f : C ⟶ Spec (.of k))
variable (hf : IsAtWorstNodalOfRelativeDimensionOne f)
include hf

/-- Over a field the Fitting locus agrees *scheme-theoretically* with the
reduced nonsmooth locus in the definition of the forward map. -/
theorem fibreIdeal_eq [LocallyOfFinitePresentation f] :
    relativeSingularIdeal f = fibreSingularIdeal f := by
  let N := (relativeSingularIdeal f).subscheme
  let _ : Unramified (singularMap f) := hf.2
  let : IsReduced N := by
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro z
    have reduced (R : Type) [CommRing R] (h : IsField R) : _root_.IsReduced R := by
      let : IsDomain R := h.isDomain
      infer_instance
    exact reduced (N.presheaf.stalk z)
      (Stacks.Curves.isField_stalk_of_unramified_over_field k (singularMap f) z)
  apply Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme
  ext x
  change x ∈ ((relativeSingularIdeal f).support : Set C) ↔ ¬ (f.stalkMap x).hom.FormallySmooth
  rw [← Scheme.IdealSheafData.range_subschemeι]
  let _ : Flat f := flat hf.1.1
  have hdim := (relativeDimension_iff_forall_topologicalKrullDimAt f 1).mpr hf.1.2
  let : IsLocallyNoetherian (Spec (.of k)) := isLocallyNoetherian_Spec.mpr inferInstance
  exact (mem_fittingIdeal_relativeDifferentials_iff_not_smoothAt f 1 hdim x).trans
    (not_congr ⟨InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f x,
      InfinitesimalLifting.formallySmooth_stalkMap_smoothAt f x⟩)

/-- The actual set of nodes is canonically the point set of the incidence scheme. -/
def pointsEquiv [LocallyOfFinitePresentation f] :
    (relativeSingularIdeal f).subscheme ≃ FibreNodes f := by
  change ↥((relativeSingularIdeal f).support : Set C) ≃ FibreNodes f
  rw [fibreIdeal_eq f hf]
  simp only [fibreSingularIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact Equiv.refl _

theorem finite_nodes [IsProper f] : Finite (FibreNodes f) := by
  let : LocallyOfFinitePresentation f := locallyOfFinitePresentation hf.1.1
  let _ := finite_singularMap f hf
  let := finite_of_isFinite_over_field k (singularMap f)
  exact Finite.of_equiv _ (pointsEquiv f hf)

theorem closed_node (q : FibreNodes f) : IsClosed ({q.val} : Set C) := by
  let : LocallyOfFinitePresentation f := locallyOfFinitePresentation hf.1.1
  let N := (relativeSingularIdeal f).subscheme
  let _ : Unramified (singularMap f) := hf.2
  have hu : (singularMap f) ⁻¹' ({default} : Set (Spec (.of k))) = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  let : DiscreteTopology N := isDiscrete_univ_iff.mp
    (hu ▸ (singularMap f).isDiscrete_preimage_singleton default)
  have hmem : q.val ∈ (relativeSingularIdeal f).support := by
    rw [fibreIdeal_eq f hf]
    change q.val ∈ ((fibreSingularIdeal f).support : Set C)
    simp only [fibreSingularIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact q.property
  let z : N := ⟨q.val, hmem⟩
  have hc := (relativeSingularIdeal f).subschemeι.isClosedEmbedding.isClosedMap
    ({z} : Set N) isClosed_singleton
  have hclosed : IsClosed (Set.image (fun z : N => (relativeSingularIdeal f).subschemeι z) {z}) := hc
  rw [Set.image_singleton] at hclosed
  exact hclosed

end Fibre

section SimultaneousCurve

open IsLocalRing Deformation Deformation.Examples
open NodeDiscriminant (reduction)

attribute [local instance 100] henselizationAlgebra

variable {k ι : Type u} [Field k] (X : Over (Spec (.of k))) (p : ι → X.left)
  [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

/-- The completed deformation of a chosen node of a marked scheme
deformation, using the three actual functors in 0DZP. -/
def restrictedCurveTangent
    (s : (schemeDeformationCategoryProjection (Λ := k) X).Fiber (tangentBase k)) (i : ι) :=
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  letI : ∀ i, Algebra k (X.left.presheaf.stalk (p i)) := fun i => stalkAlgebraOver X (p i)
  let O := fun j => X.left.presheaf.stalk (p j)
  let R := fun j => AdicCompletion (maximalIdeal (O j)) (O j)
  let L := piProj (fun j => ringDeformationBasedCategory k k (R j)) i
  let x₁ := (fiberFunctor (localRingFunctors (Λ := k) X p) (tangentBase k)).obj s
  let x₂ := (fiberFunctor (stalkHenselizationFunctors (Λ := k) X p) (tangentBase k)).obj x₁
  let x₃ := (fiberFunctor (stalkCompletionFunctors (Λ := k) X p) (tangentBase k)).obj x₂
  (fiberFunctor L (tangentBase k)).obj x₃

/-- The total scheme deformation regarded over the ordinary spectrum of the
dual numbers. The equality in the categorical fibre determines its base map. -/
def tangentFamilyMap {k : Type u} [Field k] {X : Over (Spec (.of k))}
    (s : (schemeDeformationCategoryProjection (Λ := k) X).Fiber (tangentBase k)) :
    s.1.scheme ⟶ Spec (.of (DualNumber k)) :=
  s.1.toBase ≫ Spec.map (CommRingCat.ofHom
    ((eqToHom s.2.symm).hom.toRingHom.comp (dualToArtin k).toRingHom))

/-- Its distinguished special map lies over the reduction of the ordinary
dual numbers, with the base identification of the deformation included. -/
theorem tangentFamilyMap_special {k : Type u} [Field k] {X : Over (Spec (.of k))}
    (s : (schemeDeformationCategoryProjection (Λ := k) X).Fiber (tangentBase k)) :
    s.1.specialMap ≫ tangentFamilyMap s = X.hom ≫ Spec.map (CommRingCat.ofHom (reduction k)) := by
  let e := eqToHom s.2.symm
  let b := e.hom.toRingHom.comp (dualToArtin k).toRingHom
  have hb : residueSpecMap s.1.base ≫ Spec.map (CommRingCat.ofHom b) =
      Spec.map (CommRingCat.ofHom (reduction k)) := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (e.residue_comm (dualToArtin k a)).trans
      (squareZeroExtensionArtinian_residue k k (FGModuleCat.of k k) (dualToArtin k a))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Spec.map (CommRingCat.ofHom b))
    s.1.specialCartesian.w)).trans ((Category.assoc _ _ _).trans (congrArg (X.hom ≫ ·) hb))

/-- The base of a tangent deformation, as the ordinary dual-number spectrum. -/
def tangentSpecIso {k : Type u} [Field k] (A : ArtinianLocalAlgCat.{u,u,u} k k) (h : A = tangentBase k) :
    baseSpec A ≅ Spec (.of (DualNumber k)) :=
  eqToIso (congrArg (fun t : ArtinianLocalAlgCat.{u,u,u} k k => baseSpec t) h) ≪≫
    Scheme.Spec.mapIso (dualToArtin k).toCommRingCatIso.op

theorem tangentSpecIso_hom {k : Type u} [Field k] (A : ArtinianLocalAlgCat.{u,u,u} k k) (h : A = tangentBase k) :
    (tangentSpecIso A h).hom = Spec.map (CommRingCat.ofHom
      ((eqToHom h.symm).hom.toRingHom.comp (dualToArtin k).toRingHom)) := by
  subst A
  simp only [tangentSpecIso, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp]
  rfl

theorem residue_tangentSpecIso {k : Type u} [Field k] (A : ArtinianLocalAlgCat.{u,u,u} k k) (h : A = tangentBase k) :
    residueSpecMap A ≫ (tangentSpecIso A h).hom = Spec.map (CommRingCat.ofHom (reduction k)) := by
  rw [tangentSpecIso_hom, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact ((eqToHom h.symm).residue_comm (dualToArtin k a)).trans
    (squareZeroExtensionArtinian_residue k k (FGModuleCat.of k k) (dualToArtin k a))

theorem tangentFamilyMap_eq {k : Type u} [Field k] {X : Over (Spec (.of k))}
    (s : (schemeDeformationCategoryProjection (Λ := k) X).Fiber (tangentBase k)) :
    tangentFamilyMap s = s.1.toBase ≫ (tangentSpecIso s.1.base s.2).hom := by
  rw [tangentSpecIso_hom]
  rfl

/-- The special fibre square stays cartesian on the standard dual-number
spectrum. This includes the specified isomorphism of the base of the deformation. -/
theorem tangentFamilyMap_specialCartesian {k : Type u} [Field k] {X : Over (Spec (.of k))}
    (s : (schemeDeformationCategoryProjection (Λ := k) X).Fiber (tangentBase k)) :
    IsPullback s.1.specialMap X.hom (tangentFamilyMap s) (Spec.map (CommRingCat.ofHom (reduction k))) := by
  let e := tangentSpecIso s.1.base s.2
  let j := Spec.map (CommRingCat.ofHom (reduction k))
  have sq : IsPullback (residueSpecMap s.1.base) (𝟙 _) e.hom j := IsPullback.of_vert_isIso
    ⟨(residue_tangentSpecIso s.1.base s.2).trans (Category.id_comp j).symm⟩
  simpa only [Category.comp_id, tangentFamilyMap_eq] using s.1.specialCartesian.paste_vert sq

/-- The reduction of the dual numbers is split over the ground field. -/
theorem dualSpec_section (k : Type u) [Field k] :
    Spec.map (CommRingCat.ofHom (reduction k)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) = 𝟙 _ := by
  have h : CommRingCat.ofHom (algebraMap k (DualNumber k)) ≫ CommRingCat.ofHom (reduction k) = 𝟙 _ := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun _ => rfl)
  rw [← Spec.map_comp, h, Spec.map_id]

theorem dualSpec_firstOrder (k : Type u) [Field k] :
    Stacks.Thickenings.IsFirstOrderThickening (Spec.map (CommRingCat.ofHom (reduction k))) := by
  apply Stacks.Smooth.isFirstOrderThickening_specMap _ (fun a => ⟨TrivSqZeroExt.inl a, rfl⟩)
  apply le_antisymm _ bot_le
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro a ha c hc
  change a * c = 0
  change a.fst = 0 at ha
  change c.fst = 0 at hc
  exact TrivSqZeroExt.ext (by simp only [TrivSqZeroExt.fst_mul, ha, zero_mul, TrivSqZeroExt.fst_zero])
    (by simp only [DualNumber.snd_mul, ha, hc, zero_mul, mul_zero, add_zero, TrivSqZeroExt.snd_zero])


omit [IsSeparated X.hom] [QuasiCompact X.hom] in
/-- At a rational point of the special fibre, sections of the original
scheme deformation are exactly the marked sections of its completed stalk
deformation in 0DZP. In particular a change of split coordinates cannot
change which marked node persists. -/
theorem pointPersists_iff_completedCurveTangent
    (s : (schemeDeformationCategoryProjection (Λ := k) X).Fiber (tangentBase k))
    (i : ι) (x : Spec (.of k) ⟶ X.left) (hover : x ≫ X.hom = 𝟙 _)
    (hit : p i = x (closedPoint k)) :
    letI : Algebra k (X.left.presheaf.stalk (p i)) := stalkAlgebraOver X (p i)
    ∀ e : AdicCompletion (maximalIdeal (X.left.presheaf.stalk (p i))) (X.left.presheaf.stalk (p i))
      ≃ₐ[k] CompletedSplitNode k,
      PointPersists (tangentFamilyMap s) (Spec.map (CommRingCat.ofHom (reduction k)))
        (𝟙 _) (x ≫ s.1.specialMap) ↔ TangentSection (formalNodeOrigin e) (restrictedCurveTangent X p s i) := by
  let _ : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let compare (m : X.left) (hm : m = x (closedPoint k)) :
      letI : Algebra k (X.left.presheaf.stalk m) := stalkAlgebraOver X m
      ∀ (e : AdicCompletion (maximalIdeal (X.left.presheaf.stalk m)) (X.left.presheaf.stalk m)
          ≃ₐ[k] CompletedSplitNode k),
      let R := X.left.presheaf.stalk m
      let H := (henselization R (maximalIdeal R) : Type u)
      let M := (maximalIdeal R).map (algebraMap R H)
      let f := henselizationFunctor (Λ := k) (k := k) (maximalIdeal R)
      letI := isNoetherianRing_henselization_maximalIdeal R
      let c := adicCompletionFunctor (Λ := k) (k := k) H M
      let a := ringDeformationTransport (Λ := k) (adicCompletionHenselizationEquiv R (maximalIdeal R)).symm
        (algebraMap_adicCompletionHenselizationEquiv_symm R (maximalIdeal R))
      let t : (pointedLocalBase k R).Fiber (tangentBase k) := ⟨stalkDeformation (Λ := k) X m s.1, s.2⟩
      PointPersists (tangentFamilyMap s) (Spec.map (CommRingCat.ofHom (reduction k))) (𝟙 _) (x ≫ s.1.specialMap) ↔
        TangentSection (formalNodeOrigin e) ((fiberFunctor a (tangentBase k)).obj
          ((fiberFunctor c.functor (tangentBase k)).obj ((fiberFunctor f.functor (tangentBase k)).obj t))) := by
    subst m
    dsimp only
    intro e
    let R := X.left.presheaf.stalk (x (closedPoint k))
    let : Algebra k R := stalkAlgebraOver X (x (closedPoint k))
    let t : (pointedLocalBase k R).Fiber (tangentBase k) := ⟨stalkDeformation (Λ := k) X _ s.1, s.2⟩
    exact (pointPersists_iff_stalkDeformation X s x).trans
      ((tangentSection_on_local_chain (formalNodeOrigin e) (formalNodeOrigin_ground e)
        (Scheme.stalkClosedPointTo x).hom (markedStalk_ground X.hom x hover) t
        (isNoetherianRing_henselization_maximalIdeal R) (adicCompletionHenselizationEquiv R (maximalIdeal R)).symm
        (algebraMap_adicCompletionHenselizationEquiv_symm R (maximalIdeal R))).symm)
  exact compare (p i) hit

/-- Independently prescribed coefficients at the nodes occur on a single
*scheme deformation* of the curve. Its completed local deformation at i
admits a pointed section exactly when t i vanishes. This form of 0DZP
can be used before constructing any atlas of the boundary. -/
theorem exists_curve_with_formal_sections [Finite ι] (hdim : topologicalKrullDim X.left ≤ 1)
    (hinj : Function.Injective p) (hc : ∀ i, IsClosed ({p i} : Set X.left))
    (hs : ∀ x : X.left, x ∉ Set.range p → x ∈ X.hom.smoothLocus) :
    letI : ∀ i, Algebra k (X.left.presheaf.stalk (p i)) := fun i => stalkAlgebraOver X (p i)
    ∀ (e : ∀ i, AdicCompletion (maximalIdeal (X.left.presheaf.stalk (p i)))
      (X.left.presheaf.stalk (p i)) ≃ₐ[k] CompletedSplitNode k) (t : ι → k),
    ∃ s : (schemeDeformationCategoryProjection (Λ := k) X).Fiber (tangentBase k), ∀ i,
      TangentSection (formalNodeOrigin (e i)) (restrictedCurveTangent X p s i) ↔ t i = 0 := by
  let : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let O : ι → Type u := fun i => X.left.presheaf.stalk (p i)
  let : ∀ i, Algebra k (O i) := fun i => stalkAlgebraOver X (p i)
  let R := fun i => AdicCompletion (maximalIdeal (O i)) (O i)
  let a := schemeDeformationCategoryProjection_cofiberedInGroupoids (Λ := k) X
  let b := isCofiberedInGroupoids_pi_ringDeformation (Λ := k) (k := k) O
  let c := isCofiberedInGroupoids_pi_ringDeformation (Λ := k) (k := k)
    fun i => (henselization (O i) (maximalIdeal (O i)) : Type u)
  let d := isCofiberedInGroupoids_pi_ringDeformation (Λ := k) (k := k) R
  let F := localRingFunctors (Λ := k) X p
  let G := stalkHenselizationFunctors (Λ := k) X p
  let H := stalkCompletionFunctors (Λ := k) X p
  have chain := isSmooth_localRingFunctors_and_chain (Λ := k) X p hdim hinj hc hs
  have surj := ((isSmooth_iff_differential_surjective_and_lifts
    (isDeformationCategory_schemeDeformationCategoryProjection (Λ := k) X)
    (isDeformationCategory_pi_ringDeformation (Λ := k) (k := k) O) F).mp chain.1).1
  exact fun e t =>
    exists_object_with_formal_sections R a b c d F G H surj
      chain.2.2.1.surjective chain.2.2.2.2.surjective e t

end SimultaneousCurve


section NodalCurveTangent

open IsLocalRing Deformation Deformation.Examples
open NodeDiscriminant (reduction)

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme}
    (f : C ⟶ Spec (.of k)) [IsProper f]

/-- Choose split formal coordinates at an actual geometric node,
using exactly the scalar map of the scheme deformation functor. -/
def splitStalkCoordinates (hn : IsAtWorstNodalOfRelativeDimensionOne f)
    (hd : topologicalKrullDim C = 1)
    (h : letI : C.Over (Spec (.of k)) := ⟨f⟩; Stacks.Curves.HasAtWorstNodalSingularities k C)
    (i : FibreNodes f) :
    letI : Algebra k (C.presheaf.stalk i.val) := stalkAlgebraOver (Over.mk f) i.val
    AdicCompletion (maximalIdeal (C.presheaf.stalk i.val)) (C.presheaf.stalk i.val)
      ≃ₐ[k] CompletedSplitNode k := by
  letI : C.Over (Spec (.of k)) := ⟨f⟩
  letI : LocallyOfFiniteType (C ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType f)
  have hc := closed_node f hn i
  have ht : Stacks.Curves.IsNode k C i.val := (h i.val hc).resolve_left
    (fun hs => i.property (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f i.val hs))
  have split := Stacks.Curves.isSplitNode_of_isNode k C hd i.val ht
  let e := Classical.choice (((Stacks.Curves.isSplitNode_tfae_normalizationFibre_adicCompletion
    k C hd i.val hc).out 1 3).mp split)
  have halg : stalkAlgebraOver (Over.mk f) i.val = (fieldToStalk f i.val).hom.toAlgebra := by
    refine Algebra.algebra_ext _ _ fun a => ?_
    change (f.stalkMap i.val) (StructureSheaf.toStalk k (f.base i.val) a) =
      (C.presheaf.germ ⊤ i.val _) (f.appTop ((Scheme.ΓSpecIso (.of k)).inv a))
    exact Eq.trans (by rfl) (Scheme.Hom.germ_stalkMap_apply f ⊤ i.val trivial ((Scheme.ΓSpecIso (.of k)).inv a))
  dsimp only
  rw [halg]
  exact e

/-- An actual deformation of the entire scheme curve smooths a single chosen
node to first order and all other marked points lift in the completed local
rings. Quantification over j includes each self-node separately. -/
def HasSeparatingFormalDeformations : Prop :=
  let X := Over.mk f
  letI : IsProper X.hom := ‹IsProper f›
  letI : ∀ i : FibreNodes f, Algebra k (C.presheaf.stalk i.val) := fun i => stalkAlgebraOver X i.val
  ∃ e : ∀ i : FibreNodes f, AdicCompletion (maximalIdeal (C.presheaf.stalk i.val))
      (C.presheaf.stalk i.val) ≃ₐ[k] CompletedSplitNode k, ∀ j : FibreNodes f,
    ∃ s : (schemeDeformationCategoryProjection (Λ := k) X).Fiber (tangentBase k),
      ∀ i : FibreNodes f, TangentSection (formalNodeOrigin (e i))
        (restrictedCurveTangent X (fun q : FibreNodes f => q.val) s i) ↔ i ≠ j

theorem hasSeparatingFormalDeformations_of_nodal (hn : IsAtWorstNodalOfRelativeDimensionOne f)
    (hd : topologicalKrullDim C = 1)
    (h : letI : C.Over (Spec (.of k)) := ⟨f⟩; Stacks.Curves.HasAtWorstNodalSingularities k C) :
    HasSeparatingFormalDeformations f := by
  classical
  let X := Over.mk f
  let : IsProper X.hom := ‹IsProper f›
  let _ := finite_nodes f hn
  let : ∀ i : FibreNodes f, Algebra k (C.presheaf.stalk i.val) := fun i => stalkAlgebraOver X i.val
  let e := splitStalkCoordinates f hn hd h
  refine ⟨e, fun j => ?_⟩
  have hs (z : C) (hz : z ∉ Set.range (fun i : FibreNodes f => i.val)) : z ∈ f.smoothLocus := by
    apply Scheme.Hom.mem_smoothLocus.mpr
    exact Classical.byContradiction (fun h => hz ⟨⟨z, h⟩, rfl⟩)
  obtain ⟨s, htest⟩ := exists_curve_with_formal_sections X (fun i : FibreNodes f => i.val)
    hd.le Subtype.val_injective (closed_node f hn) hs e (fun i => if i = j then (1 : k) else 0)
  refine ⟨s, fun i => (htest i).trans ?_⟩
  by_cases h : i = j <;> simp [h]

/-- A first-order deformation of the entire curve that separates each
chosen node from the other nodes, tested by sections of the actual total
scheme with the original marking on its special fibre. -/
def HasSeparatingCurveDeformations : Prop :=
  let X := Over.mk f
  letI : IsProper X.hom := ‹IsProper f›
  ∀ j : FibreNodes f, ∃ s : (schemeDeformationCategoryProjection (Λ := k) X).Fiber (tangentBase k),
    ∀ (i : FibreNodes f) (x : Spec (.of k) ⟶ C), x ≫ f = 𝟙 _ → x (closedPoint k) = i.val →
      (PointPersists (tangentFamilyMap s) (Spec.map (CommRingCat.ofHom (reduction k)))
        (𝟙 _) (x ≫ s.1.specialMap) ↔ i ≠ j)


omit [IsAlgClosed k] in
theorem HasSeparatingFormalDeformations.curve (h : HasSeparatingFormalDeformations f) :
    HasSeparatingCurveDeformations f := by
  let X := Over.mk f
  let : IsProper X.hom := ‹IsProper f›
  let p := fun i : FibreNodes f => i.val
  let : ∀ i, Algebra k (X.left.presheaf.stalk (p i)) := fun i => stalkAlgebraOver X (p i)
  obtain ⟨e, h⟩ := h
  unfold HasSeparatingCurveDeformations
  dsimp only
  intro j
  obtain ⟨s, hs⟩ := h j
  refine ⟨s, fun i x hx hi => ?_⟩
  exact (pointPersists_iff_completedCurveTangent X p s i x hx hi.symm (e i)).trans (hs i)

end NodalCurveTangent

section NamedFibre
variable {k : Type} [Field k] {C X V : Scheme.{0}} (f : C ⟶ Spec (.of k))
    (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    {π : X ⟶ V} [LocallyOfFiniteType π] {v : Spec (.of k) ⟶ V} {q : C ⟶ X}
    (sq : IsPullback q f π v)
include hf sq

theorem exists_fibreNodeRestriction [LocallyOfFinitePresentation f] :
    ∃ a, IsPullback a (fibreSingularIdeal f).subschemeι (relativeSingularIdeal π).subschemeι q := by
  rw [← fibreIdeal_eq f hf, ← relativeSingularIdeal_comap_of_isPullback q f π v sq]
  exact ⟨_, isPullback_comap_subschemeι _ _⟩

/-- Restrict the curve map itself to its node subscheme. Its composite with
the closed immersion into the total curve records the individual marked node. -/
def fibreNodeRestriction [LocallyOfFinitePresentation f] :
    (fibreSingularIdeal f).subscheme ⟶ (relativeSingularIdeal π).subscheme :=
  (exists_fibreNodeRestriction f hf sq).choose

theorem fibreNodeRestriction_cartesian [LocallyOfFinitePresentation f] :
    IsPullback (fibreNodeRestriction f hf sq) (fibreSingularIdeal f).subschemeι
      (relativeSingularIdeal π).subschemeι q :=
  (exists_fibreNodeRestriction f hf sq).choose_spec

/-- The inclusion in the total curve uniquely specifies the node map. An
arbitrary permutation of the geometric nodes would violate this identity. -/
theorem fibreNodeRestriction_unique [LocallyOfFinitePresentation f]
    (a : (fibreSingularIdeal f).subscheme ⟶ (relativeSingularIdeal π).subscheme)
    (ha : a ≫ (relativeSingularIdeal π).subschemeι = (fibreSingularIdeal f).subschemeι ≫ q) :
    a = fibreNodeRestriction f hf sq :=
  (cancel_mono _).mp (ha.trans (fibreNodeRestriction_cartesian f hf sq).w.symm)

/-- Base change of the incidence identifies the node in the fibre over
the chart with its image in the total curve. -/
def fibreIncidence : FibreIncidence f (singularMap π) v := by
  let _ : LocallyOfFinitePresentation f := locallyOfFinitePresentation hf.1.1
  let c := (fibreNodeRestriction_cartesian f hf sq).paste_vert sq
  exact { identifies := c.flip.isoPullback.symm, hom_over_field := c.flip.isoPullback_inv_fst }

/-- Pull the chart's normalization morphism back along the geometric fibre
square, using the unique map of the node subschemes over the total curve. -/
def fibreIncidence_of_chart {U N : Scheme.{0}} {p : V ⟶ U} {ν : N ⟶ U}
    {j : (relativeSingularIdeal π).subscheme ⟶ N} (chart : IsPullback j (singularMap π) ν p) :
    FibreIncidence f ν (v ≫ p) := by
  let _ : LocallyOfFinitePresentation f := locallyOfFinitePresentation hf.1.1
  let c := ((fibreNodeRestriction_cartesian f hf sq).paste_vert sq).paste_horiz chart
  exact { identifies := c.flip.isoPullback.symm, hom_over_field := c.flip.isoPullback_inv_fst }

/-- The arrow to the normalization is the composite of the restriction on
nodes and the chart comparison. In particular its action on labels is fixed. -/
theorem fibreIncidence_of_chart_inv_snd {U N : Scheme.{0}} {p : V ⟶ U} {ν : N ⟶ U}
    {j : (relativeSingularIdeal π).subscheme ⟶ N} (chart : IsPullback j (singularMap π) ν p) :
    letI : LocallyOfFinitePresentation f := locallyOfFinitePresentation hf.1.1
    (fibreIncidence_of_chart f hf sq chart).identifies.inv ≫ pullback.snd (v ≫ p) ν =
      fibreNodeRestriction f hf sq ≫ j := by
  let _ : LocallyOfFinitePresentation f := locallyOfFinitePresentation hf.1.1
  exact (((fibreNodeRestriction_cartesian f hf sq).paste_vert sq).paste_horiz chart).flip.isoPullback_hom_snd

end NamedFibre

/-- Every node gives a lift to a normalized boundary already identified
with the singular subscheme. The inverse is made from its rational point,
including when two flags of the node lie on the same component. -/
def branchNodeEquiv {k : Type} [Field k] [IsAlgClosed k] {C U N : Scheme.{0}}
    (f : C ⟶ Spec (.of k)) (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    {ν : N ⟶ U} {b : Spec (.of k) ⟶ U} (h : FibreIncidence f ν b) :
    {v : Spec (.of k) ⟶ N // v ≫ ν = b} ≃ FibreNodes f := by
  let _ := h.locallyFP
  apply Equiv.ofBijective h.toNodes
  refine ⟨h.toNodes.injective, ?_⟩
  intro node
  let Z := h.ideal.subscheme
  let j := h.ideal.subschemeι
  let q : Z := ⟨node.val, node.property⟩
  have hc : IsClosed ({q} : Set Z) := by
    have he : j ⁻¹' {node.val} = ({q} : Set Z) := by
      ext z
      exact j.isClosedEmbedding.injective.eq_iff
    rw [← he]
    exact (closed_node f hf node).preimage j.continuous
  let v := pointOfClosedPoint (j ≫ f) q hc
  let w := v ≫ h.identifies.inv
  have hw : w ≫ pullback.fst b ν = 𝟙 _ := by
    rw [← h.hom_over_field, ← Category.assoc, show w ≫ h.identifies.hom = v from
      by simp [w]]
    exact pointOfClosedPoint_comp _ _ _
  let z : {v : Spec (.of k) ⟶ N // v ≫ ν = b} :=
    ⟨w ≫ pullback.snd b ν, by rw [Category.assoc, ← pullback.condition, ← Category.assoc, hw, Category.id_comp]⟩
  have hz : pullback.lift (𝟙 _) z.val (by rw [Category.id_comp, z.property]) = w :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans hw.symm) (pullback.lift_snd _ _ _)
  have hv : h.sectionOf z = v := by
    change pullback.lift _ _ _ ≫ h.identifies.hom = v
    rw [hz]
    simp [w]
  refine ⟨z, Subtype.ext ?_⟩
  change ((h.sectionOf z) default).val = node.val
  rw [hv, show v default = q from pointOfClosedPoint_apply _ _ _ _]

section Crossings

open IsLocalRing Stacks.Divisors

/-- Reducedness of the divisor already implies radicality of its stalk ideal. -/
theorem stalk_radical {V : Scheme.{u}} (D : V.IdealSheafData) [IsReduced D.subscheme]
    (z : V) (hz : z ∈ D.support) : (AlgebraicGeometry.IdealSheafData.stalk D z).IsRadical := by
  have hr : z ∈ Set.range D.subschemeι := by rwa [Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨y, rfl⟩ := hr
  obtain ⟨U, hy⟩ := exists_affineOpens_mem (D.subschemeι y)
  have he := AlgebraicGeometry.stalk_ker_eq_of_affine_target D.subschemeι y U.1 U.2 hy
  rw [Scheme.IdealSheafData.ker_subschemeι] at he
  rw [he]
  exact (RingHom.ker_isRadical_iff_reduced_of_surjective (D.subschemeι.stalkMap_surjective y)).2
    inferInstance

/-- A testable condition on each stalk of a node chart: the reduced divisor
is the union of the node loci as sets and each node can be smoothed separately. -/
def HasNodeParameters {V : Scheme.{u}} (D : V.IdealSheafData) : Prop :=
  ∀ z : V, z ∈ D.support →
    let R := V.presheaf.stalk z
    IsRegularLocalRing R ∧ ∃ (n : ℕ) (_ : 0 < n) (a : Fin n → maximalIdeal R),
      PrimeSpectrum.zeroLocus (AlgebraicGeometry.IdealSheafData.stalk D z : Set R) =
        (⋃ i, PrimeSpectrum.zeroLocus ((Ideal.span {(a i : R)} : Ideal R) : Set R)) ∧
      ∀ i, ∃ v : R →+* DualNumber (ResidueField R),
        (∀ r, (v r).fst = residue R r) ∧ (v (a i)).snd ≠ 0 ∧
          ∀ j, i ≠ j → (v (a j)).snd = 0

theorem strictCrossings_of_nodeParameters {V : Scheme.{u}} [IsLocallyNoetherian V]
    {D : V.IdealSheafData} [IsReduced D.subscheme] (h : HasNodeParameters D) :
    IsStrictNormalCrossingsDivisor D := by
  have localEquation (z : V) (hz : z ∈ D.support) :
      let R := V.presheaf.stalk z
      IsRegularLocalRing R ∧ ∃ (rs : List R) (n : ℕ),
        IsSystemOfParameters rs ∧ Ideal.ofList rs = maximalIdeal R ∧
        1 ≤ n ∧ n ≤ rs.length ∧ AlgebraicGeometry.IdealSheafData.stalk D z =
          Ideal.span {(rs.take n).prod} := by
    obtain ⟨hreg, n, hn, a, hunion, htests⟩ := h z hz
    let _ := hreg
    choose v hpoint hsmooth hothers using htests
    have hD := NodeDiscriminant.reduced_union_eq_product a v hpoint hothers hsmooth _
      (stalk_radical D z hz) hunion
    have hi := NodeDiscriminant.independent_of_separate_smoothings a v hpoint hothers hsmooth
    obtain ⟨tail, hlist⟩ := NodeDiscriminant.extend_parameters a hi
    refine ⟨hreg, _, n, hlist.isSystemOfParameters, hlist.1, hn, ?_, ?_⟩
    · simp
    · simpa only [List.take_left' List.length_ofFn] using hD
  refine ⟨isEffectiveCartierDivisor_of_stalk_isPrincipal_nonZeroDivisor D ?_, ?_⟩
  · intro z hz
    obtain ⟨hreg, rs, n, hp, hgen, _, _, heq⟩ := localEquation z hz
    let _ := hreg
    exact ⟨_, IsRegularLocalRing.mem_nonZeroDivisors_prod_take_of_ofList_eq_maximalIdeal hp hgen n,
      heq⟩
  · intro y
    have hz : D.subschemeι y ∈ D.support := (Scheme.IdealSheafData.range_subschemeι (I := D)).le ⟨y, rfl⟩
    obtain ⟨hreg, rs, n, hp, hgen, hpos, hle, heq⟩ := localEquation _ hz
    obtain ⟨V, hy⟩ := exists_affineOpens_mem (D.subschemeι y)
    have hker := AlgebraicGeometry.stalk_ker_eq_of_affine_target D.subschemeι y V.1 V.2 hy
    rw [Scheme.IdealSheafData.ker_subschemeι] at hker
    exact ⟨hreg, rs, n, hp, hgen, hpos, hle, hker.symm.trans heq⟩

/-- Descend the chart calculation, including the effective Cartier condition. -/
theorem crossings_of_nodeCharts {U : Scheme.{u}} [IsLocallyNoetherian U]
    (D : U.IdealSheafData) [IsReduced D.subscheme]
    (h : ∀ y : D.subscheme, ∃ (V : Scheme.{u}) (p : V ⟶ U),
      Etale p ∧ D.subschemeι y ∈ Set.range p ∧ HasNodeParameters (D.comap p)) :
    IsNormalCrossingsDivisor D := by
  apply isNormalCrossingsDivisor_of_forall_etaleChart D
  intro y
  obtain ⟨V, p, het, hq, hparams⟩ := h y
  let _ := het
  let _ : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian p
  let _ := D.isReduced_subscheme_comap_of_smooth p inferInstance
  exact ⟨V, p, inferInstance, het, hq, strictCrossings_of_nodeParameters hparams⟩

end Crossings

section FiniteNormalization

open Stacks.Divisors

/-- A reduced scheme mapping onto the support of a reduced divisor factors
through that divisor. In particular a finite node incidence supplies its own
map to the boundary subscheme. -/
theorem incidence_kernel {U N : Scheme.{u}} (D : U.IdealSheafData) [IsReduced D.subscheme]
    (n : N ⟶ U) [IsReduced N] (hs : Set.range n = D.support) : n.ker = D := by
  rw [n.ker_eq_vanishingIdeal_closure_range, ← Scheme.IdealSheafData.ker_subschemeι D,
    D.subschemeι.ker_eq_vanishingIdeal_closure_range]
  rw [hs, Scheme.IdealSheafData.range_subschemeι]

/-- The factorization into the reduced boundary, with the map to the ambient
scheme specified. -/
def incidenceToDivisor {U N : Scheme.{u}} (D : U.IdealSheafData) [IsReduced D.subscheme]
    (n : N ⟶ U) [IsReduced N] (hs : Set.range n = D.support) : N ⟶ D.subscheme :=
  IsClosedImmersion.lift D.subschemeι n
    ((Scheme.IdealSheafData.ker_subschemeι D).trans (incidence_kernel D n hs).symm).le

@[reassoc (attr := simp)] theorem incidenceToDivisor_comp {U N : Scheme.{u}}
    (D : U.IdealSheafData) [IsReduced D.subscheme] (n : N ⟶ U) [IsReduced N]
    (hs : Set.range n = D.support) : incidenceToDivisor D n hs ≫ D.subschemeι = n :=
  IsClosedImmersion.lift_fac _ _ _

/-- For a finite morphism onto a reduced divisor, normality of the source
and birationality over the divisor identify the **scheme** of branches. The
isomorphism is over the divisor before forming any geometric fibre. -/
theorem incidence_is_normalization {U N : Scheme.{u}} [IsLocallyNoetherian U]
    (D : U.IdealSheafData) [IsReduced D.subscheme] (n : N ⟶ U) [IsFinite n] [IsNormal N]
    (hs : Set.range n = D.support) (hb : IsBirational (incidenceToDivisor D n hs)) :
    ∃ e : N ≅ divisorNormalizationScheme D, e.hom ≫ divisorNormalization D =
        incidenceToDivisor D n hs := by
  let α := incidenceToDivisor D n hs
  let _ : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  let _ : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian n
  have : IsFinite (α ≫ D.subschemeι) := by rw [incidenceToDivisor_comp]; infer_instance
  let _ : IsFinite α := MorphismProperty.of_postcomp (W := @IsFinite) (W' := @IsSeparated) α D.subschemeι inferInstance this
  obtain ⟨hN, j, e, hj, he⟩ := exists_normalizationFactorization_of_isIntegralHom_of_isBirational
    (finite_irreducibleComponents_of_isCompact D.subscheme) α
    (fun V hV => finite_irreducibleComponents_of_isCompact N (α ⁻¹ᵁ V) (α.isCompact_preimage hV)) hb
  let _ := N.isIso_normalization_of_isNormal hN
  let iso := e ≪≫ asIso (N.normalization hN)
  have h : iso.hom ≫ α = divisorNormalization D :=
    (congrArg (· ≫ α) he).trans hj
  exact ⟨iso.symm, (Iso.inv_comp_eq iso).mpr h.symm⟩

/-- On any étale chart, identifying the finite incidence birationally with
the reduced boundary yields its cartesian identification with the
normalization on the original atlas. -/
theorem incidence_pullback_normalization {U V N : Scheme.{u}} [IsLocallyNoetherian U]
    [IsLocallyNoetherian V] (D : U.IdealSheafData) (p : V ⟶ U) [Etale p]
    [IsReduced (D.comap p).subscheme] (n : N ⟶ V) [IsFinite n] [IsNormal N]
    (hs : Set.range n = (D.comap p).support) (hb : IsBirational (incidenceToDivisor (D.comap p) n hs)) :
    ∃ j : N ⟶ divisorNormalizationScheme D,
      IsPullback j n (divisorNormalization D ≫ D.subschemeι) p := by
  obtain ⟨e, he⟩ := incidence_is_normalization (D.comap p) n hs hb
  have sq := ((isPullback_comapNormalizationMap p D).flip.paste_horiz
    (isPullback_comapSubschemeMap p D)).flip
  have hn : e.hom ≫ divisorNormalization (D.comap p) ≫ (D.comap p).subschemeι = n := by
    rw [← Category.assoc, he, incidenceToDivisor_comp]
  refine ⟨e.hom ≫ comapNormalizationMap p D, ?_⟩
  refine IsPullback.of_iso_pullback ⟨?_⟩ (e ≪≫ sq.isoPullback) ?_ ?_
  · rw [Category.assoc, sq.w, ← Category.assoc, hn]
  · exact (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) sq.isoPullback_hom_fst)
  · exact ((Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) sq.isoPullback_hom_snd)).trans hn

/-- On an étale chart with normal node incidence, a morphism to the
normalization is determined by its composite to the ambient scheme.
This gives compatibility of the branch assignment on refinements. -/
theorem normalizedBranchMap_unique {U V N : Scheme.{u}} [IsLocallyNoetherian U]
    (D : U.IdealSheafData) (p : V ⟶ U) [Etale p] (n : N ⟶ V) [IsNormal N]
    {j : N ⟶ divisorNormalizationScheme D}
    (sq : IsPullback j n (divisorNormalization D ≫ D.subschemeι) p)
    {a : N ⟶ divisorNormalizationScheme D}
    (wa : a ≫ divisorNormalization D ≫ D.subschemeι = n ≫ p) : a = j := by
  let _ : Etale j := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
  let h := divisorNormalization D
  have generic (η : genericPoints N) : (j ≫ h) η.1 ∈ genericPoints D.subscheme := by
    exact Scheme.normalization_mem_genericPoints _ _ (j.mem_genericPoints_of_flat η.2)
  apply (Scheme.existsUnique_lift_normalization _ (j ≫ h) generic).unique _ rfl
  apply (cancel_mono D.subschemeι).mp
  exact (Category.assoc _ _ _).trans (wa.trans (sq.w.symm.trans (Category.assoc _ _ _).symm))

/-- A one-dimensional curve has a component in its normalization. -/
theorem positive_normalization_components {C : Scheme} [IsLocallyNoetherian C]
    {n : ℕ} (e : Fin n ≃ ↥(irreducibleComponents (C.normalizationScheme
      (finite_irreducibleComponents_of_isCompact C)))) (hdim : topologicalKrullDim C = 1) :
    0 < n := by
  have hC : Nonempty C := not_isEmpty_iff.mp fun h => by
    have hbot := (topologicalKrullDim_eq_bot_iff_isEmpty C).2 h
    rw [hdim] at hbot
    exact (by decide : (1 : WithBot ℕ∞) ≠ ⊥) hbot
  obtain ⟨q⟩ := hC
  obtain ⟨z, _⟩ := (C.normalization (finite_irreducibleComponents_of_isCompact C)).surjective q
  exact (e.symm ⟨_, irreducibleComponent_mem_irreducibleComponents z⟩).pos

section RegularSheets

open IsLocalRing

/-- At a chosen point of the incidence, an étale sheet is a closed
hypersurface on the base chart. The marked node has a nonzero smoothing
direction in its equation. Different points may use different charts. -/
def HasSmoothableSheets {N U : Scheme.{u}} (n : N ⟶ U) : Prop :=
  ∀ q : N, ∃ (V : Scheme.{u}) (p : V ⟶ U), Etale p ∧
    ∃ (W : (pullback n p).Opens) (z : W),
      (W.ι ≫ pullback.fst n p) z = q ∧
      let s := W.ι ≫ pullback.snd n p
      let R := V.presheaf.stalk (s z)
      IsClosedImmersion s ∧ IsRegularLocalRing R ∧
        ∃ (a : maximalIdeal R), RingHom.ker (s.stalkMap z).hom = Ideal.span {(a : R)} ∧
          ∃ w : R →+* DualNumber (ResidueField R),
            (∀ r, (w r).fst = residue R r) ∧ (w a).snd ≠ 0

/-- The total node incidence is normal if each of its marked sheets has a
nonzero smoothing direction on a regular base. This descent works at the
self-intersection of a global component as well. -/
theorem normal_of_smoothable_sheets {N U : Scheme.{u}} [IsLocallyNoetherian N]
    {n : N ⟶ U} (h : HasSmoothableSheets n) : IsNormal N := by
  rw [isNormal_iff_stalk_normal]
  intro q
  obtain ⟨V, p, he, W, z, hz, hc, hreg, a, ha, w, hw, hn⟩ := h q
  subst q
  let s := W.ι ≫ pullback.snd n p
  let b := W.ι ≫ pullback.fst n p
  let R := V.presheaf.stalk (s z)
  let _ : IsClosedImmersion s := hc
  let _ : IsRegularLocalRing R := hreg
  let t : Fin 1 → maximalIdeal R := fun _ => a
  have hi := NodeDiscriminant.independent_of_separate_smoothings t (fun _ => w)
    (fun _ => hw) (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => hn)
  let _ : IsRegularLocalRing (R ⧸ Ideal.span {(a : R)}) := NodeDiscriminant.regular_branch t hi 0
  let e := (Ideal.quotEquivOfEq ha.symm).trans
    (RingHom.quotientKerEquivOfSurjective (s.stalkMap_surjective z))
  let _ : IsRegularLocalRing (W.toScheme.presheaf.stalk z) := IsRegularLocalRing.of_ringEquiv e
  let φ := (b.stalkMap z).hom
  let _ := φ.toAlgebra
  let _ : IsLocalHom (algebraMap (N.presheaf.stalk (b z)) (W.toScheme.presheaf.stalk z)) := b.toLRSHom.prop z
  let _ : Module.Flat (N.presheaf.stalk (b z)) (W.toScheme.presheaf.stalk z) := Flat.stalkMap b z
  let _ : IsRegularLocalRing (N.presheaf.stalk (b z)) :=
    IsRegularLocalRing.of_flat_of_isLocalHom (W.toScheme.presheaf.stalk z)
  let _ : IsDomain (N.presheaf.stalk (b z)) := IsRegularLocalRing.isDomain _
  let _ : UniqueFactorizationMonoid (N.presheaf.stalk (b z)) := IsRegularLocalRing.uniqueFactorizationMonoid _
  exact ⟨inferInstance, inferInstance⟩
end RegularSheets

/-- A finite unramified surjection onto a reduced scheme is an isomorphism
when every geometric point has at most one lift. This applies to the
one-node open of the boundary, over arbitrary residue fields. -/
theorem isIso_of_single_geometric_branch {X Y : Scheme.{u}} [IsReduced Y] (f : X ⟶ Y)
    [IsFinite f] [Unramified f] [Surjective f]
    (one : ∀ (k : Type u) [Field k] [IsAlgClosed k],
      Function.Injective (fun s : Spec (.of k) ⟶ X => s ≫ f)) : IsIso f := by
  have fieldTest (k : Type u) [Field k] :
      Function.Injective (fun s : Spec (.of k) ⟶ X => s ≫ f) := by
    let e := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
    let _ : Surjective e := ⟨fun z => ⟨default, Subsingleton.elim _ z⟩⟩
    let _ : Epi e := Flat.epi_of_flat_of_surjective _
    intro a b h
    apply (cancel_epi e).mp
    apply one (AlgebraicClosure k)
    exact (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) h).trans (Category.assoc _ _ _).symm)
  have hui : UniversallyInjective f := ((tfae_universallyInjective f).out 1 2).mpr fieldTest
  let _ : Epi (pullback.diagonal f).base := (TopCat.epi_iff_surjective _).mpr
    ((UniversallyInjective.iff_diagonal f).mp hui).1
  have hδ : IsIso (pullback.diagonal f) := (isIso_iff_isOpenImmersion_and_epi_base _).mpr
    ⟨inferInstance, inferInstance⟩
  let _ : IsClosedImmersion f := (IsClosedImmersion.iff_isFinite_and_mono f).mpr
    ⟨inferInstance, (pullback.isIso_diagonal_iff f).mp hδ⟩
  exact isIso_of_isClosedImmersion_of_surjective f

/-- The geometric one-node open suffices for birationality if it meets the
generic points of the boundary and of the node incidence. -/
theorem birational_of_generic_single_node {X Y : Scheme.{u}} [IsReduced Y] (f : X ⟶ Y)
    [IsFinite f] [Unramified f] [Surjective f] (O : Y.Opens)
    (source : ∀ x ∈ genericPoints X, f x ∈ O) (target : ∀ y ∈ genericPoints Y, y ∈ O)
    (one : ∀ (k : Type u) [Field k] [IsAlgClosed k],
      Function.Injective (fun s : Spec (.of k) ⟶ (f ⁻¹ᵁ O).toScheme => s ≫ (f ∣_ O))) :
    IsBirational f := by
  let _ : Unramified (f ∣_ O) := MorphismProperty.of_isPullback (P := @Unramified)
    (isPullback_morphismRestrict f O).flip inferInstance
  let _ : Surjective (f ∣_ O) := MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_morphismRestrict f O).flip inferInstance
  exact isBirational_of_isIso_morphismRestrict f O (isIso_of_single_geometric_branch (f ∣_ O) one) source target

/-- Over this open the number of geometric nodes is precisely one. Both
generic point conditions are needed when the boundary is reducible. -/
def HasGenericSingleNode {N D : Scheme.{u}} (a : N ⟶ D) : Prop :=
  ∃ O : D.Opens, (∀ x ∈ genericPoints N, a x ∈ O) ∧ (∀ y ∈ genericPoints D, y ∈ O) ∧
    ∀ (k : Type u) [Field k] [IsAlgClosed k],
      Function.Injective (fun s : Spec (.of k) ⟶ (a ⁻¹ᵁ O).toScheme => s ≫ (a ∣_ O))

theorem birational_incidenceToDivisor {N V : Scheme.{u}} (D : V.IdealSheafData)
    [IsReduced D.subscheme] [IsReduced N] (n : N ⟶ V) [IsFinite n] [Unramified n]
    (hs : Set.range n = D.support) (hg : HasGenericSingleNode (incidenceToDivisor D n hs)) :
    IsBirational (incidenceToDivisor D n hs) := by
  let a := incidenceToDivisor D n hs
  have sq : IsPullback (𝟙 N) a n D.subschemeι :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp n).trans (incidenceToDivisor_comp D n hs).symm⟩
  let _ : IsFinite a := MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
  let _ : Unramified a := MorphismProperty.of_isPullback (P := @Unramified) sq inferInstance
  let _ : Surjective a := by
    constructor
    intro y
    have hy : D.subschemeι y ∈ Set.range n := by
      rw [hs, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y, rfl⟩
    obtain ⟨q, hq⟩ := hy
    refine ⟨q, D.subschemeι.isClosedEmbedding.injective ?_⟩
    change (a ≫ D.subschemeι) q = D.subschemeι y
    rw [incidenceToDivisor_comp, hq]
  obtain ⟨O, hN, hD, ho⟩ := hg
  exact birational_of_generic_single_node a O hN hD ho

end FiniteNormalization

section NormalizedModel

open NodeDiscriminant IsLocalRing Stacks.Divisors

/-- On an affine chart of a reduced divisor with an independent node-product
equation, the actual scheme normalization used by `BoundaryComplex` is the
spectrum of the product of the node sheets. The equality is over the divisor. -/
theorem normalization_on_node_product {X : Scheme.{u}} [IsReduced X] [IsLocallyNoetherian X]
    {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (t : Fin n → maximalIdeal R)
    (tests : Fin n → R →+* DualNumber (ResidueField R))
    (pointed : ∀ i r, (tests i r).fst = residue R r)
    (persists : ∀ i j, i ≠ j → (tests i (t j)).snd = 0)
    (smooths : ∀ i, (tests i (t i)).snd ≠ 0)
    (U : X.Opens) (e : Spec (.of (UnionRing (fun i => (t i : R)))) ≅ U.toScheme) :
    let a := fun i => (t i : R)
    let ν := X.normalization (finite_irreducibleComponents_of_isCompact X)
    ∃ N : (ν ⁻¹ᵁ U).toScheme ≅ Spec (.of (SheetRing a)),
      N.hom ≫ Spec.map (CommRingCat.ofHom (restrictToSheets a)) = (ν ∣_ U) ≫ e.inv := by
  let a := fun i => (t i : R)
  let A := UnionRing a
  let F := SheetFractions a
  let E := SheetRing a
  let _ : Algebra A E := (restrictToSheets a).toAlgebra
  let _ : Algebra A F := (toSheetFractions a).toAlgebra
  let _ : IsScalarTower A E F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨hF, hE⟩ := normalization_of_node_tests t tests pointed persists smooths
  let _ : IsFractionRing A F := hF
  let _ : IsIntegralClosure E A F := hE
  let f := IsLocalization.algEquiv (nonZeroDivisors A) F (FractionRing A)
  let g : E ≃ₐ[A] integralClosure A (FractionRing A) :=
    (IsIntegralClosure.equiv A E F (integralClosure A F)).trans f.mapIntegralClosure
  let j := Scheme.Spec.mapIso g.toRingEquiv.toCommRingCatIso.op
  have hj : j.hom ≫ Spec.map (CommRingCat.ofHom (restrictToSheets a)) =
      Spec.map (CommRingCat.ofHom (algebraMap A (integralClosure A (FractionRing A)))) := by
    change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun h => Spec.map (CommRingCat.ofHom h)) g.toAlgHom.comp_algebraMap
  refine ⟨preimageNormalizationIsoSpecIntegralClosure
    (finite_irreducibleComponents_of_isCompact X) U e ≪≫ j, ?_⟩
  rw [Iso.trans_hom, Category.assoc, hj]
  exact preimageNormalizationIsoSpecIntegralClosure_hom_comp _ _ _

/-- The total ring of fractions of a reduced ring with finitely many minimal
primes, in exactly the residue-field presentation used by scheme normalization. -/
theorem fractions_at_minimal_primes (C : Type u) [CommRing C] [IsReduced C]
    (h : (minimalPrimes C).Finite) : IsFractionRing C (minimalPrimes.residueFieldProduct C) := by
  let _ : (p : minimalPrimes C) → Algebra C (FractionRing (C ⧸ (p : Ideal C))) :=
    fun p => ((algebraMap (C ⧸ (p : Ideal C)) (FractionRing (C ⧸ (p : Ideal C)))).comp
      (Ideal.Quotient.mk (p : Ideal C))).toAlgebra
  obtain ⟨e⟩ := minimalPrimes.totalFractionRing_algEquiv_pi_fractionRing_quotient h
  let f : (∀ p : minimalPrimes C, FractionRing (C ⧸ (p : Ideal C))) ≃ₐ[C]
      minimalPrimes.residueFieldProduct C := AlgEquiv.piCongrRight fun p => by
    let l : FractionRing (C ⧸ (p : Ideal C)) ≃ₐ[C ⧸ (p : Ideal C)] (p : Ideal C).ResidueField :=
      IsLocalization.algEquiv (nonZeroDivisors (C ⧸ (p : Ideal C))) _ _
    exact AlgEquiv.ofRingEquiv (f := l.toRingEquiv) (fun x => l.commutes (Ideal.Quotient.mk _ x))
  exact IsLocalization.isLocalization_of_algEquiv _ (e.trans f)

/-- A presentation of the stalk of a closed subscheme by its actual ideal in
the ambient local ring, with the compatibility on elements of that ring. -/
theorem stalk_quotient_by_equation {V : Scheme.{u}} (D : V.IdealSheafData) (y : D.subscheme)
    (J : Ideal (V.presheaf.stalk (D.subschemeι y)))
    (hJ : AlgebraicGeometry.IdealSheafData.stalk D (D.subschemeι y) = J) :
    ∃ e : (V.presheaf.stalk (D.subschemeι y) ⧸ J) ≃+* D.subscheme.presheaf.stalk y,
      ∀ r, e (Ideal.Quotient.mk J r) = D.subschemeι.stalkMap y r := by
  obtain ⟨U, hy⟩ := exists_affineOpens_mem (D.subschemeι y)
  have hker := AlgebraicGeometry.stalk_ker_eq_of_affine_target D.subschemeι y U.1 U.2 hy
  rw [Scheme.IdealSheafData.ker_subschemeι, hJ] at hker
  refine ⟨(Ideal.quotEquivOfEq hker).trans
    (RingHom.quotientKerEquivOfSurjective (D.subschemeι.stalkMap_surjective y)), ?_⟩
  intro r
  simp only [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- The normalization over the entire local scheme of a boundary point, with
its map to the ambient local scheme. Here the equations and their smoothing
tests live in the actual atlas stalk; an affine-open presentation is unnecessary. -/
theorem normalization_at_node_product {V : Scheme.{u}} [IsLocallyNoetherian V]
    (D : V.IdealSheafData) [IsReduced D.subscheme] (y : D.subscheme)
    (hreg : IsRegularLocalRing (V.presheaf.stalk (D.subschemeι y)))
    {n : ℕ} (t : Fin n → maximalIdeal (V.presheaf.stalk (D.subschemeι y)))
    (tests : Fin n → (V.presheaf.stalk (D.subschemeι y)) →+*
      DualNumber (ResidueField (V.presheaf.stalk (D.subschemeι y))))
    (pointed : ∀ i r, (tests i r).fst = residue _ r)
    (persists : ∀ i j, i ≠ j → (tests i (t j)).snd = 0)
    (smooths : ∀ i, (tests i (t i)).snd ≠ 0)
    (equation : AlgebraicGeometry.IdealSheafData.stalk D (D.subschemeι y) =
      Ideal.span {(List.ofFn (fun i => (t i : V.presheaf.stalk (D.subschemeι y)))).prod}) :
    let R := V.presheaf.stalk (D.subschemeι y)
    let a := fun i => (t i : R)
    letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
    let ν := D.subscheme.normalization (finite_irreducibleComponents_of_isCompact D.subscheme)
    ∃ e : pullback ν (D.subscheme.fromSpecStalk y) ≅ Spec (.of (SheetRing a)),
      e.hom ≫ Spec.map (CommRingCat.ofHom ((restrictToSheets a).comp (Ideal.Quotient.mk _))) =
        pullback.snd ν (D.subscheme.fromSpecStalk y) ≫ Spec.map (D.subschemeι.stalkMap y) := by
  let _ : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  let R := V.presheaf.stalk (D.subschemeι y)
  let a := fun i => (t i : R)
  let A := UnionRing a
  let C := D.subscheme.presheaf.stalk y
  let F := SheetFractions a
  let E := SheetRing a
  let L := minimalPrimes.residueFieldProduct C
  let _ : Algebra A E := (restrictToSheets a).toAlgebra
  let _ : Algebra A F := (toSheetFractions a).toAlgebra
  let _ : IsScalarTower A E F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨hF, hE⟩ := normalization_of_node_tests t tests pointed persists smooths
  let _ : IsFractionRing A F := hF
  let _ : IsIntegralClosure E A F := hE
  let _ : IsFractionRing C L := fractions_at_minimal_primes C (minimalPrimes.finite_of_isNoetherianRing C)
  obtain ⟨b, hb⟩ := stalk_quotient_by_equation D y _ equation
  let _ : Algebra A L := ((algebraMap C L).comp b.toRingHom).toAlgebra
  let l : F ≃+* L := IsFractionRing.ringEquivOfRingEquiv b
  let lf : F ≃ₐ[A] L := AlgEquiv.ofRingEquiv (f := l) fun x =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap b x
  let u : E ≃ₐ[A] integralClosure A L :=
    (IsIntegralClosure.equiv A E F (integralClosure A F)).trans lf.mapIntegralClosure
  let changeBase := integralClosureRingEquivOfBaseRingEquiv (S := L) b rfl
  let w : E ≃+* integralClosure C L := u.toRingEquiv.trans changeBase.symm
  have hw (r : R) : w (restrictToSheets a (Ideal.Quotient.mk _ r)) =
      algebraMap C (integralClosure C L) (D.subschemeι.stalkMap y r) := by
    rw [← hb r]
    let x : A := Ideal.Quotient.mk _ r
    change changeBase.symm (u (algebraMap A E x)) = _
    rw [u.commutes]
    rfl
  let j := Scheme.Spec.mapIso w.toCommRingCatIso.op
  have hj : j.hom ≫ Spec.map (CommRingCat.ofHom ((restrictToSheets a).comp (Ideal.Quotient.mk _))) =
      Spec.map (CommRingCat.ofHom (algebraMap C (integralClosure C L))) ≫
        Spec.map (D.subschemeι.stalkMap y) := by
    rw [← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom w.toRingHom) ≫ _ = _
    rw [← Spec.map_comp]
    exact congrArg (fun f : R →+* integralClosure C L => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext hw)
  obtain ⟨i, hi⟩ := exists_iso_pullback_normalization_fromSpecStalk D.subscheme
    (finite_irreducibleComponents_of_isCompact D.subscheme) y
  refine ⟨i ≪≫ j, ?_⟩
  rw [Iso.trans_hom, Category.assoc, hj, ← Category.assoc, hi]

/-- Full faithfulness of affine spectrum, retaining the chosen base map. -/
def affinePointsOver {R E k : Type u} [CommRing R] [CommRing E] [Field k]
    (a : R →+* E) (p : R →+* k) :
    {q : E →+* k // q.comp a = p} ≃
      {s : Spec (.of k) ⟶ Spec (.of E) //
        s ≫ Spec.map (CommRingCat.ofHom a) = Spec.map (CommRingCat.ofHom p)} := by
  let send (q : {q : E →+* k // q.comp a = p}) :
      {s : Spec (.of k) ⟶ Spec (.of E) //
        s ≫ Spec.map (CommRingCat.ofHom a) = Spec.map (CommRingCat.ofHom p)} :=
    ⟨Spec.map (CommRingCat.ofHom q.val), by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, q.property]⟩
  apply Equiv.ofBijective send
  constructor
  · intro q q' h
    exact Subtype.ext (congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg Subtype.val h)))
  · rintro ⟨s, hs⟩
    obtain ⟨q, rfl : Spec.map q = s⟩ := Spec.homEquiv.symm.surjective s
    rw [← Spec.map_comp, Spec.map_injective.eq_iff] at hs
    exact ⟨⟨q.hom, congrArg CommRingCat.Hom.hom hs⟩, rfl⟩

/-- Transport lifts of a fixed point through a cartesian square, when the
model is presented over a larger ambient scheme by composing with a monomorphism. -/
def liftsInModel {N U V W Y T : Scheme.{u}} (ν : N ⟶ U) (p : V ⟶ U) (v : V ⟶ W) [Mono v]
    (q : Y ⟶ W) (e : pullback ν p ≅ Y) (he : e.hom ≫ q = pullback.snd ν p ≫ v)
    (x : T ⟶ V) :
    {z : T ⟶ Y // z ≫ q = x ≫ v} ≃ {z : T ⟶ N // z ≫ ν = x ≫ p} := by
  have hf (s : T ⟶ Y) (hs : s ≫ q = x ≫ v) : s ≫ e.inv ≫ pullback.snd ν p = x := by
    apply (cancel_mono v).mp
    rw [Category.assoc, Category.assoc, ← he, Iso.inv_hom_id_assoc, hs]
  refine
    { toFun := fun s => ⟨s.val ≫ e.inv ≫ pullback.fst ν p, ?_⟩
      invFun := fun z => ⟨pullback.lift z.val x z.property ≫ e.hom, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e.inv, ← Category.assoc,
      hf s.val s.property]
  · rw [Category.assoc, he, pullback.lift_snd_assoc]
  · intro s
    apply Subtype.ext
    apply (Iso.eq_comp_inv e).mp
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.assoc]
    · rw [pullback.lift_snd, Category.assoc, hf s.val s.property]
  · intro z
    apply Subtype.ext
    simp only [Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst]

/-- At a field point of the actual normalized boundary, each independent
node parameter gives exactly one branch. This applies to the stalk at a point
of an étale chart and to arbitrary field extensions of the point. -/
def normalizedBranchesAt {V : Scheme.{u}} [IsLocallyNoetherian V]
    (D : V.IdealSheafData) [IsReduced D.subscheme] (y : D.subscheme)
    (hreg : IsRegularLocalRing (V.presheaf.stalk (D.subschemeι y)))
    {n : ℕ} (t : Fin n → maximalIdeal (V.presheaf.stalk (D.subschemeι y)))
    (tests : Fin n → (V.presheaf.stalk (D.subschemeι y)) →+*
      DualNumber (ResidueField (V.presheaf.stalk (D.subschemeι y))))
    (pointed : ∀ i r, (tests i r).fst = residue _ r)
    (persists : ∀ i j, i ≠ j → (tests i (t j)).snd = 0)
    (smooths : ∀ i, (tests i (t i)).snd ≠ 0)
    (equation : AlgebraicGeometry.IdealSheafData.stalk D (D.subschemeι y) =
      Ideal.span {(List.ofFn (fun i => (t i : V.presheaf.stalk (D.subschemeι y)))).prod})
    {k : Type u} [Field k] (ρ : D.subscheme.presheaf.stalk y →+* k)
    (overPoint : ∀ i, ρ (D.subschemeι.stalkMap y (t i)) = 0) :
    letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
    let ν := D.subscheme.normalization (finite_irreducibleComponents_of_isCompact D.subscheme)
    Fin n ≃ {s : Spec (.of k) ⟶ _ // s ≫ ν = Spec.map (CommRingCat.ofHom ρ) ≫ D.subscheme.fromSpecStalk y} := by
  classical
  let _ : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  let a := fun i => (t i : V.presheaf.stalk (D.subschemeι y))
  let f := D.subschemeι.stalkMap y
  letI : IsClosedImmersion (Spec.map f) := .spec_of_surjective _ (D.subschemeι.stalkMap_surjective y)
  have monoOfClosed {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] : Mono i :=
    inferInstance
  letI : Mono (Spec.map f) := monoOfClosed _
  let H := normalization_at_node_product D y hreg t tests pointed persists smooths equation
  let e := Classical.choose H
  let q := (restrictToSheets a).comp (Ideal.Quotient.mk _)
  let z := sheetPointsEquiv a (ρ.comp f.hom) overPoint
  let p := Spec.map (CommRingCat.ofHom ρ)
  let ν := D.subscheme.normalization (finite_irreducibleComponents_of_isCompact D.subscheme)
  have hcomp : Spec.map (CommRingCat.ofHom (ρ.comp f.hom)) = p ≫ Spec.map f := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom]
  have eqv : {m : Spec (.of k) ⟶ Spec (.of (SheetRing a)) //
      m ≫ Spec.map (CommRingCat.ofHom q) = Spec.map (CommRingCat.ofHom (ρ.comp f.hom))} ≃
      {m : Spec (.of k) ⟶ _ // m ≫ ν = p ≫ D.subscheme.fromSpecStalk y} := by
    rw [hcomp]
    exact liftsInModel ν (D.subscheme.fromSpecStalk y) (Spec.map f)
      (Spec.map (CommRingCat.ofHom q)) e (Classical.choose_spec H) p
  exact z.trans ((affinePointsOver q (ρ.comp f.hom)).trans eqv)

end NormalizedModel

section FiniteTuples

/-- Forget the first branch. The fibre power with one more label is the
ordinary pullback of the preceding power along the branch morphism. -/
theorem tuplePower_succ {N U : Scheme.{u}} (ν : N ⟶ U) (n : ℕ) :
    let F := fun _ : Fin n => ν
    let G := fun _ : Fin (n + 1) => ν
    Nonempty (widePullback U (fun _ : Fin (n + 1) => N) G ≅
      pullback ν (WidePullback.base F)) := by
  let F := fun _ : Fin n => ν
  let G := fun _ : Fin (n + 1) => ν
  let b := WidePullback.base F
  let rest := WidePullback.lift (arrows := F) (WidePullback.base G)
    (fun i : Fin n => WidePullback.π G i.succ) (fun _ => WidePullback.π_arrow _ _)
  let splitMap : widePullback U _ G ⟶ pullback ν b := pullback.lift (WidePullback.π G 0) rest (by
    simpa only [rest, b, WidePullback.lift_base] using WidePullback.π_arrow G 0)
  let parts : Fin (n+1) → (pullback ν b ⟶ N) := Fin.cases (pullback.fst ν b)
    (fun i => pullback.snd ν b ≫ WidePullback.π F i)
  have hparts (i : Fin (n+1)) : parts i ≫ ν = pullback.snd ν b ≫ b := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact pullback.condition
    · exact Category.assoc _ _ _ |>.trans (congrArg (pullback.snd ν b ≫ ·) (WidePullback.π_arrow F j))
  let back := WidePullback.lift (arrows := G) (pullback.snd ν b ≫ b) parts hparts
  change Nonempty (widePullback U _ G ≅ pullback ν b)
  refine ⟨⟨splitMap, back, ?_, ?_⟩⟩
  · apply WidePullback.hom_ext
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [splitMap, back, parts, b, F, G]
      · simp [splitMap, back, parts, rest, b, F, G]
    · simp [splitMap, back, rest, b, F, G]
  · apply pullback.hom_ext
    · simp [splitMap, back, parts, b, F, G]
    · apply WidePullback.hom_ext
      · intro j
        simp [splitMap, rest, back, parts, b, F, G]
      · simp [splitMap, rest, back, b, F, G]

/-- Finite branch powers lie in the same size bound as their two input
schemes. This includes the zero-label power, which is the ambient scheme. -/
theorem size_tuplePower_lt {N U : Scheme.{u}} (ν : N ⟶ U) {κ : Cardinal.{u}}
    (hN : N.size < κ) (hU : U.size < κ) (n : ℕ) :
    (widePullback U (fun _ : Fin n => N) (fun _ => ν)).size < κ := by
  induction n with
  | zero =>
    let F := fun _ : Fin 0 => ν
    let back := WidePullback.lift (arrows := F) (𝟙 U) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    let e : widePullback U _ F ≅ U :=
      { hom := WidePullback.base F
        inv := back
        hom_inv_id := WidePullback.hom_ext F _ _ (fun i => i.elim0) (by simp [back])
        inv_hom_id := WidePullback.lift_base F _ _ _ }
    exact (Scheme.size_congr e).trans_lt hU
  | succ n ih =>
    exact (Scheme.size_congr (tuplePower_succ ν n).some).trans_lt
      (Scheme.size_pullback_lt ν _ hN ih)

end FiniteTuples

/-- Lift a geometric point through a finite-type chart covering its image.
No enlargement of the algebraically closed field is necessary. -/
theorem lift_geometricPoint_of_mem_range {U V : Scheme.{u}} (p : V ⟶ U) [LocallyOfFiniteType p]
    {k : Type u} [Field k] [IsAlgClosed k] (a : Spec (.of k) ⟶ U)
    (ha : a default ∈ Set.range p) : ∃ v : Spec (.of k) ⟶ V, v ≫ p = a := by
  let T := pullback p a
  let l := pullback.snd p a
  have hl : default ∈ Set.range l := by rwa [Scheme.Pullback.range_snd]
  obtain ⟨x, _⟩ := hl
  let _ : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace l
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints (Z := Set.univ) ⟨x, trivial⟩ isOpen_univ.isLocallyClosed
  let v := pointOfClosedPoint l y hy
  refine ⟨v ≫ pullback.fst p a, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, show v ≫ pullback.snd p a = 𝟙 _ from pointOfClosedPoint_comp l y hy, Category.id_comp]

section IntrinsicLifting

open Stacks Stacks.NodalEtaleLocalStructure

/-- Intrinsic square-zero lifting test with *no choice of a lift to the
0CBY diagram* as input. At a geometric node, the marked point of the
curve lifts over an arc exactly when the corresponding node does. -/
theorem pointPersists_curve_iff_incidence {C S : Scheme.{u}} {f : C ⟶ S} [LocallyOfFiniteType f]
    {k D : Type u} [Field k] [IsAlgClosed k] [CommRing D] (ρ : D →+* k)
    (hsq : (RingHom.ker ρ)^2 = ⊥)
    (hi : Stacks.Thickenings.IsFirstOrderThickening (Spec.map (CommRingCat.ofHom ρ)))
    (x : Spec (.of k) ⟶ (relativeSingularIdeal f).subscheme) (a : Spec (.of D) ⟶ S)
    (h : Spec.map (CommRingCat.ofHom ρ) ≫ a = x ≫ singularMap f)
    (d : StandardNodalDiagram f ((relativeSingularIdeal f).subschemeι (x default))) :
    PointPersists f (Spec.map (CommRingCat.ofHom ρ)) a (x ≫ (relativeSingularIdeal f).subschemeι) ↔
      PointPersists (singularMap f) (Spec.map (CommRingCat.ofHom ρ)) a x := by
  let N := relativeSingularIdeal f
  let L := N.comap d.toSource
  let n := singularMap f
  let i := Spec.map (CommRingCat.ofHom ρ)
  let e := L.subschemeMap N d.toSource (N.le_map_comap d.toSource)
  have sq := isPullback_comap_subschemeι N d.toSource
  let _ : Etale e := MorphismProperty.of_isPullback (P := @Etale) sq.flip d.etale_toSource
  let pt := incidenceChartPoint (x default) d
  have hpt : e pt = x default := by
    apply N.subschemeι.isClosedEmbedding.injective
    exact (congrArg (fun m => m pt) sq.w).trans d.pt_mem
  obtain ⟨z, hz⟩ := lift_geometricPoint_of_mem_range e x ⟨pt, hpt⟩
  let c := (z ≫ L.subschemeι) ≫ d.toSource
  have hc : c = x ≫ N.subschemeι := by
    rw [← hz, Category.assoc, sq.w, ← Category.assoc]
  let u := z ≫ L.subschemeι ≫ d.familyU
  have hu : u ≫ d.toBase = i ≫ a := by
    calc
      _ = c ≫ f := by simp only [u, c, Category.assoc, d.comm_left]
      _ = _ := by rw [hc, Category.assoc]; exact h.symm
  let _ := d.etale_toBase
  obtain ⟨v, hv, hvz⟩ := Stacks.Smooth.formallySmoothScheme_of_smooth d.toBase
    (inferInstanceAs (IsAffine (Spec (.of k)))) (inferInstanceAs (IsAffine (Spec (.of D)))) i hi u a hu
  obtain ⟨j, _, hV, hC, iff⟩ := curvePoint_persists_iff_node_persists d ρ hsq hi v z hvz
  have hfirst : (z ≫ j) ≫ pullback.fst n d.toBase = x := by
    apply (cancel_mono N.subschemeι).mp
    calc
      _ = z ≫ j ≫ pullback.fst n d.toBase ≫ N.subschemeι := by simp only [Category.assoc]
      _ = z ≫ L.subschemeι ≫ d.toSource := congrArg (z ≫ ·) hC
      _ = _ := (Category.assoc _ _ _).symm.trans hc
  have hsec : i ≫ v = (z ≫ j) ≫ pullback.snd n d.toBase := by
    rw [Category.assoc, hV]
    exact hvz
  have e₂ := pointPersists_pullback (IsPullback.of_hasPullback n d.toBase) i v (z ≫ j) hsec
  rw [hv, hfirst] at e₂
  change PointPersists f i (v ≫ d.toBase) c ↔
    PointPersists (pullback.snd n d.toBase) i v (z ≫ j) at iff
  rw [hv, hc] at iff
  exact iff.trans e₂

end IntrinsicLifting

/-- Compare two presentations of one fibre. The outer and right squares
are cartesian, and the lift on the base fixes the map on the total schemes. -/
theorem compare_two_fibre_squares {C : Type*} [Category C] {V W F T A U : C}
    {q : V ⟶ F} {m : V ⟶ T} {r : F ⟶ U} {a : T ⟶ U} (sv : IsPullback q m r a)
    {e : W ⟶ F} {h : W ⟶ A} {p : A ⟶ U} (sq : IsPullback e h r p)
    (v : T ⟶ A) (hv : v ≫ p = a) :
    ∃ j : V ⟶ W, j ≫ e = q ∧ IsPullback j m h v := by
  let j := sq.lift q (m ≫ v) (by rw [Category.assoc, hv, sv.w])
  have hj : j ≫ e = q := sq.lift_fst _ _ _
  have hm : j ≫ h = m ≫ v := sq.lift_snd _ _ _
  refine ⟨j, hj, IsPullback.of_right ?_ hm sq⟩
  simpa only [hj, hv] using sv

/-- Recover a cartesian square of actual scheme maps from a comparison in a
category where the schemes are fully faithfully represented. The marking on
the original fibre fixes the top map. -/
theorem represented_fibre_square {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [F.Full] [F.Faithful] {X Z T A B : C} {E : D}
    {f : X ⟶ T} {p : Z ⟶ A} {a : T ⟶ B} {b : A ⟶ B} {h : E ⟶ F.obj B}
    {q : F.obj X ⟶ E} {r : F.obj Z ⟶ E}
    (sx : IsPullback q (F.map f) h (F.map a)) (sz : IsPullback r (F.map p) h (F.map b))
    (v : T ⟶ A) (hv : v ≫ b = a) :
    ∃ j : X ⟶ Z, F.map j ≫ r = q ∧ IsPullback j f p v := by
  obtain ⟨t, ht, st⟩ := compare_two_fibre_squares sx sz (F.map v)
    ((F.map_comp v b).symm.trans (congrArg F.map hv))
  let j := F.preimage t
  have hj : F.map j = t := F.map_preimage t
  refine ⟨j, hj ▸ ht, IsPullback.of_map_of_faithful F ?_⟩
  simpa only [hj] using st


/-- A representative of the lifted family on a scheme chart agrees with
the prescribed marking on the entire special fibre. This also remembers
automorphisms of a fibre whose nodes have the same local equations. -/
theorem represented_marked_fibre_square {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [F.Full] [F.Faithful] {X X' Z T T' A B : C} {E : D}
    {j : X ⟶ X'} {i : T ⟶ T'} {f : X ⟶ T} {p : X' ⟶ T'} {r : Z ⟶ A}
    {q : X ⟶ Z} {x : T ⟶ A} {b : A ⟶ B} {u : T' ⟶ B}
    {h : E ⟶ F.obj B} {e : F.obj Z ⟶ E} {m : F.obj X' ⟶ E}
    (deformed : IsPullback m (F.map p) h (F.map u))
    (chart : IsPullback e (F.map r) h (F.map b))
    (mark : F.map j ≫ m = F.map q ≫ e)
    (hj : j ≫ p = f ≫ i) (hq : q ≫ r = f ≫ x)
    (a : T' ⟶ A) (ha : a ≫ b = u) (hx : i ≫ a = x) :
    ∃ w : X' ⟶ Z, IsPullback w p r a ∧ j ≫ w = q := by
  obtain ⟨w, hw, cart⟩ := represented_fibre_square F deformed chart a ha
  refine ⟨w, cart, F.map_injective (chart.hom_ext ?_ ?_)⟩
  · rw [F.map_comp, Category.assoc, hw, mark]
  · rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (by rw [Category.assoc, cart.w, ← Category.assoc, hj, Category.assoc, hx, hq])


/-- Pull a marked deformation into a specified étale scheme chart. The
residue map on total spaces is fixed before solving the lifting problem. -/
theorem represented_marked_etale_lift {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {D : Type*} [Category D] (F : BigFppfOver B S hS ⥤ D) [F.Full] [F.Faithful]
    {X X' Z T T' A U : BigFppfOver B S hS} {E : D}
    {j : X ⟶ X'} {i : T ⟶ T'} {f : X ⟶ T} {p : X' ⟶ T'} {r : Z ⟶ A}
    {q : X ⟶ Z} {x : T ⟶ A} {b : A ⟶ U} {v : T' ⟶ U}
    {h : E ⟶ F.obj U} {e : F.obj Z ⟶ E} {m : F.obj X' ⟶ E}
    [IsAffine T.left.1] [IsAffine T'.left.1] (hi : Stacks.Thickenings.IsFirstOrderThickening i.left.hom)
    (het : Etale b.left.hom) (liftBase : i ≫ v = x ≫ b)
    (deformed : IsPullback m (F.map p) h (F.map v))
    (chart : IsPullback e (F.map r) h (F.map b))
    (mark : F.map j ≫ m = F.map q ≫ e)
    (hj : j ≫ p = f ≫ i) (hq : q ≫ r = f ≫ x) :
    ∃ (a : T' ⟶ A) (w : X' ⟶ Z), i ≫ a = x ∧ IsPullback w p r a ∧ j ≫ w = q := by
  let L := BigFppfOver.toScheme B S hS
  have hb : x.left.hom ≫ b.left.hom = i.left.hom ≫ v.left.hom := congrArg L.map liftBase.symm
  obtain ⟨a, ha, hx⟩ := Stacks.Smooth.formallySmoothScheme_of_smooth b.left.hom
    (inferInstanceAs (IsAffine T.left.1)) (inferInstanceAs (IsAffine T'.left.1)) i.left.hom hi
    x.left.hom v.left.hom hb
  have w₁ : b.left.hom ≫ U.hom.hom = A.hom.hom := congrArg B.inclusion.map b.w
  have w₂ : v.left.hom ≫ U.hom.hom = T'.hom.hom := congrArg B.inclusion.map v.w
  let a' : T' ⟶ A := Over.homMk (ObjectProperty.homMk a) (ObjectProperty.hom_ext _
    (show a ≫ A.hom.hom = T'.hom.hom by rw [← w₁, ← Category.assoc, ha, w₂]))
  have hav : a' ≫ b = v := L.map_injective ha
  have hax : i ≫ a' = x := L.map_injective hx
  obtain ⟨w, hw, hwj⟩ := represented_marked_fibre_square F deformed chart mark hj hq a' hav hax
  exact ⟨a', w, hax, hw, hwj⟩


/-- Every geometric residue field on a locally finite type scheme chart is
small enough for the big site, even if the whole chart is not quasi-compact. -/
theorem chartPointField_in_site (B : BigFppfSite.{u}) {V S : Scheme.{u}} (hS : B.Contains S)
    (b : V ⟶ S) [LocallyOfFiniteType b] (z : V) :
    B.Contains (Spec (.of (AlgebraicClosure (V.residueField z)))) := by
  obtain ⟨U, hz⟩ := Stacks.Divisors.exists_affineOpens_mem z
  let _ : IsAffine U.val.toScheme := U.property
  have small : B.Contains U.val.toScheme :=
    (Scheme.size_le_of_locallyOfFiniteType (U.val.ι ≫ b)).trans_lt hS
  let x := V.fromSpecResidueField z
  let x' := IsOpenImmersion.lift U.val.ι x (by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    change V.fromSpecResidueField z q ∈ U.val
    rw [Scheme.fromSpecResidueField_apply]
    exact hz)
  have eq : x' ≫ U.val.ι = x := IsOpenImmersion.lift_fac _ _ _
  have : Mono (x' ≫ U.val.ι) := eq ▸ inferInstanceAs (Mono x)
  have : Mono x' := mono_of_mono x' U.val.ι
  have : QuasiCompact x' := quasiCompact_iff_forall_isAffineOpen.mpr fun W _ =>
    (Set.toFinite (x' ⁻¹' (W : Set U.val.toScheme))).isCompact
  exact B.contains_spec_algebraicClosure _ (Scheme.size_lt_of_mono_quasiCompact x' small)

/-- The ground fields chosen at all ordered branch tuples stay in the chosen
big site, including at generic scheme points. -/
theorem tupleField_in_site (B : BigFppfSite.{u}) {U : Scheme.{u}} [IsLocallyNoetherian U]
    (hU : B.Contains U) (D : U.IdealSheafData) (n : ℕ) :
    letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
    let ν := D.subscheme.normalization (finite_irreducibleComponents_of_isCompact D.subscheme) ≫ D.subschemeι
    let W : Scheme.{u} := widePullback U _ (fun _ : Fin n => ν)
    ∀ x : W, B.Contains (Spec (.of (AlgebraicClosure (W.residueField x)))) := by
  let _ : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  let ν := D.subscheme.normalization (finite_irreducibleComponents_of_isCompact D.subscheme) ≫ D.subschemeι
  let W : Scheme.{u} := widePullback U _ (fun _ : Fin n => ν)
  change ∀ x : W, B.Contains (Spec (.of (AlgebraicClosure (W.residueField x))))
  intro x
  apply B.contains_spec_algebraicClosure
  apply Scheme.size_lt_of_mono_quasiCompact ((widePullback U _ (fun _ : Fin n => ν)).fromSpecResidueField x)
  apply size_tuplePower_lt ν (hU := hU)
  exact (Scheme.size_normalizationScheme_le _ (finite_irreducibleComponents_of_isCompact _)).trans_lt
    (Scheme.size_lt_of_isClosedImmersion D.subschemeι hU)



section Lifting

attribute [local implicit_reducible] Functor.Fiber Functor.Fiber.fiberInclusion

variable {C X Y Z : Type*} [Category C] [Category X] [Category Y] [Category Z]

/-- A family over the larger test scheme lifts to the atlas with the specified
identification on its special fibre. Both arrows in the factorization carry
their base morphisms. -/
abbrev LiftsFamiliesAlong (p : X ⥤ C) (q : Y ⥤ C) (F : X ⥤ Y) {U U' : C} (i : U ⟶ U') :=
  ∀ (x : p.Fiber U) (y : q.Fiber U') (a : F.obj x.1 ⟶ y.1), q.IsHomLift i a →
    ∃ (x' : p.Fiber U') (b : x.1 ⟶ x'.1) (c : F.obj x'.1 ⟶ y.1),
      p.IsHomLift i b ∧ q.IsHomLift (𝟙 U') c ∧ F.map b ≫ c = a

/-- Identify the target of an infinitesimal lifting problem with the official
family category without losing the specified marking of the special fibre. -/
theorem liftsFamilies_postcomp {p : X ⥤ C} {q : Y ⥤ C} {r : Z ⥤ C} {F : X ⥤ Y}
    (e : StacksRepresentableCFG.EquivalenceOver q r) {U U' : C} {i : U ⟶ U'}
    (lift : LiftsFamiliesAlong p q F i) :
    LiftsFamiliesAlong p r (F ⋙ e.hom.functor) i := by
  let G := e.hom.functor
  let : G.IsEquivalence := e.toEquivalence.isEquivalence_functor
  intro x z a ha
  let y : q.Fiber U' := ⟨e.inv.functor.obj z.1, (Functor.congr_obj e.inv.w z.1).trans z.2⟩
  let w := e.counitIso.app z.1
  have hv : r.IsHomLift (𝟙 U') w.hom :=
    (congrArg (fun V => r.IsHomLift (𝟙 V) w.hom) z.2).mp (e.isHomLift_counitIso_hom_app z.1)
  have hv' : r.IsHomLift (𝟙 U') w.inv :=
    (congrArg (fun V => r.IsHomLift (𝟙 V) w.inv) z.2).mp (e.isHomLift_counitIso_inv_app z.1)
  let a' : F.obj x.1 ⟶ y.1 := G.preimage (a ≫ w.inv)
  have hmap : G.map a' = a ≫ w.inv := G.map_preimage _
  have ha' : q.IsHomLift i a' := by
    apply (Functor.isHomLift_map_iff_of_comp_eq q r G e.hom.w i a').mp
    rw [hmap]
    exact IsHomLift.comp_lift_id_right r i a w.inv
  obtain ⟨x', b, c, hb, hc, hbc⟩ := lift x y a' ha'
  have hgc : r.IsHomLift (𝟙 U') (G.map c) :=
    (Functor.isHomLift_map_iff_of_comp_eq q r G e.hom.w (𝟙 U') c).mpr hc
  refine ⟨x', b, G.map c ≫ w.hom, hb, IsHomLift.comp_lift_id_right r (𝟙 U') (G.map c) w.hom, ?_⟩
  change G.map (F.map b) ≫ G.map c ≫ w.hom = a
  rw [← Category.assoc, ← Functor.map_comp, hbc, hmap, Category.assoc, w.inv_hom_id]
  exact Category.comp_id a

/-- A change of scheme presentation also preserves pointed lifts. -/
theorem liftsFamilies_precomp {p : X ⥤ C} {q : Y ⥤ C} {r : Z ⥤ C} {G : Y ⥤ Z}
    (e : StacksRepresentableCFG.EquivalenceOver p q) (hG : G ⋙ r = q) {U U' : C} {i : U ⟶ U'}
    (lift : LiftsFamiliesAlong q r G i) :
    LiftsFamiliesAlong p r (e.hom.functor ⋙ G) i := by
  let F := e.hom.functor
  let : F.IsEquivalence := e.toEquivalence.isEquivalence_functor
  intro x z a ha
  let y : q.Fiber U := ⟨F.obj x.1, (Functor.congr_obj e.hom.w x.1).trans x.2⟩
  obtain ⟨y', b, c, hb, hc, hbc⟩ := lift y z a ha
  let x' : p.Fiber U' := ⟨e.inv.functor.obj y'.1, (Functor.congr_obj e.inv.w y'.1).trans y'.2⟩
  let w := e.counitIso.app y'.1
  have hv : q.IsHomLift (𝟙 U') w.hom :=
    (congrArg (fun V => q.IsHomLift (𝟙 V) w.hom) y'.2).mp (e.isHomLift_counitIso_hom_app y'.1)
  have hv' : q.IsHomLift (𝟙 U') w.inv :=
    (congrArg (fun V => q.IsHomLift (𝟙 V) w.inv) y'.2).mp (e.isHomLift_counitIso_inv_app y'.1)
  let b' : x.1 ⟶ x'.1 := F.preimage (b ≫ w.inv)
  have hmap : F.map b' = b ≫ w.inv := F.map_preimage _
  have hb' : p.IsHomLift i b' := by
    apply (Functor.isHomLift_map_iff_of_comp_eq p q F e.hom.w i b').mp
    rw [hmap]
    exact IsHomLift.comp_lift_id_right q i b w.inv
  have hg : r.IsHomLift (𝟙 U') (G.map w.hom) :=
    (Functor.isHomLift_map_iff_of_comp_eq q r G hG (𝟙 U') w.hom).mpr hv
  refine ⟨x', b', G.map w.hom ≫ c, hb', IsHomLift.comp_lift_id_right r (𝟙 U') (G.map w.hom) c, ?_⟩
  change G.map (F.map b') ≫ G.map w.hom ≫ c = a
  rw [← Category.assoc, ← Functor.map_comp, hmap, Category.assoc, w.inv_hom_id]
  exact (congrArg (fun t => G.map t ≫ c) (Category.comp_id b)).trans hbc

/-- The canonical morphism of test objects to the atlas over itself. -/
abbrev toAtlasIdentity {C : Type*} [Category C] {U : C} (x : Over U) : x ⟶ Over.mk (𝟙 U) :=
  Over.homMk x.hom (Category.comp_id _)

/-- A deformation over a new ground scheme, given over the old site, is
classified by the actual universal object on the chosen atlas. The equation
on the special fibre is an equality of arrows, so it preserves its marking. -/
theorem classifiedFamily_of_restrictedLift {C D Y : Type*} [Category C] [Category D] [Category Y]
    (b : C ⥤ D) (p : Y ⥤ D) {U T T' : C} (t : T ⟶ U) (i : T ⟶ T')
    (F : Over U ⥤ TwoFibreProductOver b p (𝟭 D) b p)
    (hF : F ⋙ TwoFibreProductOver.fst b p (𝟭 D) b p = Over.forget U)
    (fib : (TwoFibreProductOver.fst b p (𝟭 D) b p).IsFiberedInGroupoids)
    (lift : LiftsFamiliesAlong (Over.forget U) (TwoFibreProductOver.fst b p (𝟭 D) b p) F i)
    (G : Y) (m : (F.obj (Over.mk t)).y ⟶ G) (hm : p.IsHomLift (b.map i) m) :
    ∃ n : G ⟶ (F.obj (Over.mk (𝟙 U))).y, m ≫ n = (F.map (toAtlasIdentity (Over.mk t))).b := by
  let f := TwoFibreProductOver.fst b p (𝟭 D) b p
  let P := F.obj (Over.mk t)
  have he : P.x = T := Functor.congr_obj hF (Over.mk t)
  have hd := IsHomLift.domain_eq p (b.map i) m
  have hc := IsHomLift.codomain_eq p (b.map i) m
  let N : TwoFibreProductOver b p (𝟭 D) b p :=
    { base := b.obj T', x := T', y := G, hx := rfl, hy := hc, iso := eqToIso hc.symm
      vertical := IsHomLift.of_fac' (𝟭 D) _ _ rfl hc (by simp) }
  let a := eqToHom he ≫ i
  have hmap := IsHomLift.fac' p (b.map i) m
  have hvert := P.vertical
  have hφ : P.iso.hom = eqToHom (P.hx.trans P.hy.symm) := by
    have e := IsHomLift.fac' (𝟭 D) (𝟙 P.base) P.iso.hom
    simpa using e
  have wbase : eqToHom P.hy.symm ≫ p.map m ≫ eqToHom N.hy =
      eqToHom P.hx.symm ≫ b.map a ≫ eqToHom N.hx := by
    rw [hmap]
    simp [N, a, eqToHom_map]
  let M : P ⟶ N := TwoFibreProductOver.Hom.mk' a m wbase (by
    rw [hφ, hmap]
    simp [N, a, eqToHom_map])
  have hM : f.IsHomLift i M := IsHomLift.of_fac' f _ _ he rfl (by change eqToHom he ≫ i = eqToHom he ≫ i ≫ 𝟙 _; simp)
  obtain ⟨x', s, c, _, hc', hsc⟩ := lift ⟨Over.mk t, rfl⟩ ⟨N, rfl⟩ M hM
  let _ := fib.isStronglyCartesian_homLift (𝟙 T') c
  let _ : IsIso c := Functor.IsStronglyCartesian.isIso_of_base_isIso (p := f) (f := 𝟙 T') c
  let z := TwoFibreProductOver.snd b p (𝟭 D) b p
  let k := F.map (toAtlasIdentity x'.1)
  have fac : M ≫ inv c = F.map s := by rw [← hsc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hs : s ≫ toAtlasIdentity x'.1 = toAtlasIdentity (Over.mk t) := Over.OverMorphism.ext s.w
  have eq : M ≫ (inv c ≫ k) = F.map (toAtlasIdentity (Over.mk t)) := by
    rw [← Category.assoc, fac, ← F.map_comp, hs]
  have hm' : z.map M = m := rfl
  have fin := congrArg z.map eq
  rw [z.map_comp, hm'] at fin
  exact ⟨z.map (inv c ≫ k), fin⟩


/-- The smoothness of the atlas classifies any already marked cartesian
family. Different representatives of its special fibre are compared using
the cartesian property in the official category fibred in groupoids. -/
theorem classifiedFamily_of_markedLift {C D Y : Type*} [Category C] [Category D] [Category Y]
    (b : C ⥤ D) (p : Y ⥤ D) (hp : p.IsFiberedInGroupoids) {U T T' : C} (t : T ⟶ U) (i : T ⟶ T')
    (F : Over U ⥤ TwoFibreProductOver b p (𝟭 D) b p)
    (hF : F ⋙ TwoFibreProductOver.fst b p (𝟭 D) b p = Over.forget U)
    (fib : (TwoFibreProductOver.fst b p (𝟭 D) b p).IsFiberedInGroupoids)
    (lift : LiftsFamiliesAlong (Over.forget U) (TwoFibreProductOver.fst b p (𝟭 D) b p) F i)
    {H G : Y} (a : H ⟶ (F.obj (Over.mk (𝟙 U))).y) (d : H ⟶ G)
    (ha : p.IsHomLift (b.map t) a) (hd : p.IsHomLift (b.map i) d) :
    ∃ n : G ⟶ (F.obj (Over.mk (𝟙 U))).y, d ≫ n = a := by
  let fst := TwoFibreProductOver.fst b p (𝟭 D) b p
  let snd := TwoFibreProductOver.snd b p (𝟭 D) b p
  let K := F ⋙ snd
  have hK : K ⋙ p = Over.forget U ⋙ b := by
    change (F ⋙ snd) ⋙ p = _
    rw [Functor.assoc, TwoFibreProductOver.snd_comp_eq, ← TwoFibreProductOver.fst_comp_eq, ← Functor.assoc, hF]
  let s := toAtlasIdentity (Over.mk t)
  let u : (F.obj (Over.mk t)).y ⟶ (F.obj (Over.mk (𝟙 U))).y := K.map s
  have hu₀ : (Over.forget U ⋙ b).IsHomLift (b.map t) s := .map s
  let hu : p.IsHomLift (b.map t) u :=
    (Functor.isHomLift_map_iff_of_comp_eq _ p K hK _ s).mpr hu₀
  let _ := hp.isStronglyCartesian_homLift (b.map t) a
  let w := Functor.IsCartesian.map p (b.map t) a u
  have hw : w ≫ a = u := Functor.IsCartesian.fac p (b.map t) a u
  let _ : p.IsHomLift (𝟙 (b.obj T)) w := Functor.IsCartesian.map_isHomLift p (b.map t) a u
  let _ := hp.isStronglyCartesian_homLift (𝟙 (b.obj T)) w
  let _ : IsIso w := Functor.IsStronglyCartesian.isIso_of_base_isIso (p := p) (f := 𝟙 (b.obj T)) w
  obtain ⟨n, hn⟩ := classifiedFamily_of_restrictedLift b p t i F hF fib lift G (w ≫ d)
    (IsHomLift.comp_lift_id_left p (b.map i) d w)
  refine ⟨n, (cancel_epi w).mp ?_⟩
  exact (Category.assoc w d n).symm.trans (hn.trans hw.symm)


end Lifting

/-- On an arbitrary affine square-zero extension, a relatively smooth
morphism of stacks lifts a family with a specified special-fibre marking.
This version applies to field extensions of ℂ of arbitrary transcendence degree. -/
theorem liftsFamilies_of_relativelySmooth {B : BigFppfSite.{0}} {S : Scheme.{0}}
    {hS : B.Contains S} {X Y : CatFiberedInGroupoids.{0, v, 1, w} (BigFppfOver B S hS)}
    (F : X ⟶ Y) (hF : Stack.IsRelativelySmooth B S hS F)
    {U U' : BigFppfOver B S hS} (i : U ⟶ U') [hU : IsAffine U.left.1] [hU' : IsAffine U'.left.1]
    (hi : Stacks.Thickenings.IsFirstOrderThickening i.left.hom) :
    LiftsFamiliesAlong X.val.p Y.val.p (CatFiberedInGroupoids.homFunctor F) i := by
  obtain ⟨hrep, hP⟩ := hF
  apply (Stack.isFormallySmoothOnObjects_iff_exists_homLift B S hS F).mp
    (BigFppfOver.isFormallySmoothOnObjects_of_isRelativelyFormallySmooth B S hS F hrep ?_)
    U U' i hU hU' hi
  have hFS : ∀ {X Y : AlgebraicSpaces B S hS} (m : X ⟶ Y),
      Space.IsSmooth B S hS m.hom → Space.FormallySmooth m.hom :=
    fun {X Y} m hm => Space.formallySmooth_of_isSmooth_unconditional X.2 Y.2 m.hom hm
  intro V y hy T hT hE
  exact hFS _ (hP V y hy T hT hE)


/-- Stability of a specified genus can be read on a surjective base change
of a curve family. In particular this applies to the special fibre of a
deformation over an Artinian local algebra; its residue field covers the
single topological point of the base. -/
theorem stable_of_surjective_special_fibre {B : BigFppfSite.{u}} {hZ : B.Contains integerBase}
    {g : ℕ} {F G : CurveFamily B hZ} (m : F ⟶ G)
    (hm : Function.Surjective m.baseMap.left.hom)
    (hF : IsStableCurveFamilyOfFibreGenus B hZ g F) : IsStableCurveFamilyOfFibreGenus B hZ g G := by
  obtain ⟨W, hW, H⟩ := isOpenCurvesLocus_isStableCurveFamilyOfFibreGenus B hZ g G
  have h := (Space.factorsThrough_openSubspace_iff_points B integerBase hZ
    (schemeSpace G.base).2 (schemeSpace F.base).2 W hW (schemeSpaceMap m.baseMap).hom).mp
      ((H F m).mp hF)
  apply (H G (𝟙 G)).mpr
  apply (Space.factorsThrough_openSubspace_iff_points B integerBase hZ
    (schemeSpace G.base).2 (schemeSpace G.base).2 W hW _).mpr
  intro y _
  let e := Space.schemePointsHomeomorph B integerBase hZ G.base
  obtain ⟨z, hz⟩ := hm (e y)
  apply h
  refine ⟨(Space.schemePointsHomeomorph B integerBase hZ F.base).symm z, ?_⟩
  exact (Space.schemePointsHomeomorph_symm_naturality B integerBase hZ m.baseMap z).trans
    ((congrArg e.symm hz).trans (e.symm_apply_apply y))

/-- A marked deformation of a stable scheme curve is a family in the
official stable stack.  The special point covers the Artinian base. -/
def stableDeformationFamily {B : BigFppfSite.{u}} {hZ : B.Contains integerBase}
    {Λ k : Type u} [CommRing Λ] [Field k] [Algebra Λ k] {g : ℕ}
    {X : Over (Spec (.of k))} [IsProper X.hom] (hk : B.Contains (Spec (.of k)))
    (hdim : topologicalKrullDim X.left ≤ 1)
    (hstable : IsStableCurveFamilyOfFibreGenus B hZ g (curveFamilyOfScheme X B hZ hk hdim))
    (Q : Deformation.Examples.SchemeDeformationCategory (Λ := Λ) (k := k) X) :
    (moduliStableCurvesOfGenus B hZ g).val.obj :=
  ⟨Q.curveFamily B hZ hk hdim, stable_of_surjective_special_fibre
    (Q.toCurveDeformation B hZ hk hdim (specULiftZIsTerminal.from _)).arrow
    (Deformation.Examples.residueSpecMap_surjective Q.base) hstable⟩

section TransverseSheets

open IsLocalRing Stacks.Divisors

/-- The sheets through a fixed point, discarding the sheets whose image
misses that point. Each index corresponds to a unique lift over a field. -/
abbrev SheetsAt {N V : Scheme.{u}} (π : N ⟶ V) {r : ℕ} (W : Fin r → N.Opens) (z : V) :=
  {i : Fin r // z ∈ Set.range ((W i).ι ≫ π)}

/-- On a separated chart choose equations only for the sheets through z.
Their distinguishing tangent directions can be taken over the algebraic
closure of its residue field. There is no prior assumption about the
normalization or about an equation for the union. -/
def HasMarkedSheetTests {N V : Scheme.{u}} (π : N ⟶ V) {r : ℕ} (W : Fin r → N.Opens) : Prop :=
  ∀ z : V, Nonempty (SheetsAt π W z) →
    let R := V.presheaf.stalk z
    letI : Algebra (ResidueField R) (AlgebraicClosure (ResidueField R)) :=
      @AlgebraicClosure.instAlgebra (ResidueField R) _ (ResidueField R) _ (Algebra.id _)
    IsRegularLocalRing R ∧ ∃ (m : ℕ) (e : Fin m ≃ SheetsAt π W z) (a : Fin m → maximalIdeal R),
      (∀ i, AlgebraicGeometry.IdealSheafData.stalk ((W (e i).val).ι ≫ π).ker z =
        Ideal.span {(a i : R)}) ∧
      ∃ t : Fin m → R →+* DualNumber (AlgebraicClosure (ResidueField R)),
        (∀ i b, (t i b).fst =
          algebraMap (ResidueField R) (AlgebraicClosure (ResidueField R)) (residue R b)) ∧
        (∀ i j, i ≠ j → (t i (a j)).snd = 0) ∧ (∀ i, (t i (a i)).snd ≠ 0)

/-- An étale neighbourhood for the entire finite incidence, with disjoint
closed sheets and simultaneous tests at every point in their images. -/
def HasTransverseNodeCharts {N U : Scheme.{u}} (n : N ⟶ U) : Prop :=
  ∀ u : U, ∃ (V : EtaleNeighborhood U u) (r : ℕ) (W : Fin r → (pullback n V.toBase).Opens),
    sSup (Set.range W) = ⊤ ∧ Pairwise (fun i j => Disjoint (W i) (W j)) ∧
    (∀ i, IsClosedImmersion ((W i).ι ≫ pullback.snd n V.toBase)) ∧
      HasMarkedSheetTests (pullback.snd n V.toBase) W

/-- The zero locus of a stalk ideal is the inverse image of its support on
the local spectrum. This compares the whole boundary against the stalk
ideals of the actual closed sheets. -/
theorem stalk_vanishing_set {V : Scheme.{u}} (D : V.IdealSheafData) (z : V) :
    PrimeSpectrum.zeroLocus (AlgebraicGeometry.IdealSheafData.stalk D z : Set (V.presheaf.stalk z)) =
      V.fromSpecStalk z ⁻¹' (D.support : Set V) := by
  obtain ⟨U, hz⟩ := exists_affineOpens_mem z
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ D z U hz]
  ext p
  let q := PrimeSpectrum.comap (V.presheaf.germ U.1 z hz).hom p
  have hq : U.2.fromSpec q ∈ U.1 := U.2.range_fromSpec.subset ⟨_, rfl⟩
  change (D.ideal U).map (V.presheaf.germ U.1 z hz).hom ≤ p.asIdeal ↔ V.fromSpecStalk z p ∈ D.support
  rw [← U.2.fromSpecStalk_eq_fromSpecStalk hz]
  change _ ↔ U.2.fromSpec q ∈ D.support
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hq]
  change _ ↔ q ∈ U.2.fromSpec ⁻¹' V.zeroLocus (D.ideal U : Set Γ(V, U.1))
  rw [U.2.fromSpec_preimage_zeroLocus]
  exact Ideal.map_le_iff_le_comap

theorem nodeParameters_of_markedSheetTests {N V : Scheme.{u}} (D : V.IdealSheafData)
    (π : N ⟶ V) {r : ℕ} (W : Fin r → N.Opens)
    (hc : ∀ i, IsClosedImmersion ((W i).ι ≫ π))
    (hs : (D.support : Set V) = ⋃ i, Set.range ((W i).ι ≫ π))
    (ht : HasMarkedSheetTests π W) : HasNodeParameters D := by
  intro z hz
  let s (i : Fin r) := (W i).ι ≫ π
  have him (i : Fin r) : ((s i).ker.support : Set V) = Set.range (s i) := by
    let : IsClosedImmersion (s i) := hc i
    have qc {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] : QuasiCompact f := inferInstance
    let : QuasiCompact (s i) := qc _
    rw [Scheme.Hom.support_ker]
    exact (s i).isClosedEmbedding.isClosed_range.closure_eq
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hs ▸ (show z ∈ (D.support : Set V) from hz))
  let J := SheetsAt π W z
  have hJ : Nonempty J := ⟨⟨i₀, hi₀⟩⟩
  obtain ⟨hR, m, e, a, ha, t, hres, hoff, hon⟩ := ht z hJ
  obtain ⟨w, hw, h₀, h₁⟩ := NodeDiscriminant.descend_separating_tests
    (algebraMap (V.residueField z) (AlgebraicClosure (V.residueField z))) a t hres hoff hon
  refine ⟨hR, m, (e.symm ⟨i₀, hi₀⟩).pos, a, ?_, fun i => ⟨w i, hw i, h₁ i, h₀ i⟩⟩
  rw [stalk_vanishing_set, hs]
  apply Set.ext
  intro qp
  let q : PrimeSpectrum (V.presheaf.stalk z) := qp
  change (V.fromSpecStalk z q ∈ ⋃ i, Set.range (s i)) ↔ q ∈ ⋃ i, PrimeSpectrum.zeroLocus ((Ideal.span {(a i : V.presheaf.stalk z)} : Ideal _) : Set _)
  rw [Set.mem_iUnion, Set.mem_iUnion]
  have hsp : V.fromSpecStalk z q ⤳ z :=
    ((specializes_closedPoint q).map (V.fromSpecStalk z).continuous).trans
      (specializes_of_eq V.fromSpecStalk_closedPoint)
  constructor
  · rintro ⟨i, hi⟩
    let _ := hc i
    have hz' := hsp.mem_closed ((s i).isClosedEmbedding.isClosed_range) hi
    let j := e.symm ⟨i, hz'⟩
    have hj : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hz'⟩)
    refine ⟨j, ?_⟩
    rw [← ha, stalk_vanishing_set, ← show s (e j).val = (W (e j).val).ι ≫ π from rfl,
      him, hj]
    exact hi
  · rintro ⟨i, hi⟩
    refine ⟨(e i).val, ?_⟩
    rw [← ha, stalk_vanishing_set, ← show s (e i).val = (W (e i).val).ι ≫ π from rfl, him] at hi
    exact hi

/-- The same marked tests give a nonzero first-order smoothing at every
point of the total incidence, including nonclosed points. -/
theorem smoothableSheets_of_transverse {N U : Scheme.{u}} (n : N ⟶ U)
    (h : HasTransverseNodeCharts n) : HasSmoothableSheets n := by
  intro q
  obtain ⟨V, r, W, hcover, _, hc, ht⟩ := h (n q)
  let p := V.toBase
  have hq : q ∈ Set.range (pullback.fst n p) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨V.point, V.map_point⟩
  obtain ⟨t, hpt⟩ := hq
  have hmem : t ∈ sSup (Set.range W) := hcover ▸ (show t ∈ (⊤ : (pullback n p).Opens) from trivial)
  rw [sSup_range, Opens.mem_iSup] at hmem
  obtain ⟨i, hi⟩ := hmem
  let y : W i := ⟨t, hi⟩
  let s := (W i).ι ≫ pullback.snd n p
  let idx : SheetsAt (pullback.snd n p) W (s y) := ⟨i, y, rfl⟩
  obtain ⟨hreg, m, e, a, ha, ts, hr, h0, h1⟩ := ht (s y) ⟨idx⟩
  let j := e.symm idx
  have hji : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply idx)
  obtain ⟨w, hw, _, hne⟩ := NodeDiscriminant.descend_separating_tests
    (algebraMap (V.scheme.residueField (s y)) (AlgebraicClosure (V.scheme.residueField (s y))))
    a ts hr h0 h1
  refine ⟨V.scheme, p, V.etale_toBase, W i, y, hpt, hc i, hreg, a j, ?_, w j, hw j, hne j⟩
  let _ : IsClosedImmersion s := hc i
  obtain ⟨O, hy⟩ := exists_affineOpens_mem (s y)
  rw [← AlgebraicGeometry.stalk_ker_eq_of_affine_target s y O.1 O.2 hy]
  have hj := ha j
  rw [hji] at hj
  exact hj

/-- A map out of a local test scheme factors through a closed sheet
precisely when it kills the defining ideal of the sheet in the base stalk. -/
theorem factors_closed_sheet_iff {W V : Scheme.{u}} (s : W ⟶ V) [IsClosedImmersion s]
    (y : W) {A : Type u} [CommRing A] [IsLocalRing A]
    (w : V.presheaf.stalk (s y) →+* A) [IsLocalHom w] :
    (∃ a : Spec (.of A) ⟶ W,
      a ≫ s = Spec.map (CommRingCat.ofHom w) ≫ V.fromSpecStalk (s y)) ↔
      RingHom.ker (s.stalkMap y).hom ≤ RingHom.ker w := by
  constructor
  · rintro ⟨a, ha⟩
    have h : a (closedPoint A) = y := by
      apply s.isClosedEmbedding.injective
      refine (congrArg (fun m : Spec (.of A) ⟶ V => m (closedPoint A)) ha).trans ?_
      change V.fromSpecStalk (s y) (PrimeSpectrum.comap w (closedPoint A)) = s y
      rw [IsLocalRing.comap_closedPoint w]
      exact Scheme.fromSpecStalk_closedPoint
    subst y
    let θ := Scheme.stalkClosedPointTo a
    have hh : θ.hom.comp (s.stalkMap (a (closedPoint A))).hom = w := by
      apply_fun (fun φ : V.presheaf.stalk _ →+* A => Spec.map (CommRingCat.ofHom φ))
        using (fun _ _ h => congrArg CommRingCat.Hom.hom (Spec.map_injective h))
      apply (cancel_mono (V.fromSpecStalk _)).mp
      change Spec.map (s.stalkMap _ ≫ θ) ≫ _ = _
      rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
        ← Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
      exact ha
    intro r hr
    change w r = 0
    rw [← hh, RingHom.comp_apply, show (s.stalkMap _) r = 0 from hr, map_zero]
  · intro h
    let φ := (s.stalkMap y).hom
    let p := φ.liftOfSurjective (s.stalkMap_surjective y) ⟨w, h⟩
    have he : p.comp φ = w := φ.liftOfSurjective_comp _ _
    refine ⟨Spec.map (CommRingCat.ofHom p) ≫ W.fromSpecStalk y, ?_⟩
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc]
    exact congrArg (fun m : V.presheaf.stalk _ →+* A =>
      Spec.map (CommRingCat.ofHom m) ≫ V.fromSpecStalk _) he

/-- A geometric tangent test fixes the residue marking and extends to
exactly the sheets other than the chosen one. This condition mentions only
liftings of the actual finite incidence, without choosing its equations. -/
def HasSeparateNodeArcs {N V : Scheme.{u}} (π : N ⟶ V) {r : ℕ} (W : Fin r → N.Opens) : Prop :=
  ∀ (z : V) (i : SheetsAt π W z),
    let K := AlgebraicClosure (V.residueField z)
    let u := Spec.map (CommRingCat.ofHom (algebraMap (V.residueField z) K)) ≫ V.fromSpecResidueField z
    ∃ v : Spec (.of (DualNumber K)) ⟶ V,
      Spec.map (CommRingCat.ofHom (NodeDiscriminant.reduction K)) ≫ v = u ∧
      ∀ j : SheetsAt π W z,
        (∃ t : Spec (.of (DualNumber K)) ⟶ (W j.val).toScheme, t ≫ (W j.val).ι ≫ π = v) ↔ j ≠ i

/-- Separate geometric arcs, principal incident sheets and regular base
stalks give the separating cotangent tests used by the boundary comparison. -/
theorem markedSheetTests_of_arcs {N V : Scheme.{u}} (π : N ⟶ V) {r : ℕ} (W : Fin r → N.Opens)
    (hc : ∀ i, IsClosedImmersion ((W i).ι ≫ π))
    (regular : ∀ z, Nonempty (SheetsAt π W z) → IsRegularLocalRing (V.presheaf.stalk z))
    (principal : ∀ i (y : (W i).toScheme), (RingHom.ker (((W i).ι ≫ π).stalkMap y).hom).IsPrincipal)
    (arcs : HasSeparateNodeArcs π W) : HasMarkedSheetTests π W := by
  classical
  intro z hz
  let J := SheetsAt π W z
  let R := V.presheaf.stalk z
  let K := AlgebraicClosure (V.residueField z)
  let σ : V.residueField z →+* K := algebraMap _ (AlgebraicClosure (V.residueField z))
  let ρ := NodeDiscriminant.reduction K
  let _ : IsLocalRing (DualNumber K) := ⟨fun hb => by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg TrivSqZeroExt.fst hb) with h | h
    · exact Or.inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h)
    · exact Or.inr (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h)⟩
  let _ : IsLocalHom ρ := ⟨fun _ h => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h⟩
  let s (j : J) := (W j.val).ι ≫ π
  have gen (j : J) : ∃ a : maximalIdeal R,
      AlgebraicGeometry.IdealSheafData.stalk (s j).ker z = Ideal.span {(a : R)} := by
    obtain ⟨y, hy⟩ := j.property
    let _ : IsClosedImmersion (s j) := hc _
    have aux (v : (W j.val).toScheme) :
        ∃ a : maximalIdeal (V.presheaf.stalk (s j v)),
          AlgebraicGeometry.IdealSheafData.stalk (s j).ker (s j v) = Ideal.span {(a : V.presheaf.stalk _)} := by
      obtain ⟨O, hO⟩ := exists_affineOpens_mem (s j v)
      rw [AlgebraicGeometry.stalk_ker_eq_of_affine_target _ v O.1 O.2 hO]
      obtain ⟨a, ha⟩ := (principal j.val v).principal
      have hmem : a ∈ RingHom.ker ((s j).stalkMap v).hom := ha ▸ Ideal.subset_span (Set.mem_singleton a)
      have hm : a ∈ maximalIdeal _ := (IsLocalRing.le_maximalIdeal
        (RingHom.ker_ne_top ((s j).stalkMap v).hom)) hmem
      exact ⟨⟨a, hm⟩, ha⟩
    change ∃ a : maximalIdeal (V.presheaf.stalk z), _ = Ideal.span {(a : V.presheaf.stalk z)}
    exact Eq.mp (congrArg (fun p : V => ∃ a : maximalIdeal (V.presheaf.stalk p),
      AlgebraicGeometry.IdealSheafData.stalk (s j).ker p = Ideal.span {(a : V.presheaf.stalk p)}) hy) (aux y)
  choose a ha using gen
  let test (i : J) := (arcs z i).choose
  have spec (i : J) := (arcs z i).choose_spec
  choose w hw hfact using fun i : J => stalkMap_of_pointed_arc ρ z σ (test i) (spec i).1
  have hres (i : J) (b : R) : (w i b).fst = σ (residue R b) := RingHom.congr_fun (hw i) b
  have criterion (i j : J) : (w i (a j)).snd = 0 ↔ j ≠ i := by
    have kir (j : J) : IsLocalHom (w j) := by
      let _ : IsLocalHom σ := ⟨fun b hb => isUnit_iff_ne_zero.mpr (fun e =>
        hb.ne_zero ((congrArg σ e).trans (map_zero σ)))⟩
      have hloc : IsLocalHom (ρ.comp (w j)) := by
        rw [hw]
        exact ⟨fun b hb => (residue_ne_zero_iff_isUnit b).mp (fun e =>
          hb.ne_zero ((congrArg σ e).trans (map_zero σ)))⟩
      exact isLocalHom_of_comp (w j) ρ
    let _ := kir i
    have eq {y : (W j.val).toScheme} (hy : s j y = z) :
        (∃ t : Spec (.of (DualNumber K)) ⟶ (W j.val).toScheme, t ≫ s j = test i) ↔
          w i (a j) = 0 := by
      let _ : IsClosedImmersion (s j) := hc _
      have H (z' : V) (w' : V.presheaf.stalk z' →+* DualNumber K) [IsLocalHom w']
          (a' : V.presheaf.stalk z') (hgen : AlgebraicGeometry.IdealSheafData.stalk (s j).ker z' =
              Ideal.span {a'}) (hz' : s j y = z') :
          (∃ t : Spec (.of (DualNumber K)) ⟶ (W j.val).toScheme,
            t ≫ s j = Spec.map (CommRingCat.ofHom w') ≫ V.fromSpecStalk z') ↔ w' a' = 0 := by
        subst z'
        obtain ⟨O, hO⟩ := exists_affineOpens_mem (s j y)
        rw [AlgebraicGeometry.stalk_ker_eq_of_affine_target _ y O.1 O.2 hO] at hgen
        rw [factors_closed_sheet_iff, hgen, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      rw [← hfact i]
      exact H _ _ _ (ha j) hy
    obtain ⟨y, hy⟩ := j.property
    have hf : (w i (a j)).fst = 0 := (hres i (a j)).trans
      ((congrArg σ ((residue_eq_zero_iff _).2 (a j).property)).trans (map_zero σ))
    exact (show (w i (a j)).snd = 0 ↔ w i (a j) = 0 from
      ⟨fun h => TrivSqZeroExt.ext hf h, fun h => h ▸ rfl⟩).trans ((eq hy).symm.trans ((spec i).2 j))
  let e := (Fintype.equivFin J).symm
  refine ⟨regular z hz, _, e, fun i => a (e i), fun i => ha (e i), fun i => w (e i),
    fun i => hres (e i), ?_, ?_⟩
  · intro i j h
    exact (criterion _ _).mpr (fun he => h ((e.injective he).symm))
  · intro i h
    exact (criterion _ _).mp h rfl

section CurveArcs

open Stacks Stacks.NodalEtaleLocalStructure

/-- The statement of independent smoothing in the language of the *curve*.
The points in question are the individually marked points in its singular
locus. Their liftings are required only in the total curve. -/
def HasMarkedCurveArcsAt {C S : Scheme.{u}} (f : C ⟶ S) {k : Type u} [Field k]
    (x : Spec (.of k) ⟶ S) : Prop :=
  ∀ (p : {m : Spec (.of k) ⟶ (relativeSingularIdeal f).subscheme // m ≫ singularMap f = x}),
    let i := Spec.map (CommRingCat.ofHom (NodeDiscriminant.reduction k))
    ∃ v : Spec (.of (DualNumber k)) ⟶ S, i ≫ v = x ∧
      ∀ q : {m : Spec (.of k) ⟶ (relativeSingularIdeal f).subscheme // m ≫ singularMap f = x},
        PointPersists f i v (q.val ≫ (relativeSingularIdeal f).subschemeι) ↔ q ≠ p

open Deformation Deformation.Examples IsLocalRing Moduli.Curves.NodeDiscriminant

/-- If each pointed deformation is a pullback of a chart with the very
same identification on the special fibre, that chart has independent
arcs for every branch. The étale neighbourhood may contain two labels
mapping to the same component of the boundary. -/
theorem markedCurveArcs_of_lifting
    {k : Type} [Field k] {C X V : Scheme.{0}} (f : C ⟶ Spec (.of k))
    {π : X ⟶ V} [LocallyOfFiniteType π] {x : Spec (.of k) ⟶ V} {q : C ⟶ X}
    (sq : IsPullback q f π x) (hn : IsAtWorstNodalOfRelativeDimensionOne f)
    (directions : HasSeparatingCurveDeformations f)
    (realize : ∀ s : (schemeDeformationCategoryProjection (Λ := k) (Over.mk f)).Fiber (tangentBase k),
      ∃ (a : Spec (.of (DualNumber k)) ⟶ V) (b : s.1.scheme ⟶ X),
        Spec.map (CommRingCat.ofHom (reduction k)) ≫ a = x ∧
        IsPullback b (tangentFamilyMap s) π a ∧ s.1.specialMap ≫ b = q) :
    HasMarkedCurveArcsAt π x := by
  let _ : LocallyOfFinitePresentation f := locallyOfFinitePresentation hn.1.1
  let N := (fibreSingularIdeal f).subscheme
  let j := (fibreSingularIdeal f).subschemeι
  let j' := (relativeSingularIdeal π).subschemeι
  let n := fibreNodeRestriction f hn sq
  let sn := fibreNodeRestriction_cartesian f hn sq
  let c := sn.paste_vert sq
  let M := {z : Spec (.of k) ⟶ (relativeSingularIdeal π).subscheme // z ≫ singularMap π = x}
  let t (z : M) : Spec (.of k) ⟶ N := c.lift z.val (𝟙 _) (z.property.trans (Category.id_comp _).symm)
  have tn (z : M) : t z ≫ n = z.val := c.lift_fst _ _ _
  have tf (z : M) : t z ≫ j ≫ f = 𝟙 _ := c.lift_snd _ _ _
  let w (z : M) := t z ≫ j
  have wf (z : M) : w z ≫ f = 𝟙 _ := (Category.assoc _ _ _).trans (tf z)
  have wq (z : M) : w z ≫ q = z.val ≫ j' := by
    change (t z ≫ j) ≫ q = _
    rw [Category.assoc, ← sn.w, ← Category.assoc, tn]
  let v (z : M) : FibreNodes f :=
    ⟨(t z (closedPoint k)).val, (t z (closedPoint k)).property⟩
  have hwv (z : M) : w z (closedPoint k) = (v z).val := rfl
  have vinj : Function.Injective v := by
    intro y z e
    have ef := congrArg Subtype.val e
    have eh : w y (closedPoint k) = w z (closedPoint k) := (hwv y).trans (ef.trans (hwv z).symm)
    have ew : w y = w z := field_sections_ext f (wf y) (wf z) (by
      have h : (default : Spec (.of k)) = closedPoint k := Subsingleton.elim _ _
      rwa [h])
    apply Subtype.ext
    exact (cancel_mono j').mp ((wq y).symm.trans ((congrArg (· ≫ q) ew).trans (wq z)))
  intro p
  obtain ⟨s, hs⟩ := directions (v p)
  obtain ⟨a, b, ha, cart, hb⟩ := realize s
  refine ⟨a, ha, fun z => ?_⟩
  let i := Spec.map (CommRingCat.ofHom (reduction k))
  let W := w z ≫ s.1.specialMap
  have base : W ≫ tangentFamilyMap s = i := by
    change (w z ≫ s.1.specialMap) ≫ tangentFamilyMap s = _
    rw [Category.assoc, tangentFamilyMap_special, ← Category.assoc]
    exact (congrArg (· ≫ i) (wf z)).trans (Category.id_comp _)
  have mark : W ≫ b = z.val ≫ j' := by
    change (w z ≫ s.1.specialMap) ≫ b = _
    rw [Category.assoc, hb, wq]
  have h := pointPersists_pullback cart i (𝟙 _) W ((Category.comp_id _).trans base.symm)
  rw [Category.id_comp, mark] at h
  exact h.symm.trans ((hs (v z) (w z) (wf z) (hwv z)).trans
    ⟨fun h e => h (congrArg v e), fun h e => h (vinj e)⟩)

/-- Transfer marked curve deformations through an étale base change and
onto the disjoint closed sheets, maintaining each point and its residue
marking. This also applies when several nodes lie on a single component. -/
theorem separateNodeArcs_of_curveArcs {C S V : Scheme.{u}} (f : C ⟶ S) [LocallyOfFiniteType f]
    (charts : ∀ z : (relativeSingularIdeal f).subscheme,
      StandardNodalDiagram f ((relativeSingularIdeal f).subschemeι z))
    (b : V ⟶ S) [Etale b]
    (arcs : ∀ z : V, HasMarkedCurveArcsAt f
      ((Spec.map (CommRingCat.ofHom (algebraMap (V.residueField z) (AlgebraicClosure (V.residueField z)))) ≫
        V.fromSpecResidueField z) ≫ b))
    {r : ℕ} (W : Fin r → (pullback (singularMap f) b).Opens)
    (hd : Pairwise (fun i j => Disjoint (W i) (W j)))
    (hc : ∀ i, IsClosedImmersion ((W i).ι ≫ pullback.snd (singularMap f) b)) :
    HasSeparateNodeArcs (pullback.snd (singularMap f) b) W := by
  classical
  intro z idx
  let k : Type u := AlgebraicClosure (V.residueField z)
  let ρ : DualNumber k →+* k := NodeDiscriminant.reduction k
  let i : Spec (.of k) ⟶ Spec (.of (DualNumber k)) := Spec.map (CommRingCat.ofHom ρ)
  let u : Spec (.of k) ⟶ V := Spec.map (CommRingCat.ofHom (algebraMap (V.residueField z) k)) ≫ V.fromSpecResidueField z
  have hu : u default = z := by
    exact Scheme.fromSpecResidueField_apply (X := V) z
      ((Spec.map (CommRingCat.ofHom (algebraMap (V.residueField z) k))) default)
  have hρ : (RingHom.ker ρ)^2 = ⊥ := by
    apply le_antisymm _ bot_le
    rw [pow_two]
    apply Ideal.mul_le.mpr
    intro a ha c hc
    change a * c = 0
    change a.fst = 0 at ha
    change c.fst = 0 at hc
    exact TrivSqZeroExt.ext (by simp only [TrivSqZeroExt.fst_mul, ha, zero_mul, TrivSqZeroExt.fst_zero])
      (by simp only [DualNumber.snd_mul, ha, hc, zero_mul, mul_zero, add_zero, TrivSqZeroExt.snd_zero])
  have hi := Stacks.Smooth.isFirstOrderThickening_specMap (CommRingCat.ofHom ρ)
    (fun a => ⟨TrivSqZeroExt.inl a, rfl⟩) hρ
  let n := singularMap f
  let p := pullback.snd n b
  let J := SheetsAt p W z
  let s (j : J) := (W j.val).ι ≫ p
  have lifts (j : J) : ∃ m : Spec (.of k) ⟶ (W j.val).toScheme, m ≫ s j = u := by
    let _ : IsClosedImmersion (s j) := hc _
    exact (lift_fieldPoint (s j) u (by rw [hu]; exact j.property)).exists
  choose m hm using lifts
  let jv (l : J) := m l ≫ (W l.val).ι
  have hju (l : J) : jv l ≫ p = u := (Category.assoc _ _ _).trans (hm l)
  let atNode (l : J) : {q : Spec (.of k) ⟶ (relativeSingularIdeal f).subscheme //
      q ≫ n = u ≫ b} :=
    ⟨jv l ≫ pullback.fst n b, by rw [Category.assoc, pullback.condition, ← Category.assoc]; exact congrArg (· ≫ b) (hju l)⟩
  have inj : Function.Injective atNode := by
    intro l l' h
    have he : jv l = jv l' := pullback.hom_ext (congrArg Subtype.val h) ((hju l).trans (hju l').symm)
    apply Subtype.ext
    by_contra hne
    have H : jv l default ∈ W l.val ⊓ W l'.val := ⟨(m l default).property,
      he ▸ (m l' default).property⟩
    rwa [(hd hne).eq_bot] at H
  obtain ⟨a, ha, lift⟩ := arcs z (atNode idx)
  obtain ⟨v, hv, hres⟩ := Stacks.Smooth.formallySmoothScheme_of_smooth b
    (inferInstanceAs (IsAffine (Spec (.of k)))) (inferInstanceAs (IsAffine (Spec (.of (DualNumber k)))))
    i hi u a ha.symm
  refine ⟨v, hres, fun l => ?_⟩
  let _ : IsClosedImmersion (s l) := hc _
  have hpoint : (∃ v' : Spec (.of (DualNumber k)) ⟶ (W l.val).toScheme, v' ≫ s l = v) ↔
      PointPersists (s l) i v (m l) := by
    constructor
    · rintro ⟨v', h⟩
      refine ⟨v', (cancel_mono (s l)).mp ?_, h⟩
      rw [Category.assoc, h, hres, hm]
    · rintro ⟨v', _, h⟩
      exact ⟨v', h⟩
  have hcart := pointPersists_pullback (IsPullback.of_hasPullback n b) i v (jv l)
    (hres.trans (hju l).symm)
  rw [hv] at hcart
  have htest := pointPersists_curve_iff_incidence ρ hρ hi (atNode l).val a
    (ha.trans (atNode l).property.symm) (charts ((atNode l).val default))
  exact hpoint.trans ((pointPersists_etale p (W l.val).ι i hi v (m l)).trans
    (hcart.trans (htest.symm.trans ((lift (atNode l)).trans (not_congr inj.eq_iff)))))

end CurveArcs

/-- At a generic point of a reduced incidence sheet its stalk is a field.
Consequently its equation generates the maximal ideal downstairs, and a
second sheet through that point would contradict the two tangent tests. -/
theorem unique_sheet_over_generic {N V : Scheme.{u}} [IsReduced N] (π : N ⟶ V)
    {r : ℕ} (W : Fin r → N.Opens) (hc : ∀ i, IsClosedImmersion ((W i).ι ≫ π))
    (ht : HasMarkedSheetTests π W) (i : Fin r) (y : (W i).toScheme)
    (hy : y ∈ genericPoints (W i).toScheme) :
    Subsingleton (SheetsAt π W (((W i).ι ≫ π) y)) := by
  let s := (W i).ι ≫ π
  let _ : IsClosedImmersion s := hc i
  let z := s y
  let idx : SheetsAt π W z := ⟨i, y, rfl⟩
  obtain ⟨_, m, e, a, ha, t, hr, h₀, h₁⟩ := ht z ⟨idx⟩
  let j := e.symm idx
  have hj : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply idx)
  have heq := ha j
  rw [hj] at heq
  obtain ⟨O, hyO⟩ := exists_affineOpens_mem z
  have hf := isField_stalk_of_closure_mem_irreducibleComponents (W i).toScheme y hy
  let _ : Field ((W i).toScheme.presheaf.stalk y) := hf.toField
  have hmax : Ideal.span {(a j : V.presheaf.stalk z)} = maximalIdeal _ :=
    heq.symm.trans ((AlgebraicGeometry.stalk_ker_eq_of_affine_target s y O.1 O.2 hyO).trans
      (ker_eq_maximalIdeal (s.stalkMap y).hom (s.stalkMap_surjective y)))
  have hequal (k : Fin m) : k = j := by
    by_contra hk
    have hmem : (a k : V.presheaf.stalk z) ∈ Ideal.span {(a j : V.presheaf.stalk z)} :=
      by rw [hmax]; exact (a k).property
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
    have hz' : t k (a j) = 0 := by
      apply TrivSqZeroExt.ext
      · simp only [hr, (residue_eq_zero_iff _).2 (a j).property, map_zero, TrivSqZeroExt.fst_zero]
      · exact h₀ k j hk
    apply h₁ k
    rw [hb, map_mul, hz', zero_mul, TrivSqZeroExt.snd_zero]
  exact ⟨fun v w => e.symm.injective ((hequal _).trans (hequal _).symm)⟩

/-- Above the image of a generic point of the node incidence there is at
most one geometric node, including when the residue field is not closed. -/
theorem unique_geometric_lifts_at_generic {N U : Scheme.{u}} [IsReduced N]
    (n : N ⟶ U) (h : HasTransverseNodeCharts n) (q : N) (hq : q ∈ genericPoints N)
    {k : Type u} [Field k] [IsAlgClosed k] (a b : Spec (.of k) ⟶ N)
    (hs : a ≫ n = b ≫ n) (ha : (a ≫ n) default = n q) : a = b := by
  obtain ⟨V, r, W, hcov, hd, hc, ht⟩ := h (n q)
  let p := V.toBase
  obtain ⟨v, hv⟩ := lift_geometricPoint_of_mem_range p (a ≫ n) ⟨V.point, V.map_point.trans ha.symm⟩
  have hqv : n q = p (v default) :=
    ha.symm.trans (congrArg (fun f : Spec (.of k) ⟶ U => f default) hv.symm)
  obtain ⟨z, hzq, hzv⟩ := Scheme.Pullback.exists_preimage_pullback (f := n) (g := p) q (v default) hqv
  have hz : z ∈ genericPoints ↥(pullback n p) :=
    mem_genericPoints_of_etale (pullback.fst n p) (by simpa only [hzq] using hq : (pullback.fst n p) z ∈ genericPoints N)
  let _ : IsReduced (pullback n p) := isReduced_of_smooth (pullback.fst n p)
  have hzw : z ∈ sSup (Set.range W) := hcov ▸ (show z ∈ (⊤ : (pullback n p).Opens) from trivial)
  rw [sSup_range, Opens.mem_iSup] at hzw
  obtain ⟨i, hi⟩ := hzw
  let y : (W i).toScheme := ⟨z, hi⟩
  have hy := mem_genericPoints_of_etale (W i).ι (show (W i).ι y ∈ genericPoints ↥(pullback n p) from hz)
  have huni := unique_sheet_over_generic (pullback.snd n p) W hc ht i y hy
  change Subsingleton (SheetsAt (pullback.snd n p) W ((pullback.snd n p) z)) at huni
  rw [hzv] at huni
  let e := sheetsOverPoint (pullback.snd n p) W hcov hd hc v
  let A := pullback.lift a v hv.symm
  let B := pullback.lift b v (hs.symm.trans hv.symm)
  have hAB := e.symm.injective (Subsingleton.elim (e.symm ⟨A, pullback.lift_snd _ _ _⟩)
    (e.symm ⟨B, pullback.lift_snd _ _ _⟩))
  have he : A = B := congrArg Subtype.val hAB
  exact (pullback.lift_fst _ _ _).symm.trans ((congrArg (· ≫ pullback.fst n p) he).trans
    (pullback.lift_fst _ _ _))

/-- The complement of the locus of two distinct geometric nodes. The diagonal
is open and the projection of the proper fibre square is closed. Points with
no node also belong to this open in the ambient base. -/
def atMostOneNodeOpen {N U : Scheme.{u}} (n : N ⟶ U) [IsFinite n] [Unramified n] : U.Opens :=
  let h := pullback.fst n n ≫ n
  ⟨(h '' (Set.range (pullback.diagonal n))ᶜ)ᶜ,
    (h.isClosedMap _ (pullback.diagonal n).isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl⟩

/-- Membership can be tested on algebraically closed fields. The field is
allowed to contain the residue fields of both marked nodes simultaneously. -/
theorem mem_atMostOneNodeOpen_iff {N U : Scheme.{u}} (n : N ⟶ U) [IsFinite n] [Unramified n]
    (u : U) : u ∈ atMostOneNodeOpen n ↔
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (a b : Spec (.of k) ⟶ N),
      a ≫ n = b ≫ n → (a ≫ n) default = u → a = b := by
  let T := pullback n n
  let p := pullback.fst n n
  let q := pullback.snd n n
  let δ := pullback.diagonal n
  constructor
  · intro hu k _ _ a b hab hau
    let t := pullback.lift a b hab
    have ht : t default ∈ Set.range δ := by
      by_contra h
      apply hu
      exact ⟨t default, h, (congrArg (fun f : Spec (.of k) ⟶ N => n (f default))
        (pullback.lift_fst a b hab)).trans hau⟩
    have hr : Set.range t ⊆ Set.range δ := by
      rintro _ ⟨x, rfl⟩
      simpa only [Subsingleton.elim x default] using ht
    let s := IsOpenImmersion.lift δ t hr
    have hs : s ≫ δ = t := IsOpenImmersion.lift_fac δ t hr
    have hp := pullback.lift_fst a b hab
    have hq := pullback.lift_snd a b hab
    change t ≫ p = a at hp
    change t ≫ q = b at hq
    rw [← hs, Category.assoc, pullback.diagonal_fst, Category.comp_id] at hp
    rw [← hs, Category.assoc, pullback.diagonal_snd, Category.comp_id] at hq
    exact hp.symm.trans hq
  · rintro h ⟨z, hz, hu⟩
    let k := AlgebraicClosure (T.residueField z)
    let b : Spec (.of k) ⟶ T := Spec.map (CommRingCat.ofHom (algebraMap (T.residueField z) k)) ≫
      T.fromSpecResidueField z
    have hb : b default = z := by
      exact Scheme.fromSpecResidueField_apply (X := T) z
        ((Spec.map (CommRingCat.ofHom (algebraMap (T.residueField z) k))) default)
    have eq : b ≫ p = b ≫ q := h k (b ≫ p) (b ≫ q)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc]) (by
        change n (p (b default)) = u
        rw [hb]
        exact hu)
    have hfac : (b ≫ p) ≫ δ = b :=
      pullback.hom_ext (by simp [p, δ]) (by simpa [p, q, δ] using eq)
    apply hz
    exact ⟨(b ≫ p) default, (congrArg (fun f : Spec (.of k) ⟶ T => f default) hfac).trans hb⟩

/-- The open just constructed gives birationality over the reduced boundary
once distinct geometric lifts have been ruled out over images of generic
points of the incidence. No geometric one-node-open axiom is necessary. -/
theorem genericSingle_of_unique_over_generic {N V : Scheme.{u}} (D : V.IdealSheafData)
    [IsReduced D.subscheme] [IsReduced N] (n : N ⟶ V) [IsFinite n] [Unramified n]
    (hs : Set.range n = D.support)
    (one : ∀ x ∈ genericPoints N, n x ∈ atMostOneNodeOpen n) :
    HasGenericSingleNode (incidenceToDivisor D n hs) := by
  let a := incidenceToDivisor D n hs
  let O := D.subschemeι ⁻¹ᵁ atMostOneNodeOpen n
  have hx (x : N) (h : x ∈ genericPoints N) : a x ∈ O := by
    change (a ≫ D.subschemeι) x ∈ atMostOneNodeOpen n
    rw [incidenceToDivisor_comp]
    exact one _ h
  refine ⟨O, hx, ?_, ?_⟩
  · intro y hY
    have hsur : D.subschemeι y ∈ Set.range n := by
      rw [hs, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y,rfl⟩
    obtain ⟨q, hq⟩ := hsur
    have hqy : a q = y := D.subschemeι.isClosedEmbedding.injective
      ((congrArg (fun m : N ⟶ V => m q) (incidenceToDivisor_comp D n hs)).trans hq)
    let Z : irreducibleComponents N := ⟨_, irreducibleComponent_mem_irreducibleComponents q⟩
    let η := genericPoints.ofComponent Z
    have hη : η.val ⤳ q := specializes_iff_mem_closure.mpr
      ((genericPoints.isGenericPoint_ofComponent Z).symm ▸ mem_irreducibleComponent)
    have hey : a η.val = y := (TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq _).mp hY _
      (hqy ▸ (hη.map a.continuous))
    exact hey ▸ hx _ η.property
  · intro k _ _ b c he
    let j := (a ⁻¹ᵁ O).ι
    let b' := b ≫ j
    let c' := c ≫ j
    have hom (s : Spec (.of k) ⟶ (a ⁻¹ᵁ O).toScheme) :
        (s ≫ j) ≫ n = (s ≫ (a ∣_ O)) ≫ O.ι ≫ D.subschemeι := by
      rw [Category.assoc, Category.assoc, ← Category.assoc (a ∣_ O),
        morphismRestrict_ι, Category.assoc, incidenceToDivisor_comp]
    have hbc : b' ≫ n = c' ≫ n := (hom b).trans ((congrArg (· ≫ O.ι ≫ D.subschemeι) he).trans (hom c).symm)
    have hm : (b' ≫ n) default ∈ atMostOneNodeOpen n := by
      rw [show b' ≫ n = _ from hom b]
      exact ((b ≫ (a ∣_ O)) default).property
    apply (cancel_mono j).mp
    exact (mem_atMostOneNodeOpen_iff n _).mp hm k b' c' hbc rfl

end TransverseSheets

/-- On the integer site every structure morphism is the unique one.
This identifies a chosen scheme atlas object with the canonical object
used by the Stacks scheme-to-curve-deformation functor. -/
def integerPresentationIso {B : BigFppfSite.{u}} {hZ : B.Contains integerBase}
    (T : BigFppfOver B integerBase hZ) : integerSiteObject B hZ T.left.2 ≅ T :=
  Over.isoMk (Iso.refl _) (ObjectProperty.hom_ext _ (specULiftZIsTerminal.hom_ext _ _))

/-- A map between two chosen site representatives over the terminal integer scheme. -/
abbrev integerOverMap {B : BigFppfSite.{u}} {hZ : B.Contains integerBase}
    {V W : BigFppfOver B integerBase hZ} (m : V.left.1 ⟶ W.left.1) : V ⟶ W :=
  Over.homMk (ObjectProperty.homMk m) (ObjectProperty.hom_ext _ (specULiftZIsTerminal.hom_ext _ _))

/-- A finite closed cover of a connected space detects connectedness of
a graph whenever meeting pieces can be joined by its edges. -/
theorem joined_of_closed_cover {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (G : WeightedGraph) (V : G.Vertex → Set X)
    (closed : ∀ i, IsClosed (V i)) (inhabited : ∀ i, (V i).Nonempty)
    (cover : ∀ x, ∃ i, x ∈ V i)
    (meet : ∀ i j, (V i ∩ V j).Nonempty → G.JoinedBy (fun _ => True) i j) :
    ∀ i j, G.JoinedBy (fun _ => True) i j := by
  classical
  intro i j
  let J := G.JoinedBy (fun _ => True)
  let S (p : G.Vertex → Prop) : Set X := ⋃ v : {v // p v}, V v.val
  have mem (p : G.Vertex → Prop) (x : X) : x ∈ S p ↔ ∃ v, p v ∧ x ∈ V v := by
    simp only [S, Set.mem_iUnion, Subtype.exists, exists_prop]
  have c (p : G.Vertex → Prop) : IsClosed (S p) :=
    isClosed_iUnion_of_finite fun v => closed v.val
  have cmp : (S (J i))ᶜ = S (fun v => ¬J i v) := by
    ext x
    constructor
    · intro h
      obtain ⟨v, hv⟩ := cover x
      exact (mem _ _).mpr ⟨v, fun hj => h ((mem _ _).mpr ⟨v, hj, hv⟩), hv⟩
    · intro h h'
      obtain ⟨v, hn, hv⟩ := (mem _ _).mp h
      obtain ⟨w, hw, hx⟩ := (mem _ _).mp h'
      exact hn (Relation.EqvGen.trans _ _ _ hw (meet w v ⟨x, hx, hv⟩))
  have op : IsOpen (S (J i)) := isClosed_compl_iff.mp (cmp ▸ c _)
  obtain ⟨x, hx⟩ := inhabited i
  have all := IsClopen.eq_univ ⟨c _, op⟩ ⟨x, (mem _ _).mpr ⟨i, Relation.EqvGen.refl _, hx⟩⟩
  obtain ⟨z, hz⟩ := inhabited j
  obtain ⟨v, hv, hV⟩ := (mem (J i) z).mp (all ▸ Set.mem_univ z)
  exact Relation.EqvGen.trans _ _ _ hv (meet v j ⟨z, hV, hz⟩)

/-- In a normalized curve each point belongs to precisely one component.
This includes the two possibly distinct flags of a self-node. -/
theorem normalization_component_at (C : Scheme.{u})
    (h : ∀ U : C.Opens, IsCompact (U : Set C) → (irreducibleComponents U).Finite)
    (Z : irreducibleComponents (C.normalizationScheme h)) {z : C.normalizationScheme h}
    (hz : z ∈ (Z : Set _)) : Z.val = irreducibleComponent z := by
  obtain ⟨ι, Y, _, hY, ⟨e⟩⟩ := C.exists_iso_sigma_isIntegral_isNormal_normalizationScheme h
  let U := (sigmaOpenCover Y).pushforwardIso e.inv
  let i := U.idx z
  let j := U.f i
  let _ : IsIntegral (Y i) := hY i
  have hI : IsIrreducible (Set.range j) := by
    have ir : IsIrreducible (Set.univ : Set (Y i)) := IrreducibleSpace.isIrreducible_univ _
    exact Set.image_univ (f := j) ▸ ir.image j j.continuous.continuousOn
  have hm : z ∈ Set.range j := U.covers z
  exact component_eq_of_open_irreducible_nhd _ _ Z.property
    (irreducibleComponent_mem_irreducibleComponents z) _ (IsOpenImmersion.isOpen_range j) hI
    ⟨z, hz, hm⟩ ⟨z, mem_irreducibleComponent, hm⟩

/-- Over the smooth locus the finite normalization has at most one point
above a given point. -/
theorem normalization_injective_over_smooth {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [LocallyOfFinitePresentation f] [IsLocallyNoetherian C]
    {a b : C.normalizationScheme (finite_irreducibleComponents_of_isCompact C)}
    (e : C.normalization (finite_irreducibleComponents_of_isCompact C) a =
      C.normalization (finite_irreducibleComponents_of_isCompact C) b)
    (hs : C.normalization (finite_irreducibleComponents_of_isCompact C) a ∈ f.smoothLocus) : a = b := by
  let U := f.smoothLocus
  have sm : Smooth (U.ι ≫ f) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique (fun x _ => x.property)
  have hn : IsNormal U.toScheme := by
    rw [isNormal_iff_stalk_normal]
    intro z
    let _ := isRegularLocalRing_stalk_of_smooth_over_field (U.ι ≫ f) z
    let _ : IsDomain (U.toScheme.presheaf.stalk z) := IsRegularLocalRing.isDomain _
    let _ : UniqueFactorizationMonoid (U.toScheme.presheaf.stalk z) := IsRegularLocalRing.uniqueFactorizationMonoid _
    exact ⟨inferInstance, inferInstance⟩
  let h := finite_irreducibleComponents_of_isCompact C
  let ν := C.normalization h
  let _ := C.isIso_normalization_restrict_of_isNormal h U hn
  let a' : (ν ⁻¹ᵁ U).toScheme := ⟨a, hs⟩
  let b' : (ν ⁻¹ᵁ U).toScheme := ⟨b, show ν b ∈ U from (congrArg (· ∈ U) e).mp hs⟩
  have proj (w : (ν ⁻¹ᵁ U).toScheme) : U.ι ((ν ∣_ U) w) = ν ((ν ⁻¹ᵁ U).ι w) :=
    congrArg (fun t : (ν ⁻¹ᵁ U).toScheme ⟶ C => t w) (morphismRestrict_ι ν U)
  have he : (ν ∣_ U) a' = (ν ∣_ U) b' := U.ι.isOpenEmbedding.injective
    ((proj a').trans (e.trans (proj b').symm))
  exact congrArg Subtype.val ((asIso (ν ∣_ U)).hom.isOpenEmbedding.injective he)

/-- The graph constructed from a split fibre is connected whenever the
underlying curve is connected. Properness makes the images of the components
closed, and off the nodes the normalization is injective. -/
theorem joined_split_fibre {k : Type} [Field k] {C : Scheme} {f : C ⟶ Spec (.of k)}
    [PreconnectedSpace C] [LocallyOfFinitePresentation f] (F : SplitFibre f) :
    ∀ v w, F.graph.JoinedBy (fun _ => True) v w := by
  classical
  let _ := F.locallyNoetherian
  let h := finite_irreducibleComponents_of_isCompact C
  let N := C.normalizationScheme h
  let ν := C.normalization h
  let pieces (v : F.graph.Vertex) : Set C := ν '' (F.vertices v).val
  apply joined_of_closed_cover F.graph pieces
  · intro i
    exact ν.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ (F.vertices i).property)
  · intro i
    exact (F.vertices i).property.1.nonempty.image _
  · intro z
    obtain ⟨y, hy⟩ := (C.normalization h).surjective z
    let W : irreducibleComponents N := ⟨_, irreducibleComponent_mem_irreducibleComponents y⟩
    refine ⟨F.vertices.symm W, y, ?_, hy⟩
    simpa only [Equiv.apply_symm_apply] using (mem_irreducibleComponent (x := y))
  · rintro i j ⟨z, ⟨a, ha, ea⟩, b, hb, eb⟩
    have idx (v : Fin F.vertexCount) (y : N) (hy : y ∈ (F.vertices v).val) :
        v = F.vertices.symm ⟨_, irreducibleComponent_mem_irreducibleComponents y⟩ := by
      apply F.vertices.injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (normalization_component_at _ h _ hy)
    by_cases hz : (f.stalkMap z).hom.FormallySmooth
    · have ab : a = b := normalization_injective_over_smooth f (ea.trans eb.symm)
          (show ν a ∈ f.smoothLocus from (congrArg (· ∈ f.smoothLocus) ea).mpr hz)
      subst b
      have ij := (idx i a ha).trans (idx j a hb).symm
      exact ij ▸ Relation.EqvGen.refl i
    · let q : FibreNodes f := ⟨z, hz⟩
      let e := F.nodes.symm q
      have he : (F.nodes e).val = z := congrArg Subtype.val (F.nodes.apply_symm_apply q)
      obtain ⟨s, hs⟩ := (F.flags e).surjective ⟨a, ea.trans he.symm⟩
      obtain ⟨t, ht⟩ := (F.flags e).surjective ⟨b, eb.trans he.symm⟩
      have iv : F.endpoint e s = i := by
        simpa only [SplitFibre.endpoint, hs] using (idx i a ha).symm
      have jv : F.endpoint e t = j := by
        simpa only [SplitFibre.endpoint, ht] using (idx j b hb).symm
      have edge : F.graph.JoinedBy (fun _ => True) (F.endpoint e 0) (F.endpoint e 1) :=
        Relation.EqvGen.rel _ _ ⟨e, trivial, rfl, rfl⟩
      rw [← iv, ← jv]
      fin_cases s <;> fin_cases t
      · exact Relation.EqvGen.refl _
      · exact edge
      · exact Relation.EqvGen.symm _ _ edge
      · exact Relation.EqvGen.refl _

end Moduli.Curves.LocalBranches

namespace Moduli.Curves.BoundaryAtlas.FamilyChart

open Moduli.Curves.LocalBranches

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g : ℕ} (A : FamilyChart B hZ S g)

/-- The actual stable family classified by the identity section of the atlas. -/
abbrev universalFamily := A.family.obj (Over.mk (𝟙 A.U))

theorem universalFamily_stable : IsStableCurveFamilyOfFibreGenus B hZ g A.universalFamily :=
  (A.toStable.toFunctor.obj (Over.mk (𝟙 A.U))).y.property

/-- A scheme presenting the pullback of the universal curve after an étale
change of its base. The cartesian square identifies which family is being used. -/
structure SchemeChart where
  base : BigFppfOver B integerBase hZ
  curve : BigFppfOver B integerBase hZ
  baseMap : base ⟶ A.universalFamily.base
  projection : curve ⟶ base
  toFamily : schemeSpace curve ⟶ A.universalFamily.total
  cartesian : IsPullback toFamily (schemeSpaceMap projection) A.universalFamily.toBase
    (schemeSpaceMap baseMap)
  etaleBase : Etale baseMap.left.hom

namespace SchemeChart
variable {A} (Q : A.SchemeChart)

abbrev π := Q.projection.left.hom

abbrev toAtlas := Q.baseMap.left.hom ≫ (A.testBaseIso (Over.mk (𝟙 A.U))).hom

theorem etale_toAtlas : Etale Q.toAtlas := by
  let _ := Q.etaleBase
  change Etale (Q.baseMap.left.hom ≫ (A.testBaseIso (Over.mk (𝟙 A.U))).hom)
  infer_instance

theorem locallyOfFiniteType_toAtlas : LocallyOfFiniteType Q.toAtlas := by
  have finiteTypeOfEtale {X Y : Scheme} (f : X ⟶ Y) [Etale f] : LocallyOfFiniteType f :=
    inferInstance
  let := Q.etale_toAtlas
  exact finiteTypeOfEtale Q.toAtlas

theorem proper : IsProper Q.π :=
  A.universalFamily.isProper_toScheme_map_of_isPullback_schemeSpaceMap Q.cartesian

theorem nodal : IsAtWorstNodalOfRelativeDimensionOne Q.π :=
  (Space.holdsOnEveryEtaleChart_yoneda_map_iff B integerBase hZ
    isAtWorstNodalOfRelativeDimensionOne_isEtaleLocalOnSourceAndTarget Q.projection).1
      ((Space.isAtWorstNodalOfRelativeDimensionOne_isStableUnderBaseChange B integerBase hZ).of_isPullback
        Q.cartesian A.universalFamily_stable.1.1.1)

theorem locallyFP : LocallyOfFinitePresentation Q.π :=
  A.universalFamily.locallyOfFinitePresentation_toScheme_map_of_isPullback Q.cartesian

attribute [local instance] Space.pointTopology
/-- Detect membership in the smooth open of the actual atlas by checking all
points of the scheme fibre in this chart. This also treats nonclosed points. -/
theorem smooth_iff (v : Q.base.left.1) :
    letI := Q.locallyFP
    Q.toAtlas v ∈ A.smoothOpen ↔ ∀ x : Q.curve.left.1, Q.π x = v → x ∈ Q.π.smoothLocus := by
  let _ := Q.locallyFP
  let _ : LocallyOfFinitePresentation
      ((BigFppfOver.toScheme B integerBase hZ).map Q.projection) := Q.locallyFP
  let e := A.testBaseIso (Over.mk (𝟙 A.U))
  let ez := Space.schemePointsHomeomorph B integerBase hZ Q.curve
  let ev := Space.schemePointsHomeomorph B integerBase hZ Q.base
  let F := A.universalFamily
  let F' := F.ofIsPullback B hZ Q.baseMap Q.toFamily (schemeSpaceMap Q.projection) Q.cartesian
  let m : F' ⟶ F := F.homOfIsPullback B hZ Q.baseMap Q.toFamily (schemeSpaceMap Q.projection) Q.cartesian
  change e.inv (e.hom (Q.baseMap.left.hom v)) ∈ familySmoothOpen F ↔ _
  rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  refine (mem_familySmoothOpen_map m v).trans ?_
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
    have hn := Space.schemePointsHomeomorph_symm_naturality
      B integerBase hZ Q.projection (ez x)
    change Space.pointsMap B integerBase hZ _ (yoneda.map Q.projection)
      (ez.symm (ez x)) = ev.symm (Q.π (ez x)) at hn
    rw [Homeomorph.symm_apply_apply] at hn
    exact hn.symm.trans hx

/-- The reduced moduli boundary and the image of the finite node incidence
have exactly the same points on the chosen chart. -/
theorem boundary_support [IsLocallyNoetherian A.U.left.1] :
    ((A.divisor.comap Q.toAtlas).support : Set Q.base.left.1) = Set.range (singularMap Q.π) := by
  classical
  let _ := Q.locallyFP
  let : IsLocallyNoetherian Q.base.left.1 :=
    @LocallyOfFiniteType.isLocallyNoetherian Q.base.left.1 A.U.left.1
      Q.toAtlas Q.locallyOfFiniteType_toAtlas ‹IsLocallyNoetherian A.U.left.1›
  rw [Scheme.IdealSheafData.support_comap]
  ext v
  change Q.toAtlas v ∈ A.divisor.support ↔ _
  rw [mem_range_iff Q.π Q.nodal v]
  have hs := (A.outside_divisor (Q.toAtlas v)).trans (Q.smooth_iff v)
  simpa only [not_not, not_forall, Classical.not_imp, exists_prop] using not_congr hs

/-- After an étale refinement the actual reduced boundary is the union of
the images of disjoint node sheets. Different sheets can meet in the base. -/
theorem boundary_sheets [IsLocallyNoetherian A.U.left.1] (v : Q.base.left.1) :
    ∃ (V : EtaleNeighborhood Q.base.left.1 v) (n : ℕ)
      (W : Fin n → (pullback (singularMap Q.π) V.toBase).Opens),
      sSup (Set.range W) = ⊤ ∧ Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      (∀ i, IsClosedImmersion ((W i).ι ≫ pullback.snd (singularMap Q.π) V.toBase)) ∧
      ((A.divisor.comap (V.toBase ≫ Q.toAtlas)).support : Set _) =
        ⋃ i, Set.range ((W i).ι ≫ pullback.snd (singularMap Q.π) V.toBase) := by
  let _ := Q.proper
  obtain ⟨V, n, W, hW, hd, hc⟩ := separate_nodes Q.π Q.nodal v
  refine ⟨V, n, W, hW, hd, hc, ?_⟩
  rw [← range_on_separated_chart _ _ W hW, ← Q.boundary_support,
    Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
  rfl

/-- The geometric point of the universal stable family determined by a
field-valued point of this particular chart. -/
abbrev fieldPointAt {k : Type} [Field k] (hk : B.Contains (Spec (.of k)))
    (x : Spec (.of k) ⟶ Q.base.left.1) :
    Space.FieldValuedPoint B integerBase hZ (schemeSpace A.universalFamily.base).obj :=
  let p := x ≫ Q.baseMap.left.hom
  { carrier := k
    contained := hk
    toBase := p ≫ A.universalFamily.base.hom.hom
    value := Over.homMk (⟨p⟩ : B.obj hk ⟶ A.universalFamily.base.left)
      (ObjectProperty.hom_ext _ rfl) }

/-- The actual fibre provided by the Stacks genus predicate represents the
pullback of this particular scheme chart. The special-fibre marking is the
map into the universal curve supplied by the predicate itself. -/
theorem representedAtField {k : Type} [Field k] (hk : B.Contains (Spec (.of k)))
    (x : Spec (.of k) ⟶ Q.base.left.1) (V : BigFppfOver B integerBase hZ)
    (v : V ⟶ (Q.fieldPointAt hk x).siteObject) (m : yoneda.obj V ⟶ A.universalFamily.total.obj)
    (sq : IsPullback m (yoneda.map v) A.universalFamily.toBase.hom
      (yonedaEquiv.symm (Q.fieldPointAt hk x).value)) :
    ∃ q : V ⟶ Q.curve, schemeSpaceMap q ≫ Q.toFamily = ObjectProperty.homMk m ∧
      IsPullback q.left.hom v.left.hom Q.π x := by
  let z := Q.fieldPointAt hk x
  let a : z.siteObject ⟶ Q.base := Over.homMk (⟨x⟩ : z.siteObject.left ⟶ Q.base.left)
    (ObjectProperty.hom_ext _ (specULiftZIsTerminal.hom_ext _ _))
  have ha : a ≫ Q.baseMap = z.value := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    rfl
  obtain ⟨q, hq, h⟩ := represented_fibre_square (schemeSpaceFunctor B integerBase hZ)
    (CurveFamily.isPullback_schemeSpace_of_isPullback_yoneda sq) Q.cartesian a ha
  let _ := Space.preservesLimitsOfShape_walkingCospan_toScheme B integerBase hZ
  exact ⟨q, hq, h.map (BigFppfOver.toScheme B integerBase hZ)⟩

/-- Apply 0DZP to the fibre provided by the actual Stacks genus predicate,
*before* using transversality, a normalized divisor, or any boundary atlas.
The cartesian square keeps the connection to this universal family. -/
theorem exists_fibre_with_formal_sections {k : Type} [Field k] [IsAlgClosed k]
    (hk : B.Contains (Spec (.of k))) (x : Spec (.of k) ⟶ Q.base.left.1) :
    let z := Q.fieldPointAt hk x
    ∃ (V : BigFppfOver B integerBase hZ) (v : V ⟶ z.siteObject)
      (m : yoneda.obj V ⟶ A.universalFamily.total.obj),
      IsPullback m (yoneda.map v) A.universalFamily.toBase.hom (yonedaEquiv.symm z.value) ∧
      genus v.left.hom = g ∧ ∃ hp : IsProper v.left.hom,
        letI := hp
        HasSeparatingFormalDeformations v.left.hom := by
  let z := Q.fieldPointAt hk x
  let : IsAlgClosed z.carrier := inferInstanceAs (IsAlgClosed k)
  obtain ⟨V, v, m, sq, hgen⟩ := A.universalFamily_stable.2 z
  have standing := CurveFamily.fibre_standing_of_isPrestableCurveFamily A.universalFamily_stable.1.1 sq
  let _ : IsProper v.left.hom := standing.1
  have hn : IsAtWorstNodalOfRelativeDimensionOne v.left.hom := by
    apply (Space.holdsOnEveryEtaleChart_yoneda_map_iff B integerBase hZ
      isAtWorstNodalOfRelativeDimensionOne_isEtaleLocalOnSourceAndTarget v).1
    exact (Space.isAtWorstNodalOfRelativeDimensionOne_isStableUnderBaseChange B integerBase hZ).of_isPullback
      (CurveFamily.isPullback_schemeSpace_of_isPullback_yoneda sq) A.universalFamily_stable.1.1.1
  exact ⟨V, v, m, sq, hgen, standing.1,
    hasSeparatingFormalDeformations_of_nodal v.left.hom hn standing.2.2.1 standing.2.2.2⟩

end SchemeChart

/-- Existence of the scheme chart and its universal-curve square at each
point of the actual atlas. No family, nodality proof or choice of local
equations is requested from the caller. -/
theorem exists_schemeChart (u : A.U.left.1) :
    ∃ Q : A.SchemeChart, u ∈ Set.range Q.toAtlas := by
  let e := A.testBaseIso (Over.mk (𝟙 A.U))
  obtain ⟨V, C, φ, q, p, het, ⟨v, hv⟩, hsq⟩ :=
    C1590Private.hasEtaleLocalSchemeCharts B hZ A.universalFamily (e.inv u)
  let Q : A.SchemeChart := ⟨V, C, φ, q, p, hsq, het⟩
  refine ⟨Q, v, ?_⟩
  change e.hom (((BigFppfOver.toScheme B integerBase hZ).map φ) v) = u
  rw [hv, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
  rfl

end Moduli.Curves.BoundaryAtlas.FamilyChart

namespace Moduli.Curves.BoundaryAtlas

open Moduli.Curves.LocalBranches

/-- The chosen étale chart lifts every pointed stable-curve deformation over
an affine square-zero thickening. The target is the original family-valued
Stacks definition over the chosen base. -/
theorem Chart.liftStableFamily {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {S : BigFppfOver B integerBase hZ} {g : ℕ} {M : StableOpen B hZ g} (A : Chart M S)
    {T T' : BigFppfOver B S.left.1 S.left.2} (i : T ⟶ T')
    [IsAffine T.left.1] [IsAffine T'.left.1] (hi : Stacks.Thickenings.IsFirstOrderThickening i.left.hom) :
    LiftsFamiliesAlong (Over.forget A.U)
      (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val.p A.toStable.toFunctor i := by
  exact liftsFamilies_postcomp (M.familiesOver S)
    (liftsFamilies_of_relativelySmooth A.map
      (Stack.isRelativelySmooth_of_isRelativelyEtale B S.left.1 S.left.2 A.map A.etale) i hi)

/-- The actual étale chart of the stable open lifts pointed deformations across
small extensions at finite-type field points (07WK). The target is the small
stack model identified with stable families by `StableOpen.familiesOver`. -/
theorem complexChart_lifts_deformations (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (g : ℕ) :
    let A := complexChart B hZ hC g
    let S := integerSiteObject B hZ hC
    Deformation.Artin.IsSmoothOnPredeformationCategories B S.left.1 S.left.2
      (Over.forget A.U) ((stableOpen B hZ g).over S).val.val.p
      (CatFiberedInGroupoids.homFunctor A.map) (CatFiberedInGroupoids.homFunctor_comp_p A.map) := by
  let S := integerSiteObject B hZ hC
  let A := complexChart B hZ hC g
  let : IsLocallyNoetherian S.left.1 := isLocallyNoetherian_Spec.mpr inferInstance
  change Deformation.Artin.IsSmoothOnPredeformationCategories B S.left.1 S.left.2
    (Over.forget A.U) ((stableOpen B hZ g).over S).val.val.p
    (CatFiberedInGroupoids.homFunctor A.map) (CatFiberedInGroupoids.homFunctor_comp_p A.map)
  intro Λ k _ _ _ iΛ x₀ hx₀ hft hqc hOpen
  exact @Deformation.Artin.isSmoothOnPredeformationCategories_of_isRelativelySmooth B S.left.1
    S.left.2 _ _ _ A.map (Stack.isRelativelySmooth_of_isRelativelyEtale B S.left.1 S.left.2 A.map A.etale)
    (fun {X Y} m hm => Space.formallySmooth_of_isSmooth_unconditional X.2 Y.2 m.hom hm)
    Λ k _ _ _ iΛ x₀ hx₀ hft hqc hOpen

end Moduli.Curves.BoundaryAtlas

namespace Moduli.Curves.BoundaryAtlas.Presentation

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g : ℕ} (P : Presentation B hZ S g)

/-- Pointed deformations in this quotient groupoid are exactly pointed
deformations in the official Stacks category of stable genus-`g` families.
The equivalence respects the Artinian test algebra and its special fibre. -/
def officialDeformations {Λ k : Type} [CommRing Λ] [Field k] [Algebra Λ k]
    (iΛ : Spec (.of Λ) ⟶ S.left.1) (x₀ : (Stack.quotientStack P.realization).obj)
    (hx₀ : ((Stack.quotientStack P.realization).p ⋙ Over.post B.inclusion).obj x₀ =
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Λ k)) ≫ iΛ)) :=
  Deformation.Artin.predeformationEquivalenceOfEquivalenceOver B S.left.2 iΛ
    (Stack.quotientStack P.realization).p
    (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val.p x₀ hx₀
    (Stack.isFiberedInGroupoids_quotientStack P.realization)
    (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).property P.presents

/-- The very quotient atlas used to define `P.divisor` lifts pointed
deformations at finite-type field points. Use `officialDeformations`
to read the target in terms of the stable families that it classifies. -/
theorem quotientAtlas_lifts_deformations [IsLocallyNoetherian S.left.1] :
    let p := Stack.quotientStackProjectionHom P.realization
    Deformation.Artin.IsSmoothOnPredeformationCategories B S.left.1 S.left.2
      (Stack.liftedObjectSpace P.realization).val.p (Stack.quotientStack P.realization).p
      (CatFiberedInGroupoids.homFunctor p) (CatFiberedInGroupoids.homFunctor_comp_p p) := by
  let _ := P.etaleSource
  let _ := P.etaleTarget
  have hs : GroupoidInAlgebraicSpaces.IsSmooth B S.left.1 S.left.2 P.realization :=
    ⟨(Space.isSmooth_yoneda_map_iff B S.left.1 S.left.2 P.s).2
       (inferInstanceAs (Smooth P.s.left.hom)),
     (Space.isSmooth_yoneda_map_iff B S.left.1 S.left.2 P.t).2
       (inferInstanceAs (Smooth P.t.left.hom))⟩
  dsimp only
  intro Λ k _ _ _ iΛ x₀ hx₀ hft hqc hOpen
  exact @Deformation.Artin.isSmoothOnPredeformationCategories_of_isRelativelySmooth B
    S.left.1 S.left.2 _ _ _ (Stack.quotientStackProjectionHom P.realization)
    (Stack.QuotientAtlas.isRelativelySmooth hs)
    (fun {X Y} m hm => Space.formallySmooth_of_isSmooth_unconditional X.2 Y.2 m.hom hm)
    Λ k _ _ _ iΛ x₀ hx₀ hft hqc hOpen

/-- Every square-zero deformation of a stable family with a given special
point on the quotient atlas is induced by a lift of that very point. The
classifying map here is literally the one used to construct `P.divisor`. -/
theorem liftStableFamily {T T' : BigFppfOver B S.left.1 S.left.2} (i : T ⟶ T')
    [IsAffine T.left.1] [IsAffine T'.left.1] (hi : Stacks.Thickenings.IsFirstOrderThickening i.left.hom) :
    LocalBranches.LiftsFamiliesAlong (Over.forget P.U)
      (StablePair.restrictToBase S (moduliStableCurvesOfGenus B hZ g)).val.p
      P.familyChart.toStable.toFunctor i := by
  let G := P.realization
  let _ := P.etaleSource
  let _ := P.etaleTarget
  have hG : GroupoidInAlgebraicSpaces.IsSmooth B S.left.1 S.left.2 G :=
    ⟨(Space.isSmooth_yoneda_map_iff B S.left.1 S.left.2 P.s).mpr
       (inferInstanceAs (Smooth P.s.left.hom)),
     (Space.isSmooth_yoneda_map_iff B S.left.1 S.left.2 P.t).mpr
       (inferInstanceAs (Smooth P.t.left.hom))⟩
  let H := Stack.quotientStackProjectionHom G
  let up := Stack.objectSpaceLiftUp G
  let eUp := StacksRepresentableCFG.equivalenceOverOfIsEquivalence
    (Stack.fibredCategory B S.left.1 S.left.2 G.objects.obj).property
    (Stack.liftedObjectSpace G).property up.toFunctor up.w inferInstance
  let eU := (PresheafOfCategories.sliceElementsEquivalenceOver P.U).trans
    (Stack.spaceEquivalenceOver B S.left.1 S.left.2 (yoneda.obj P.U)).symm
  have hLift := LocalBranches.liftsFamilies_of_relativelySmooth H
    (Stack.QuotientAtlas.isRelativelySmooth hG) i hi
  have hSmall := LocalBranches.liftsFamilies_precomp eUp H.hom.w hLift
  have hSmallBase : (eUp.hom.functor ⋙ H.hom.toFunctor) ⋙ (Stack.quotientStack G).p =
      (Stack.fibredCategory B S.left.1 S.left.2 G.objects.obj).val.p := by
    rw [Functor.assoc, H.hom.w, eUp.hom.w]
  exact LocalBranches.liftsFamilies_postcomp P.presents
    (LocalBranches.liftsFamilies_precomp eU hSmallBase hSmall)

end Moduli.Curves.BoundaryAtlas.Presentation

namespace Moduli.CGP.DeltaG.StableCurveBoundaryAtlas.GeometricLift

open Moduli.Curves.LocalBranches


variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g : ℕ}
  {A : StableCurveBoundaryAtlas B hZ S g} {I : Labelsᵒᵖ} {x : A.Tuple I} (l : A.GeometricLift I x)

/-- Properness of the scheme in the actual fibre square. -/
theorem proper_fibreMap : IsProper l.fibreMap :=
  (CurveFamily.fibre_standing_of_isPrestableCurveFamily A.chartFamily_stable.1.1
    l.fibre.cartesian).1

theorem dimension_fibre : topologicalKrullDim l.fibre.schemeObject.left.1 = 1 :=
  (CurveFamily.fibre_standing_of_isPrestableCurveFamily A.chartFamily_stable.1.1
    l.fibre.cartesian).2.2.1

/-- The particular scheme fibre as a stable curve in the same convention
as Stacks' deformation functor. Both comparisons have identity underlying
scheme maps and the original cartesian square is retained. -/
theorem stable_schemeFibre :
    letI : IsProper (Over.mk l.fibreMap).hom := l.proper_fibreMap
    IsStableCurveFamilyOfFibreGenus B hZ g (curveFamilyOfScheme (Over.mk l.fibreMap)
      B hZ l.contained l.dimension_fibre.le) := by
  let : IsProper (Over.mk l.fibreMap).hom := l.proper_fibreMap
  let e := integerPresentationIso l.fibre.schemeObject
  let b := integerPresentationIso l.fieldPoint.siteObject
  let u := integerSiteMap B hZ l.fibre.schemeObject.left.2 l.contained l.fibreMap
  have h : e.hom ≫ l.fibre.proj = u ≫ b.hom := by
    apply Over.OverMorphism.ext
    exact ObjectProperty.hom_ext _
      ((Category.id_comp l.fibreMap).trans (Category.comp_id l.fibreMap).symm)
  let F := schemeSpaceFunctor B integerBase hZ
  have sq : IsPullback (F.map e.hom) (F.map u)
      (F.map l.fibre.proj) (F.map b.hom) := by
    refine @IsPullback.of_horiz_isIso _ _ _ _ _ _
      (F.map e.hom) (F.map u) (F.map l.fibre.proj) (F.map b.hom)
      (F.mapIso e).isIso_hom (F.mapIso b).isIso_hom ?_
    constructor
    exact (F.map_comp e.hom l.fibre.proj).symm.trans
      ((congrArg (fun m => F.map m) h).trans (F.map_comp u b.hom))
  have fibreSq := CurveFamily.isPullback_schemeSpace_of_isPullback_yoneda
    (X := A.chartFamily) (p := l.fieldPoint) l.fibre.cartesian
  refine CurveFamily.isStableCurveFamilyOfFibreGenus_of_hom B hZ
    (Y := A.chartFamily) ?_ A.chartFamily_stable
  refine
    { baseMap := b.hom ≫ l.fieldPoint.value
      totalMap := schemeSpaceMap e.hom ≫ ObjectProperty.homMk l.fibre.toFamily
      cartesian := ?_ }
  change IsPullback
    (schemeSpaceMap e.hom ≫ ObjectProperty.homMk l.fibre.toFamily)
    (schemeSpaceMap u) A.chartFamily.toBase
    (schemeSpaceMap (b.hom ≫ l.fieldPoint.value))
  exact (congrArg
    (fun k => IsPullback
      (F.map e.hom ≫ ObjectProperty.homMk l.fibre.toFamily)
      (F.map u) A.chartFamily.toBase k)
    (F.map_comp b.hom l.fieldPoint.value)).mpr (sq.paste_horiz fibreSq)


/-- The scheme at the chosen geometric lift and its object in the Stacks
stack of all curves have equivalent pointed deformation categories. The
comparison sends each total scheme and its special-fibre marking to the
corresponding family of curves. -/
abbrev schemeToCurves_isEquivalence :=
  @Deformation.Examples.schemeDeformationToCurves_isEquivalence
    l.k l.k inferInstance l.field inferInstance
    B hZ (Over.mk l.fibreMap) l.proper_fibreMap
    l.contained l.dimension_fibre.le l.fieldPoint.toBase

theorem nodal_fibreMap : IsAtWorstNodalOfRelativeDimensionOne l.fibreMap := by
  apply (Space.holdsOnEveryEtaleChart_yoneda_map_iff B integerBase hZ
    isAtWorstNodalOfRelativeDimensionOne_isEtaleLocalOnSourceAndTarget l.fibre.proj).1
  exact (Space.isAtWorstNodalOfRelativeDimensionOne_isStableUnderBaseChange B integerBase hZ).of_isPullback
    (CurveFamily.isPullback_schemeSpace_of_isPullback_yoneda l.fibre.cartesian) A.chartFamily_stable.1.1.1

/-- The actual fibre has two flags at each geometric node, with independently
enumerated components and nodes; this includes loops on one component. -/
def dualGraphFibre : SplitFibre l.fibreMap := by
  let f := l.fibreMap
  let C := l.fibre.schemeObject.left.1
  letI : IsProper f := l.proper_fibreMap
  letI : IsLocallyNoetherian (Spec (.of l.k)) := isLocallyNoetherian_Spec.mpr inferInstance
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian f
  let ν := C.normalization (finite_irreducibleComponents_of_isCompact C)
  letI : IsFinite ν := isFinite_normalizationOverField l.k f
  letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
  letI : CompactSpace (C.normalizationScheme (finite_irreducibleComponents_of_isCompact C)) :=
    QuasiCompact.compactSpace_of_compactSpace ν
  letI : IsLocallyNoetherian (C.normalizationScheme (finite_irreducibleComponents_of_isCompact C)) :=
    LocallyOfFiniteType.isLocallyNoetherian ν
  letI : AlgebraicGeometry.IsNoetherian (C.normalizationScheme (finite_irreducibleComponents_of_isCompact C)) := {}
  refine SplitFibre.ofFinite (f := f) (inferInstanceAs (IsLocallyNoetherian C))
    (AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian
      (X := C.normalizationScheme (finite_irreducibleComponents_of_isCompact C))).to_subtype
    (finite_nodes f l.nodal_fibreMap) ?_
  intro q
  let : C.Over (Spec (.of l.k)) := ⟨f⟩
  let : LocallyOfFiniteType (C ↘ Spec (.of l.k)) := inferInstanceAs (LocallyOfFiniteType f)
  have hnod := (CurveFamily.fibre_standing_of_isPrestableCurveFamily A.chartFamily_stable.1.1
    l.fibre.cartesian).2.2.2
  have hclosed := closed_node f l.nodal_fibreMap q
  have hnode : Stacks.Curves.IsNode l.k C q.val := (hnod q.val hclosed).resolve_left
    (fun hs => q.property (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f q.val hs))
  exact encard_normalizationFiber_eq_two_of_isNode l.dimension_fibre
    (finite_irreducibleComponents_of_isCompact C) q.val hnode

/-- Smoothness of the simultaneous restriction from deformations of the actual
geometric curve to deformations of the local rings of *all* its nodes (0DZP). -/
theorem smooth_deformation_to_nodes :
    let X : Over (Spec (.of l.k)) := Over.mk l.fibreMap
    letI : IsProper X.hom := l.proper_fibreMap
    let p : FibreNodes l.fibreMap → X.left := Subtype.val
    letI : ∀ i, Algebra l.k (X.left.presheaf.stalk (p i)) :=
      fun i => Deformation.Examples.stalkAlgebraOver X (p i)
    Deformation.IsSmooth (Deformation.Examples.localRingFunctors (Λ := l.k) X p) := by
  let : IsProper (Over.mk l.fibreMap).hom := l.proper_fibreMap
  let : Finite (FibreNodes l.fibreMap) :=
    @finite_nodes l.k l.field _ l.fibreMap l.nodal_fibreMap l.proper_fibreMap
  exact (Deformation.Examples.isSmooth_localRingFunctors_and_chain (Λ := l.k)
    (Over.mk l.fibreMap) (fun q : FibreNodes l.fibreMap => q.val)
    l.dimension_fibre.le Subtype.val_injective (closed_node _ l.nodal_fibreMap)
    (fun z hz => Classical.byContradiction fun h => hz ⟨⟨z, h⟩, rfl⟩)).1

/-- Every first-order class at the nodes simultaneously comes from a
first-order deformation of the actual geometric fibre. The source and target
are the tangent sets of the scheme and its tuple of local rings. -/
theorem surjective_tangent_to_nodes :
    let X : Over (Spec (.of l.k)) := Over.mk l.fibreMap
    letI : IsProper X.hom := l.proper_fibreMap
    let p : FibreNodes l.fibreMap → X.left := Subtype.val
    letI : ∀ i, Algebra l.k (X.left.presheaf.stalk (p i)) :=
      fun i => Deformation.Examples.stalkAlgebraOver X (p i)
    Function.Surjective (Deformation.differential
      (Deformation.Examples.schemeDeformationCategoryProjection_cofiberedInGroupoids (Λ := l.k) X)
      (Deformation.Examples.isCofiberedInGroupoids_pi_ringDeformation (Λ := l.k) (k := l.k)
        fun i => X.left.presheaf.stalk (p i))
      (Deformation.Examples.localRingFunctors (Λ := l.k) X p)) := by
  let X : Over (Spec (.of l.k)) := Over.mk l.fibreMap
  let p : FibreNodes l.fibreMap → X.left := Subtype.val
  let : IsProper X.hom := l.proper_fibreMap
  let : ∀ i, Algebra l.k (X.left.presheaf.stalk (p i)) :=
    fun i => Deformation.Examples.stalkAlgebraOver X (p i)
  exact ((Deformation.isSmooth_iff_differential_surjective_and_lifts
    (Deformation.Examples.isDeformationCategory_schemeDeformationCategoryProjection (Λ := l.k) X)
    (Deformation.Examples.isDeformationCategory_pi_ringDeformation (Λ := l.k) (k := l.k)
      fun i => X.left.presheaf.stalk (p i))
    (Deformation.Examples.localRingFunctors (Λ := l.k) X p)).mp l.smooth_deformation_to_nodes).1

section CompletedFibre

open IsLocalRing Deformation Deformation.Examples

/-- Every geometric node of this stable fibre is a split node (0CBW).  The
stalk has the algebra structure used in the deformation functor (0DZM). -/
def completedFibreNode (i : FibreNodes l.fibreMap) :
    let X := Over.mk l.fibreMap
    letI : Algebra l.k (X.left.presheaf.stalk i.val) := stalkAlgebraOver X i.val
    AdicCompletion (maximalIdeal (X.left.presheaf.stalk i.val)) (X.left.presheaf.stalk i.val)
      ≃ₐ[l.k] CompletedSplitNode l.k := by
  let _ := l.proper_fibreMap
  exact splitStalkCoordinates l.fibreMap l.nodal_fibreMap l.dimension_fibre
    (CurveFamily.fibre_standing_of_isPrestableCurveFamily A.chartFamily_stable.1.1 l.fibre.cartesian).2.2.2 i

attribute [local instance 100] henselizationAlgebra

/-- Restriction of a first-order curve deformation to the completed local
rings at its nodes. The three maps of 0DZP retain the special-fibre markings. -/
def completedNodeDifferential :=
  let X : Over (Spec (.of l.k)) := Over.mk l.fibreMap
  let p : FibreNodes l.fibreMap → X.left := Subtype.val
  letI : IsProper X.hom := l.proper_fibreMap
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  letI : ∀ i, Algebra l.k (X.left.presheaf.stalk (p i)) := fun i => stalkAlgebraOver X (p i)
  let O : FibreNodes l.fibreMap → Type := fun i => X.left.presheaf.stalk (p i)
  let A₀ := schemeDeformationCategoryProjection_cofiberedInGroupoids (Λ := l.k) X
  let A₁ := isCofiberedInGroupoids_pi_ringDeformation (Λ := l.k) (k := l.k) O
  let A₂ := isCofiberedInGroupoids_pi_ringDeformation (Λ := l.k) (k := l.k)
    fun i => (henselization (O i) (maximalIdeal (O i)) : Type)
  let A₃ := isCofiberedInGroupoids_pi_ringDeformation (Λ := l.k) (k := l.k)
    fun i => AdicCompletion (maximalIdeal (O i)) (O i)
  (differential A₂ A₃ (stalkCompletionFunctors (Λ := l.k) X p)) ∘
    (differential A₁ A₂ (stalkHenselizationFunctors (Λ := l.k) X p)) ∘
    (differential A₀ A₁ (localRingFunctors (Λ := l.k) X p))

theorem surjective_completedNodeDifferential : Function.Surjective l.completedNodeDifferential := by
  let X : Over (Spec (.of l.k)) := Over.mk l.fibreMap
  let : IsProper X.hom := l.proper_fibreMap
  let : Finite (FibreNodes l.fibreMap) :=
    @finite_nodes l.k l.field _ l.fibreMap l.nodal_fibreMap l.proper_fibreMap
  have h := isSmooth_localRingFunctors_and_chain (Λ := l.k)
    X (fun q : FibreNodes l.fibreMap => q.val)
    l.dimension_fibre.le Subtype.val_injective (closed_node _ l.nodal_fibreMap)
    (fun z hz => Classical.byContradiction fun h => hz ⟨⟨z, h⟩, rfl⟩)
  exact h.2.2.2.2.surjective.comp
    (h.2.2.1.surjective.comp l.surjective_tangent_to_nodes)

/-- The tuple with independently prescribed smoothing coefficients at the
geometric nodes, expressed using each node's chosen formal coordinates. -/
def prescribedSmoothing (c : FibreNodes l.fibreMap → l.k) :=
  let X : Over (Spec (.of l.k)) := Over.mk l.fibreMap
  let O := fun i : FibreNodes l.fibreMap => X.left.presheaf.stalk i.val
  letI : ∀ i, Algebra l.k (O i) := fun i => stalkAlgebraOver X i.val
  let R := fun i => AdicCompletion (maximalIdeal (O i)) (O i)
  let F := fun i => ringDeformationBasedCategory l.k l.k (R i)
  let Z : PiOver (fun i => (F i).p) :=
    { base := tangentBase l.k
      x := fun i => formalNodeDeformation (l.completedFibreNode i) (c i)
      hx := fun i => formalNodeDeformation_base (l.completedFibreNode i) (c i) }
  classOf (piBasedCategory F) (isCofiberedInGroupoids_pi_ringDeformation (Λ := l.k) (k := l.k) R)
    (A := tangentBase l.k) ⟨Z, rfl⟩

/-- Every tuple of first-order smoothings of the nodes of this geometric
stable curve occurs on one deformation of the curve. In particular one can
take the coefficient to be one at a chosen node and zero at all others. -/
theorem exists_smoothing_with_coefficients (c : FibreNodes l.fibreMap → l.k) :
    ∃ d, l.completedNodeDifferential d = l.prescribedSmoothing c :=
  l.surjective_completedNodeDifferential _

/-- Represent the prescribed tuple by a *family*, with its marked scheme
deformation over the dual numbers. Its total family belongs to the Stacks
stable subcategory of the same genus. -/
theorem exists_stable_family_with_coefficients (c : FibreNodes l.fibreMap → l.k) :
    let X : Over (Spec (.of l.k)) := Over.mk l.fibreMap
    letI : IsProper X.hom := l.proper_fibreMap
    let p := schemeDeformationCategoryProjection (Λ := l.k) X
    let h := schemeDeformationCategoryProjection_cofiberedInGroupoids (Λ := l.k) X
    ∃ Q : p.Fiber (tangentBase l.k),
      IsStableCurveFamilyOfFibreGenus B hZ g (Q.1.curveFamily B hZ l.contained l.dimension_fibre.le) ∧
      l.completedNodeDifferential (classOf (BasedCategory.ofFunctor p) h Q) = l.prescribedSmoothing c := by
  let X : Over (Spec (.of l.k)) := Over.mk l.fibreMap
  let : IsProper X.hom := l.proper_fibreMap
  let p := schemeDeformationCategoryProjection (Λ := l.k) X
  let h := schemeDeformationCategoryProjection_cofiberedInGroupoids (Λ := l.k) X
  obtain ⟨d, hd⟩ := l.exists_smoothing_with_coefficients c
  obtain ⟨Q, hQ⟩ := classOf_surjective (BasedCategory.ofFunctor p) h (tangentBase l.k) d
  refine ⟨Q, (stableDeformationFamily l.contained l.dimension_fibre.le l.stable_schemeFibre Q.1).property, ?_⟩
  exact (congrArg l.completedNodeDifferential hQ).trans hd

end CompletedFibre

end Moduli.CGP.DeltaG.StableCurveBoundaryAtlas.GeometricLift

namespace Moduli.CGP.DeltaG.StableCurveBoundaryAtlas

open Moduli.Curves.LocalBranches

/-- The algebraic closure used to examine a branch tuple belongs to the
same big site as the atlas. The argument works at generic points as well as
closed points, and at the empty tuple. -/
def geometricLift {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {S : BigFppfOver B integerBase hZ} {g : ℕ} (A : StableCurveBoundaryAtlas B hZ S g)
    (I : Labelsᵒᵖ) (x : A.Tuple I) : A.GeometricLift I x := by
  let _ := A.locallyNoetherian
  exact A.geometricLiftOfClosure I x (tupleField_in_site B A.objects_in_site A.divisor I.unop.card x.val)

end Moduli.CGP.DeltaG.StableCurveBoundaryAtlas

namespace Moduli.Curves.BoundaryAtlas

open Moduli.Curves.LocalBranches

/-- The stable open used for the atlas is the smooth stack over the integers
in the Stacks Project. The genus predicates agree on every curve family. -/
theorem StableOpen.smooth_over_integers {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {g : ℕ} (M : StableOpen B hZ g) : Stack.AlgebraicStacks.IsSmooth B integerBase hZ
      (Stack.structureMorphism B integerBase hZ M.locus.toAlgebraicStack) := by
  let hP := isOpenCurvesLocus_isStableCurveFamilyOfGenus_unconditional B hZ g
  let h := curvesFiberedCategory_isAlgebraicStack.{0, 1} B hZ
  let W := curvesSmallOpenSubstack B hZ h hP
  let E := curvesEquiv B hZ
  have hW : M.locus = W := by
    apply Stack.OpenSubstack.ext
    funext x
    apply propext
    let := M.locus.strictlyFull
    let := W.strictlyFull
    let F := E.inverse.obj x
    exact (M.locus.property.prop_iff_of_iso (E.counitIso.app x)).symm.trans
      ((M.mem_iff F).trans ((isStableCurveFamilyOfFibreGenus_iff_isStableCurveFamilyOfGenus
        B hZ g F).trans ((curvesSmallOpenSubstack_property_iff B hZ h hP F).symm.trans
          (W.property.prop_iff_of_iso (E.counitIso.app x)))))
  rw [hW]
  have hs := (isSmoothOverIntegers_stable_and_stableOfGenus_unconditional B hZ).2 g
  change Stack.AlgebraicStacks.IsSmooth B integerBase hZ
    (W.inclusion ≫ Stack.structureMorphism B integerBase hZ (curvesAlg B hZ)) at hs
  simpa only [Stack.comp_structureMorphism] using hs

/-- Smoothness after changing the ground scheme. The second projection of
the 2-fibre product is the structure map over the new ground scheme. -/
theorem StableOpen.over_smooth {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {g : ℕ} (M : StableOpen B hZ g) (S : BigFppfOver B integerBase hZ) :
    Stack.AlgebraicStacks.IsSmooth B S.left.1 S.left.2
      (Stack.structureMorphism B S.left.1 S.left.2 (M.over S)) := by
  let X := M.locus.toAlgebraicStack
  let T := Stack.schemeStack.{0, 1} B integerBase hZ S
  let f := Stack.structureMorphism B integerBase hZ X
  let t := Stack.structureMorphism B integerBase hZ T
  let Q := Stack.twoFibreProductSquareAlgebraicStacks B integerBase hZ f t
  let hQ := Stack.isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks B integerBase hZ f t
  have hs : Stack.AlgebraicStacks.IsSmooth B integerBase hZ Q.snd :=
    Stack.AlgebraicStacks.isSmooth_baseChange B integerBase hZ f t Q.swap
      (Bicategory.isTwoFibreProduct_swap hQ) M.smooth_over_integers
  let Z := Stack.changeBaseAlgebraicStack B S.left.1 integerBase S.left.2 hZ S.hom (M.over S)
  let e := Stack.baseChangeProductEquivalence B S.left.1 integerBase S.left.2 hZ S.hom X.val.val
  let a : Z ⟶ Q.pt := Bicategory.InducedBicategory.mkHom
    (Bicategory.InducedBicategory.mkHom e.functor)
  have ha := Stack.AlgebraicStacks.isSmooth_of_isEquivalence B integerBase hZ a
    e.equiv.isEquivalence_functor
  apply (Stack.isSmooth_structureMorphism_iff_changeBase B S.left.1 integerBase
    S.left.2 hZ S.hom (M.over S)).mpr
  exact Stack.AlgebraicStacks.isSmooth_comp B integerBase hZ a Q.snd ha hs

section ComplexComparison


variable (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
  (hC : B.Contains (Spec (.of ℂ))) (g : ℕ) (hg : 2 ≤ g)

local notation "P" => complexPresentation B hZ hC g hg

/-- Smoothness of the scheme of objects of the chosen étale presentation over ℂ. -/
theorem complexChart_smooth : Smooth (P).groupoid.objects.hom := by
  let S := integerSiteObject B hZ hC
  let M := stableOpen B hZ g
  let X := M.over S
  let G := (P).realization
  let _ := (P).etaleSource
  let _ := (P).etaleTarget
  have hG : GroupoidInAlgebraicSpaces.IsSmooth B S.left.1 S.left.2 G :=
    ⟨(Space.isSmooth_yoneda_map_iff B S.left.1 S.left.2 (P).s).mpr
       (inferInstanceAs (Smooth (P).s.left.hom)),
     (Space.isSmooth_yoneda_map_iff B S.left.1 S.left.2 (P).t).mpr
       (inferInstanceAs (Smooth (P).t.left.hom))⟩
  let H := Stack.quotientStackProjectionHom G
  let up := Stack.objectSpaceLiftUp G
  let eU := (PresheafOfCategories.sliceElementsEquivalenceOver (P).U).trans
    (Stack.spaceEquivalenceOver B S.left.1 S.left.2 (yoneda.obj (P).U)).symm
  let e₀ : BasedCategory.Equivalence (Stack.schemeFibredCategory B S.left.1 S.left.2 (P).U).val
      (Stack.fibredCategory B S.left.1 S.left.2 G.objects.obj).val := eU.toBasedEquivalence
  let e₁ : BasedCategory.Equivalence (Stack.quotientStack G) X.val.val :=
    ((P).presents.trans (M.familiesOver S).symm).toBasedEquivalence
  let a := e₀.functor.comp up
  let F := a.comp H.hom
  let φ : Stack.schemeStack.{0, 1} B S.left.1 S.left.2 (P).U ⟶ X :=
    Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom (F.comp e₁.functor))
  let : a.toFunctor.IsEquivalence := by
    let : e₀.functor.toFunctor.IsEquivalence := e₀.equiv.isEquivalence_functor
    let : up.toFunctor.IsEquivalence :=
      inferInstanceAs (Stack.objectSpaceLiftUp G).toFunctor.IsEquivalence
    exact inferInstanceAs (Functor.IsEquivalence (e₀.functor.toFunctor ⋙ up.toFunctor))
  let : e₁.inverse.toFunctor.IsEquivalence := e₁.equiv.isEquivalence_inverse
  let α : a.comp H.hom ≅ φ.hom.hom.comp e₁.inverse :=
    BasedNatIso.mkNatIso
      (Functor.isoWhiskerLeft F.toFunctor
        (BasedFunctor.toFunctorIso e₁.functor e₁.inverse e₁.unitIso).symm)
      (fun z => e₁.unitIso.inv.isHomLift (F.w_obj z))
  have hrel := Stack.isRelativelySmooth_of_equivalences B S.left.1 S.left.2
    φ.hom H a e₁.inverse α (Stack.QuotientAtlas.isRelativelySmooth hG)
  have : (Stack.spaceProperty B S.left.1 S.left.2
      (fun _ _ m => Space.IsSmooth B S.left.1 S.left.2 m)).IsStableUnderBaseChange :=
    Space.isSmooth_isStableUnderBaseChange B S.left.1 S.left.2
  have : (Space.smoothMorphismProperty B S.left.1 S.left.2).IsLocalAtTarget
      (Space.Topology.fppf.precoverage.{0, 0} B S.left.1 S.left.2) :=
    Space.smooth_isLocalAtTarget_fppf B S.left.1 S.left.2
  have hφ : Stack.AlgebraicStacks.IsSmooth B S.left.1 S.left.2 φ :=
    Stack.hasPropertyOnSomeSmoothDiagram_of_hasRelativeProperty.{0, 1, 0} B S.left.1 S.left.2
      (fun _ _ m => Space.IsSmooth B S.left.1 S.left.2 m) X.property φ.hom hrel.1 hrel.2
  have h := Stack.AlgebraicStacks.isSmooth_comp B S.left.1 S.left.2 φ
    (Stack.structureMorphism B S.left.1 S.left.2 X) hφ (M.over_smooth S)
  rw [Stack.comp_structureMorphism] at h
  exact (Stack.isSmooth_structureMorphism_schemeStack_iff.{0, 1} B S.left.1 S.left.2 (P).U).mp h

/-- Local Noetherianity of the object scheme follows from its smoothness
over the actual complex base. -/
theorem complexChart_locallyNoetherian_of_smooth : IsLocallyNoetherian (P).groupoid.objects.left := by
  let : IsLocallyNoetherian (integerSiteObject B hZ hC).left.1 :=
    (isLocallyNoetherian_Spec.mpr inferInstance : IsLocallyNoetherian (Spec (.of ℂ)))
  let _ := complexChart_smooth B hZ hC g hg
  exact LocallyOfFiniteType.isLocallyNoetherian (P).groupoid.objects.hom

/-- A single marked stable scheme deformation is a cartesian pullback of
the universal family in this chosen étale chart. The last equation fixes
the special-fibre identification on total schemes, including its automorphisms. -/
theorem complexNodeChart_liftPointedFamily (Q : (P).familyChart.SchemeChart)
    {k : Type} [Field k] [IsAlgClosed k] (hk : B.Contains (Spec (.of k)))
    (x : Spec (.of k) ⟶ Q.base.left.1)
    (V : BigFppfOver B integerBase hZ) (v : V ⟶ (Q.fieldPointAt hk x).siteObject)
    (m : yoneda.obj V ⟶ (P).familyChart.universalFamily.total.obj)
    (sq : IsPullback m (yoneda.map v) (P).familyChart.universalFamily.toBase.hom
      (yonedaEquiv.symm (Q.fieldPointAt hk x).value))
    (q : V ⟶ Q.curve) (hcart : IsPullback q.left.hom v.left.hom Q.π x) [IsProper v.left.hom]
    (s : (Deformation.Examples.schemeDeformationCategoryProjection (Λ := k) (Over.mk v.left.hom)).Fiber
      (tangentBase k)) :
    ∃ (a : Spec (.of (DualNumber k)) ⟶ Q.base.left.1) (b : s.1.scheme ⟶ Q.curve.left.1),
      Spec.map (CommRingCat.ofHom (NodeDiscriminant.reduction k)) ≫ a = x ∧
      IsPullback b (tangentFamilyMap s) Q.π a ∧ s.1.specialMap ≫ b = q.left.hom := by
  let S := integerSiteObject B hZ hC
  let A := (P).familyChart
  let L := BigFppfOver.toScheme B integerBase hZ
  let base := Over.map S.hom
  let Y := moduliStableCurvesOfGenus B hZ g
  let p := Y.val.p
  let T : BigFppfOver B S.left.1 S.left.2 := Over.mk
    (ObjectProperty.homMk ((x ≫ Q.toAtlas) ≫ (P).U.hom.hom) : B.obj hk ⟶ S.left)
  let t : T ⟶ (P).U := Over.homMk (ObjectProperty.homMk (x ≫ Q.toAtlas)) rfl
  let red := Spec.map (CommRingCat.ofHom (NodeDiscriminant.reduction k))
  let pr := Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))
  let e := tangentSpecIso s.1.base s.2
  have hA := Deformation.Examples.contains_baseSpec B hk s.1.base
  have hD : B.Contains (Spec (.of (DualNumber k))) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact e.inv hA
  let T' : BigFppfOver B S.left.1 S.left.2 := Over.mk
    (ObjectProperty.homMk (pr ≫ T.hom.hom) : B.obj hD ⟶ S.left)
  let i : T ⟶ T' := Over.homMk (ObjectProperty.homMk red) (ObjectProperty.hom_ext _ (by
    change red ≫ pr ≫ T.hom.hom = T.hom.hom
    rw [← Category.assoc, dualSpec_section, Category.id_comp]))
  let B₀ := base.obj T
  let B₁ := base.obj T'
  let : IsProper (Over.mk v.left.hom).hom := ‹IsProper v.left.hom›
  let E := integerSiteObject B hZ (s.1.contains_scheme B hk)
  let f₀ : V ⟶ B₀ := integerOverMap v.left.hom
  let f₁ : E ⟶ B₁ := integerOverMap (tangentFamilyMap s)
  let j : V ⟶ E := integerOverMap s.1.specialMap
  let kx : B₀ ⟶ Q.base := integerOverMap x
  have hd : topologicalKrullDim V.left.1 = 1 :=
    (CurveFamily.fibre_standing_of_isPrestableCurveFamily A.universalFamily_stable.1.1 sq).2.2.1
  have hflat₀ : Flat v.left.hom :=
    MorphismProperty.of_isPullback («P» := @Flat) hcart (flat Q.nodal.1.1)
  have hfp₀ : LocallyOfFinitePresentation v.left.hom :=
    MorphismProperty.of_isPullback («P» := @LocallyOfFinitePresentation) hcart Q.locallyFP
  let C₀ := curveFamilyOfProperFlatMorphism B hZ f₀ hflat₀ (inferInstanceAs (IsProper v.left.hom)) hfp₀ hd.le
  let := s.1.flat
  let := s.1.isProper_toBase
  let := s.1.locallyOfFinitePresentation_toBase
  have hflat : Flat (tangentFamilyMap s) := by rw [tangentFamilyMap_eq]; infer_instance
  have hprop : IsProper (tangentFamilyMap s) := by rw [tangentFamilyMap_eq]; infer_instance
  have hfp : LocallyOfFinitePresentation (tangentFamilyMap s) := by rw [tangentFamilyMap_eq]; infer_instance
  let C₁ := curveFamilyOfProperFlatMorphism B hZ f₁ hflat hprop hfp
    (s.1.topologicalKrullDim_scheme.trans_le hd.le)
  have sch0 : IsPullback q f₀ Q.projection kx := IsPullback.of_map_of_faithful L hcart
  have sch1 : IsPullback j f₀ f₁ (base.map i) :=
    IsPullback.of_map_of_faithful L (tangentFamilyMap_specialCartesian s)
  let toChart : C₀ ⟶ A.universalFamily :=
    { baseMap := kx ≫ Q.baseMap
      totalMap := schemeSpaceMap q ≫ Q.toFamily
      cartesian := by
        change IsPullback _ (schemeSpaceMap f₀) _ (schemeSpaceMap (kx ≫ Q.baseMap))
        rw [schemeSpaceMap_comp]
        exact (isPullback_schemeSpaceMap sch0).paste_horiz Q.cartesian }
  let spec : C₀ ⟶ C₁ :=
    { baseMap := base.map i, totalMap := schemeSpaceMap j
      cartesian := isPullback_schemeSpaceMap sch1 }
  have hC₀ := CurveFamily.isStableCurveFamilyOfFibreGenus_of_hom B hZ toChart A.universalFamily_stable
  have hred := dualSpec_firstOrder k
  have hC₁ := stable_of_surjective_special_fibre spec hred.isThickening.2 hC₀
  let C : Y.val.obj := ⟨C₀, hC₀⟩
  let D : Y.val.obj := ⟨C₁, hC₁⟩
  let F := A.toStable.toFunctor
  let z := Over.mk (𝟙 (P).U)
  let a : C ⟶ (F.obj z).y := ObjectProperty.homMk toChart
  let d : C ⟶ D := ObjectProperty.homMk spec
  have hd' : p.IsHomLift (base.map i) d := .map d
  have hu : A.universalFamily.base = base.obj (P).U := Functor.congr_obj A.family_over z
  have hbase : kx ≫ Q.baseMap = base.map t ≫ eqToHom hu.symm := by
    apply L.map_injective
    change x ≫ Q.baseMap.left.hom =
      (x ≫ (Q.baseMap.left.hom ≫ (A.testBaseIso z).hom)) ≫ (A.testBaseIso z).inv
    exact (A.testBaseIso z).eq_comp_inv.mpr
      (Category.assoc x Q.baseMap.left.hom (A.testBaseIso z).hom)
  have ha : p.IsHomLift (base.map t) a := IsHomLift.of_fac' p _ _ rfl hu (by
    change kx ≫ Q.baseMap = 𝟙 _ ≫ base.map t ≫ eqToHom hu.symm
    rw [Category.id_comp, hbase])
  let : IsAffine T.left.1 := inferInstanceAs (IsAffine (Spec (.of k)))
  let : IsAffine T'.left.1 := inferInstanceAs (IsAffine (Spec (.of (DualNumber k))))
  obtain ⟨n, hn⟩ := classifiedFamily_of_markedLift base p Y.property t i F A.toStable.w
    (StablePair.restrictToBase S Y).property ((P).liftStableFamily i hred) a d ha hd'
  have fac : spec ≫ n.hom = toChart :=
    congrArg (moduliStableCurvesOfGenusInclusion B hZ g).hom.toFunctor.map hn
  have liftBase : base.map i ≫ n.hom.baseMap = kx ≫ Q.baseMap := congrArg CurveFamily.Hom.baseMap fac
  have mark : schemeSpaceMap j ≫ n.hom.totalMap = schemeSpaceMap q ≫ Q.toFamily :=
    congrArg CurveFamily.Hom.totalMap fac
  let _ := Space.preservesLimitsOfShape_walkingCospan_toScheme B integerBase hZ
  let : IsAffine B₀.left.1 := inferInstanceAs (IsAffine (Spec (.of k)))
  let : IsAffine B₁.left.1 := inferInstanceAs (IsAffine (Spec (.of (DualNumber k))))
  obtain ⟨a', w, ha', cart, hw⟩ := represented_marked_etale_lift
    (schemeSpaceFunctor B integerBase hZ) (i := base.map i) hred Q.etaleBase liftBase
    n.hom.cartesian Q.cartesian mark sch1.w sch0.w
  exact ⟨a'.left.hom, w.left.hom, congrArg L.map ha', cart.map L, congrArg L.map hw⟩

/-- Transport independent actual scheme deformations to the atlas. This
also proves that a lift of a given singular section labels the same node
in both cartesian squares. -/
theorem complexNodeChart_transport_markedDeformations (Q : (P).familyChart.SchemeChart)
    {k : Type} [Field k] [IsAlgClosed k] (hk : B.Contains (Spec (.of k)))
    (x : Spec (.of k) ⟶ Q.base.left.1)
    (V : BigFppfOver B integerBase hZ) (v : V ⟶ (Q.fieldPointAt hk x).siteObject)
    (m : yoneda.obj V ⟶ (P).familyChart.universalFamily.total.obj)
    (sq : IsPullback m (yoneda.map v) (P).familyChart.universalFamily.toBase.hom
      (yonedaEquiv.symm (Q.fieldPointAt hk x).value))
    [IsProper v.left.hom] (d : HasSeparatingCurveDeformations v.left.hom) :
    HasMarkedCurveArcsAt Q.π x := by
  obtain ⟨q, _, hcart⟩ := Q.representedAtField hk x V v m sq
  let _ := Q.locallyFP
  exact markedCurveArcs_of_lifting v.left.hom hcart
    (IsAtWorstNodalOfRelativeDimensionOne.of_isPullback hcart Q.nodal) d
    (complexNodeChart_liftPointedFamily B hZ hC g hg Q hk x V v m sq q hcart)

/-- The closed sheet belonging to a prescribed node can be left to first
order while all the other marked nodes persist. The scheme and its deformations
come from the official stable-family predicate over the chosen point. -/
theorem complexNodeChart_markedCurveArcs (Q : (P).familyChart.SchemeChart)
    {k : Type} [Field k] [IsAlgClosed k] (hk : B.Contains (Spec (.of k)))
    (x : Spec (.of k) ⟶ Q.base.left.1) : HasMarkedCurveArcsAt Q.π x := by
  obtain ⟨V, v, m, sq, _, hp, d⟩ := Q.exists_fibre_with_formal_sections hk x
  let _ := hp
  exact complexNodeChart_transport_markedDeformations B hZ hC g hg Q hk x V v m sq (HasSeparatingFormalDeformations.curve _ d)

/-- On a separated étale chart, independent marked-curve deformations give
the tangent tests for the individual principal incidence sheets. -/
theorem complexNodeChart_markedTests (Q : (P).familyChart.SchemeChart)
    (v : Q.base.left.1) (V : EtaleNeighborhood Q.base.left.1 v) {r : ℕ}
    (W : Fin r → (pullback (singularMap Q.π) V.toBase).Opens)
    (hdis : Pairwise (fun i j => Disjoint (W i) (W j)))
    (hc : ∀ i, IsClosedImmersion ((W i).ι ≫ pullback.snd (singularMap Q.π) V.toBase)) :
    HasMarkedSheetTests (pullback.snd (singularMap Q.π) V.toBase) W := by
  have chartStalks {T X U : Scheme.{0}} (v : T ⟶ X) (a : X ⟶ U)
      (p : U ⟶ Spec (.of ℂ)) [Etale v] [Etale a] [Smooth p] :
      IsLocallyNoetherian T ∧ ∀ z : T, IsRegularLocalRing (T.presheaf.stalk z) := by
    let f := v ≫ a ≫ p
    let _ : Smooth f := inferInstanceAs (Smooth (v ≫ a ≫ p))
    let _ : IsLocallyNoetherian (Spec (.of ℂ)) := isLocallyNoetherian_Spec.mpr inferInstance
    exact ⟨LocallyOfFiniteType.isLocallyNoetherian f,
      AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field f⟩
  have hU := complexChart_smooth B hZ hC g hg
  simp only [Presentation.groupoid, Space.representedGroupoidScheme_objects] at hU
  change Smooth (P).U.hom.hom at hU
  let hv : Etale V.toBase := V.etale_toBase
  obtain ⟨hV, hreg⟩ := @chartStalks V.scheme Q.base.left.1 (P).U.left.1
    V.toBase Q.toAtlas (P).U.hom.hom hv Q.etale_toAtlas hU
  let _ : IsLocallyNoetherian V.scheme := hV
  let _ := Q.locallyFP
  apply markedSheetTests_of_arcs _ W hc
  · exact fun z _ => hreg z
  · intro i y
    let _ := hc i
    exact principal_on_separated_node_sheet Q.π V.toBase (W i)
      (equationChart _ (IsAtWorstNodalOfRelativeDimensionOne.of_isPullback
        (IsPullback.of_hasPullback Q.π V.toBase) Q.nodal)) y
  · exact separateNodeArcs_of_curveArcs Q.π (equationChart _ Q.nodal) V.toBase
      (fun z => complexNodeChart_markedCurveArcs B hZ hC g hg Q
        (chartPointField_in_site B Q.base.left.2 V.toBase z) _) W hdis hc

theorem complexNodeCharts_transverse (Q : (P).familyChart.SchemeChart) :
    HasTransverseNodeCharts (singularMap Q.π) := by
  let _ := Q.proper
  intro v
  obtain ⟨V, r, W, hcov, hd, hc⟩ := separate_nodes Q.π Q.nodal v
  exact ⟨V, r, W, hcov, hd, hc, complexNodeChart_markedTests B hZ hC g hg Q v V W hd hc⟩

/-- This proves the normal-crossings assertion of BoundaryAtlas directly
from the marked-sheet calculation. The local Noetherianity used here follows
from smoothness of the object scheme over the complex base. -/
theorem complexBoundary_normalCrossings_from_nodes :
    @Stacks.Divisors.IsNormalCrossingsDivisor _ (complexChart_locallyNoetherian_of_smooth B hZ hC g hg)
      (P).divisor := by
  let : IsLocallyNoetherian (P).familyChart.U.left.1 := complexChart_locallyNoetherian_of_smooth B hZ hC g hg
  let : IsReduced (P).divisor.subscheme := (P).divisor_reduced
  apply crossings_of_nodeCharts (P).divisor
  intro y
  obtain ⟨Q, v, hv⟩ := (P).familyChart.exists_schemeChart ((P).divisor.subschemeι y)
  let : Etale Q.toAtlas := Q.etale_toAtlas
  obtain ⟨V, _, W, hcov, _, hc, ht⟩ := complexNodeCharts_transverse B hZ hC g hg Q v
  refine ⟨V.scheme, V.toBase ≫ Q.toAtlas, inferInstance,
    ⟨V.point, (congrArg Q.toAtlas V.map_point).trans hv⟩, ?_⟩
  apply nodeParameters_of_markedSheetTests _ _ W hc _ ht
  rw [← range_on_separated_chart _ _ W hcov, ← Q.boundary_support,
    Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
  rfl

/-- The unmarked atlas with its boundary given by the node equations. -/
def complexBoundaryAtlas : Moduli.CGP.DeltaG.StableCurveBoundaryAtlas B hZ
    (integerSiteObject B hZ hC) g :=
  (P).toBoundaryAtlas hg (complexChart_locallyNoetherian_of_smooth B hZ hC g hg)
    (complexBoundary_normalCrossings_from_nodes B hZ hC g hg)

local notation "A" => complexBoundaryAtlas B hZ hC g hg

/-- Compare the scheme fibre chosen by the official stable-stack definition
with a scheme chart of its universal family, at the given geometric point.
The equation on the total space keeps the original marking of the curve. -/
theorem geometricFibreChart {I : Labelsᵒᵖ} {x : (A).Tuple I} (l : (A).GeometricLift I x) :
    ∃ (Q : (P).familyChart.SchemeChart) (v : l.fieldPoint.siteObject ⟶ Q.base)
      (q : l.fibre.schemeObject ⟶ Q.curve),
      v.left.hom ≫ Q.toAtlas = l.toChart ∧
      schemeSpaceMap q ≫ Q.toFamily = ObjectProperty.homMk l.fibre.toFamily ∧
      IsPullback q.left.hom l.fibreMap Q.π v.left.hom := by
  let e := (P).familyChart.testBaseIso (Over.mk (𝟙 (P).U))
  have hm : l.fieldPoint.value.left.hom ≫ e.hom = l.toChart := by
    have hbase := Functor.congr_obj (P).familyChart.family_over (Over.mk (𝟙 (P).U))
    have he := (eqToHom_map (BigFppfOver.toScheme B integerBase hZ) hbase.symm).symm
    exact e.eq_comp_inv.mp (congrArg (l.toChart ≫ ·) he)
  obtain ⟨Q, hQ⟩ := (P).familyChart.exists_schemeChart (l.toChart default)
  let : Etale Q.toAtlas := Q.etale_toAtlas
  let : LocallyOfFiniteType Q.toAtlas := Q.locallyOfFiniteType_toAtlas
  obtain ⟨v, hv⟩ := lift_geometricPoint_of_mem_range Q.toAtlas l.toChart hQ
  let v' : l.fieldPoint.siteObject ⟶ Q.base := Over.homMk
    (⟨v⟩ : l.fieldPoint.siteObject.left ⟶ Q.base.left)
    (ObjectProperty.hom_ext _ (specULiftZIsTerminal.hom_ext _ _))
  have hv' : v' ≫ Q.baseMap = l.fieldPoint.value := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    apply (cancel_mono e.hom).mp
    change (v ≫ Q.baseMap.left.hom) ≫ e.hom = _
    exact (Category.assoc _ _ _).trans (hv.trans hm.symm)
  obtain ⟨j, hj, sj⟩ := represented_fibre_square (schemeSpaceFunctor B integerBase hZ)
    (CurveFamily.isPullback_schemeSpace_of_isPullback_yoneda l.fibre.cartesian)
    Q.cartesian v' hv'
  let _ := Space.preservesLimitsOfShape_walkingCospan_toScheme B integerBase hZ
  exact ⟨Q, v', j, hv, hj, sj.map (BigFppfOver.toScheme B integerBase hZ)⟩

/-- At each distinguished node in the incidence the local sheet is regular. -/
theorem complexNodeSheets_smoothable (Q : (P).familyChart.SchemeChart) :
    HasSmoothableSheets (singularMap Q.π) :=
  smoothableSheets_of_transverse _ (complexNodeCharts_transverse B hZ hC g hg Q)

/-- The total node incidence is normal, even where different local branches
map to the same irreducible component of the boundary. -/
theorem complexNodeIncidence_normal (Q : (P).familyChart.SchemeChart) :
    IsNormal (relativeSingularIdeal Q.π).subscheme := by
  let _ : IsLocallyNoetherian Q.base.left.1 :=
    @LocallyOfFiniteType.isLocallyNoetherian Q.base.left.1 (P).familyChart.U.left.1
      Q.toAtlas Q.locallyOfFiniteType_toAtlas
      (complexChart_locallyNoetherian_of_smooth B hZ hC g hg)
  let _ := Q.proper
  let _ := finite_singularMap Q.π Q.nodal
  let _ : IsLocallyNoetherian (relativeSingularIdeal Q.π).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (singularMap Q.π)
  exact normal_of_smoothable_sheets (complexNodeSheets_smoothable B hZ hC g hg Q)

/-- The canonical map remembering the base curve and forgetting the
distinguished node; its target is the reduced nonsmooth locus on the chart. -/
def complexIncidenceToDivisor (Q : (P).familyChart.SchemeChart) :
    (relativeSingularIdeal Q.π).subscheme ⟶ ((P).divisor.comap Q.toAtlas).subscheme := by
  letI : IsLocallyNoetherian (P).familyChart.U.left.1 := complexChart_locallyNoetherian_of_smooth B hZ hC g hg
  letI : IsReduced (P).divisor.subscheme := (P).divisor_reduced
  letI : Etale Q.toAtlas := Q.etale_toAtlas
  letI : IsReduced ((P).divisor.comap Q.toAtlas).subscheme :=
    (P).divisor.isReduced_subscheme_comap_of_smooth Q.toAtlas inferInstance
  let _ := complexNodeIncidence_normal B hZ hC g hg Q
  exact incidenceToDivisor ((P).divisor.comap Q.toAtlas) (singularMap Q.π) Q.boundary_support.symm

/-- The one-node locus contains the generic points of the reduced boundary
and of the incidence with one distinguished node. -/
theorem complexNodeIncidence_genericOne (Q : (P).familyChart.SchemeChart) :
    HasGenericSingleNode (complexIncidenceToDivisor B hZ hC g hg Q) := by
  let : IsLocallyNoetherian (P).familyChart.U.left.1 := complexChart_locallyNoetherian_of_smooth B hZ hC g hg
  let : Etale Q.toAtlas := Q.etale_toAtlas
  let : IsReduced (P).divisor.subscheme := (P).divisor_reduced
  let : IsReduced ((P).divisor.comap Q.toAtlas).subscheme :=
    (P).divisor.isReduced_subscheme_comap_of_smooth Q.toAtlas inferInstance
  let _ := complexNodeIncidence_normal B hZ hC g hg Q
  let _ := Q.proper
  let _ := finite_singularMap Q.π Q.nodal
  let _ : Unramified (singularMap Q.π) := Q.nodal.2
  change HasGenericSingleNode (incidenceToDivisor ((P).divisor.comap Q.toAtlas)
    (singularMap Q.π) Q.boundary_support.symm)
  apply genericSingle_of_unique_over_generic ((P).divisor.comap Q.toAtlas)
    (singularMap Q.π) Q.boundary_support.symm
  intro x hx
  apply (mem_atMostOneNodeOpen_iff _ _).mpr
  intro k _ _ a b hab ha
  exact unique_geometric_lifts_at_generic _ (complexNodeCharts_transverse B hZ hC g hg Q)
    x hx a b hab ha

/-- Normalizing the reduced moduli boundary recovers exactly the actual
node incidence on an étale chart of its universal stable curve. -/
theorem complexNodeIncidence_cartesian (Q : (P).familyChart.SchemeChart) :
    ∃ j : (relativeSingularIdeal Q.π).subscheme ⟶ _,
      IsPullback j (singularMap Q.π) (A).branchMap Q.toAtlas := by
  let : IsLocallyNoetherian (P).familyChart.U.left.1 := complexChart_locallyNoetherian_of_smooth B hZ hC g hg
  let : Etale Q.toAtlas := Q.etale_toAtlas
  let : LocallyOfFiniteType Q.toAtlas := Q.locallyOfFiniteType_toAtlas
  let _ : IsLocallyNoetherian Q.base.left.1 :=
    @LocallyOfFiniteType.isLocallyNoetherian Q.base.left.1 (P).familyChart.U.left.1
      Q.toAtlas Q.locallyOfFiniteType_toAtlas
      (complexChart_locallyNoetherian_of_smooth B hZ hC g hg)
  let : IsReduced (P).divisor.subscheme := (P).divisor_reduced
  let : IsReduced ((P).divisor.comap Q.toAtlas).subscheme :=
    (P).divisor.isReduced_subscheme_comap_of_smooth Q.toAtlas inferInstance
  let _ := Q.proper
  let _ := finite_singularMap Q.π Q.nodal
  let _ : Unramified (singularMap Q.π) := Q.nodal.2
  let _ := complexNodeIncidence_normal B hZ hC g hg Q
  have hs := Q.boundary_support.symm
  exact incidence_pullback_normalization (P).divisor Q.toAtlas (singularMap Q.π) hs
    (birational_incidenceToDivisor _ _ hs (complexNodeIncidence_genericOne B hZ hC g hg Q))

/-- The distinguished node on this chart, viewed as a branch of the fixed
object scheme of the presentation. -/
def complexNodeToBranch (Q : (P).familyChart.SchemeChart) :=
  (complexNodeIncidence_cartesian B hZ hC g hg Q).choose

theorem complexNodeToBranch_cartesian (Q : (P).familyChart.SchemeChart) :
    IsPullback (complexNodeToBranch B hZ hC g hg Q) (singularMap Q.π) (A).branchMap Q.toAtlas :=
  (complexNodeIncidence_cartesian B hZ hC g hg Q).choose_spec

/-- The chosen identification of nodes with normalized boundary branches
agrees on every refinement of two charts over the same object scheme. -/
theorem complexNodeToBranch_natural (Q R : (P).familyChart.SchemeChart)
    (k : (relativeSingularIdeal R.π).subscheme ⟶ (relativeSingularIdeal Q.π).subscheme)
    (hk : k ≫ singularMap Q.π ≫ Q.toAtlas = singularMap R.π ≫ R.toAtlas) :
    k ≫ complexNodeToBranch B hZ hC g hg Q = complexNodeToBranch B hZ hC g hg R := by
  let : IsLocallyNoetherian (P).familyChart.U.left.1 := complexChart_locallyNoetherian_of_smooth B hZ hC g hg
  let : Etale R.toAtlas := R.etale_toAtlas
  let _ := complexNodeIncidence_normal B hZ hC g hg R
  exact normalizedBranchMap_unique (P).divisor R.toAtlas (singularMap R.π)
    (complexNodeToBranch_cartesian B hZ hC g hg R)
    ((Category.assoc _ _ _).trans ((congrArg (k ≫ ·)
      (complexNodeToBranch_cartesian B hZ hC g hg Q).w).trans hk))

/-- Over a field, a lift to the normalized boundary is a node of the
specific geometric curve classified by that field point. The comparison
is an isomorphism of schemes over the field. -/
def complexFibreIncidence {I : Labelsᵒᵖ} {x : (A).Tuple I} (l : (A).GeometricLift I x) :
    FibreIncidence l.fibreMap (A).branchMap l.toChart := by
  let a := geometricFibreChart B hZ hC g hg l
  let Q := a.choose
  let b := a.choose_spec
  let v := b.choose
  let e := b.choose_spec
  let sq := e.choose_spec
  let c := complexNodeToBranch_cartesian B hZ hC g hg Q
  let _ := Q.locallyFP
  exact Eq.mp (congrArg (fun u => FibreIncidence l.fibreMap (A).branchMap u) sq.1)
    (fibreIncidence_of_chart l.fibreMap l.nodal_fibreMap sq.2.2 c)

/-- The geometric branches of the moduli boundary at this point are in
bijection with the nodes of its actual fibre, with no ordering of either set. -/
def complexBranchNodeEquiv {I : Labelsᵒᵖ} {x : (A).Tuple I} (l : (A).GeometricLift I x) :
    (A).BranchAt l.toChart ≃ FibreNodes l.fibreMap :=
  branchNodeEquiv l.fibreMap l.nodal_fibreMap (complexFibreIncidence B hZ hC g hg l)

/-- The actual distinct nodes marked by an ordered branch tuple. This
construction precedes the genus, stability and specialization of its graph. -/
def complexLabelledNodes {I : Labelsᵒᵖ} {x : (A).Tuple I} (l : (A).GeometricLift I x) :
    Fin I.unop.card ↪ FibreNodes l.fibreMap :=
  l.selectedBranches.trans (complexFibreIncidence B hZ hC g hg l).toNodes

/-- On the same geometric fibre, forgetting or permuting branch labels
retains exactly the corresponding nodes. This also covers the empty tuple. -/
theorem complexLabelledNodes_restrict_sameFibre {I J : Labelsᵒᵖ} {x : (A).Tuple I}
    (l : (A).GeometricLift I x) (u : I ⟶ J) (i : Fin J.unop.card) :
    (complexBranchNodeEquiv B hZ hC g hg l)
      ⟨((l.restrict u).selectedBranches i).val,
        ((l.restrict u).selectedBranches i).property.trans (l.restrict_toChart u)⟩ =
      complexLabelledNodes B hZ hC g hg l ((show Fin J.unop.card ↪ Fin I.unop.card from u.unop) i) := by
  let ι : Fin J.unop.card ↪ Fin I.unop.card := u.unop
  change (complexBranchNodeEquiv B hZ hC g hg l) _ =
    (complexBranchNodeEquiv B hZ hC g hg l) (l.selectedBranches (ι i))
  apply congrArg (complexBranchNodeEquiv B hZ hC g hg l)
  exact Subtype.ext (l.selectedBranches_restrict u i)

/-- Connectedness of the dual graph of one geometric stable curve. -/
theorem fibreGraph_connected {I : Labelsᵒᵖ} {x : (A).Tuple I} (l : (A).GeometricLift I x) :
    ∀ v w, l.dualGraphFibre.graph.JoinedBy (fun _ => True) v w := by
  let _ : IsIso ((Scheme.ΓSpecIso (.of l.k)).inv ≫ l.fibreMap.appTop) :=
    (CurveFamily.fibre_standing_of_isPrestableCurveFamily (A).chartFamily_stable.1.1 l.fibre.cartesian).2.1
  let _ : ConnectedSpace l.fibre.schemeObject.left.1 :=
    connectedSpace_of_isIso_globalSections l.k l.fibreMap
  let _ := l.proper_fibreMap
  let _ : IsLocallyNoetherian (Spec (.of l.k)) := isLocallyNoetherian_Spec.mpr inferInstance
  exact joined_split_fibre l.dualGraphFibre

end ComplexComparison

/-- The node sheets cover exactly the boundary of the chosen Stacks presentation
of the stable-curve stack over ℂ. The chart, the nodes and their immersions are
all supplied by the conclusion. This theorem only uses local Noetherianity of
the pre-existing atlas; it does not use its normal-crossings assertion. -/
theorem complexBoundary_branchCharts (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (g : ℕ) (hg : 2 ≤ g) :
    let P := complexPresentation B hZ hC g hg
    ∀ u : P.U.left.1, ∃ (Q : P.familyChart.SchemeChart) (v : Q.base.left.1),
      Q.toAtlas v = u ∧ ∃ (V : EtaleNeighborhood Q.base.left.1 v) (n : ℕ)
        (W : Fin n → (pullback (singularMap Q.π) V.toBase).Opens),
        sSup (Set.range W) = ⊤ ∧ Pairwise (fun i j => Disjoint (W i) (W j)) ∧
        (∀ i, IsClosedImmersion ((W i).ι ≫ pullback.snd (singularMap Q.π) V.toBase)) ∧
        ((P.divisor.comap (V.toBase ≫ Q.toAtlas)).support : Set _) =
          ⋃ i, Set.range ((W i).ι ≫ pullback.snd (singularMap Q.π) V.toBase) := by
  intro P
  let : IsLocallyNoetherian P.familyChart.U.left.1 := complexChart_locallyNoetherian_of_smooth B hZ hC g hg
  intro u
  obtain ⟨Q, v, hv⟩ := P.familyChart.exists_schemeChart u
  exact ⟨Q, v, hv, Q.boundary_sheets v⟩

end Moduli.Curves.BoundaryAtlas

end
