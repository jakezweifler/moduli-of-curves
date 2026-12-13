module

public import Moduli.Geometry.ClutchingStability
public import Moduli.Geometry.BoundaryGraph
import Moduli.Curves.LocalBranches
import StacksFrontier.AlgebraicGeometry.Chow.ClopenDecomposition.Coproduct
import StacksFrontier.AlgebraicGeometry.ClosedCoverGlue.Basic
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalTails.DualizingSheafDegree
import StacksFrontier.AlgebraicGeometry.Curves.NodalVectorFieldsVanishing
import StacksFrontier.AlgebraicGeometry.Curves.SmoothVectorFields
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedPoint

/-!
# Geometry of each numbered piece

The component of the normalization at a numbered vertex is isomorphic over
the field to the normalization of a reduced component of the original
curve. Connectedness in dimension one rules out isolated zero-dimensional
components. Each normalization is then a smooth proper curve, and the
algebraically closed field supplies a rational point.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Moduli.CGP
open Moduli.Curves.Clutching Moduli.Curves.LocalBranches Stacks.Curves

namespace Moduli.Curves.PointedBoundary.FibreNumbering

variable {K : Type} [Field K] {X : Scheme.{0}} {g n k : ℕ} {f : X ⟶ Spec (.of K)}
  {m : Fin n → X} {l : Fin k → X} (D : FibreNumbering f m l)

set_option maxHeartbeats 1600000 in
/-- Keep the isomorphism with a normalized irreducible component, including
its map over the ground field. -/
theorem piece_over_component [IsProper f] (v : Fin D.vertexCount) :
    ∃ (Z : irreducibleComponents X)
      (e : piece D v ≅ normalizationSchemeOverField K (X.reducedComponentι Z ≫ f)),
      e.hom ≫ normalizationOverField K (X.reducedComponentι Z ≫ f) ≫
        X.reducedComponentι Z ≫ f =
      (pieceIdeal D v).subschemeι ≫
        X.normalization (@finite_irreducibleComponents_of_isCompact X D.locallyNoetherian) ≫ f := by
  classical
  let _ := D.locallyNoetherian
  let H := finite_irreducibleComponents_of_isCompact X
  let Y := X.normalizationScheme H
  let ν := X.normalization H
  let W (Z : irreducibleComponents X) :=
    (X.reducedComponent Z).normalizationScheme (X.finite_irreducibleComponents_reducedComponent Z)
  obtain ⟨e,he⟩ := X.exists_iso_normalizationScheme_sigma_reducedComponent H
  obtain ⟨z,hz⟩ := (D.vertices v).property.1.nonempty
  let U := (sigmaOpenCover W).pushforwardIso e.hom
  let Z : irreducibleComponents X := U.idx z
  let j := Sigma.ι W Z ≫ e.hom
  let _ : IsOpenImmersion (Sigma.ι W Z) := (sigmaOpenCover W).map_prop Z
  let _ : IsClosedImmersion (Sigma.ι W Z) := Stacks.Chow.isClosedImmersion_sigmaι W Z
  let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (Sigma.ι W Z ≫ e.hom))
  let _ : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (Sigma.ι W Z ≫ e.hom))
  have hj : z ∈ Set.range j := U.covers z
  have cl : IsClopen (Set.range j) :=
    ⟨j.isClosedEmbedding.isClosed_range, IsOpenImmersion.isOpen_range j⟩
  have irr : IsIrreducible (Set.range j) := by
    let _ : IsIntegral (W Z) := (X.reducedComponent Z).isIntegral_normalizationScheme _
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (W Z)).image j j.continuous.continuousOn
  have sub : (D.vertices v).val ⊆ Set.range j :=
    (D.vertices v).property.1.isPreirreducible.isPreconnected.subset_isClopen cl ⟨z,hz,hj⟩
  have ran : Set.range j = (D.vertices v).val :=
    Set.Subset.antisymm ((D.vertices v).property.2 irr sub) sub
  let i := (pieceIdeal D v).subschemeι
  have ri : Set.range i = (D.vertices v).val :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  let _ : IsNormal Y := X.isNormal_normalizationScheme H
  let _ : IsOpenImmersion i := StacksTag09NE.isOpenImmersion_of_closedImmersion_of_open_range i
    ((ri.trans ran.symm).symm ▸ cl.isOpen)
  let b := IsOpenImmersion.isoOfRangeEq i j (ri.trans ran.symm)
  have bi : b.hom ≫ j = i := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have proj : j ≫ ν = normalizationOverField K (X.reducedComponentι Z ≫ f) ≫
      X.reducedComponentι Z := by
    change (Sigma.ι W Z ≫ e.hom) ≫ X.normalization H = _
    exact (Category.assoc _ _ _).trans ((congrArg (fun h => Sigma.ι W Z ≫ h) he).trans
      (Sigma.ι_comp_desc (fun Z : irreducibleComponents X =>
        (X.reducedComponent Z).normalization (X.finite_irreducibleComponents_reducedComponent Z) ≫
          X.reducedComponentι Z) Z))
  refine ⟨Z,b,?_⟩
  change b.hom ≫ normalizationOverField K (X.reducedComponentι Z ≫ f) ≫
    X.reducedComponentι Z ≫ f = i ≫ ν ≫ f
  rw [← Category.assoc (normalizationOverField K (X.reducedComponentι Z ≫ f)),
    ← proj, Category.assoc j ν,
    ← Category.assoc b.hom, bi]

variable [IsAlgClosed K]

private theorem normalized_curve_geometry {C : Scheme.{0}} (p : C ⟶ Spec (.of K))
    [IsProper p] [IsCurve K p] :
    let q := normalizationOverField K p ≫ p
    IsProper q ∧ SmoothOfRelativeDimension 1 q ∧ GeometricallyConnected q := by
  let q := normalizationOverField K p ≫ p
  let hq : IsCurve K q := isCurve_normalizationOverField_comp K p
  let _ : Smooth q := smooth_normalizationOverField_of_isCurve p
  refine ⟨isProper_normalizationOverField_comp K p,
    smoothOfRelativeDimension_one_of_isCurve q, ?_⟩
  let _ : LocallyOfFiniteType q := hq.toIsVariety.toLocallyOfFiniteType
  let _ : IsIntegral (normalizationSchemeOverField K p) := hq.toIsVariety.toIsIntegral
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥(normalizationSchemeOverField K p))
  obtain ⟨s,hs⟩ := lift_geometricPoint_of_mem_range q (𝟙 (Spec (.of K)))
    ⟨x,Subsingleton.elim _ _⟩
  exact geometricallyConnected_of_connectedSpace_of_section q s hs

set_option maxHeartbeats 1200000 in
/-- A numbered normalized component is a smooth proper geometrically
connected curve over the given algebraically closed field. -/
theorem piece_geometry (facts : Atlas.CurveModel.NumberingFibreFacts f g)
    [ConnectedSpace X] (v : Fin D.vertexCount) :
    let r := (pieceIdeal D v).subschemeι ≫
      X.normalization (@finite_irreducibleComponents_of_isCompact X D.locallyNoetherian) ≫ f
    IsProper r ∧ SmoothOfRelativeDimension 1 r ∧ GeometricallyConnected r := by
  let _ := D.locallyNoetherian
  let _ : IsProper f := facts.proper
  let _ : UniversallyClosed f := facts.proper.toUniversallyClosed
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let _ : AlgebraicGeometry.IsNoetherian X := {}
  let _ : X.Over (Spec (.of K)) := ⟨f⟩
  let _ : IsProper (X ↘ Spec (.of K)) := facts.proper
  have heq : Equidimensional X :=
    equidimensional_of_connectedSpace_of_topologicalKrullDim_eq_one facts.dimension
  obtain ⟨Z,e,he⟩ := D.piece_over_component v
  let p := X.reducedComponentι Z ≫ f
  let _ : IsCurve K p := isCurve_componentStructure (k := K) heq facts.dimension Z
  let _ : IsProper p := inferInstanceAs (IsProper (X.reducedComponentι Z ≫ f))
  let q := normalizationOverField K p ≫ p
  let r := (pieceIdeal D v).subschemeι ≫
    X.normalization (@finite_irreducibleComponents_of_isCompact X D.locallyNoetherian) ≫ f
  have sq : IsPullback e.hom r q (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id r).symm⟩
  obtain ⟨hp,hs,hc⟩ := normalized_curve_geometry p
  exact ⟨MorphismProperty.of_isPullback (P := @IsProper) sq hp,
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) sq hs,
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq hc⟩

end Moduli.Curves.PointedBoundary.FibreNumbering
end
