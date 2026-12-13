module

public import Moduli.Geometry.ClutchingRationalComponents
public import Moduli.Geometry.ClutchingConstruction
import StacksFrontier.AlgebraicGeometry.ClosedCoverGlue.Basic
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.GeometricGenusNormalizationBound

/-!
# The weights of a pinched family

The scheme on the vertex side of the normalization is a pullback of the
vertex atlas. Its arithmetic genus is therefore the vertex weight. In this
argument only geometric points belonging to the chosen site are needed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP
open Moduli.Curves.LocalBranches Moduli.CGP.DeltaG Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
    {G : DeltaGN.StableGraph g n} {K : Type} [Field K]

/-- Read the genus on any presentation of the field fibre. -/
theorem Atlas.CurveModel.genus_at_field
    {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
    (C : A.CurveModel) (hk : B.Contains (Spec (.of K)))
    {a : Spec (.of K) ⟶ A.groupoid.objects.left} {V : Scheme.{0}}
    {j : V ⟶ C.total.left.1} {p : V ⟶ Spec (.of K)}
    (sq : IsPullback j p C.π a) : genus p = g := by
  let Q := C.globalNodeModel
  let z := Q.fieldPointAt hk a
  obtain ⟨T, t, m, cart, hg⟩ := PointedFamilyBoundary.fibreGenus A.presentation.chartObject z
  obtain ⟨r, _, hs⟩ := Q.representedAtField hk a T t m cart
  let e := sq.isoIsPullback _ _ hs
  have he : e.hom ≫ t.left.hom = p := sq.isoIsPullback_hom_snd _ _ hs
  have ht : IsProper t.left.hom :=
    MorphismProperty.of_isPullback (P := @IsProper) hs Q.proper
  exact (congrArg genus he).symm.trans ((@genus_comp_iso_eq K _ _ _ t.left.hom ht e).trans hg)

namespace VertexModels

variable (P : VertexModels B hZ hC G)

theorem vertex_genus (hk : B.Contains (Spec (.of K)))
    (b : Spec (.of K) ⟶ P.product) (i : G.graph.Vertex) :
    genus ((P.components.baseChange b).π i) = G.graph.weight i := by
  have sq : IsPullback (pullback.snd b (P.components.π i))
      ((P.components.baseChange b).π i) (P.components.π i) b :=
    (IsPullback.of_hasPullback b (P.components.π i)).flip
  have right : IsPullback (pullback.snd (P.restriction i) (P.model i).π)
      (P.components.π i) (P.model i).π (P.restriction i) :=
    (IsPullback.of_hasPullback _ _).flip
  exact (P.model i).genus_at_field hk (sq.paste_horiz right)

/-- An open immersion whose image is an entire irreducible component of a
normalization identifies its domain with the reduced closed component. -/
theorem normalized_piece_iso {X V : Scheme.{0}}
    (H : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (Z : ↥(irreducibleComponents (X.normalizationScheme H)))
    (j : V ⟶ X.normalizationScheme H) [IsOpenImmersion j]
    (hj : Set.range j = Z.val) :
    let D := Scheme.IdealSheafData.vanishingIdeal (X := X.normalizationScheme H)
      ⟨Z.val, isClosed_of_mem_irreducibleComponents _ Z.property⟩
    ∃ e : V ≅ D.subscheme, e.hom ≫ D.subschemeι = j := by
  intro D
  let _ := X.isNormal_normalizationScheme H
  have hd : Set.range D.subschemeι = Z.val :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have he : Set.range j = Set.range D.subschemeι := hj.trans hd.symm
  let _ : IsOpenImmersion D.subschemeι :=
    StacksTag09NE.isOpenImmersion_of_closedImmersion_of_open_range D.subschemeι
      (by rw [← he]; exact IsOpenImmersion.isOpen_range j)
  exact ⟨IsOpenImmersion.isoOfRangeEq j D.subschemeι he,
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩

/-- Comparing genera using the inverse isomorphism only requires
properness of the original vertex curve. -/
theorem genus_of_normalized_piece {X V : Scheme.{0}} (L : IsLocallyNoetherian X)
    (p : X ⟶ Spec (.of K)) (q : V ⟶ Spec (.of K)) [IsProper q]
    (Z : ↥(irreducibleComponents
      (X.normalizationScheme (@finite_irreducibleComponents_of_isCompact X L))))
    (j : V ⟶ X.normalizationScheme (@finite_irreducibleComponents_of_isCompact X L))
    [IsOpenImmersion j] (hj : Set.range j = Z.val)
    (hp : j ≫ X.normalization (@finite_irreducibleComponents_of_isCompact X L) ≫ p = q) :
    SplitFibre.componentGenus p L Z = genus q := by
  let H := @finite_irreducibleComponents_of_isCompact X L
  let D := Scheme.IdealSheafData.vanishingIdeal (X := X.normalizationScheme H)
    ⟨Z.val, isClosed_of_mem_irreducibleComponents _ Z.property⟩
  obtain ⟨e,he⟩ := normalized_piece_iso H Z j hj
  have eq : e.inv ≫ q = D.subschemeι ≫ X.normalization H ≫ p := by
    rw [← hp, ← he, Category.assoc, Iso.inv_hom_id_assoc]
  exact (congrArg genus eq).symm.trans (genus_comp_iso_eq K q e.symm)

namespace PinchingData

variable {P} (Q : PinchingData P)

/-- Identification of the weighted vertices on an arbitrary presentation of
a field fibre, in particular the geometric points of the parameter product. -/
theorem graph_at_field (hk : B.Contains (Spec (.of K)))
    {b : Spec (.of K) ⟶ P.product} {X : Scheme.{0}} {j : X ⟶ P.components.curve Q.affine}
    {p : X ⟶ Spec (.of K)} (sq : IsPullback j p (P.family Q.affine) b) :
    GraphIdentification G p := by
  let _ : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) sq Q.proper
  let _ : LocallyOfFiniteType p := @IsProper.toLocallyOfFiniteType _ _ p ‹IsProper p›
  let _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let D := P.components.baseChange b
  obtain ⟨e,v,_,hp,hr⟩ := P.normalized_components Q.affine sq
  refine ⟨‹IsLocallyNoetherian X›,v,?_⟩
  intro i
  let _ : IsOpenImmersion (D.part i) := (sigmaOpenCover D.X).map_prop i
  let _ : IsProper (D.π i) := D.proper i
  refine Eq.trans (genus_of_normalized_piece _ p (D.π i) (v i)
    (D.part i ≫ e.hom) (hr i) ?_) (P.vertex_genus hk b i)
  rw [Category.assoc, ← Category.assoc e.hom, hp, D.part_projection]

theorem geometricGraph : Q.GeometricGraph := by
  intro s
  exact Q.graph_at_field (chartPointField_in_site B P.product_mem (𝟙 P.product) s)
    (IsPullback.of_hasPullback (P.family Q.affine) (geometricPoint s))

theorem genus_eq (s : P.product) :
    genus ((P.family Q.affine).fiberToSpecResidueField s) = g :=
  Q.genus_of_geometricGraph Q.geometricGraph s

end PinchingData
end VertexModels
end Moduli.Curves.PointedBoundary
end
