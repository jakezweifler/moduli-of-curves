module

public import Moduli.Geometry.CutPieces
import StacksFrontier.AlgebraicGeometry.Curves.NodalEtaleComposition
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyBaseChange
import StacksFrontier.AlgebraicGeometry.Curves.StableLocus.NodalConnectedLocus
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Proper
import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedConnected
import StacksFrontier.AlgebraicGeometry.Quot.PrestableCurveFamilyFibres

/-!
# Geometric fibres of a split Stein piece

For a sheet W of the pulled-back Stein factor, its inverse image on the
fibre is itself a fibre of the first morphism in the Stein factorization.
This proves connectedness, properness and the assertions needed to apply
the genus formula on the piece.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Moduli.Curves.PointedBoundary.Atlas.CurveModel

namespace Moduli.Curves.PointedBoundary.CutComparison

/-- Recover the hypotheses for numbering a connected proper nodal curve.
The point of Spec K has residue field canonically isomorphic to K. -/
theorem numberingFactsOfNodal {K : Type} [Field K] {T : Scheme.{0}}
    (f : T ⟶ Spec (.of K)) [IsProper f] [GeometricallyConnected f]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) :
    NumberingFibreFacts f (genus f) := by
  let _ : GeometricallyReduced f := geometricallyReduced_of_isAtWorstNodalOfRelativeDimensionOne f hf
  have hΓ := Stacks.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper K f
  let _ : Nonempty T := (GeometricallyConnected.connectedSpace_of_subsingleton f).toNonempty
  let s : Spec (.of K) := default
  let ρ := (Spec (.of K)).fromSpecResidueField s
  let _ : IsIso ρ := isIso_fromSpecResidueField_of_field K s
  let g := f ≫ inv ρ
  have hg : g ≫ ρ = f := by simp [g]
  have sq : IsPullback (𝟙 T) g f ρ := IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hg]⟩
  obtain ⟨hd, hn⟩ := Stacks.Models.hasAtWorstNodalSingularities_of_isPullback_fiber hf s sq
  refine ⟨inferInstance, hf, hΓ, hd, ?_, rfl⟩
  let φ : CommRingCat.of K ⟶ CommRingCat.of ((Spec (.of K)).residueField s) := Spec.preimage ρ
  have hφ : Spec.map φ = ρ := Spec.map_preimage ρ
  let _ : IsIso (Spec.map φ) := by rw [hφ]; infer_instance
  let _ : IsIso (Scheme.Spec.map φ.op) := inferInstanceAs (IsIso (Spec.map φ))
  let _ : IsIso φ.op := isIso_of_reflects_iso φ.op Scheme.Spec
  have hφiso : IsIso φ := isIso_of_op φ
  have hgft : LocallyOfFiniteType g :=
    @locallyOfFiniteType_of_comp _ _ _ g ρ (by
      rw [hg]
      exact @IsProper.toLocallyOfFiniteType _ _ f ‹IsProper f›)
  exact @Stacks.Curves.hasAtWorstNodalSingularities_of_isIso
    _ _ _ _ _ _ g f hgft hd (𝟙 T) inferInstance φ hφiso
    (by
      rw [Category.id_comp]
      exact (congrArg (fun k => g ≫ k) hφ).trans hg) hn


local instance (priority := 2000) properQuasiSeparated
    {X Y : Scheme.{0}} (p : X ⟶ Y) [hp : IsProper p] :
    QuasiSeparated p :=
  @IsSeparated.instQuasiSeparated _ _ p
    (@IsProper.toIsSeparated _ _ p hp)
local instance (priority := 2000) properQuasiCompact
    {X Y : Scheme.{0}} (p : X ⟶ Y) [hp : IsProper p] :
    QuasiCompact p :=
  @instQuasiCompactOfUniversallyClosed _ _ p
    (@IsProper.toUniversallyClosed _ _ p hp)
/-- An active closed sheet has a unique lift of x. Its inverse image in
Z is the geometric fibre over the corresponding point of the Stein factor.
We only need the sheet to be monic once we have chosen this lift. -/
private theorem steinSheetSquare {Y S U Z : Scheme.{0}} (p : Y ⟶ S) [IsProper p]
    (u : U ⟶ S) (W : (pullback p.fromNormalization u).Opens)
    [IsClosedImmersion (W.ι ≫ pullback.snd p.fromNormalization u)]
    {K : Type} [Field K] (x : Spec (.of K) ⟶ U)
    (t : Spec (.of K) ⟶ W.toScheme)
    (ht : t ≫ W.ι ≫ pullback.snd p.fromNormalization u = x)
    {a : Z ⟶ Y} {q : Z ⟶ Spec (.of K)} (cart : IsPullback a q p (x ≫ u))
    (l : Z ⟶ pullback p.fromNormalization u)
    (hl : l ≫ pullback.fst p.fromNormalization u = a ≫ p.toNormalization)
    (hr : l ≫ pullback.snd p.fromNormalization u = q ≫ x) :
    IsPullback ((l ⁻¹ᵁ W).ι ≫ a) ((l ⁻¹ᵁ W).ι ≫ q) p.toNormalization
      (t ≫ W.ι ≫ pullback.fst p.fromNormalization u) := by
  let i := (l ⁻¹ᵁ W).ι
  let h := pullback.fst p.fromNormalization u
  let b := t ≫ W.ι ≫ h
  have fac : (l ∣_ W) = (i ≫ q) ≫ t := by
    apply (cancel_mono (W.ι ≫ pullback.snd p.fromNormalization u)).mp
    rw [← Category.assoc (l ∣_ W), morphismRestrict_ι]
    simp only [i, Category.assoc, hr, ht]
  have down : b ≫ p.fromNormalization = x ≫ u := by
    rw [← ht]
    simp only [b, h, Category.assoc, pullback.condition]
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [Category.assoc, ← hl, ← Category.assoc, ← morphismRestrict_ι, fac]
    simp only [i, Category.assoc]
  · intro T d d' ha hq
    apply (cancel_mono (l ⁻¹ᵁ W).ι).mp
    apply cart.hom_ext
    · simpa only [Category.assoc] using ha
    · simpa only [Category.assoc] using hq
  · intro T y r hy
    change y ≫ p.toNormalization = r ≫ b at hy
    have compat : y ≫ p = r ≫ x ≫ u := calc
      y ≫ p = (y ≫ p.toNormalization) ≫ p.fromNormalization := by
        rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
      _ = r ≫ x ≫ u := by rw [hy, Category.assoc, down]
    obtain ⟨d, hd, hd'⟩ := cart.exists_lift y r compat
    have eq : (r ≫ t) ≫ W.ι = d ≫ l := by
      apply pullback.hom_ext
      · simp only [Category.assoc, hl]
        rw [← Category.assoc d a, hd, hy]
      · simp only [Category.assoc, hr, ht]
        rw [← Category.assoc d q, hd']
    obtain ⟨m, _, hm⟩ := (isPullback_morphismRestrict l W).exists_lift (r ≫ t) d eq
    exact ⟨m, by rw [← Category.assoc, hm, hd], by rw [← Category.assoc, hm, hd']⟩

/-- All the fibrewise input for the genus and connectivity of one Stein
piece. There is no stability requirement on this partial normalization. -/
theorem steinPieceFacts {Y S U Z : Scheme.{0}} (p : Y ⟶ S) [IsProper p]
    (hp : IsAtWorstNodalOfRelativeDimensionOne p) (hc : GeometricallyConnected p.toNormalization)
    (u : U ⟶ S) (W : (pullback p.fromNormalization u).Opens)
    [IsClosedImmersion (W.ι ≫ pullback.snd p.fromNormalization u)]
    {K : Type} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ U)
    (hx : x default ∈ Set.range (W.ι ≫ pullback.snd p.fromNormalization u))
    {a : Z ⟶ Y} {q : Z ⟶ Spec (.of K)} (cart : IsPullback a q p (x ≫ u))
    (l : Z ⟶ pullback p.fromNormalization u)
    (hl : l ≫ pullback.fst p.fromNormalization u = a ≫ p.toNormalization)
    (hr : l ≫ pullback.snd p.fromNormalization u = q ≫ x) :
    NumberingFibreFacts ((l ⁻¹ᵁ W).ι ≫ q) (genus ((l ⁻¹ᵁ W).ι ≫ q)) := by
  obtain ⟨t, ht, _⟩ := LocalBranches.lift_fieldPoint (W.ι ≫ pullback.snd p.fromNormalization u) x hx
  have sq := steinSheetSquare p u W x t ht cart l hl hr
  let _ : IsProper ((l ⁻¹ᵁ W).ι ≫ q) :=
    MorphismProperty.of_isPullback (P := @IsProper) sq
      (Stacks.SteinFactorization.isProper_toNormalization p)
  let _ : GeometricallyConnected ((l ⁻¹ᵁ W).ι ≫ q) :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq hc
  exact numberingFactsOfNodal _ (isAtWorstNodalOfRelativeDimensionOne_comp_etale q _
    (IsAtWorstNodalOfRelativeDimensionOne.of_isPullback cart hp))

end Moduli.Curves.PointedBoundary.CutComparison

end
