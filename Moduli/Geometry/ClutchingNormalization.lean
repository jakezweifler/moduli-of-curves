module

public import Moduli.Geometry.ClutchingSingular
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Components
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne

/-!
# Normalization of the geometric fibres of a clutching

The pullback of the gluing morphism is finite and is an isomorphism over
the complement of the pulled-back node sections. Its source is smooth
over the new base, and the preimage of the omitted sections is étale over
that base. Thus both schemes have their generic points in the isomorphism
locus. Over a normal locally Noetherian base this identifies the morphism
with the normalization. The argument needs no commutation theorem for
arbitrary pushouts or arbitrary normalizations under base change.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Moduli.Curves.Clutching.Pinching

variable {S T X Y Z : Scheme.{0}} {π : X ⟶ S} {E : Type} [Finite E]
  [IsSeparated π] (D : Pinching π E)
  {b : T ⟶ S} {p : Y ⟶ T} {j : Y ⟶ D.curve} {q : Z ⟶ X} {a : Z ⟶ Y}

/-- The isomorphism on the complement of the identified sections survives
every change of base on the glued curve. -/
theorem away_iso_after_baseChange (sz : IsPullback q a D.glue j) :
    IsIso (a ∣_ (j ⁻¹ᵁ D.away)) := by
  have big := ((isPullback_morphismRestrict a (j ⁻¹ᵁ D.away)).paste_vert sz.flip).flip
  rw [← morphismRestrict_ι] at big
  exact (big.of_right' (isPullback_morphismRestrict D.glue D.away).flip).isIso_snd_of_isIso
    D.away_iso

variable [SmoothOfRelativeDimension 1 π]

/-- After any base change the inverse image of the complement of the nodes
is dense on the source. -/
theorem dense_after_baseChange (sq : IsPullback j p D.toBase b)
    (sz : IsPullback q a D.glue j) : Dense (a ⁻¹' (j ⁻¹' (D.away : Set D.curve))) := by
  have src : IsPullback q (a ≫ p) π b := by
    simpa only [D.glue_over] using sz.paste_vert sq
  have sm : SmoothOfRelativeDimension 1 (a ≫ p) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) src inferInstance
  have := D.flags_closed
  have he₀ : Etale (D.flags ≫ π) := by rw [D.flags_over]; exact etale_fold _ _
  have he : Etale (pullback.snd D.flags q ≫ a ≫ p) :=
    MorphismProperty.of_isPullback (P := @Etale)
      ((IsPullback.of_hasPullback D.flags q).paste_vert src) he₀
  refine (dense_compl_of_etale (a ≫ p) (pullback.snd D.flags q)).mono ?_
  intro z hz
  change j (a z) ∈ D.away
  rw [← Scheme.Hom.comp_apply, ← sz.w, Scheme.Hom.comp_apply, D.glue_mem_away_iff]
  rw [Scheme.Pullback.range_snd] at hz
  exact hz

variable [IsLocallyNoetherian Y]

theorem birational_after_baseChange (sq : IsPullback j p D.toBase b)
    (sz : IsPullback q a D.glue j) : IsBirational a := by
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have : IsFinite a := MorphismProperty.of_isPullback (P := @IsFinite) sz D.glue_finite
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian a
  have hs : Surjective a := MorphismProperty.of_isPullback (P := @Surjective) sz D.glue_surjective
  let U := j ⁻¹ᵁ D.away
  have hd : Dense (a ⁻¹' (U : Set Y)) := D.dense_after_baseChange sq sz
  have hU : Dense (U : Set Y) :=
    (hs.surj.denseRange.dense_image a.continuous hd).mono (Set.image_preimage_subset _ _)
  exact isBirational_of_isIso_morphismRestrict a U (D.away_iso_after_baseChange sz)
    (fun _ hx => scheme_genericPoints_mem_dense_open Z (a ⁻¹ᵁ U).isOpen hd hx)
    (fun _ hy => scheme_genericPoints_mem_dense_open Y U.isOpen hU hy)

/-- In particular the vertex curves, pulled back to a field-valued point,
are the normalization of the fibre of the glued curve at that point. -/
theorem normalization_after_baseChange [IsNormal T]
    (sq : IsPullback j p D.toBase b) (sz : IsPullback q a D.glue j) :
    ∃ e : Z ≅ Y.normalizationScheme (finite_irreducibleComponents_of_isCompact Y),
      e.hom ≫ Y.normalization (finite_irreducibleComponents_of_isCompact Y) = a := by
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have : IsFinite a := MorphismProperty.of_isPullback (P := @IsFinite) sz D.glue_finite
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian a
  have src : IsPullback q (a ≫ p) π b := by
    simpa only [D.glue_over] using sz.paste_vert sq
  have : Smooth (a ≫ p) := MorphismProperty.of_isPullback (P := @Smooth) src inferInstance
  have : IsNormal Z := isNormal_of_smooth (a ≫ p)
  have hb := D.birational_after_baseChange sq sz
  exact Scheme.exists_iso_normalizationScheme_of_isIntegralHom_of_isBirational
    (finite_irreducibleComponents_of_isCompact Y) a
    (fun U hU => finite_irreducibleComponents_of_isCompact Z _ (a.isCompact_preimage hU))
    (fun U _ => hb.morphismRestrict U)

/-- Field-valued points have normal base automatically. No smoothness or
reducedness assumption on the glued fibre is needed. -/
theorem normalization_after_field {K : Type} [Field K]
    {t : Spec (.of K) ⟶ S} {r : Y ⟶ Spec (.of K)}
    (sq : IsPullback j r D.toBase t) (sz : IsPullback q a D.glue j) :
    ∃ e : Z ≅ Y.normalizationScheme (finite_irreducibleComponents_of_isCompact Y),
      e.hom ≫ Y.normalization (finite_irreducibleComponents_of_isCompact Y) = a := by
  have : IsNormal (Spec (.of K)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed K)
  exact D.normalization_after_baseChange sq sz

end Moduli.Curves.Clutching.Pinching
end
