module

public import Moduli.Geometry.ClutchingProduct
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Restriction to the open smooth loci of the vertex charts

The overlap scheme of a restricted chart consists of the arrows whose
two endpoints are in the open. There is no invariance assumption on the
chosen open subscheme.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Moduli.CGP.DeltaGN.SmoothStrata.ProductChart

/-- Restrict the schemes of arrows at the vertices to the given opens
and retain the original overlap relation on their points. -/
def openArrows {K : Type} [Field K] {I : Type} {X Y : I → Scheme.{0}}
    (U : ∀ i, (X i).Opens) (f : ∀ i, X i ⟶ Spec (.of K))
    (s t : ∀ i, Y i ⟶ X i) («over» : ∀ i, t i ≫ f i = s i ≫ f i)
    (e : ∀ i, X i ⟶ Y i)
    (hs : ∀ i, e i ≫ s i = 𝟙 _) (ht : ∀ i, e i ≫ t i = 𝟙 _) :
    Arrows (fun i => (U i).toScheme) (fun i => (U i).ι ≫ f i)
      (fun i x y => ∃ r, s i r = (U i).ι x ∧ t i r = (U i).ι y) := by
  let V (i : I) : (Y i).Opens := (s i ⁻¹ᵁ U i) ⊓ (t i ⁻¹ᵁ U i)
  have h (i : I) : U i ≤ e i ⁻¹ᵁ V i := by
    intro x hx
    refine ⟨?_, ?_⟩
    · change s i (e i x) ∈ U i
      rw [← Scheme.Hom.comp_apply, hs]
      exact hx
    · change t i (e i x) ∈ U i
      rw [← Scheme.Hom.comp_apply, ht]
      exact hx
  refine
    { A := fun i => (V i).toScheme
      src := fun i => (s i).resLE (U i) (V i) inf_le_left
      dst := fun i => (t i).resLE (U i) (V i) inf_le_right
      «over» := ?_
      id := fun i => (e i).resLE (V i) (U i) (h i)
      id_src := ?_
      id_dst := ?_
      lift := ?_ }
  · intro i
    rw [← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Category.assoc, «over»]
  · intro i
    apply (cancel_mono (U i).ι).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, hs, Category.comp_id, Category.id_comp]
  · intro i
    apply (cancel_mono (U i).ι).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, ht, Category.comp_id, Category.id_comp]
  · rintro i x y ⟨r, hr, hr'⟩
    have hrV : r ∈ V i := by
      refine ⟨?_, ?_⟩
      · change s i r ∈ U i
        rw [hr]
        exact x.property
      · change t i r ∈ U i
        rw [hr']
        exact y.property
    let z : (V i).toScheme := ⟨r, hrV⟩
    refine ⟨z, ?_, ?_⟩
    · apply (U i).ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply]
      exact hr
    · apply (U i).ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply]
      exact hr'

end Moduli.CGP.DeltaGN.SmoothStrata.ProductChart
end
