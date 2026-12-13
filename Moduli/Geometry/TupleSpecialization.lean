module

public import Moduli.Geometry.SurvivingSheets
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Étale descent and the identities of the selected edges

The original tuple space lives inside a power R of the boundary over S.
Pull R back along the chart that splits the nodes. A coordinate selecting a
node on the power gives a morphism to the curve over the chart, so membership
in a fixed closed sheet is closed on the pulled-back power. We shrink there,
then project an open down to the original power.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Moduli.CGP Moduli.Curves.LocalBranches Moduli.Curves.PersistentNode
open Moduli.Curves.SheetTransport

namespace Moduli.Curves.PointedBoundary.CutComparison

variable {X S R V : Scheme.{0}} {K : Type} [Field K] {g n k : ℕ}
    {f : X ⟶ S} {m : Fin n → (S ⟶ X)} {a : R ⟶ S} {d : Fin k → (R ⟶ X)}
    {w : Spec (.of K) ⟶ R} {A : Curve K g n k}

/-- Specifying the section morphisms avoids an invalid inference from a pair
of equalities of underlying points into a scheme fibre product. -/
structure OnPower (A : Curve K g n k) (f : X ⟶ S) (m : Fin n → (S ⟶ X))
    (a : R ⟶ S) (d : Fin k → (R ⟶ X)) (w : Spec (.of K) ⟶ R) where
  j : A.Z ⟶ X
  cart : IsPullback j A.p f (w ≫ a)
  mark : Fin n → (Spec (.of K) ⟶ A.Z)
  mark_id : ∀ i, mark i ≫ A.p = 𝟙 _
  mark_map : ∀ i, mark i ≫ j = (w ≫ a) ≫ m i
  mark_val : ∀ i, mark i default = A.marks i
  node : Fin k → (Spec (.of K) ⟶ A.Z)
  node_id : ∀ i, node i ≫ A.p = 𝟙 _
  node_map : ∀ i, node i ≫ j = w ≫ d i
  node_val : ∀ i, node i default = A.selected i

def coordinate (a : R ⟶ S) (f : X ⟶ S) (b : V ⟶ S) (u : R ⟶ X) (hu : u ≫ f = a) :
    pullback a b ⟶ pullback f b :=
  pullback.lift (pullback.fst a b ≫ u) (pullback.snd a b)
    (by rw [Category.assoc, hu, pullback.condition])

theorem placeOnChart (P : OnPower A f m a d w) (hm : ∀ i, m i ≫ f = 𝟙 _)
    (hd : ∀ i, d i ≫ f = a) (b : V ⟶ S)
    (v : Spec (.of K) ⟶ pullback a b) (hv : v ≫ pullback.fst a b = w) :
    ∃ Q : Placement A (pullback.snd f b) (fun i => baseSection f b (m i) (hm i))
        (v ≫ pullback.snd a b),
      ∀ i, Q.j (A.selected i) = coordinate a f b (d i) (hd i) (v default) := by
  let z := v ≫ pullback.snd a b
  have hz : z ≫ b = w ≫ a := by
    change (v ≫ pullback.snd a b) ≫ b = w ≫ a
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hv]
  obtain ⟨l, cart, fac⟩ := changeBase P.cart b z hz
  have marks (i) : P.mark i ≫ l = z ≫ baseSection f b (m i) (hm i) := by
    apply pullback.hom_ext
    · rw [Category.assoc, fac, P.mark_map, Category.assoc z (baseSection f b (m i) (hm i)),
        baseSection_fst, ← Category.assoc z b, hz]
    · rw [Category.assoc, cart.w, ← Category.assoc, P.mark_id, Category.id_comp,
        Category.assoc, baseSection_snd, Category.comp_id]
  have nodes (i) : P.node i ≫ l = v ≫ coordinate a f b (d i) (hd i) := by
    apply pullback.hom_ext
    · rw [Category.assoc, fac, P.node_map, Category.assoc, coordinate, pullback.lift_fst,
        ← Category.assoc, hv]
    · rw [Category.assoc, cart.w, ← Category.assoc, P.node_id, Category.id_comp,
        Category.assoc, coordinate, pullback.lift_snd]
  refine ⟨⟨l, cart, ?_⟩, ?_⟩
  · intro i
    rw [← P.mark_val i]
    exact congrArg (fun r : Spec (.of K) ⟶ pullback f b => r default) (marks i)
  · intro i
    change l (A.selected i) = _
    rw [← P.node_val i]
    exact congrArg (fun r : Spec (.of K) ⟶ pullback f b => r default) (nodes i)

/-- Descent from a split node chart. Neither the set of irreducible
components nor the dual graph is assumed locally constant. -/
theorem onPower [IsLocallyNoetherian S] [IsProper f] [IsAlgClosed K]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    (hm : ∀ i, m i ≫ f = 𝟙 _)
    (smooth : ∀ i z, m i z ∉ Set.range (relativeSingularIdeal f).subschemeι)
    (hd : ∀ i, d i ≫ f = a) (P : OnPower A f m a d w) :
    ∃ O : Set R, IsOpen O ∧ w default ∈ O ∧
      ∀ {L : Type} [Field L] [IsAlgClosed L] (u : Spec (.of L) ⟶ R), u default ∈ O →
        ∀ (B : Curve L g n k), OnPower B f m a d u → DeltaGN.Contracts A.graph B.graph := by
  classical
  obtain ⟨V, ⟨D⟩⟩ := existsSheets f hf (a (w default))
  let b := V.toBase
  let _ : Etale b := V.etale_toBase
  let _ : IsLocallyNoetherian V.scheme := LocallyOfFiniteType.isLocallyNoetherian b
  let r := pullback.fst a b
  let q := pullback.snd a b
  have mem : w default ∈ Set.range r := by
    change w default ∈ Set.range (pullback.fst a b)
    rw [Scheme.Pullback.range_fst]
    exact ⟨V.point, V.map_point⟩
  obtain ⟨v, hv⟩ := lift_geometricPoint_of_mem_range r w mem
  obtain ⟨P', labels⟩ := placeOnChart P hm hd b v hv
  let F := pullback.snd f b
  let M (i) := baseSection f b (m i) (hm i)
  have hf' := IsAtWorstNodalOfRelativeDimensionOne.of_isPullback (IsPullback.of_hasPullback f b) hf
  have hs (i) (z : V.scheme) : M i z ∉ Set.range (relativeSingularIdeal F).subschemeι := by
    rw [node_iff_pullback (IsPullback.of_hasPullback f b)]
    change (baseSection f b (m i) (hm i) ≫ pullback.fst f b) z ∉ _
    rw [baseSection_fst]
    exact smooth i _
  obtain ⟨O, ho, hx, near⟩ := D.near hf' P' (fun i => baseSection_snd f b (m i) (hm i)) hs
  let Z (ij : Fin k × Fin D.r) :=
    (coordinate a f b (d ij.1) (hd ij.1)) ⁻¹' D.image ij.2
  have closed (ij) : IsClosed (Z ij) :=
    (D.closedImage ij.2).preimage (coordinate a f b (d ij.1) (hd ij.1)).continuous
  obtain ⟨W, hw, hW, same⟩ := shrinkIncidences Z closed (v default)
  obtain ⟨U, hu, hmU, lift⟩ := descendOpen r v hv (W ∩ q ⁻¹' O)
    (hw.inter (ho.preimage q.continuous)) ⟨hW, hx⟩
  refine ⟨U, hu, hmU, ?_⟩
  intro L _ _ u hu' B Q
  obtain ⟨v', hv', hw', ho'⟩ := lift u hu'
  obtain ⟨Q', labels'⟩ := placeOnChart Q hm hd b v' hv'
  apply near (v' ≫ q) ho' B Q'
  intro i j h
  rw [labels' i] at h
  rw [labels i]
  exact same (v' default) hw' (i, j) h

end Moduli.Curves.PointedBoundary.CutComparison

end
