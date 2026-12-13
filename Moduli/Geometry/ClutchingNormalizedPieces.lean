module

public import Moduli.Geometry.ClutchingReassembly
public import Moduli.Geometry.ClutchingStability
import Moduli.Curves.LocalBranches
import Mathlib.CategoryTheory.Extensive
import StacksFrontier.AlgebraicGeometry.ClosedCoverGlue.Basic

/-!
# Assembling the normalized components

The reduced components of the normalization are a finite, disjoint closed
cover of a reduced scheme. They therefore form a coproduct. Pullback
distributes over this coproduct, so the component comparisons give one
cartesian comparison of the entire normalization. The factorization on
each summand tracks the actual points of every flag and marking.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP
open Moduli.Curves.Clutching Moduli.Curves.LocalBranches

namespace Moduli.Curves.PointedBoundary.VertexModels.PinchingData

section Coproduct

variable {ι : Type} [Finite ι] {S T Y : Scheme.{0}} {W Z : ι → Scheme.{0}}

/-- Assemble cartesian squares on a disjoint cover of the source. -/
private theorem assemble_cartesian (a : ∀ i, W i ⟶ Y) (ha : IsIso (Sigma.desc a))
    (q : Y ⟶ T) (p : T ⟶ S) (π : ∀ i, Z i ⟶ S) (t : ∀ i, W i ⟶ Z i)
    (sq : ∀ i, IsPullback (t i) (a i ≫ q) (π i) p) :
    ∃ j : Y ⟶ ∐ Z, IsPullback j q (Sigma.desc π) p ∧
      ∀ i, a i ≫ j = t i ≫ Sigma.ι Z i := by
  obtain ⟨H⟩ := (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk Y a)).mpr ha
  have he : Cofan.IsColimit.desc H (fun i => a i ≫ q) = q :=
    Cofan.IsColimit.hom_ext H _ _ (fun i => Cofan.IsColimit.fac H (fun r => a r ≫ q) i)
  have h := FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct Z)
  have cart := (h.isPullback_of_isColimit_left π (Sigma.desc π) p
    (fun i => a i ≫ q) t (fun i => (sq i).flip) H (by simp)).flip
  rw [he] at cart
  exact ⟨_,cart,fun i => Cofan.IsColimit.fac H (fun r => t r ≫ Sigma.ι Z r) i⟩

end Coproduct

variable {K : Type} [Field K] {X : Scheme.{0}} {g n k : ℕ}
  {G : DeltaGN.StableGraph g n} {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (.of ℂ))} {P : VertexModels B hZ hC G}
  {f : X ⟶ Spec (.of K)} {m : Fin n → X} {l : Fin k → X}

/-- Reindex the normalized components by the vertices of the target graph. -/
theorem isIso_piece_desc (D : FibreNumbering f m l)
    (v : Fin D.vertexCount ≃ G.graph.Vertex) :
    IsIso (Sigma.desc (fun i => (pieceIdeal D (v.symm i)).subschemeι)) := by
  let _ := D.locallyNoetherian
  let H := @finite_irreducibleComponents_of_isCompact X D.locallyNoetherian
  let Y := X.normalizationScheme H
  let _ : IsNormal Y := X.isNormal_normalizationScheme H
  let a (i : G.graph.Vertex) := (pieceIdeal D (v.symm i)).subschemeι
  have hr (i : G.graph.Vertex) : Set.range (a i) = (D.vertices (v.symm i)).val :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  apply StacksTag09NE.isIso_sigmaDesc_of_disjointClosedCover (X := Y)
    (fun i => piece D (v.symm i)) a
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    change z ∈ Set.range (a i) at hi
    change z ∈ Set.range (a j) at hj
    rw [hr] at hi hj
    apply hij
    apply v.symm.injective
    apply D.vertices.injective
    exact Subtype.ext ((normalization_component_at X H _ hi).trans
      (normalization_component_at X H _ hj).symm)
  · intro z
    refine ⟨v (D.vertexOf z), ?_⟩
    change z ∈ Set.range (a (v (D.vertexOf z)))
    rw [hr, Equiv.symm_apply_apply]
    change z ∈ (D.vertices (D.vertices.symm _)).val
    rw [Equiv.apply_symm_apply]
    exact mem_irreducibleComponent

/-- A cartesian comparison on each numbered component, with the points
that realize the prescribed slots. The two sides of a loop are separate
slots of the same component. -/
structure PieceInput (D : FibreNumbering f m l) (P : VertexModels B hZ hC G) where
  p : Spec (.of K) ⟶ P.product
  edge : Fin D.edgeCount ≃ G.graph.Edge
  side : Fin D.edgeCount → Equiv.Perm (Fin 2)
  vertex : Fin D.vertexCount ≃ G.graph.Vertex
  t : ∀ v, piece D (vertex.symm v) ⟶ P.components.X v
  cart : ∀ v, IsPullback (t v) ((pieceIdeal D (vertex.symm v)).subschemeι ≫
    X.normalization (@finite_irreducibleComponents_of_isCompact X D.locallyNoetherian) ≫ f)
    (P.components.π v) p
  flags : ∀ e u,
    let i := G.flagSlot (edge e) (side e u)
    ∃ y, (pieceIdeal D (vertex.symm i.1)).subschemeι y = (D.flags e u).val ∧
      t i.1 y = P.components.mark i.1 i.2 (p default)
  legs : ∀ j,
    let i := G.legSlot j
    ∃ y, (pieceIdeal D (vertex.symm i.1)).subschemeι y = D.liftedMark j ∧
      t i.1 y = P.components.mark i.1 i.2 (p default)

namespace PieceInput

variable {D : FibreNumbering f m l} (R : PieceInput D P)

/-- The cartesian comparison assembled from the maps on the numbered components. -/
theorem assembled :
    ∃ j : X.normalizationScheme (@finite_irreducibleComponents_of_isCompact X
        D.locallyNoetherian) ⟶ P.components.total,
      IsPullback j (X.normalization (@finite_irreducibleComponents_of_isCompact X
        D.locallyNoetherian) ≫ f) P.components.projection R.p ∧
      ∀ v, (pieceIdeal D (R.vertex.symm v)).subschemeι ≫ j =
        R.t v ≫ P.components.part v :=
  assemble_cartesian (fun v => (pieceIdeal D (R.vertex.symm v)).subschemeι)
    (isIso_piece_desc (G := G) D R.vertex)
    (X.normalization (@finite_irreducibleComponents_of_isCompact X D.locallyNoetherian) ≫ f)
    R.p P.components.π R.t R.cart

/-- The map on the whole normalization retains the chosen base point,
edge equivalence and side permutations definitionally. -/
def toNormalized [IsAlgClosed K] : NormalizedInput D P := by
  let j := Classical.choose R.assembled
  have cart := (Classical.choose_spec R.assembled).1
  have part := (Classical.choose_spec R.assembled).2
  have slot (i : G.Slot) (y : piece D (R.vertex.symm i.1))
      (hy : R.t i.1 y = P.components.mark i.1 i.2 (R.p default)) :
      j ((pieceIdeal D (R.vertex.symm i.1)).subschemeι y) =
        P.components.slot i (R.p default) := by
    change ((pieceIdeal D (R.vertex.symm i.1)).subschemeι ≫ j) y = _
    rw [show (pieceIdeal D (R.vertex.symm i.1)).subschemeι ≫ j =
      R.t i.1 ≫ P.components.part i.1 from part i.1, Scheme.Hom.comp_apply, hy]; rfl
  refine { p := R.p, j := j, cart := cart, edge := R.edge, side := R.side
           flags := ?_, legs := ?_ }
  · intro e u
    obtain ⟨y,he,hy⟩ := R.flags e u
    rw [← he]
    exact slot (G.flagSlot (R.edge e) (R.side e u)) y hy
  · intro i
    obtain ⟨y,he,hy⟩ := R.legs i
    rw [← he]
    exact slot (G.legSlot i) y hy

@[simp] theorem toNormalized_p [IsAlgClosed K] : R.toNormalized.p = R.p := rfl

@[simp] theorem toNormalized_edge [IsAlgClosed K] : R.toNormalized.edge = R.edge := rfl

@[simp] theorem toNormalized_side [IsAlgClosed K] : R.toNormalized.side = R.side := rfl

end PieceInput
end Moduli.Curves.PointedBoundary.VertexModels.PinchingData

end
