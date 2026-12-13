module

public import Moduli.Geometry.ClutchingVertexSections

/-!
# Synchronizing the individual vertex lifts

Every vertex is presented over the same field, with the same structure
morphism to the complex base. The wide pullback produces one point of
the product. The component map is the comparison with the restricted
universal curve, pulled back through the appropriate projection.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP
open Moduli.Curves.Clutching

namespace Moduli.Curves.PointedBoundary.VertexModels.PinchingData

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} {g n k : ℕ}
  {B : BigFppfSite.{0}} {hZ : B.Contains integerBase} {hC : B.Contains (Spec (.of ℂ))}
  {M : DeltaGN.Marked g n k}
  {f : X ⟶ Spec (.of K)} {m : Fin n → X} {l : Fin k → X}
  (D : FibreNumbering f m l) (hs : D.StableOfGenus g)
  (s : DeltaGN.Marked.Splitting (D.marked hs) M)
  (P : VertexModels B hZ hC M.graph)

private theorem restrict_vertex {V : Scheme.{0}} (v : M.graph.graph.Vertex)
    (r : V ⟶ Spec (.of K)) (p : Spec (.of K) ⟶ P.product)
    (a : V ⟶ (P.model v).total.left.1)
    (cart : IsPullback a r (P.model v).π (p ≫ P.restriction v))
    (z : Fin (M.graph.arity v) → (Spec (.of K) ⟶ V))
    (sec : ∀ i, z i ≫ r = 𝟙 _)
    (marks : ∀ i, z i ≫ a = (p ≫ P.restriction v) ≫ (P.model v).mark i) :
    ∃ t : V ⟶ P.components.X v, IsPullback t r (P.components.π v) p ∧
      ∀ i, t (z i default) = P.components.mark v i (p default) := by
  let t : V ⟶ P.components.X v :=
    pullback.lift (r ≫ p) a ((Category.assoc r p (P.restriction v)).trans cart.w.symm)
  have ft : t ≫ pullback.fst (P.restriction v) (P.model v).π = r ≫ p := pullback.lift_fst ..
  have st : t ≫ pullback.snd (P.restriction v) (P.model v).π = a := pullback.lift_snd ..
  refine ⟨t, ?_, ?_⟩
  · refine IsPullback.of_right ?_ ft
      (IsPullback.of_hasPullback (P.restriction v) (P.model v).π).flip
    rw [st]
    exact cart
  · intro i
    have eq : z i ≫ t = p ≫ P.components.mark v i := by
      apply pullback.hom_ext
      · erw [Category.assoc, ft, ← Category.assoc, sec, Category.id_comp, Category.assoc]
        change p = p ≫ P.components.mark v i ≫ P.components.π v
        rw [P.components.over, Category.comp_id]
      · erw [Category.assoc, st, marks, Category.assoc p (P.restriction v),
          Category.assoc p (P.components.mark v i)]
        have snd : P.components.mark v i ≫ pullback.snd (P.restriction v) (P.model v).π =
            P.restriction v ≫ (P.model v).mark i := pullback.lift_snd ..
        erw [snd]
    exact congrArg (fun u : Spec (.of K) ⟶ P.components.X v => u default) eq

/-- A lift of one pointed smooth curve to its factor. This condition is
entirely vertexwise and contains no comparison of nodal curves. -/
def VertexLift (b : Spec (.of K) ⟶ Spec (.of ℂ)) (v : M.graph.graph.Vertex) : Prop :=
  let w := s.vertex.symm v
  ∃ (p : Spec (.of K) ⟶ P.factor v) (a : piece D w ⟶ (P.model v).total.left.1)
    (z : Fin (M.graph.arity v) → (Spec (.of K) ⟶ piece D w)),
      p ≫ P.baseMap v = b ∧
      IsPullback a (D.pieceProjection w) (P.model v).π (p ≫ (P.locus v).ι) ∧
      (∀ i, z i ≫ D.pieceProjection w = 𝟙 _) ∧
      (∀ i, z i ≫ a = (p ≫ (P.locus v).ι) ≫ (P.model v).mark i) ∧
      ∀ i, (pieceIdeal D w).subschemeι (z i default) = D.slotPoint hs s ⟨v,i⟩

theorem pieceInput_of_lifts (b : Spec (.of K) ⟶ Spec (.of ℂ))
    (lifts : ∀ v, VertexLift D hs s P b v) :
    ∃ R : PieceInput D P, R.p ≫ WidePullback.base P.baseMap = b ∧
      ∀ i, R.edge (D.label i) = M.label i := by
  classical
  unfold VertexLift at lifts
  dsimp only at lifts
  choose u a z overB cart sec mark hit using lifts
  let p : Spec (.of K) ⟶ P.product := WidePullback.lift b u overB
  have res (v) : p ≫ P.restriction v = u v ≫ (P.locus v).ι := by
    change p ≫ WidePullback.π P.baseMap v ≫ _ = _
    rw [← Category.assoc, show p ≫ WidePullback.π P.baseMap v = u v from
      WidePullback.lift_π ..]
  have liftAt (v) := restrict_vertex P v (D.pieceProjection (s.vertex.symm v)) p (a v)
    (by rw [res]; exact cart v) (z v) (sec v) (by rw [res]; exact mark v)
  choose t ht together using liftAt
  have flags (e : Fin D.edgeCount) (u : Fin 2) :
      let i := M.graph.flagSlot (s.edge e) (s.side e u)
      ∃ y, (pieceIdeal D (s.vertex.symm i.1)).subschemeι y = (D.flags e u).val ∧
        t i.1 y = P.components.mark i.1 i.2 (p default) := by
    let i := M.graph.flagSlot (s.edge e) (s.side e u)
    exact ⟨z i.1 i.2 default, (hit i.1 i.2).trans (D.slotPoint_flag hs s e u),
      together i.1 i.2⟩
  have legs (j : Fin n) :
      let i := M.graph.legSlot j
      ∃ y, (pieceIdeal D (s.vertex.symm i.1)).subschemeι y = D.liftedMark j ∧
        t i.1 y = P.components.mark i.1 i.2 (p default) := by
    let i := M.graph.legSlot j
    exact ⟨z i.1 i.2 default, (hit i.1 i.2).trans (D.slotPoint_leg hs s j),
      together i.1 i.2⟩
  exact ⟨⟨p,s.edge,s.side,s.vertex,t,ht,flags,legs⟩, WidePullback.lift_base .., s.labels⟩

end Moduli.Curves.PointedBoundary.VertexModels.PinchingData
end
