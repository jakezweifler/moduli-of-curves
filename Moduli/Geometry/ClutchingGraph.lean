module

public import Moduli.Geometry.ClutchingFlags

/-!
# Splittings and the exact graph stratum

A splitting identifies every component and every node, with a choice of
order for the two normalized branches over each node. The labelled nodes
need not exhaust all nodes. Forgetting the choices gives precisely the
predicate `SameType` used for exact strata.
-/

@[expose] public noncomputable section

namespace Moduli.CGP.DeltaGN.Marked

variable {g n k : ℕ} {M H : Marked g n k}

/-- An identification of two marked graphs, including the ordering of the
branches at every node. Both orderings are possible at a loop. -/
structure Splitting (M H : Marked g n k) where
  vertex : M.graph.graph.Vertex ≃ H.graph.graph.Vertex
  edge : M.graph.graph.Edge ≃ H.graph.graph.Edge
  side : M.graph.graph.Edge → Equiv.Perm (Fin 2)
  weights : ∀ v, M.graph.graph.weight v = H.graph.graph.weight (vertex v)
  legs : ∀ i, vertex (M.graph.leg i) = H.graph.leg i
  flags : ∀ e i, vertex (M.graph.flagSlot e i).1 = (H.graph.flagSlot (edge e) (side e i)).1
  labels : ∀ i, edge (M.label i) = H.label i

namespace Splitting

/-- With all edges retained, each contracted component is a single vertex. -/
theorem joined_iff_eq {P Q : WeightedGraph} (keep : Q.Edge ↪ P.Edge)
    (hk : Function.Surjective keep) (x y : P.Vertex) :
    P.JoinedBy (fun e => e ∉ Set.range keep) x y ↔ x = y := by
  constructor
  · intro h
    exact Relation.EqvGen.rec (motive := fun a b _ => a = b)
      (fun _ _ ⟨e, he, _, _⟩ => (he (hk e)).elim) (fun _ => rfl)
      (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ ih ij => ih.trans ij) h
  · rintro rfl
    exact .refl _

theorem sameType (s : Splitting M H) : SameType M H := by
  classical
  have kept : Function.Surjective s.edge.symm.toEmbedding := s.edge.symm.surjective
  refine ⟨{ vertex := s.vertex, onto := s.vertex.surjective, keep := s.edge.symm.toEmbedding,
            ends := ?_, components := ?_, weights := ?_, map_leg := s.legs }, kept, ?_⟩
  · intro j
    let i := s.edge.symm j
    have distinct := (s.side i).injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    have order : (s.side i 0 = 0 ∧ s.side i 1 = 1) ∨
        (s.side i 0 = 1 ∧ s.side i 1 = 0) := by omega
    have h₀ := s.flags i 0
    have h₁ := s.flags i 1
    have hi : s.edge i = j := s.edge.apply_symm_apply j
    rcases order with ⟨a,b⟩ | ⟨a,b⟩
    · rw [hi, a] at h₀
      rw [hi, b] at h₁
      exact Or.inl ⟨h₀,h₁⟩
    · rw [hi, a] at h₀
      rw [hi, b] at h₁
      exact Or.inr ⟨h₀,h₁⟩
  · intro x y
    rw [joined_iff_eq (P := M.graph.graph) (Q := H.graph.graph) _ kept]
    exact s.vertex.injective.eq_iff
  · intro y
    have hv : M.graph.graph.vertexFiber (H := H.graph.graph) s.vertex y =
        {s.vertex.symm y} := by
      ext i
      simp [WeightedGraph.vertexFiber, Equiv.eq_symm_apply]
    have he : M.graph.graph.collapsedEdgesAt (H := H.graph.graph) s.vertex
        s.edge.symm.toEmbedding y = ∅ := by
      ext i
      simp [WeightedGraph.collapsedEdgesAt]
    simpa [hv, he] using (s.weights (s.vertex.symm y)).symm
  · intro i
    exact s.edge.symm_apply_eq.mpr (s.labels i).symm

/-- Lift a contraction retaining every edge to a splitting. On non-loops
the incidence condition determines the branch permutation uniquely. -/
theorem nonempty_of_sameType (h : SameType M H) : Nonempty (Splitting M H) := by
  classical
  obtain ⟨c, hk, hl⟩ := h
  have hinj : Function.Injective c.vertex := fun x y hxy =>
    (joined_iff_eq (P := M.graph.graph) (Q := H.graph.graph) _ hk x y).mp
      ((c.components x y).mp hxy)
  let v := Equiv.ofBijective c.vertex ⟨hinj, c.onto⟩
  let a := Equiv.ofBijective c.keep ⟨c.keep.injective, hk⟩
  have branches (e : M.graph.graph.Edge) : ∃ σ : Equiv.Perm (Fin 2), ∀ t,
      v (M.graph.flagSlot e t).1 = (H.graph.flagSlot (a.symm e) (σ t)).1 := by
    have ends := c.ends (a.symm e)
    have kept : c.keep (a.symm e) = e := a.apply_symm_apply e
    rw [kept] at ends
    rcases ends with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · refine ⟨Equiv.refl _, ?_⟩
      intro t
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact h₀
      · exact h₁
    · refine ⟨Equiv.swap 0 1, ?_⟩
      intro t
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · rw [Equiv.swap_apply_left]
        exact h₀
      · rw [Equiv.swap_apply_right]
        exact h₁
  choose side flags using branches
  refine ⟨⟨v, a.symm, side, ?_, c.map_leg, flags, ?_⟩⟩
  · intro x
    have hv : M.graph.graph.vertexFiber (H := H.graph.graph) c.vertex (c.vertex x) = {x} := by
      ext y
      simp [WeightedGraph.vertexFiber, hinj.eq_iff]
    have he : M.graph.graph.collapsedEdgesAt (H := H.graph.graph) c.vertex c.keep
        (c.vertex x) = ∅ := by
      ext i
      simp only [WeightedGraph.collapsedEdgesAt, Finset.mem_filter, Finset.notMem_empty,
        iff_false]
      exact fun hi => hi.2.1 (hk i)
    change M.graph.graph.weight x = H.graph.graph.weight (c.vertex x)
    simpa [hv, he] using (c.weights (c.vertex x)).symm
  · intro i
    exact a.symm_apply_eq.mpr (hl i).symm

/-- Choose the component, edge and branch identifications of an exact stratum. -/
def ofSameType (h : SameType M H) : Splitting M H :=
  Classical.choice (nonempty_of_sameType h)

end Splitting

theorem sameType_iff_splitting (M H : Marked g n k) :
    SameType M H ↔ Nonempty (Splitting M H) :=
  ⟨Splitting.nonempty_of_sameType, fun ⟨s⟩ => s.sameType⟩

end Moduli.CGP.DeltaGN.Marked
end
