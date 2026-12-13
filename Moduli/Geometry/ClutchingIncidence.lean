module

public import Moduli.Geometry.ClutchingGraph

/-!
# Reading the graph after every node has been selected

Only the components, genera, legs and incidences at the selected nodes
have to be identified. The indexing of the nodes and the permutation of
their branches are recovered using the labelling.
-/

@[expose] public noncomputable section

namespace Moduli.CGP.DeltaGN.Marked

variable {g n k : ℕ} {M H : Marked g n k}

/-- An identification of the components with the vertices of the input graph.
An edge only records its unordered pair of incident components. -/
structure Incidence (M H : Marked g n k) where
  vertex : M.graph.graph.Vertex ≃ H.graph.graph.Vertex
  weight : ∀ v, M.graph.graph.weight v = H.graph.graph.weight (vertex v)
  leg : ∀ i, vertex (M.graph.leg i) = H.graph.leg i
  ends : ∀ i, ∃ σ : Equiv.Perm (Fin 2), ∀ t,
    vertex (M.graph.flagSlot (M.label i) t).1 = (H.graph.flagSlot (H.label i) (σ t)).1

/-- Equal genus, vertex count and edge count force the same total vertex
weight. If that total is zero, every vertex has weight zero. -/
theorem allWeightsZero_of_vertexEquiv (full : M.FullyLabelled) (all : H.FullyLabelled)
    (zero : H.graph.AllWeightsZero) (vertex : M.graph.graph.Vertex ≃ H.graph.graph.Vertex) :
    M.graph.AllWeightsZero := by
  have card : M.graph.graph.vertexCount = H.graph.graph.vertexCount := by
    simpa [WeightedGraph.Vertex] using Fintype.card_congr vertex
  have hm := M.graph.genus_eq
  have hh := H.graph.genus_eq
  unfold WeightedGraph.HasGenus at hm hh
  rw [M.fullyLabelled_iff.mp full] at hm
  rw [H.fullyLabelled_iff.mp all, Finset.sum_eq_zero (fun v _ => zero v)] at hh
  have total : (∑ v, M.graph.graph.weight v) = 0 := by omega
  intro v
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp total v
    (Finset.mem_univ v)

/-- For an entirely rational target, recognizing the vertices, legs and
unordered pairs of branches suffices. No genus calculation on individual
normalized components is required. -/
def Incidence.ofAllWeightsZero (full : M.FullyLabelled) (all : H.FullyLabelled)
    (zero : H.graph.AllWeightsZero) (vertex : M.graph.graph.Vertex ≃ H.graph.graph.Vertex)
    (leg : ∀ i, vertex (M.graph.leg i) = H.graph.leg i)
    (ends : ∀ i, ∃ σ : Equiv.Perm (Fin 2), ∀ t,
      vertex (M.graph.flagSlot (M.label i) t).1 = (H.graph.flagSlot (H.label i) (σ t)).1) :
    Incidence M H where
  vertex := vertex
  weight v := (allWeightsZero_of_vertexEquiv full all zero vertex v).trans (zero _).symm
  leg := leg
  ends := ends

def Incidence.splitting (D : Incidence M H) (full : M.FullyLabelled)
    (all : H.FullyLabelled) : Splitting M H := by
  let e := Equiv.ofBijective M.label ⟨M.label.injective,full⟩
  let f := Equiv.ofBijective H.label ⟨H.label.injective,all⟩
  choose σ hσ using D.ends
  refine ⟨D.vertex,e.symm.trans f,fun j => σ (e.symm j),D.weight,D.leg,?_,?_⟩
  · intro j t
    have h := hσ (e.symm j) t
    rw [show M.label (e.symm j) = j from e.apply_symm_apply j] at h
    exact h
  · intro i
    exact congrArg f (e.symm_apply_apply i)

def Splitting.incidence (D : Splitting M H) : Incidence M H where
  vertex := D.vertex
  weight := D.weights
  leg := D.legs
  ends i := ⟨D.side (M.label i), fun t => by
    simpa only [D.labels] using D.flags (M.label i) t⟩

/-- A splitting supplies the labels of the points on each normalized component. -/
def Splitting.slotEquiv (D : Splitting M H) : M.graph.Slot ≃ H.graph.Slot :=
  M.graph.slotEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongrRight D.side).trans (Equiv.prodCongr D.edge (Equiv.refl _)))).trans
    H.graph.slotEquiv)

@[simp] theorem Splitting.slotEquiv_leg (D : Splitting M H) (i : Fin n) :
    D.slotEquiv (M.graph.legSlot i) = H.graph.legSlot i := by
  simp [slotEquiv, StableGraph.legSlot]

@[simp] theorem Splitting.slotEquiv_flag (D : Splitting M H)
    (e : M.graph.graph.Edge) (t : Fin 2) :
    D.slotEquiv (M.graph.flagSlot e t) = H.graph.flagSlot (D.edge e) (D.side e t) := by
  simp [slotEquiv, StableGraph.flagSlot]

theorem Splitting.slot_vertex (D : Splitting M H) (x : M.graph.Slot) :
    (D.slotEquiv x).1 = D.vertex x.1 := by
  rcases M.graph.slot_cases x with ⟨i,rfl⟩ | ⟨e,t,rfl⟩
  · rw [D.slotEquiv_leg]
    exact (D.legs i).symm
  · rw [D.slotEquiv_flag]
    exact (D.flags e t).symm

end Moduli.CGP.DeltaGN.Marked
end
