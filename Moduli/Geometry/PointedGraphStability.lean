module

public import Moduli.Geometry.DeltaGN

@[expose] public noncomputable section
open scoped BigOperators
namespace Moduli.CGP.WeightedGraph

private theorem valence_pos_of_other (G : WeightedGraph) (v : G.Vertex)
    (hc : ∀ a b, G.JoinedBy (fun _ => True) a b) (other : ∃ w, w ≠ v) :
    0 < G.valence v := by
  classical
  by_contra! h
  have noSrc (e : G.Edge) : G.src e ≠ v := by
    intro he
    have hpos := Finset.card_pos.mpr
      (⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩ :
        (Finset.univ.filter (fun i => G.src i = v)).Nonempty)
    unfold valence at h
    omega
  have noDst (e : G.Edge) : G.dst e ≠ v := by
    intro he
    have hpos := Finset.card_pos.mpr
      (⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩ :
        (Finset.univ.filter (fun i => G.dst i = v)).Nonempty)
    unfold valence at h
    omega
  have invariant {a b : G.Vertex} (hab : G.JoinedBy (fun _ => True) a b) :
      a = v ↔ b = v := by
    induction hab with
    | rel a b h =>
      obtain ⟨e, _, rfl, rfl⟩ := h
      exact iff_of_false (noSrc e) (noDst e)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  obtain ⟨w, hw⟩ := other
  exact hw ((invariant (hc v w)).mp rfl)

/-- For a connected graph of stable total type, a vertex can fail stability only
if it has weight zero, has a neighbour distinct from itself, and has one or two incident flags. -/
theorem stable_of_rational_vertices (G : WeightedGraph) {g n : ℕ} (leg : Fin n → G.Vertex)
    (hr : DeltaGN.StableRange g n) (hc : ∀ v w, G.JoinedBy (fun _ => True) v w)
    (hg : G.HasGenus g)
    (hrat : ∀ v : G.Vertex, G.weight v = 0 → (∃ w : G.Vertex, w ≠ v) →
      (G.valence v = 1 ∨ G.valence v = 2) → 3 ≤ G.valence v + DeltaGN.legCount leg v)
    (v : G.Vertex) : 3 ≤ 2 * G.weight v + G.valence v + DeltaGN.legCount leg v := by
  classical
  by_cases ho : ∃ w : G.Vertex, w ≠ v
  · have hv := valence_pos_of_other G v hc ho
    by_cases hw : G.weight v = 0
    · by_cases hd : G.valence v = 1 ∨ G.valence v = 2
      · have := hrat v hw ho hd
        omega
      · omega
    · omega
  · push Not at ho
    have allv : (Finset.univ : Finset G.Vertex) = {v} := by
      ext i
      simp [ho i]
    have count : G.vertexCount = 1 := by
      simpa using congrArg Finset.card allv
    have hw : ∑ i, G.weight i = G.weight v := by rw [allv, Finset.sum_singleton]
    have hd : G.valence v = 2 * G.edgeCount := by simp [valence, ho, two_mul]
    have hl : DeltaGN.legCount leg v = n := by simp [DeltaGN.legCount, ho]
    unfold HasGenus at hg
    unfold DeltaGN.StableRange at hr
    omega

end Moduli.CGP.WeightedGraph
end
