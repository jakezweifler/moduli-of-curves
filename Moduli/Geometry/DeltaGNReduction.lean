module

public import Moduli.Geometry.DeltaGNExcess

/-!
# Contract all unlabelled edges

Every cell admits a graph with exactly the specified edges. We construct
its vertices as connected components, and its genera from the subgraphs
over those vertices. The construction works in the augmented level too.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

namespace Moduli.CGP.DeltaGN

variable {g n k : ℕ}

def Marked.FullyLabelled (M : Marked g n k) : Prop := Function.Surjective M.label

theorem Marked.fullyLabelled_iff (M : Marked g n k) :
    M.FullyLabelled ↔ M.graph.graph.edgeCount = k := by
  have e := Fintype.bijective_iff_injective_and_card M.label
  simpa [Marked.FullyLabelled, Function.Bijective, M.label.injective, WeightedGraph.Edge,
    eq_comm] using e

namespace Reduction

/-- A connected fibre with v vertices has at least v-1 internal edges.
Grow a subtree from one vertex, counting a new edge at each enlargement. -/
private theorem card_bound (P Q : WeightedGraph) (p : P.Vertex → Q.Vertex)
    (u : Q.Edge ↪ P.Edge)
    (path : ∀ x y, p x = p y ↔ P.JoinedBy (fun e => e ∉ Set.range u) x y)
    (onto : Function.Surjective p) (w : Q.Vertex) :
    (P.vertexFiber (H := Q) p w).card ≤ (P.collapsedEdgesAt (H := Q) p u w).card + 1 := by
  classical
  let V := P.vertexFiber (H := Q) p w
  let E := P.collapsedEdgesAt (H := Q) p u w
  let internal (S : Finset P.Vertex) := E.filter (fun i => P.src i ∈ S ∧ P.dst i ∈ S)
  let ok (S : Finset P.Vertex) :=
    S ⊆ V ∧ S.Nonempty ∧ S.card ≤ (internal S).card + 1
  let choices := V.powerset.filter ok
  have mem (x : P.Vertex) : x ∈ V ↔ p x = w := by simp [V, WeightedGraph.vertexFiber]
  obtain ⟨v, hv⟩ := onto w
  have seed : ({v} : Finset P.Vertex) ⊆ V := singleton_subset_iff.mpr ((mem v).mpr hv)
  have hn : choices.Nonempty := ⟨{v}, mem_filter.mpr
    ⟨mem_powerset.mpr seed, seed, singleton_nonempty v, by simp⟩⟩
  obtain ⟨S, hs, maxS⟩ := exists_max_image choices Finset.card hn
  obtain ⟨sub, ⟨a, ha⟩, small⟩ := (mem_filter.mp hs).2
  have no_add (x : P.Vertex) (hx : x ∈ V) (i : P.Edge) (hi : i ∈ E)
      (touch : P.src i ∈ insert x S ∧ P.dst i ∈ insert x S)
      (new : P.src i = x ∨ P.dst i = x) : x ∈ S := by
    by_contra out
    have notin : i ∉ internal S := by
      intro he
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp he).2
      exact out (new.elim (fun e => e ▸ h₁) (fun e => e ▸ h₂))
    have increase : insert i (internal S) ⊆ internal (insert x S) := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact mem_filter.mpr ⟨hi, touch⟩
      obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨h₁, mem_insert_of_mem h₂, mem_insert_of_mem h₃⟩
    have bound := card_le_card increase
    rw [card_insert_of_notMem notin] at bound
    have ok' : ok (insert x S) :=
      ⟨insert_subset hx sub, insert_nonempty .., by rw [card_insert_of_notMem out]; omega⟩
    have big := maxS _ (mem_filter.mpr ⟨mem_powerset.mpr ok'.1,ok'⟩)
    rw [card_insert_of_notMem out] at big
    omega
  have along (i : P.Edge) (hi : i ∉ Set.range u) : P.src i ∈ S ↔ P.dst i ∈ S := by
    have h := (path _ _).mpr (.rel _ _ ⟨i, hi, rfl, rfl⟩)
    have he (h' : p (P.src i) = w) : i ∈ E := mem_filter.mpr ⟨mem_univ _, hi, h'⟩
    constructor
    · intro hx
      have h' := (mem _).mp (sub hx)
      exact no_add _ ((mem _).mpr (h.symm.trans h')) i (he h')
        ⟨mem_insert_of_mem hx, mem_insert_self ..⟩ (Or.inr rfl)
    · intro hx
      have h' := h.trans ((mem _).mp (sub hx))
      exact no_add _ ((mem _).mpr h') i (he h')
        ⟨mem_insert_self .., mem_insert_of_mem hx⟩ (Or.inl rfl)
  have all : V ⊆ S := by
    intro b hb
    have joined := (path a b).mp (((mem a).mp (sub ha)).trans ((mem b).mp hb).symm)
    have iff_mem : a ∈ S ↔ b ∈ S :=
      Relation.EqvGen.rec (motive := fun x y _ => x ∈ S ↔ y ∈ S)
        (fun _ _ ⟨i, hi, e, f⟩ => e ▸ f ▸ along i hi)
        (fun _ => Iff.rfl) (fun _ _ _ h => h.symm) (fun _ _ _ _ _ h l => h.trans l) joined
    exact iff_mem.mp ha
  exact (card_le_card all).trans (small.trans
    (Nat.add_le_add_right (card_le_card (filter_subset _ E)) 1))

private theorem genus (G : StableGraph g n) (Q : WeightedGraph) (p : G.graph.Vertex → Q.Vertex)
    (u : Q.Edge ↪ G.graph.Edge)
    (hw : ∀ w, Q.weight w + (G.graph.vertexFiber (H := Q) p w).card =
      vertexSum p G.graph.weight w + (G.graph.collapsedEdgesAt (H := Q) p u w).card + 1) :
    Q.HasGenus g := by
  classical
  let lost := (univ : Finset G.graph.Edge).filter (fun i => i ∉ Set.range u)
  have he : lost.card + Q.edgeCount = G.graph.edgeCount := by
    have hk : (univ.filter (fun i => i ∈ Set.range u)) = univ.map u := by
      ext; simp [Set.mem_range]
    have t := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ Set.range u)
    simp only [hk, card_map, card_univ, WeightedGraph.Edge, Fintype.card_fin] at t
    exact (add_comm ..).trans t
  have hv : (∑ w, (G.graph.vertexFiber (H := Q) p w).card) = G.graph.vertexCount := by
    simpa [WeightedGraph.vertexFiber, WeightedGraph.Vertex] using
      sum_card_fiberwise_eq_card_filter univ univ p
  have hd : (∑ w, (G.graph.collapsedEdgesAt (H := Q) p u w).card) = lost.card := by
    simpa [WeightedGraph.collapsedEdgesAt, lost, filter_filter] using
      sum_card_fiberwise_eq_card_filter lost univ (fun i => p (G.graph.src i))
  have hsum : (∑ w, vertexSum p G.graph.weight w) = ∑ v, G.graph.weight v :=
    sum_fiberwise univ p G.graph.weight
  have h := sum_congr (s₁ := univ) rfl (fun w _ => hw w)
  simp only [sum_add_distrib, hv, hd, hsum, sum_const, card_univ,
    WeightedGraph.Vertex, Fintype.card_fin, smul_eq_mul, mul_one] at h
  have hg := G.genus_eq
  unfold WeightedGraph.HasGenus at *
  omega

private theorem reduced_of_partition (M : Marked g n k) {r : ℕ}
    (p : M.graph.graph.Vertex → Fin r) (onto : Function.Surjective p)
    (path : ∀ x y, p x = p y ↔ M.graph.graph.JoinedBy (fun e => e ∉ Set.range M.label) x y) :
    ∃ N : Marked g n k, N.FullyLabelled ∧ Contracts M N := by
  classical
  let G := M.graph
  let P := G.graph
  let Q₀ : WeightedGraph := ⟨r, k, p ∘ P.src ∘ M.label, p ∘ P.dst ∘ M.label, fun _ => 0⟩
  let gen (w : Fin r) := vertexSum p P.weight w +
    (P.collapsedEdgesAt (H := Q₀) p M.label w).card + 1 - (P.vertexFiber (H := Q₀) p w).card
  let Q : WeightedGraph := { Q₀ with weight := gen }
  have hw (w : Q.Vertex) : Q.weight w + (P.vertexFiber (H := Q) p w).card =
      vertexSum p P.weight w + (P.collapsedEdgesAt (H := Q) p M.label w).card + 1 := by
    have bound := card_bound P Q p M.label path onto w
    exact Nat.sub_add_cancel (show (P.vertexFiber (H := Q) p w).card ≤
      vertexSum p P.weight w + (P.collapsedEdgesAt (H := Q) p M.label w).card + 1 by omega)
  have drop (i : P.Edge) (hi : i ∉ Set.range M.label) : p (P.src i) = p (P.dst i) :=
    (path _ _).mpr (.rel _ _ ⟨i, hi, rfl, rfl⟩)
  have con (x y : Q.Vertex) : Q.JoinedBy (fun _ => True) x y := by
    obtain ⟨a, rfl⟩ := onto x
    obtain ⟨b, rfl⟩ := onto y
    refine Relation.EqvGen.rec
      (motive := fun v w _ => Q.JoinedBy (fun _ => True) (p v) (p w)) ?_
      (fun _ => .refl _) (fun _ _ _ h => .symm _ _ h) (fun _ _ _ _ _ h l => .trans _ _ _ h l)
      (G.connected a b)
    rintro _ _ ⟨i, _, rfl, rfl⟩
    by_cases hi : i ∈ Set.range M.label
    · obtain ⟨j, rfl⟩ := hi
      exact .rel _ _ ⟨j, trivial, rfl, rfl⟩
    · rw [drop i hi]
      exact .refl _
  have ends (i : Q.Edge) : SameEnds (p (P.src (M.label i))) (p (P.dst (M.label i)))
      (Q.src i) (Q.dst i) := Or.inl ⟨rfl, rfl⟩
  have stable (w : Q.Vertex) : 3 ≤ 2 * Q.weight w + Q.valence w + legCount (p ∘ G.leg) w := by
    obtain ⟨v, hv⟩ := onto w
    have pos : 0 < vertexSum p G.degree w :=
      lt_of_lt_of_le (G.degree_pos v) (single_le_sum (f := G.degree) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨mem_univ _, hv⟩))
    have count := Contraction.sum_degree G Q p M.label ends drop w
    have weight := hw w
    change Q.weight w + (G.graph.vertexFiber (H := Q) p w).card =
      vertexSum p G.graph.weight w + (G.graph.collapsedEdgesAt (H := Q) p M.label w).card + 1 at weight
    omega
  let v : P.Vertex := ⟨0,G.nonempty_vertices⟩
  let H : StableGraph g n := ⟨Q, p ∘ G.leg, Fin.pos (p v), con, genus G Q p M.label hw, stable⟩
  let c : Contraction M.graph H :=
    { vertex := p, onto := onto, keep := M.label, ends := ends,
      components := path, weights := hw, map_leg := fun _ => rfl }
  exact ⟨⟨H, Function.Embedding.refl _⟩, fun i => ⟨i, rfl⟩, c, fun _ => rfl⟩

end Reduction

/-- Collapse all unlabelled edges at once, including loops and parallel edges. -/
theorem exists_fullyLabelled_contraction (M : Marked g n k) :
    ∃ N : Marked g n k, N.FullyLabelled ∧ Contracts M N := by
  classical
  let P := M.graph.graph
  let S : Setoid P.Vertex :=
    ⟨P.JoinedBy (fun e => e ∉ Set.range M.label),
      fun _ => .refl _, fun h => .symm _ _ h, fun h l => .trans _ _ _ h l⟩
  let : Fintype (Quotient S) := Fintype.ofFinite _
  let e := Fintype.equivFin (Quotient S)
  refine Reduction.reduced_of_partition M (e ∘ Quotient.mk S) ?_ ?_
  · exact e.surjective.comp Quotient.mk_surjective
  · intro x y
    exact e.injective.eq_iff.trans Quotient.eq

theorem exists_fullyLabelled_representative (z : Cell g n k) :
    ∃ M : Marked g n k, M.FullyLabelled ∧ Quot.mk Contracts M = z := by
  induction z using Quot.inductionOn with
  | _ M =>
    obtain ⟨N, h, c⟩ := exists_fullyLabelled_contraction M
    exact ⟨N, h, (Quot.sound c).symm⟩

end Moduli.CGP.DeltaGN
end
