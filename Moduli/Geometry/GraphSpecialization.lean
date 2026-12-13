module

public import Moduli.Geometry.DeltaGN
import Mathlib.Topology.Connected.Clopen

/-!
# Specialization of marked weighted graphs

Finiteness of the set of numbered marked graphs, and reconstruction of a
weighted contraction from the pieces obtained by cutting the retained edges.
-/

@[expose] public noncomputable section

open Moduli.CGP
open scoped BigOperators

namespace Moduli.CGP.DeltaGN

private theorem sumLegs {m n : ℕ} (f : Fin n → Fin m) :
    ∑ v, legCount f v = n := by
  simpa [legCount] using
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ f

private theorem sumFlags (G : WeightedGraph) :
    ∑ v, G.valence v = 2 * G.edgeCount := by
  change ∑ v, (legCount G.src v + legCount G.dst v) = _
  rw [Finset.sum_add_distrib, sumLegs, sumLegs, Nat.two_mul]

/-- Summing stability gives the usual bound on the number of components. -/
theorem StableGraph.vertexCount_add_two_le {g n : ℕ} (G : StableGraph g n) :
    G.graph.vertexCount + 2 ≤ 2 * g + n := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => G.stable v)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, sumFlags, sumLegs] at hs
  have hg := G.genus_eq
  unfold WeightedGraph.HasGenus at hg
  omega

private theorem vertexWeight_bound {g n : ℕ} (G : StableGraph g n) (v : G.graph.Vertex) :
    G.graph.weight v < g + (2 * g + n) + 1 := by
  have hv := G.vertexCount_add_two_le
  have hg := G.genus_eq
  unfold WeightedGraph.HasGenus at hg
  have hw : G.graph.weight v ≤ ∑ w, G.graph.weight w :=
    Finset.single_le_sum (f := G.graph.weight) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)
  omega

/-- The data of a marked graph before imposing the stability and genus conditions. -/
private structure NumberedGraphData (n k : ℕ) where
  graph : WeightedGraph
  leg : Fin n → graph.Vertex
  label : Fin k ↪ graph.Edge

private def Marked.toNumberedData {g n k : ℕ} (M : Marked g n k) :
    NumberedGraphData n k :=
  ⟨M.graph.graph, M.graph.leg, M.label⟩

private theorem toNumberedData_injective {g n k : ℕ} :
    Function.Injective (Marked.toNumberedData (g := g) (n := n) (k := k)) := by
  rintro ⟨⟨G, l, _, _, _, _⟩, a⟩ ⟨⟨G', l', _, _, _, _⟩, a'⟩ he
  change (NumberedGraphData.mk G l a) = NumberedGraphData.mk G' l' a' at he
  cases he
  rfl

private abbrev BoundedGraphData (g n k : ℕ) :=
  Σ v : Fin (2 * g + n + 1), Σ e : Fin (3 * g + n + 1),
    (Fin e.val → Fin v.val) × (Fin e.val → Fin v.val) ×
    (Fin v.val → Fin (g + (2 * g + n) + 1)) ×
    (Fin n → Fin v.val) × (Fin k ↪ Fin e.val)

private def Marked.encodeBounded {g n k : ℕ} (M : Marked g n k) :
    BoundedGraphData g n k :=
  ⟨⟨M.graph.graph.vertexCount, by
     have bound := M.graph.vertexCount_add_two_le
     omega⟩,
   ⟨M.graph.graph.edgeCount, by
     have bound := M.graph.edge_bound
     omega⟩,
   M.graph.graph.src, M.graph.graph.dst,
   (fun v => ⟨M.graph.graph.weight v, vertexWeight_bound M.graph v⟩),
   M.graph.leg, M.label⟩

private def BoundedGraphData.decode {g n k : ℕ} :
    BoundedGraphData g n k → NumberedGraphData n k
  | ⟨v, e, s, t, w, l, a⟩ => ⟨⟨v.val, e.val, s, t, fun i => (w i).val⟩, l, a⟩

/-- For fixed genus, markings and distinguished edges there are finitely many
numbered representatives, including all choices of orientations and enumerations. -/
theorem finite_marked (g n k : ℕ) : Finite (Marked g n k) := by
  classical
  apply Finite.of_injective (Marked.encodeBounded (g := g) (n := n) (k := k))
  intro M H eq
  exact toNumberedData_injective (congrArg (BoundedGraphData.decode (g := g)
    (n := n) (k := k)) eq)

end Moduli.CGP.DeltaGN

namespace Moduli.CGP.DeltaGN

/-- An open neighbourhood can be obtained by excluding all the graph types that
cannot occur as contractions of the graph at its centre. Numberings may vary
arbitrarily, since only containment in the closure of a numbered stratum is used. -/
theorem exists_open_of_graph_stratum_closures {T : Type*} [TopologicalSpace T]
    {g n k : ℕ} (G : T → Marked g n k) (x : T)
    (specialize : ∀ H : Marked g n k, x ∈ closure {t : T | G t = H} → Contracts (G x) H) :
    ∃ V : Set T, IsOpen V ∧ x ∈ V ∧ ∀ t ∈ V, Contracts (G x) (G t) := by
  classical
  let _ : Finite (Marked g n k) := finite_marked g n k
  let Bad := {H : Marked g n k // ¬ Contracts (G x) H}
  let O (H : Bad) : Set T := (closure {t : T | G t = H.val})ᶜ
  have atCenter (H : Bad) : x ∈ O H := fun hx => H.property (specialize H.val hx)
  refine ⟨⋂ H : Bad, O H, isOpen_iInter_of_finite (fun _ => isClosed_closure.isOpen_compl),
    Set.mem_iInter.mpr atCenter, ?_⟩
  intro t ht
  by_contra hn
  let H : Bad := ⟨G t, hn⟩
  exact (Set.mem_iInter.mp ht H) (subset_closure (show G t = H.val from rfl))

/-- A closed image gives the required closure inclusion. The source can be the
space of pointed component curves with specified pairs of branches to glue. -/
theorem contracts_of_closed_image {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    {g n k : ℕ} (G : T → Marked g n k) (H : Marked g n k)
    (glue : S → T) (closed : IsClosedMap glue)
    (cut : ∀ t, G t = H → t ∈ Set.range glue)
    (graphOfGluing : ∀ s, Contracts (G (glue s)) H) :
    ∀ t ∈ closure {t : T | G t = H}, Contracts (G t) H := by
  have hc : IsClosed (Set.range glue) := by
    simpa only [Set.image_univ] using closed Set.univ isClosed_univ
  have sub : {t : T | G t = H} ⊆ Set.range glue := by
    intro t ht
    exact cut t ht
  intro t ht
  obtain ⟨s, rfl⟩ := (closure_minimal sub hc) ht
  exact graphOfGluing s

end Moduli.CGP.DeltaGN

namespace Moduli.CGP.DeltaGN

/-- Components obtained by cutting the kept edges. The uncut edges generate
the equivalence relation, so a smoothed loop stays inside one component. -/
def cutSetoid (P : WeightedGraph) {E : Type*} (keep : E ↪ P.Edge) : Setoid P.Vertex where
  r := P.JoinedBy (fun e => e ∉ Set.range keep)
  iseqv := ⟨fun v => Relation.EqvGen.refl v,
    fun h => Relation.EqvGen.symm _ _ h,
    fun h j => Relation.EqvGen.trans _ _ _ h j⟩

abbrev CutPiece (P : WeightedGraph) {E : Type*} (keep : E ↪ P.Edge) :=
  Quotient (cutSetoid P keep)

/-- Send an irreducible component of the central fibre to its connected piece
after cutting the retained nodes. -/
def pieceOf (P : WeightedGraph) {E : Type*} (keep : E ↪ P.Edge) : P.Vertex → CutPiece P keep :=
  Quotient.mk (cutSetoid P keep)

/-- Summing the genus equation over all target vertices gives an identity,
before any conditions on the vertex map or the embedding of surviving edges. -/
private theorem pieceWeightTotals {g n : ℕ} (M H : StableGraph g n)
    (p : M.graph.Vertex → H.graph.Vertex) (keep : H.graph.Edge ↪ M.graph.Edge) :
    (∑ w, (H.graph.weight w + (M.graph.vertexFiber (H := H.graph) p w).card)) =
      ∑ w, ((∑ v ∈ M.graph.vertexFiber (H := H.graph) p w, M.graph.weight v) +
        (M.graph.collapsedEdgesAt (H := H.graph) p keep w).card + 1) := by
  classical
  let P := M.graph
  let Q := H.graph
  let vertices (w : Q.Vertex) := P.vertexFiber (H := Q) p w
  let edges (w : Q.Vertex) := P.collapsedEdgesAt (H := Q) p keep w
  let retained := Finset.univ.map keep
  let dropped : Finset P.Edge := Finset.univ \ retained
  have hV : (∑ w, (vertices w).card) = P.vertexCount := by
    simpa [vertices, WeightedGraph.vertexFiber, WeightedGraph.Vertex] using
      Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ p
  have hW : (∑ w, ∑ v ∈ vertices w, P.weight v) = ∑ v, P.weight v :=
    Finset.sum_fiberwise Finset.univ p P.weight
  have atVertex (w : Q.Vertex) : edges w = dropped.filter (fun e => p (P.src e) = w) := by
    ext e
    simp only [edges, WeightedGraph.collapsedEdgesAt, dropped, retained, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
    rfl
  have hD : (∑ w, (edges w).card) = dropped.card := by
    simp_rw [atVertex]
    simpa using
      (Finset.sum_card_fiberwise_eq_card_filter dropped Finset.univ (fun e => p (P.src e)))
  have hE : dropped.card + Q.edgeCount = P.edgeCount := by
    simpa [dropped, retained, WeightedGraph.Edge] using
      (Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ retained : retained ⊆ (Finset.univ : Finset P.Edge)))
  have hgP := M.genus_eq
  have hgQ := H.genus_eq
  change g + P.vertexCount = (∑ v, P.weight v) + P.edgeCount + 1 at hgP
  change g + Q.vertexCount = (∑ w, Q.weight w) + Q.edgeCount + 1 at hgQ
  change (∑ w, (Q.weight w + (vertices w).card)) =
      ∑ w, ((∑ v ∈ vertices w, P.weight v) + (edges w).card + 1)
  simp only [Finset.sum_add_distrib, hV, hW, hD, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, WeightedGraph.Vertex, smul_eq_mul, Nat.mul_one]
  omega

/-- Both sides of the componentwise genus equation have the same total. Thus a
one-sided genus bound on every piece already implies all the required equalities. -/
private theorem pieceWeights_of_le {g n : ℕ} (M H : StableGraph g n)
    (p : M.graph.Vertex → H.graph.Vertex) (keep : H.graph.Edge ↪ M.graph.Edge)
    (leWeight : ∀ w, H.graph.weight w + (M.graph.vertexFiber (H := H.graph) p w).card ≤
      (∑ v ∈ M.graph.vertexFiber (H := H.graph) p w, M.graph.weight v) +
        (M.graph.collapsedEdgesAt (H := H.graph) p keep w).card + 1) :
    ∀ w, H.graph.weight w + (M.graph.vertexFiber (H := H.graph) p w).card =
      (∑ v ∈ M.graph.vertexFiber (H := H.graph) p w, M.graph.weight v) +
        (M.graph.collapsedEdgesAt (H := H.graph) p keep w).card + 1 := by
  intro w
  exact (Finset.sum_eq_sum_iff_of_le
    (s := Finset.univ) (fun u _ => leWeight u)).mp
    (pieceWeightTotals M H p keep) w (Finset.mem_univ w)

/-- Specialization from the connected pieces of the partially normalized
central fibre. Only the geometric comparisons of flags, sections and genera
are inputs. Surjectivity and the contracted-path criterion follow from the quotient. -/
theorem contracts_of_cut_pieces {g n k : ℕ} (M H : Marked g n k)
    (keep : H.graph.graph.Edge ↪ M.graph.graph.Edge)
    (pieces : CutPiece M.graph.graph keep ≃ H.graph.graph.Vertex)
    (ends : ∀ e,
      (pieces (pieceOf _ keep (M.graph.graph.src (keep e))) = H.graph.graph.src e ∧
       pieces (pieceOf _ keep (M.graph.graph.dst (keep e))) = H.graph.graph.dst e) ∨
      (pieces (pieceOf _ keep (M.graph.graph.src (keep e))) = H.graph.graph.dst e ∧
       pieces (pieceOf _ keep (M.graph.graph.dst (keep e))) = H.graph.graph.src e))
    (legs : ∀ i, pieces (pieceOf _ keep (M.graph.leg i)) = H.graph.leg i)
    (labels : ∀ i, keep (H.label i) = M.label i)
    (weight : ∀ w,
      let p := fun v => pieces (pieceOf M.graph.graph keep v)
      H.graph.graph.weight w + (M.graph.graph.vertexFiber (H := H.graph.graph) p w).card ≤
        (∑ v ∈ M.graph.graph.vertexFiber (H := H.graph.graph) p w, M.graph.graph.weight v) +
          (M.graph.graph.collapsedEdgesAt (H := H.graph.graph) p keep w).card + 1) :
    Contracts M H := by
  let p := fun v => pieces (pieceOf M.graph.graph keep v)
  refine ⟨{ vertex := p, onto := ?_, keep := keep, ends := ends, components := ?_,
            weights := pieceWeights_of_le M.graph H.graph p keep weight, map_leg := legs },
    labels⟩
  · intro w
    obtain ⟨v, hv⟩ := Quotient.exists_rep (pieces.symm w)
    exact ⟨v, (congrArg pieces hv).trans (pieces.apply_symm_apply w)⟩
  · intro v w
    constructor
    · intro hg
      exact Quotient.exact (pieces.injective hg)
    · intro hg
      exact congrArg pieces (Quotient.sound hg)

/-- Let Z be a partial normalization of a nodal fibre, covered by the images
K v of its normalized irreducible components. If the intersections of those
images identify precisely vertices joined by uncut nodes, the connected
components of Z are the pieces of the cut graph. The comparison identifies
the class of every point, including markings and flags. -/
theorem cutPieces_equiv_connectedComponents {P : WeightedGraph} {E : Type*}
    (keep : E ↪ P.Edge) {Z : Type*} [TopologicalSpace Z] (K : P.Vertex → Set Z)
    (closed : ∀ v, IsClosed (K v)) (conn : ∀ v, IsConnected (K v))
    (cover : ∀ z, ∃ v, z ∈ K v)
    (meet : ∀ v w, (K v ∩ K w).Nonempty →
      P.JoinedBy (fun e => e ∉ Set.range keep) v w)
    (atNode : ∀ e : P.Edge, e ∉ Set.range keep → (K (P.src e) ∩ K (P.dst e)).Nonempty) :
    ∃ e : CutPiece P keep ≃ ConnectedComponents Z,
      ∀ v z, z ∈ K v → e (pieceOf P keep v) = ConnectedComponents.mk z := by
  classical
  let q := pieceOf P keep
  let pt (v : P.Vertex) : Z := (conn v).nonempty.choose
  have hpt (v : P.Vertex) : pt v ∈ K v := (conn v).nonempty.choose_spec
  let c (v : P.Vertex) := ConnectedComponents.mk (pt v)
  have onK (v : P.Vertex) (z : Z) (hz : z ∈ K v) : c v = ConnectedComponents.mk z :=
    ConnectedComponents.coe_eq_coe'.2 ((conn v).subset_connectedComponent hz (hpt v))
  have same (u v : P.Vertex) (h : P.JoinedBy (fun e => e ∉ Set.range keep) u v) :
      c u = c v := by
    refine Relation.EqvGen.rec (motive := fun a b _ => c a = c b) ?_
      (fun _ => rfl) (fun _ _ _ ih => ih.symm)
      (fun _ _ _ _ _ ih ij => ih.trans ij) h
    rintro a b ⟨e, he, rfl, rfl⟩
    obtain ⟨z, h₁, h₂⟩ := atNode e he
    exact (onK _ z h₁).trans (onK _ z h₂).symm
  let f : CutPiece P keep → ConnectedComponents Z := Quotient.lift c same
  let region (a : CutPiece P keep) : Set Z := ⋃ v : {v : P.Vertex // q v = a}, K v.val
  have includes (v : P.Vertex) {z : Z} (h : z ∈ K v) : z ∈ region (q v) :=
    Set.mem_iUnion.mpr ⟨⟨v, rfl⟩, h⟩
  have uniqueRegion (v : P.Vertex) {z : Z} (hv : z ∈ K v) (a : CutPiece P keep)
      (ha : z ∈ region a) : q v = a := by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp ha
    exact (show q v = q w.val from Quotient.sound (meet v w.val ⟨z, hv, hw⟩)).trans w.property
  have clopen (a : CutPiece P keep) : IsClopen (region a) := by
    have hc : IsClosed (region a) := isClosed_iUnion_of_finite (fun v => closed v.val)
    have complement : (region a)ᶜ = ⋃ v : {v : P.Vertex // q v ≠ a}, K v.val := by
      ext z
      constructor
      · intro hz
        obtain ⟨v, hv⟩ := cover z
        have ne : q v ≠ a := by
          intro he
          exact hz (Set.mem_iUnion.mpr ⟨⟨v, he⟩, hv⟩)
        exact Set.mem_iUnion.mpr ⟨⟨v, ne⟩, hv⟩
      · intro hz ha
        obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hz
        exact v.property (uniqueRegion v.val hv a ha)
    have hc' : IsClosed (region a)ᶜ := by
      rw [complement]
      exact isClosed_iUnion_of_finite (fun v => closed v.val)
    exact ⟨hc, by simpa only [compl_compl] using hc'.isOpen_compl⟩
  have inj : Function.Injective f := by
    intro a b he
    obtain ⟨u, rfl⟩ := Quotient.exists_rep a
    obtain ⟨v, rfl⟩ := Quotient.exists_rep b
    change c u = c v at he
    have hm : pt u ∈ connectedComponent (pt v) := ConnectedComponents.coe_eq_coe'.mp he
    exact uniqueRegion u (hpt u) (q v)
      ((clopen (q v)).connectedComponent_subset (includes v (hpt v)) hm)
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe z
    obtain ⟨v, hv⟩ := cover t
    exact ⟨q v, onK v t hv⟩
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, onK⟩

/-- Fibrewise form for a partial normalization covered by the maps from
the components of the full normalization. Two different components can meet
only at the two branches of a node which was not cut. -/
theorem cutPieces_of_component_maps {P : WeightedGraph} {E : Type*}
    (keep : E ↪ P.Edge) {Z : Type*} [TopologicalSpace Z]
    (T : P.Vertex → Type*) [∀ v, TopologicalSpace (T v)] [∀ v, ConnectedSpace (T v)]
    (j : ∀ v, T v → Z) (cont : ∀ v, Continuous (j v))
    (closed : ∀ v, IsClosed (Set.range (j v))) (cover : ∀ z, ∃ v t, j v t = z)
    (collisions : ∀ v w a b, j v a = j w b → v = w ∨
      ∃ e : P.Edge, e ∉ Set.range keep ∧
        ((P.src e = v ∧ P.dst e = w) ∨ (P.src e = w ∧ P.dst e = v)))
    (uncut : ∀ e : P.Edge, e ∉ Set.range keep →
      ∃ a b, j (P.src e) a = j (P.dst e) b) :
    ∃ i : CutPiece P keep ≃ ConnectedComponents Z, ∀ v t,
      i (pieceOf P keep v) = ConnectedComponents.mk (j v t) := by
  have intersects (v w : P.Vertex) (h : (Set.range (j v) ∩ Set.range (j w)).Nonempty) :
      P.JoinedBy (fun e => e ∉ Set.range keep) v w := by
    obtain ⟨_, ⟨a, rfl⟩, ⟨b, hb⟩⟩ := h
    rcases collisions v w a b hb.symm with rfl | ⟨e, he, h⟩
    · exact Relation.EqvGen.refl _
    · rcases h with huv | hvu
      · exact Relation.EqvGen.rel _ _ ⟨e, he, huv.1, huv.2⟩
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e, he, hvu.1, hvu.2⟩)
  have both (e : P.Edge) (h : e ∉ Set.range keep) :
      (Set.range (j (P.src e)) ∩ Set.range (j (P.dst e))).Nonempty := by
    obtain ⟨a, b, hab⟩ := uncut e h
    exact ⟨j (P.src e) a, ⟨a, rfl⟩, ⟨b, hab.symm⟩⟩
  obtain ⟨i, hi⟩ := cutPieces_equiv_connectedComponents keep (fun v => Set.range (j v))
    closed (fun v => isConnected_range (cont v)) cover intersects both
  exact ⟨i, fun v t => hi v _ ⟨t, rfl⟩⟩

/-- Apply the genus formula of a connected component of the partial
normalization. Its vertices are the old vertices in that piece and its
nodes are exactly the uncut nodes in that piece. -/
theorem weight_eq_of_piece_graph {P Q : WeightedGraph}
    (p : P.Vertex → Q.Vertex) (keep : Q.Edge ↪ P.Edge) (w : Q.Vertex)
    (T : WeightedGraph)
    (vertices : T.Vertex ≃ ↥(P.vertexFiber (H := Q) p w))
    (edges : T.Edge ≃ ↥(P.collapsedEdgesAt (H := Q) p keep w))
    (weights : ∀ v, T.weight v = P.weight (vertices v).val)
    (genus : T.HasGenus (Q.weight w)) :
    Q.weight w + (P.vertexFiber (H := Q) p w).card =
      (∑ v ∈ P.vertexFiber (H := Q) p w, P.weight v) +
        (P.collapsedEdgesAt (H := Q) p keep w).card + 1 := by
  classical
  let V := P.vertexFiber (H := Q) p w
  let E := P.collapsedEdgesAt (H := Q) p keep w
  have hv : T.vertexCount = V.card := by
    simpa only [WeightedGraph.Vertex, Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_congr vertices
  have he : T.edgeCount = E.card := by
    simpa only [WeightedGraph.Edge, Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_congr edges
  have hw : (∑ v, T.weight v) = ∑ v ∈ V, P.weight v := calc
    (∑ v, T.weight v) = ∑ v : V, P.weight v.val :=
      Fintype.sum_equiv vertices _ _ weights
    _ = _ := Finset.sum_coe_sort V P.weight
  unfold WeightedGraph.HasGenus at genus
  rw [hw, hv, he] at genus
  exact genus

end Moduli.CGP.DeltaGN

end
