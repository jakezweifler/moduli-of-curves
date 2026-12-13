module

public import Moduli.Geometry.DeltaGN

/-!
# Reducing graph realization to rational components

Expanding a vertex of positive weight inserts an unlabelled loop and
lowers its weight by one. The total genus and the stability expression
at each vertex stay fixed. Iterating gives an induction principle for
ordered graphs and a surjectivity test for maps to the graph complex.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped BigOperators

namespace Moduli.CGP.DeltaGN

variable {g n k : ℕ}

/-- The normalizations of all the components should have genus zero. -/
def StableGraph.AllWeightsZero (G : StableGraph g n) : Prop :=
  ∀ v, G.graph.weight v = 0

namespace LoopExpansion

private abbrev endpoint {m l : ℕ} (v : Fin m) (f : Fin l → Fin m) :
    Fin (l + 1) → Fin m :=
  Fin.cons (α := fun _ => Fin m) v f

private theorem count_endpoint {m l : ℕ} (v : Fin m) (f : Fin l → Fin m) (w : Fin m) :
    (Finset.univ.filter (fun i => endpoint v f i = w)).card =
      (if v = w then 1 else 0) + (Finset.univ.filter (fun i => f i = w)).card := by
  rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
  simp only [endpoint, Fin.cons_zero, Fin.cons_succ]

private abbrev expanded (P : WeightedGraph) (v : P.Vertex) : WeightedGraph where
  vertexCount := P.vertexCount
  edgeCount := P.edgeCount + 1
  src := endpoint v P.src
  dst := endpoint v P.dst
  weight w := P.weight w - (if v = w then 1 else 0)

private theorem weight (P : WeightedGraph) (v : P.Vertex) (hv : 0 < P.weight v)
    (w : P.Vertex) :
    (expanded P v).weight w + (if v = w then 1 else 0) = P.weight w := by
  apply Nat.sub_add_cancel
  split
  · next he => subst w; exact hv
  · exact Nat.zero_le _

private theorem total (P : WeightedGraph) (v : P.Vertex) (hv : 0 < P.weight v) :
    (∑ w, (expanded P v).weight w) + 1 = ∑ w, P.weight w := by
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun w _ => weight P v hv w)
  rw [Finset.sum_add_distrib] at hh
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hh

private theorem valence (P : WeightedGraph) (v w : P.Vertex) :
    (expanded P v).valence w = P.valence w + 2 * (if v = w then 1 else 0) := by
  unfold WeightedGraph.valence
  change (Finset.univ.filter (fun i => endpoint v P.src i = w)).card +
    (Finset.univ.filter (fun i => endpoint v P.dst i = w)).card = _
  rw [count_endpoint, count_endpoint]
  omega

private theorem connected (G : StableGraph g n) (v : G.graph.Vertex) :
    ∀ a b, (expanded G.graph v).JoinedBy (fun _ => True) a b := by
  intro a b
  apply Relation.EqvGen.mono _ a b (G.connected a b)
  rintro i j ⟨e, _, h₁, h₂⟩
  exact ⟨e.succ, trivial, h₁, h₂⟩

private def stable (G : StableGraph g n) (v : G.graph.Vertex) (hv : 0 < G.graph.weight v) :
    StableGraph g n where
  graph := expanded G.graph v
  leg := G.leg
  nonempty_vertices := G.nonempty_vertices
  connected := connected G v
  genus_eq := by
    have h := G.genus_eq
    unfold WeightedGraph.HasGenus at h ⊢
    change g + G.graph.vertexCount = (∑ w, (expanded G.graph v).weight w) +
      (G.graph.edgeCount + 1) + 1
    rw [← total G.graph v hv] at h
    omega
  stable w := by
    have h := G.stable w
    have hw := weight G.graph v hv w
    rw [valence]
    omega

private theorem outside_keep (l : ℕ) (i : Fin (l + 1)) :
    i ∉ Set.range (Fin.succEmb l) ↔ i = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact iff_of_true (fun ⟨j, hj⟩ => Fin.succ_ne_zero j hj) rfl
  · exact iff_of_false (fun h => h ⟨j, rfl⟩) (Fin.succ_ne_zero j)

private theorem vertexEq (P : WeightedGraph) (v a b : P.Vertex) :
    a = b ↔ (expanded P v).JoinedBy (fun e => e ∉ Set.range (Fin.succEmb P.edgeCount)) a b := by
  constructor
  · rintro rfl
    exact Relation.EqvGen.refl _
  · intro h
    refine Relation.EqvGen.rec (motive := fun x y _ => x = y) ?_
      (fun _ => rfl) (fun _ _ _ e => e.symm) (fun _ _ _ _ _ e f => e.trans f) h
    rintro x y ⟨e, he, hx, hy⟩
    have h0 : e = 0 := (outside_keep P.edgeCount e).mp he
    subst e
    exact hx.symm.trans hy

private theorem collapsed (P : WeightedGraph) (v w : P.Vertex) :
    ((expanded P v).collapsedEdgesAt (H := P) (fun a => a)
      (Fin.succEmb P.edgeCount) w).card = if v = w then 1 else 0 := by
  classical
  have he : (expanded P v).collapsedEdgesAt (H := P) (fun a => a)
      (Fin.succEmb P.edgeCount) w = if v = w then {0} else ∅ := by
    ext i
    simp only [WeightedGraph.collapsedEdgesAt, Finset.mem_filter, Finset.mem_univ,
      true_and, outside_keep]
    by_cases hi : i = 0
    · subst i
      change (0 = (0 : Fin (P.edgeCount + 1)) ∧ v = w) ↔ _
      by_cases h : v = w <;> simp [h]
    · split <;> simp [hi]
  rw [he]
  split <;> rfl

private def contract (G : StableGraph g n) (v : G.graph.Vertex)
    (hv : 0 < G.graph.weight v) : Contraction (stable G v hv) G where
  vertex w := w
  onto w := ⟨w, rfl⟩
  keep := Fin.succEmb G.graph.edgeCount
  ends _ := Or.inl ⟨rfl, rfl⟩
  components := vertexEq G.graph v
  weights w := by
    have hF : (expanded G.graph v).vertexFiber (H := G.graph) (fun a => a) w = {w} := by
      ext i
      simp [WeightedGraph.vertexFiber]
    change G.graph.weight w +
      ((expanded G.graph v).vertexFiber (H := G.graph) (fun a => a) w).card =
      (∑ a ∈ (expanded G.graph v).vertexFiber (H := G.graph) (fun a => a) w,
        (expanded G.graph v).weight a) +
      ((expanded G.graph v).collapsedEdgesAt (H := G.graph) (fun a => a)
        (Fin.succEmb G.graph.edgeCount) w).card + 1
    rw [hF, Finset.card_singleton, Finset.sum_singleton, collapsed, weight G.graph v hv]
  map_leg _ := rfl

/-- The new edge has index zero. The old labels move along the successor embedding. -/
theorem exists_refinement (M : Marked g n k) (v : M.graph.graph.Vertex)
    (hv : 0 < M.graph.graph.weight v) :
    ∃ N : Marked g n k, Contracts N M ∧
      N.graph.graph.edgeCount = M.graph.graph.edgeCount + 1 := by
  let c := contract M.graph v hv
  exact ⟨⟨stable M.graph v hv, M.label.trans c.keep⟩, ⟨c, fun _ => rfl⟩, rfl⟩

end LoopExpansion

/-- A property descending along contractions can be checked on graphs
with zero vertex weights. This includes the empty set of selected edges. -/
theorem induction_of_zero_weights (P : Marked g n k → Prop)
    (zero : ∀ M, M.graph.AllWeightsZero → P M)
    (down : ∀ M N, Contracts M N → P M → P N) (M : Marked g n k) : P M := by
  classical
  suffices ∀ r : ℕ, ∀ T : Marked g n k, 3 * g + n ≤ T.graph.graph.edgeCount + 3 + r → P T from
    this (3 * g + n) M (by omega)
  intro r
  induction r with
  | zero =>
    intro T h
    apply zero T
    intro v
    by_contra hv
    obtain ⟨N, _, he⟩ := LoopExpansion.exists_refinement T v (Nat.pos_of_ne_zero hv)
    have hn := N.graph.edge_bound
    omega
  | succ r ih =>
    intro T h
    by_cases hz : T.graph.AllWeightsZero
    · exact zero T hz
    obtain ⟨v, hv⟩ := not_forall.mp hz
    obtain ⟨N, hc, he⟩ := LoopExpansion.exists_refinement T v (Nat.pos_of_ne_zero hv)
    exact down N T hc (ih N (by omega))

/-- Every cell has a representative with all vertex weights zero, possibly
with more unlabelled edges than in the starting representative. -/
theorem exists_zero_weight_representative (z : Cell g n k) :
    ∃ M : Marked g n k, M.graph.AllWeightsZero ∧ Quot.mk Contracts M = z := by
  induction z using Quot.inductionOn with
  | _ M =>
    refine induction_of_zero_weights (fun N => ∃ L : Marked g n k,
      L.graph.AllWeightsZero ∧ Quot.mk Contracts L = Quot.mk Contracts N)
      (fun N hn => ⟨N, hn, rfl⟩) ?_ M
    rintro N L c ⟨T, ht, e⟩
    exact ⟨T, ht, e.trans (Quot.sound c)⟩

/-- It suffices to hit fully edge-labelled cells with rational components.
The face maps supply every partial labelling. -/
theorem surjective_of_zero_weight_graphs {K : SymmetricDeltaComplex.{0}}
    {h : StableRange g n} (q : K ⟶ DeltaGN g n h)
    (hit : ∀ G : StableGraph g n, G.AllWeightsZero →
      ∃ x : K.level G.graph.edgeCount, q.app (op ⟨G.graph.edgeCount⟩) x = ofGraph h G)
    (I : Labelsᵒᵖ) : Function.Surjective (q.app I) := by
  intro z
  obtain ⟨M, hM, e⟩ := exists_zero_weight_representative (g := g) (n := n)
    (k := I.unop.card) z
  obtain ⟨x, hx⟩ := hit M.graph hM
  let f : op (⟨M.graph.graph.edgeCount⟩ : Labels) ⟶ I :=
    (show I.unop ⟶ (⟨M.graph.graph.edgeCount⟩ : Labels) from M.label).op
  refine ⟨K.map f x, ?_⟩
  have w := ConcreteCategory.congr_hom (q.naturality f) x
  exact w.trans ((congrArg (fun t => (DeltaGN g n h).map f t) hx).trans e)

end Moduli.CGP.DeltaGN

end
