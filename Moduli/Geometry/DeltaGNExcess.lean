module

public import Moduli.Geometry.DeltaGNStrata

/-!
# Degrees of the pointed dualizing bundle on a graph

The degree at a vertex is twice its weight plus the number of special
points minus two. The degree at the image of a connected subgraph is the
sum of its degrees. This version of the genus condition is convenient for
passing through a sequence of contractions.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

namespace Moduli.CGP.DeltaGN

variable {g n k : ℕ}

/-- Two ordered pairs have the same underlying unordered pair, with multiplicity. -/
def SameEnds {V : Type*} (a b x y : V) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

namespace SameEnds

variable {V W : Type*} {a b x y u v : V}

theorem map (h : SameEnds a b x y) (f : V → W) : SameEnds (f a) (f b) (f x) (f y) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem symm (h : SameEnds a b x y) : SameEnds x y a b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem trans (h : SameEnds a b x y) (i : SameEnds x y u v) : SameEnds a b u v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact i
  · rcases i with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

end SameEnds

/-- Push a function on vertices forward by adding it over each fibre. -/
def vertexSum {V W : Type*} [Fintype V] [DecidableEq W] (p : V → W) (f : V → ℕ)
    (w : W) : ℕ := ∑ v with p v = w, f v

theorem vertexSum_comp {U V W : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    [DecidableEq W] (p : U → V) (q : V → W) (f : U → ℕ) (w : W) :
    vertexSum (q ∘ p) f w = vertexSum q (vertexSum p f) w := by
  unfold vertexSum
  simp only [sum_filter, Function.comp_apply]
  have hs (v : V) : (if q v = w then ∑ i, if p i = v then f i else 0 else 0) =
      ∑ i, if q v = w then (if p i = v then f i else 0) else 0 := by
    by_cases h : q v = w <;> simp [h]
  simp_rw [hs]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  have e (v : V) : (if q v = w then (if p i = v then f i else 0) else 0) =
      if p i = v then (if q v = w then f i else 0) else 0 := by
    by_cases h : p i = v <;> simp [h]
  simp_rw [e]
  simp

/-- This is the number of points needed on the normalization of a vertex.
It includes the two distinct flags at each self-intersection. -/
def StableGraph.arity (G : StableGraph g n) (v : G.graph.Vertex) : ℕ :=
  G.graph.valence v + legCount G.leg v

theorem StableGraph.stable_vertex (G : StableGraph g n) (v : G.graph.Vertex) :
    StableRange (G.graph.weight v) (G.arity v) := by
  rw [StableRange, StableGraph.arity, ← Nat.add_assoc]
  exact G.stable v

def StableGraph.degree (G : StableGraph g n) (v : G.graph.Vertex) : ℕ :=
  2 * G.graph.weight v + G.arity v - 2

theorem StableGraph.degree_pos (G : StableGraph g n) (v : G.graph.Vertex) :
    0 < G.degree v := Nat.sub_pos_of_lt (G.stable_vertex v)

theorem StableGraph.degree_add_two (G : StableGraph g n) (v : G.graph.Vertex) :
    G.degree v + 2 = 2 * G.graph.weight v + G.arity v :=
  Nat.sub_add_cancel (G.stable_vertex v).le

namespace Contraction

variable {G H : StableGraph g n} {P Q : WeightedGraph}

theorem collapsed_equal (c : GraphContraction P Q) (e : P.Edge)
    (he : e ∉ Set.range c.keep) : c.vertex (P.src e) = c.vertex (P.dst e) :=
  (c.components _ _).mpr (.rel _ _ ⟨e, he, rfl, rfl⟩)

private theorem sum_valence (P Q : WeightedGraph) (p : P.Vertex → Q.Vertex)
    (u : Q.Edge ↪ P.Edge)
    (ends : ∀ i, SameEnds (p (P.src (u i))) (p (P.dst (u i))) (Q.src i) (Q.dst i))
    (drop : ∀ e, e ∉ Set.range u → p (P.src e) = p (P.dst e)) (w : Q.Vertex) :
    (∑ v ∈ P.vertexFiber (H := Q) p w, P.valence v) =
      Q.valence w + 2 * (P.collapsedEdgesAt (H := Q) p u w).card := by
  classical
  let hit (v : Q.Vertex) : ℕ := if v = w then 1 else 0
  let flags (e : P.Edge) := hit (p (P.src e)) + hit (p (P.dst e))
  let kept := (univ : Finset P.Edge).filter (fun i => i ∈ Set.range u)
  let lost := (univ : Finset P.Edge).filter (fun i => i ∉ Set.range u)
  have left : (∑ v ∈ P.vertexFiber (H := Q) p w, P.valence v) = ∑ e, flags e := by
    simp only [WeightedGraph.valence, sum_add_distrib, sum_card_fiberwise_eq_card_filter,
      flags, hit, sum_boole, Nat.cast_id, WeightedGraph.vertexFiber, mem_filter, mem_univ,
      true_and]
  have right : (∑ e ∈ kept, flags e) = Q.valence w := by
    have hk : kept = univ.map u := by ext; simp [kept, Set.mem_range]
    rw [hk, sum_map]
    calc
      _ = ∑ i, (hit (Q.src i) + hit (Q.dst i)) := by
        refine sum_congr rfl (fun i _ => ?_)
        unfold flags
        rcases ends i with ⟨a,b⟩ | ⟨a,b⟩
        · rw [a, b]
        · rw [a, b, add_comm]
      _ = _ := by simp [WeightedGraph.valence, hit, sum_add_distrib]
  have internal : (∑ e ∈ lost, flags e) =
      2 * (P.collapsedEdgesAt (H := Q) p u w).card := by
    calc
      _ = ∑ e ∈ lost, 2 * hit (p (P.src e)) := by
        refine sum_congr rfl (fun i hi => ?_)
        unfold flags
        rw [← drop i (mem_filter.mp hi).2, two_mul]
      _ = _ := by
        rw [← mul_sum]
        simp only [hit, sum_boole, Nat.cast_id, lost, filter_filter, WeightedGraph.collapsedEdgesAt]
  rw [left, ← right, ← internal]
  exact (sum_filter_add_sum_filter_not univ (fun i => i ∈ Set.range u) flags).symm

theorem sum_arity (G : StableGraph g n) (Q : WeightedGraph) (p : G.graph.Vertex → Q.Vertex)
    (u : Q.Edge ↪ G.graph.Edge)
    (ends : ∀ i, SameEnds (p (G.graph.src (u i))) (p (G.graph.dst (u i))) (Q.src i) (Q.dst i))
    (drop : ∀ e, e ∉ Set.range u → p (G.graph.src e) = p (G.graph.dst e))
    (w : Q.Vertex) :
    (∑ v ∈ G.graph.vertexFiber (H := Q) p w, G.arity v) =
      Q.valence w + legCount (p ∘ G.leg) w +
        2 * (G.graph.collapsedEdgesAt (H := Q) p u w).card := by
  have hl : (∑ v ∈ G.graph.vertexFiber (H := Q) p w, legCount G.leg v) =
      legCount (p ∘ G.leg) w := by
    simp only [legCount, sum_card_fiberwise_eq_card_filter, WeightedGraph.vertexFiber,
      mem_filter, mem_univ, true_and, Function.comp_apply]
  simp only [StableGraph.arity, sum_add_distrib, sum_valence _ _ p u ends drop w, hl]
  omega

theorem sum_degree (G : StableGraph g n) (Q : WeightedGraph) (p : G.graph.Vertex → Q.Vertex)
    (u : Q.Edge ↪ G.graph.Edge)
    (ends : ∀ i, SameEnds (p (G.graph.src (u i))) (p (G.graph.dst (u i))) (Q.src i) (Q.dst i))
    (drop : ∀ e, e ∉ Set.range u → p (G.graph.src e) = p (G.graph.dst e))
    (w : Q.Vertex) :
    vertexSum p G.degree w + 2 * (G.graph.vertexFiber (H := Q) p w).card =
      2 * vertexSum p G.graph.weight w + (Q.valence w + legCount (p ∘ G.leg) w) +
        2 * (G.graph.collapsedEdgesAt (H := Q) p u w).card := by
  let S := G.graph.vertexFiber (H := Q) p w
  have e := sum_congr (s₁ := S) rfl (fun v _ => G.degree_add_two v)
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, S,
    sum_arity G Q p u ends drop w] at e
  change (∑ v ∈ S, G.degree v) + 2 * S.card =
    2 * (∑ v ∈ S, G.graph.weight v) + _ + _
  rw [mul_comm 2 S.card, e, ← add_assoc]

/-- The genus formula in the definition of a contraction is equivalent to
additivity of the pointed dualizing degree. -/
theorem weight_iff_degree (G H : StableGraph g n) (p : G.graph.Vertex → H.graph.Vertex)
    (u : H.graph.Edge ↪ G.graph.Edge)
    (ends : ∀ i, SameEnds (p (G.graph.src (u i))) (p (G.graph.dst (u i)))
      (H.graph.src i) (H.graph.dst i))
    (drop : ∀ e, e ∉ Set.range u → p (G.graph.src e) = p (G.graph.dst e))
    (leg : ∀ i, p (G.leg i) = H.leg i) (w : H.graph.Vertex) :
    H.graph.weight w + (G.graph.vertexFiber (H := H.graph) p w).card =
      (∑ v ∈ G.graph.vertexFiber (H := H.graph) p w, G.graph.weight v) +
        (G.graph.collapsedEdgesAt (H := H.graph) p u w).card + 1 ↔
      vertexSum p G.degree w = H.degree w := by
  have hd := sum_degree G H.graph p u ends drop w
  rw [show p ∘ G.leg = H.leg from funext leg] at hd
  have hw := H.degree_add_two w
  unfold StableGraph.arity at hw
  change H.graph.weight w + _ = vertexSum p G.graph.weight w + _ + 1 ↔ _
  omega

theorem degree (c : Contraction G H) (w : H.graph.Vertex) :
    vertexSum c.vertex G.degree w = H.degree w :=
  (weight_iff_degree G H c.vertex c.keep c.ends (collapsed_equal c.toGraphContraction)
    c.map_leg w).mp (c.weights w)

end Contraction
end Moduli.CGP.DeltaGN
end
