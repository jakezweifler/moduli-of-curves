module

public import Moduli.Geometry.DeltaG
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The marked stable-graph complex Δ_{g,n}

A leg is a label of a marked point attached to a vertex. An edge represents a node.
Only edges are contracted. The symmetric Δ-complex structure permutes and forgets
edge labels while keeping all curve markings. Permuting the curve markings gives
a separate symmetry.

We use the quotient presentation of `Moduli.CGP.DeltaG`. A representative at
level `k` designates `k` different edges. A contraction retaining them gives the
same cell. Thus a graph with `p + 1` edges defines a `p`-simplex. Level zero is
the augmentation. See Chan–Galatius–Payne, *Topology of moduli spaces of tropical
curves with marked points*, §§2–3.
-/

open CategoryTheory Opposite
open scoped BigOperators

@[expose] public noncomputable section

namespace Moduli.CGP
namespace DeltaGN

/-- The stable range, written without subtraction in ℕ. -/
abbrev StableRange (g n : ℕ) : Prop := 2 < 2 * g + n

/-- Count the marked points on a component. Several distinct labels can lie on it. -/
def legCount {V : Type*} [DecidableEq V] {n : ℕ} (leg : Fin n → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun i => leg i = v)).card

/-- A weighted dual graph with ordered markings and stable components. -/
structure StableGraph (g n : ℕ) where
  graph : WeightedGraph
  leg : Fin n → graph.Vertex
  nonempty_vertices : 0 < graph.vertexCount
  connected : ∀ v w, graph.JoinedBy (fun _ => True) v w
  genus_eq : graph.HasGenus g
  stable : ∀ v, 3 ≤ 2 * graph.weight v + graph.valence v + legCount leg v

/-- A weighted graph contraction carries each marked point to the image component. -/
structure Contraction {g n : ℕ} (G H : StableGraph g n)
    extends GraphContraction G.graph H.graph where
  map_leg : ∀ i, vertex (G.leg i) = H.leg i

/-- A representative with `n` marked points and `k` distinguished edges. -/
structure Marked (g n k : ℕ) where
  graph : StableGraph g n
  label : Fin k ↪ graph.graph.Edge

def Contracts {g n k : ℕ} (A B : Marked g n k) : Prop :=
  ∃ c : Contraction A.graph B.graph, ∀ i, c.keep (B.label i) = A.label i

abbrev Cell (g n k : ℕ) := Quot (@Contracts g n k)

def Marked.restrict {g n j k : ℕ} (ι : Fin j ↪ Fin k) (A : Marked g n k) : Marked g n j :=
  ⟨A.graph, ι.trans A.label⟩

def restrict {g n j k : ℕ} (ι : Fin j ↪ Fin k) : Cell g n k → Cell g n j :=
  Quot.map (Marked.restrict ι) (by
    rintro A B ⟨c, hc⟩
    exact ⟨c, fun i => hc (ι i)⟩)

@[simp] theorem restrict_id {g n k : ℕ} (x : Cell g n k) :
    restrict (Function.Embedding.refl (Fin k)) x = x := by
  induction x using Quot.inductionOn with
  | _ A => rfl

theorem restrict_comp {g n j k l : ℕ} (ι : Fin j ↪ Fin k) (κ : Fin k ↪ Fin l)
    (x : Cell g n l) : restrict (ι.trans κ) x = restrict ι (restrict κ x) := by
  induction x using Quot.inductionOn with
  | _ A => rfl

end DeltaGN

/-- The augmented symmetric Δ-complex of stable genus-`g`, `n`-marked graphs. -/
def DeltaGN (g n : ℕ) (_h : DeltaGN.StableRange g n) : SymmetricDeltaComplex.{0} where
  obj I := DeltaGN.Cell g n I.unop.card
  map f := ↾(DeltaGN.restrict f.unop)
  map_id _ := by ext x; exact DeltaGN.restrict_id x
  map_comp f h := by ext x; exact DeltaGN.restrict_comp h.unop f.unop x

namespace DeltaGN

def ofGraph {g n : ℕ} (h : StableRange g n) (G : StableGraph g n) :
    (DeltaGN g n h).level G.graph.edgeCount :=
  Quot.mk _ (⟨G, Function.Embedding.refl _⟩ : Marked g n G.graph.edgeCount)

/-- Selecting the surviving edges gives the simplex of the contracted marked graph. -/
theorem restrict_of_contraction {g n : ℕ} (h : StableRange g n)
    {G H : StableGraph g n} (c : Contraction G H) :
    (DeltaGN g n h).restrict c.keep (ofGraph h G) = ofGraph h H := by
  apply Quot.sound
  exact ⟨c, fun _ => rfl⟩

/-- The graph of a smooth pointed curve. All markings lie on its sole component. -/
def corolla (g n : ℕ) (h : StableRange g n) : StableGraph g n where
  graph := DeltaG.corollaGraph g
  leg _ := 0
  nonempty_vertices := Nat.zero_lt_succ 0
  connected v w := by
    have he : v = w := Subsingleton.elim _ _
    subst w
    exact Relation.EqvGen.refl _
  genus_eq := by simp [WeightedGraph.HasGenus, DeltaG.corollaGraph]
  stable v := by
    have hv : v = (0 : Fin 1) := Subsingleton.elim _ _
    subst v
    have hs : 3 ≤ 2 * g + n := by unfold StableRange at h; omega
    simpa [legCount, WeightedGraph.valence, DeltaG.corollaGraph] using hs

/-- Collapsing all internal edges pushes every leg to the unique vertex. -/
def StableGraph.collapseGraph {g n : ℕ} (G : StableGraph g n) :
    GraphContraction G.graph (DeltaG.corollaGraph g) where
  vertex _ := 0
  onto y := ⟨⟨0, G.nonempty_vertices⟩, Subsingleton.elim _ _⟩
  keep := DeltaG.noEdges _
  ends e := e.elim0
  components x y := by
    constructor
    · intro _
      refine Relation.EqvGen.mono ?_ x y (G.connected x y)
      rintro a b ⟨e, _, ha, hb⟩
      exact ⟨e, fun ⟨i, _⟩ => i.elim0, ha, hb⟩
    · intro _
      rfl
  weights y := by
    have hy : y = (0 : Fin 1) := Subsingleton.elim _ _
    subst y
    have dropped (e : G.graph.Edge) : e ∉ Set.range (DeltaG.noEdges G.graph.edgeCount) :=
      fun ⟨i, _⟩ => i.elim0
    simpa [DeltaG.corollaGraph, WeightedGraph.vertexFiber,
      WeightedGraph.collapsedEdgesAt, WeightedGraph.HasGenus, dropped] using G.genus_eq

/-- The total contraction respects all markings. -/
def contractAll {g n : ℕ} (h : StableRange g n) (G : StableGraph g n) :
    Contraction G (corolla g n h) := ⟨G.collapseGraph, fun _ => rfl⟩

theorem augmentation_eq {g n : ℕ} (h : StableRange g n) (x : (DeltaGN g n h).level 0) :
    x = ofGraph h (corolla g n h) := by
  induction x using Quot.inductionOn with
  | _ A =>
    apply Quot.sound
    exact ⟨contractAll h A.graph, fun i => i.elim0⟩

/-! ## Permutations of the marked points -/

private theorem legCount_perm {V : Type*} [DecidableEq V] {n : ℕ}
    (leg : Fin n → V) (σ : Equiv.Perm (Fin n)) (v : V) :
    legCount (fun i => leg (σ i)) v = legCount leg v := by
  unfold legCount
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simpa using hi
  · intro i _ j _ hij
    exact σ.injective hij
  · intro j hj
    exact ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩

/-- Reindex the legs by precomposition. Internal edge labels are independent. -/
def StableGraph.reindex {g n : ℕ} (G : StableGraph g n) (σ : Equiv.Perm (Fin n)) :
    StableGraph g n where
  graph := G.graph
  leg i := G.leg (σ i)
  nonempty_vertices := G.nonempty_vertices
  connected := G.connected
  genus_eq := G.genus_eq
  stable v := by rw [legCount_perm]; exact G.stable v

def reindexCell {g n k : ℕ} (σ : Equiv.Perm (Fin n)) : Cell g n k → Cell g n k :=
  Quot.map (fun A => ⟨A.graph.reindex σ, A.label⟩) (by
    rintro A B ⟨c, hc⟩
    exact ⟨⟨c.toGraphContraction, fun i => c.map_leg (σ i)⟩, hc⟩)

/-- Reindex the curve markings at every simplex. Naturality says that this
commutes with every face map and permutation of edge labels. -/
def reindexMarkings {g n : ℕ} (h : StableRange g n) (σ : Equiv.Perm (Fin n)) :
    DeltaGN g n h ⟶ DeltaGN g n h where
  app _ := ↾(reindexCell σ)
  naturality _ _ f := by
    ext x
    induction x using Quot.inductionOn with
    | _ A => rfl

@[simp] theorem reindexMarkings_refl {g n : ℕ} (h : StableRange g n) :
    reindexMarkings h (Equiv.refl _) = 𝟙 (DeltaGN g n h) := by
  ext I x
  induction x using Quot.inductionOn with
  | _ A => rfl

theorem reindexMarkings_trans {g n : ℕ} (h : StableRange g n) (σ τ : Equiv.Perm (Fin n)) :
    reindexMarkings h (σ.trans τ) = reindexMarkings h τ ≫ reindexMarkings h σ := by
  ext I x
  induction x using Quot.inductionOn with
  | _ A => rfl

/-- A permutation of the markings acts by an automorphism of the entire complex. -/
def markingIso {g n : ℕ} (h : StableRange g n) (σ : Equiv.Perm (Fin n)) :
    DeltaGN g n h ≅ DeltaGN g n h where
  hom := reindexMarkings h σ
  inv := reindexMarkings h σ.symm
  hom_inv_id := by rw [← reindexMarkings_trans]; simp
  inv_hom_id := by rw [← reindexMarkings_trans]; simp

/-! ## Specialization to the unmarked complex -/

def StableGraph.forgetZero {g : ℕ} (G : StableGraph g 0) : Moduli.CGP.StableGraph g where
  graph := G.graph
  nonempty_vertices := G.nonempty_vertices
  connected := G.connected
  genus_eq := G.genus_eq
  stable v := by simpa [legCount] using G.stable v

def StableGraph.ofUnmarked {g : ℕ} (G : Moduli.CGP.StableGraph g) : StableGraph g 0 where
  graph := G.graph
  leg := Fin.elim0
  nonempty_vertices := G.nonempty_vertices
  connected := G.connected
  genus_eq := G.genus_eq
  stable v := by simpa [legCount] using G.stable v

def forgetZeroCell {g k : ℕ} : Cell g 0 k → DeltaG.Cell g k :=
  Quot.map (fun A => ⟨A.graph.forgetZero, A.label⟩) (by
    rintro A B ⟨c, hc⟩
    exact ⟨c.toGraphContraction, hc⟩)

def addZeroCell {g k : ℕ} : DeltaG.Cell g k → Cell g 0 k :=
  Quot.map (fun A => ⟨StableGraph.ofUnmarked A.graph, A.label⟩) (by
    rintro A B ⟨c, hc⟩
    exact ⟨⟨c, fun i => i.elim0⟩, hc⟩)

/-- With zero marked points the pointed complex is naturally isomorphic to `DeltaG g`. -/
def zeroIso (g : ℕ) (h : StableRange g 0) : DeltaGN g 0 h ≅ DeltaG g where
  hom :=
    { app := fun _ => ↾forgetZeroCell
      naturality := by
        intro I J f
        ext x
        induction x using Quot.inductionOn with
        | _ A => rfl }
  inv :=
    { app := fun _ => ↾addZeroCell
      naturality := by
        intro I J f
        ext x
        induction x using Quot.inductionOn with
        | _ A => rfl }
  hom_inv_id := by
    ext I x
    induction x using Quot.inductionOn with
    | _ A =>
      rcases A with ⟨⟨G, legs, hv, hc, hg, hs⟩, labels⟩
      have hempty : legs = (Fin.elim0 : Fin 0 → G.Vertex) := funext fun i => i.elim0
      subst legs
      rfl
  inv_hom_id := by
    ext I x
    induction x using Quot.inductionOn with
    | _ A => rfl

/-! ## Bounds on the number of internal edges -/

private theorem sum_legCount {m n : ℕ} (f : Fin n → Fin m) :
    ∑ v, legCount f v = n := by
  simpa [legCount] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ f

private theorem sum_valence (G : WeightedGraph) :
    ∑ v, G.valence v = 2 * G.edgeCount := by
  change ∑ v, (legCount G.src v + legCount G.dst v) = _
  rw [Finset.sum_add_distrib, sum_legCount, sum_legCount, Nat.two_mul]

/-- A stable graph has at most `3g - 3 + n` edges, expressed without subtraction. -/
theorem StableGraph.edge_bound {g n : ℕ} (G : StableGraph g n) :
    G.graph.edgeCount + 3 ≤ 3 * g + n := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => G.stable v)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_valence, sum_legCount] at hs
  have hg := G.genus_eq
  unfold WeightedGraph.HasGenus at hg
  omega

/-- Levels above the edge bound are empty. Ordinary simplex dimension is one less. -/
theorem level_isEmpty_of_edge_bound {g n k : ℕ} (h : StableRange g n)
    (hk : 3 * g + n < k + 3) : IsEmpty ((DeltaGN g n h).level k) := by
  constructor
  intro x
  induction x using Quot.inductionOn with
  | _ A =>
    have hlabel : k ≤ A.graph.graph.edgeCount := by
      simpa using Fintype.card_le_of_injective A.label A.label.injective
    have hbound := A.graph.edge_bound
    omega

/-! ## One-node curves -/

/-- A nonseparating node on a curve whose normalization has genus `a`. -/
def loopGraph (a n : ℕ) (h : StableRange (a + 1) n) : StableGraph (a + 1) n where
  graph := ⟨1, 1, fun _ => 0, fun _ => 0, fun _ => a⟩
  leg _ := 0
  nonempty_vertices := Nat.zero_lt_succ 0
  connected v w := by
    have hv : v = w := Subsingleton.elim _ _
    subst w
    exact Relation.EqvGen.refl _
  genus_eq := by simp [WeightedGraph.HasGenus, Nat.add_assoc]
  stable v := by
    have hv : v = (0 : Fin 1) := Subsingleton.elim _ _
    subst v
    simp [WeightedGraph.valence, legCount]
    unfold StableRange at h
    omega

/-- Two components of genera `a` and `b` meeting at a node. The conditions allow
rational tails exactly when they carry at least two markings. -/
def bridgeGraph (a b : ℕ) {n : ℕ} (side : Fin n → Fin 2)
    (ha : 2 ≤ 2 * a + legCount side 0) (hb : 2 ≤ 2 * b + legCount side 1) :
    StableGraph (a + b) n where
  graph := ⟨2, 1, fun _ => 0, fun _ => 1, fun v => if v = 0 then a else b⟩
  leg := side
  nonempty_vertices := Nat.zero_lt_succ 1
  connected v w := by
    let G : WeightedGraph :=
      ⟨2, 1, fun _ => 0, fun _ => 1, fun v => if v = 0 then a else b⟩
    have edge : G.JoinedBy (fun _ => True) 0 1 :=
      Relation.EqvGen.rel _ _ ⟨0, trivial, rfl, rfl⟩
    change Fin 2 at v w
    fin_cases v <;> fin_cases w <;>
      first | exact Relation.EqvGen.refl _ | exact edge | exact Relation.EqvGen.symm _ _ edge
  genus_eq := by simp [WeightedGraph.HasGenus, Fin.sum_univ_two, Nat.add_assoc]
  stable v := by
    change Fin 2 at v
    fin_cases v <;> simp [WeightedGraph.valence] <;> omega

/-- The boundary point of Δ_{0,4} with split 01 | 23 (zero-based marking labels). -/
def split01_23 : (DeltaGN 0 4 (by decide)).simplex 0 :=
  ofGraph (by decide) (bridgeGraph 0 0 (fun i : Fin 4 => if i.val < 2 then 0 else 1)
    (by decide) (by decide))

end DeltaGN
end Moduli.CGP

end
