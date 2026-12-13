module

public import Moduli.Geometry.DeltaGNReduction

/-!
# Equality in the graph quotient

For a fixed fully labelled target, admitting a contraction onto that target
is unchanged by any generating contraction. This is enough for descent
through the quotient, without choosing an ordering of its vertices.
-/

@[expose] public noncomputable section

namespace Moduli.CGP.DeltaGN

variable {g n k : ℕ} {M N H : Marked g n k}

/-- Two vertices belong to the same piece after cutting the labelled nodes. -/
def Marked.Uncut (M : Marked g n k) :=
  M.graph.graph.JoinedBy (fun e => e ∉ Set.range M.label)

namespace Reduction

variable (c : Contraction M.graph N.graph) (labels : ∀ i, c.keep (N.label i) = M.label i)
include labels

private theorem kept_unlabelled (e : N.graph.graph.Edge) :
    c.keep e ∉ Set.range M.label ↔ e ∉ Set.range N.label := by
  constructor
  · rintro h ⟨i, rfl⟩
    exact h ⟨i, (labels i).symm⟩
  · rintro h ⟨i, hi⟩
    exact h ⟨i, c.keep.injective ((labels i).trans hi)⟩

private theorem same_fibre {x y : M.graph.graph.Vertex} (e : c.vertex x = c.vertex y) :
    M.Uncut x y := by
  refine Relation.EqvGen.mono ?_ x y ((c.components x y).mp e)
  rintro _ _ ⟨i, hi, rfl, rfl⟩
  refine ⟨i, ?_, rfl, rfl⟩
  rintro ⟨j, rfl⟩
  exact hi ⟨N.label j, labels j⟩

private theorem path_map {x y : M.graph.graph.Vertex} (h : M.Uncut x y) :
    N.Uncut (c.vertex x) (c.vertex y) := by
  refine Relation.EqvGen.rec (motive := fun i j _ => N.Uncut (c.vertex i) (c.vertex j))
    ?_ (fun _ => .refl _) (fun _ _ _ a => .symm _ _ a)
    (fun _ _ _ _ _ a b => .trans _ _ _ a b) h
  rintro _ _ ⟨e, he, rfl, rfl⟩
  by_cases hk : e ∈ Set.range c.keep
  · obtain ⟨j, rfl⟩ := hk
    have a : N.Uncut (N.graph.graph.src j) (N.graph.graph.dst j) :=
      .rel _ _ ⟨j, (kept_unlabelled c labels j).mp he, rfl, rfl⟩
    rcases c.ends j with ⟨s,t⟩ | ⟨s,t⟩
    · rw [s,t]
      exact a
    · rw [s,t]
      exact .symm _ _ a
  · rw [Contraction.collapsed_equal c.toGraphContraction e hk]
    exact .refl _

private theorem path_lift {x y : M.graph.graph.Vertex}
    (h : N.Uncut (c.vertex x) (c.vertex y)) : M.Uncut x y := by
  let r := Function.surjInv c.onto
  have hr : ∀ z, c.vertex (r z) = z := Function.rightInverse_surjInv c.onto
  have align (v : M.graph.graph.Vertex) (w : N.graph.graph.Vertex) (e : c.vertex v = w) :
      M.Uncut (r w) v := same_fibre c labels ((hr w).trans e.symm)
  have path : M.Uncut (r (c.vertex x)) (r (c.vertex y)) := by
    refine Relation.EqvGen.rec (motive := fun i j _ => M.Uncut (r i) (r j))
      ?_ (fun _ => .refl _) (fun _ _ _ a => .symm _ _ a)
      (fun _ _ _ _ _ a b => .trans _ _ _ a b) h
    rintro _ _ ⟨e, he, rfl, rfl⟩
    have a : M.Uncut (M.graph.graph.src (c.keep e)) (M.graph.graph.dst (c.keep e)) :=
      .rel _ _ ⟨_, (kept_unlabelled c labels e).mpr he, rfl, rfl⟩
    rcases c.ends e with ⟨s,t⟩ | ⟨s,t⟩
    · exact .trans _ _ _ (align _ _ s) (.trans _ _ _ a (.symm _ _ (align _ _ t)))
    · exact .trans _ _ _ (align _ _ t) (.trans _ _ _ (.symm _ _ a) (.symm _ _ (align _ _ s)))
  exact .trans _ _ _ (.symm _ _ (align x _ rfl)) (.trans _ _ _ path (align y _ rfl))

theorem uncut_iff (x y : M.graph.graph.Vertex) :
    M.Uncut x y ↔ N.Uncut (c.vertex x) (c.vertex y) :=
  ⟨path_map c labels, path_lift c labels⟩

omit labels in
private theorem degree_comp (p : N.graph.graph.Vertex → H.graph.graph.Vertex)
    (w : H.graph.graph.Vertex) :
    vertexSum (p ∘ c.vertex) M.graph.degree w = vertexSum p N.graph.degree w := by
  rw [vertexSum_comp, show vertexSum c.vertex M.graph.degree = N.graph.degree from funext c.degree]

/-- A numbering of the pieces after the cut. Only the original labels
are inspected, so the edge numbers outside the image of the labels do not matter. -/
structure Matches (M H : Marked g n k) (p : M.graph.graph.Vertex → H.graph.graph.Vertex) : Prop where
  onto : Function.Surjective p
  pieces : ∀ x y, p x = p y ↔ M.Uncut x y
  degree : ∀ w, vertexSum p M.graph.degree w = H.graph.degree w
  leg : ∀ i, p (M.graph.leg i) = H.graph.leg i
  ends : ∀ i, SameEnds (p (M.graph.graph.src (M.label i))) (p (M.graph.graph.dst (M.label i)))
    (H.graph.graph.src (H.label i)) (H.graph.graph.dst (H.label i))

private theorem matches_comp (p : N.graph.graph.Vertex → H.graph.graph.Vertex) :
    Matches M H (p ∘ c.vertex) ↔ Matches N H p := by
  have ends (i : Fin k) : SameEnds
      ((p ∘ c.vertex) (M.graph.graph.src (M.label i)))
      ((p ∘ c.vertex) (M.graph.graph.dst (M.label i)))
      (p (N.graph.graph.src (N.label i))) (p (N.graph.graph.dst (N.label i))) := by
    rw [← labels i]
    exact SameEnds.map (c.ends (N.label i)) p
  constructor
  · intro a
    refine ⟨?_, ?_, fun w => (degree_comp (H := H) c p w).symm.trans (a.degree w),
      ?_, fun i => (ends i).symm.trans (a.ends i)⟩
    · intro w
      obtain ⟨v,hv⟩ := a.onto w
      exact ⟨c.vertex v, hv⟩
    · intro v w
      obtain ⟨x,rfl⟩ := c.onto v
      obtain ⟨y,rfl⟩ := c.onto w
      exact (a.pieces x y).trans (uncut_iff c labels x y)
    · intro i
      rw [← c.map_leg i]
      exact a.leg i
  · intro a
    refine ⟨a.onto.comp c.onto, fun x y => (a.pieces _ _).trans (uncut_iff c labels x y).symm,
      fun w => (degree_comp (H := H) c p w).trans (a.degree w), ?_,
      fun i => (ends i).trans (a.ends i)⟩
    exact fun i => (congrArg p (c.map_leg i)).trans (a.leg i)

theorem exists_matches_iff (H : Marked g n k) :
    (∃ p, Matches M H p) ↔ (∃ p, Matches N H p) := by
  constructor
  · rintro ⟨q, hq⟩
    let p := q ∘ Function.surjInv c.onto
    have hp : p ∘ c.vertex = q := by
      funext v
      exact (hq.pieces _ _).mpr (same_fibre c labels (Function.rightInverse_surjInv c.onto _))
    exact ⟨p, (matches_comp c labels p).mp (hp.symm ▸ hq)⟩
  · rintro ⟨p,hp⟩
    exact ⟨_, (matches_comp c labels p).mpr hp⟩

omit labels

theorem matches_self (H : Marked g n k) (h : H.FullyLabelled) : Matches H H id := by
  refine ⟨Function.surjective_id, ?_, ?_, fun _ => rfl, fun _ => Or.inl ⟨rfl,rfl⟩⟩
  · intro x y
    change x = y ↔ _
    constructor
    · rintro rfl
      exact .refl _
    · intro a
      exact Relation.EqvGen.rec (motive := fun i j _ => i = j)
        (fun _ _ ⟨e,he,_,_⟩ => (he (h e)).elim) (fun _ => rfl)
        (fun _ _ _ u => u.symm) (fun _ _ _ _ _ u v => u.trans v) a
  · intro w
    simp [vertexSum, Finset.sum_filter]

theorem Matches.contracts {p : M.graph.graph.Vertex → H.graph.graph.Vertex}
    (a : Matches M H p) (h : H.FullyLabelled) : Contracts M H := by
  let e := Equiv.ofBijective H.label ⟨H.label.injective, h⟩
  let u := e.symm.toEmbedding.trans M.label
  have labels' (i : Fin k) : u (H.label i) = M.label i := congrArg M.label (e.symm_apply_apply i)
  have range : Set.range u = Set.range M.label := by
    ext j
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨e.symm l,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_, labels' i⟩
  have ends (j : H.graph.graph.Edge) : SameEnds
      (p (M.graph.graph.src (u j))) (p (M.graph.graph.dst (u j)))
      (H.graph.graph.src j) (H.graph.graph.dst j) := by
    obtain ⟨i,rfl⟩ := h j
    rw [labels']
    exact a.ends i
  have path (x y : M.graph.graph.Vertex) :
      p x = p y ↔ M.graph.graph.JoinedBy (fun j => j ∉ Set.range u) x y := by
    rw [range]
    exact a.pieces x y
  have drop (j : M.graph.graph.Edge) (hj : j ∉ Set.range u) :
      p (M.graph.graph.src j) = p (M.graph.graph.dst j) :=
    (path _ _).mpr (.rel _ _ ⟨j,hj,rfl,rfl⟩)
  exact ⟨{vertex := p, onto := a.onto, keep := u, ends := ends, components := path,
          weights := fun w => (Contraction.weight_iff_degree M.graph H.graph p u ends drop
            a.leg w).mpr (a.degree w), map_leg := a.leg}, labels'⟩

end Reduction

/-- Equality with a fully labelled target can be witnessed by a single
contraction, even when the original equality used a zigzag of contractions. -/
theorem cell_eq_iff_contracts (h : H.FullyLabelled) :
    Quot.mk Contracts M = Quot.mk Contracts H ↔ Contracts M H := by
  refine ⟨fun e => ?_, Quot.sound⟩
  let P : Cell g n k → Prop := Quot.lift (fun N => ∃ p, Reduction.Matches N H p)
    (by
      rintro X Y ⟨c,l⟩
      exact propext (Reduction.exists_matches_iff c l H))
  have a : P (Quot.mk Contracts H) := ⟨_, Reduction.matches_self H h⟩
  have b : P (Quot.mk Contracts M) := e.symm ▸ a
  obtain ⟨_,hb⟩ := b
  exact hb.contracts h

/-- In the fully labelled locus contractions preserve every edge. -/
theorem cell_eq_iff_sameType (m : M.FullyLabelled) (h : H.FullyLabelled) :
    Quot.mk Contracts M = Quot.mk Contracts H ↔ SameType M H := by
  rw [cell_eq_iff_contracts h]
  refine ⟨?_, SameType.contracts⟩
  rintro ⟨c,l⟩
  refine ⟨c, ?_, l⟩
  intro e
  obtain ⟨i,rfl⟩ := m e
  exact ⟨H.label i, l i⟩

end Moduli.CGP.DeltaGN
end
