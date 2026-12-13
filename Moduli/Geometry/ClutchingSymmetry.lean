module

public import Moduli.Geometry.ClutchingFamily

/-!
# Graph symmetries and the clutching construction

A relabelling preserves the weight of each vertex and the labels of the
legs. Each edge carries its own permutation of the two branches, so that
flips of loops are allowed. The slot bijection determines the reordering
of the local sections without choosing extra permutations at the vertices.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP

namespace Moduli.Curves.Clutching

variable {g n : ℕ} {G : DeltaGN.StableGraph g n} {S : Scheme.{0}}

/-- A graph automorphism with labelled legs and unordered branches at each edge. -/
structure Relabelling (G : DeltaGN.StableGraph g n) where
  vertex : Equiv.Perm G.graph.Vertex
  edge : Equiv.Perm G.graph.Edge
  side : G.graph.Edge → Equiv.Perm (Fin 2)
  weight : ∀ v, G.graph.weight (vertex v) = G.graph.weight v
  legs : ∀ i, vertex (G.leg i) = G.leg i
  incidence : ∀ e t, vertex (G.flagSlot e t).1 = (G.flagSlot (edge e) (side e t)).1

namespace Relabelling

variable (r q : Relabelling G)

def refl (G : DeltaGN.StableGraph g n) : Relabelling G where
  vertex := Equiv.refl _
  edge := Equiv.refl _
  side _ := Equiv.refl _
  weight _ := rfl
  legs _ := rfl
  incidence _ _ := rfl

def trans : Relabelling G where
  vertex := r.vertex.trans q.vertex
  edge := r.edge.trans q.edge
  side e := (r.side e).trans (q.side (r.edge e))
  weight v := (q.weight _).trans (r.weight v)
  legs i := (congrArg q.vertex (r.legs i)).trans (q.legs i)
  incidence e t := (congrArg q.vertex (r.incidence e t)).trans (q.incidence _ _)

def symm : Relabelling G where
  vertex := r.vertex.symm
  edge := r.edge.symm
  side e := (r.side (r.edge.symm e)).symm
  weight v := by simpa using (r.weight (r.vertex.symm v)).symm
  legs i := by rw [Equiv.symm_apply_eq, r.legs]
  incidence e t := by rw [Equiv.symm_apply_eq, r.incidence]; simp

def flags : Equiv.Perm (G.graph.Edge × Fin 2) where
  toFun b := (r.edge b.1, r.side b.1 b.2)
  invFun b := (r.edge.symm b.1, (r.side (r.edge.symm b.1)).symm b.2)
  left_inv := by rintro ⟨e,t⟩; simp
  right_inv := by rintro ⟨e,t⟩; simp

def slots : Equiv.Perm G.Slot :=
  (G.slotEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) r.flags)).trans G.slotEquiv

@[simp] theorem slots_leg (i : Fin n) : r.slots (G.legSlot i) = G.legSlot i := by
  simp [slots, DeltaGN.StableGraph.legSlot]

@[simp] theorem slots_flag (e : G.graph.Edge) (t : Fin 2) :
    r.slots (G.flagSlot e t) = G.flagSlot (r.edge e) (r.side e t) := by
  simp [slots, DeltaGN.StableGraph.flagSlot, flags]

theorem slots_vertex (i : G.Slot) : (r.slots i).1 = r.vertex i.1 := by
  rcases G.slot_cases i with ⟨a,rfl⟩ | ⟨e,t,rfl⟩
  · rw [slots_leg, G.legSlot_fst, r.legs]
  · rw [slots_flag, r.incidence]

def index (v : G.graph.Vertex) (i : Fin (G.arity v)) : Fin (G.arity (r.vertex v)) :=
  Fin.cast (congrArg G.arity (r.slots_vertex ⟨v,i⟩)) (r.slots ⟨v,i⟩).2

theorem mk_index (v : G.graph.Vertex) (i : Fin (G.arity v)) :
    (⟨r.vertex v, r.index v i⟩ : G.Slot) = r.slots ⟨v,i⟩ := by
  apply Sigma.ext (r.slots_vertex ⟨v,i⟩).symm
  have hcast {m n : ℕ} (h : m = n) (x : Fin m) : HEq (Fin.cast h x) x := by
    subst n
    rfl
  exact hcast (congrArg G.arity (r.slots_vertex ⟨v,i⟩)) _

theorem index_injective (v : G.graph.Vertex) : Function.Injective (r.index v) := by
  intro i j h
  have eq : (⟨v,i⟩ : G.Slot) = ⟨v,j⟩ := by
    apply r.slots.injective
    rw [← r.mk_index, ← r.mk_index, h]
  exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2

@[simp] theorem refl_index (v : G.graph.Vertex) (i : Fin (G.arity v)) :
    (refl G).index v i = i := by
  have h : (refl G).slots ⟨v,i⟩ = ⟨v,i⟩ := by
    rcases G.slot_cases ⟨v,i⟩ with ⟨a,h⟩ | ⟨e,t,h⟩
    · rw [h, slots_leg]
    · rw [h, slots_flag]; rfl
  have eq : (⟨v,(refl G).index v i⟩ : G.Slot) = ⟨v,i⟩ :=
    ((refl G).mk_index v i).trans h
  exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2

theorem slots_trans (i : G.Slot) : (r.trans q).slots i = q.slots (r.slots i) := by
  rcases G.slot_cases i with ⟨a,rfl⟩ | ⟨e,t,rfl⟩
  · rw [slots_leg, slots_leg, slots_leg]
  · rw [slots_flag, slots_flag, slots_flag]; rfl

theorem index_trans (v : G.graph.Vertex) (i : Fin (G.arity v)) :
    (r.trans q).index v i = q.index (r.vertex v) (r.index v i) := by
  have eq : (⟨q.vertex (r.vertex v),(r.trans q).index v i⟩ : G.Slot) =
      ⟨q.vertex (r.vertex v),q.index (r.vertex v) (r.index v i)⟩ :=
    ((r.trans q).mk_index v i).trans ((r.slots_trans q _).trans
      ((congrArg q.slots (r.mk_index v i)).symm.trans (q.mk_index _ _).symm))
  exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2

@[simp] theorem trans_symm : r.trans r.symm = refl G := by
  cases r
  simp [trans, symm, refl]

@[simp] theorem symm_trans : r.symm.trans r = refl G := by
  cases r
  simp [trans, symm, refl]

end Relabelling

namespace Components

variable (D : Components G S) (r q : Relabelling G)

/-- Pull the vertex families and their ordered marks back along the graph symmetry. -/
def reindex : Components G S where
  X v := D.X (r.vertex v)
  π v := D.π (r.vertex v)
  proper v := D.proper (r.vertex v)
  mark v i := D.mark (r.vertex v) (r.index v i)
  «over» _ _ := D.over _ _
  distinct v s := (D.distinct (r.vertex v) s).comp (r.index_injective v)

@[simp] theorem reindex_refl : D.reindex (.refl G) = D := by
  simp only [reindex, Relabelling.refl_index]
  rfl

theorem reindex_trans : D.reindex (r.trans q) = (D.reindex q).reindex r := by
  simp only [reindex, Relabelling.index_trans]
  rfl

def reindexTotal : (D.reindex r).total ≅ D.total := Sigma.reindex r.vertex D.X

@[reassoc] theorem part_reindexTotal (v : G.graph.Vertex) :
    (D.reindex r).part v ≫ (D.reindexTotal r).hom = D.part (r.vertex v) :=
  Sigma.ι_reindex_hom r.vertex D.X v

@[reassoc] theorem slot_reindexTotal (i : G.Slot) :
    (D.reindex r).slot i ≫ (D.reindexTotal r).hom = D.slot (r.slots i) := by
  obtain ⟨v,i⟩ := i
  rw [slot, Category.assoc, part_reindexTotal, ← r.mk_index]
  rfl

def reindexMap : Map (D.reindex r) D (𝟙 S) where
  total := (D.reindexTotal r).hom
  edge := r.edge
  side := r.side
  «over» := by
    apply Sigma.hom_ext
    intro v
    rw [Category.comp_id, part_reindexTotal_assoc, part_projection]
    exact D.part_projection (r.vertex v)
  legs i := by rw [leg, slot_reindexTotal, r.slots_leg, Category.id_comp]; rfl
  flags e t := by rw [flag, slot_reindexTotal, r.slots_flag, Category.id_comp]; rfl

def reindexInv : Map D (D.reindex r) (𝟙 S) where
  total := (D.reindexTotal r).inv
  edge := r.edge.symm
  side e := (r.side (r.edge.symm e)).symm
  «over» := by
    have h := (D.reindexMap r).over
    change (D.reindexTotal r).hom ≫ _ = _ at h
    rw [Category.comp_id] at h ⊢
    rw [← h, Iso.inv_hom_id_assoc]
  legs i := by
    apply (cancel_mono (D.reindexTotal r).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp, leg,
      leg, slot_reindexTotal, r.slots_leg]
  flags e t := by
    apply (cancel_mono (D.reindexTotal r).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp, flag,
      flag, slot_reindexTotal, r.slots_flag]
    simp

theorem reindex_affine (h : D.AffinePairs) : (D.reindex r).AffinePairs := by
  intro e s
  obtain ⟨U,hU,mem⟩ := h (r.edge e) s
  refine ⟨_, hU.preimage (D.reindexTotal r).hom, ?_⟩
  intro t
  change ((D.reindex r).flag (e,t) ≫ (D.reindexTotal r).hom) s ∈ U
  rw [flag, slot_reindexTotal, r.slots_flag]
  exact mem (r.side e t)

def reindexIso (h : D.AffinePairs) : (D.reindex r).curve (D.reindex_affine r h) ≅ D.curve h :=
  (D.reindexMap r).descendIso (D.reindexInv r) (D.reindexTotal r).hom_inv_id
    (D.reindexTotal r).inv_hom_id (D.reindex_affine r h) h

@[reassoc] theorem reindexIso_over (h : D.AffinePairs) :
    (D.reindexIso r h).hom ≫ D.toBase h = (D.reindex r).toBase (D.reindex_affine r h) :=
  ((D.reindexMap r).descend_over (D.reindex_affine r h) h).trans (Category.comp_id _)

@[reassoc] theorem reindexIso_mark (h : D.AffinePairs) (i : Fin n) :
    (D.reindex r).gluedMark (D.reindex_affine r h) i ≫ (D.reindexIso r h).hom =
      D.gluedMark h i :=
  ((D.reindexMap r).descend_mark (D.reindex_affine r h) h i).trans (Category.id_comp _)

@[reassoc] theorem reindexIso_node (h : D.AffinePairs) (e : G.graph.Edge) :
    (D.reindex r).node (D.reindex_affine r h) e ≫ (D.reindexIso r h).hom =
      D.node h (r.edge e) :=
  ((D.reindexMap r).descend_node (D.reindex_affine r h) h e).trans (Category.id_comp _)

@[reassoc] theorem reindexIso_component (h : D.AffinePairs) (v : G.graph.Vertex) :
    (D.reindex r).component (D.reindex_affine r h) v ≫ (D.reindexIso r h).hom =
      D.component h (r.vertex v) := by
  change ((D.reindex r).part v ≫ (D.reindex r).glue (D.reindex_affine r h)) ≫
    (D.reindexMap r).descend (D.reindex_affine r h) h = _
  rw [Category.assoc, Map.glue_descend]
  exact D.part_reindexTotal_assoc r v (D.glue h)

end Components

/-! ## Descent to isomorphism classes on each fixed base -/

/-- A scheme over the base equipped with disjoint ordered sections. -/
structure MarkedScheme (n : ℕ) (S : Scheme.{0}) where
  X : Scheme.{0}
  π : X ⟶ S
  mark : Fin n → (S ⟶ X)
  «over» : ∀ i, mark i ≫ π = 𝟙 S
  disjoint : Pairwise fun i j => Disjoint (Set.range (mark i)) (Set.range (mark j))

/-- Isomorphisms preserve the projection and each individual marking. -/
def markedSetoid (n : ℕ) (S : Scheme.{0}) : Setoid (MarkedScheme n S) where
  r A B := ∃ f : A.X ≅ B.X, f.hom ≫ B.π = A.π ∧ ∀ i, A.mark i ≫ f.hom = B.mark i
  iseqv := by
    constructor
    · intro A
      exact ⟨Iso.refl _, Category.id_comp _, fun _ => Category.comp_id _⟩
    · rintro A B ⟨f,hπ,hm⟩
      refine ⟨f.symm, ?_, ?_⟩
      · rw [Iso.symm_hom, ← hπ, Iso.inv_hom_id_assoc]
      · intro i
        rw [Iso.symm_hom, ← hm i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rintro A B C ⟨f,hπ,hm⟩ ⟨g,kπ,km⟩
      refine ⟨f ≪≫ g, ?_, ?_⟩
      · rw [Iso.trans_hom, Category.assoc, kπ, hπ]
      · intro i
        rw [Iso.trans_hom, ← Category.assoc, hm, km]

abbrev Admissible (G : DeltaGN.StableGraph g n) (S : Scheme.{0}) :=
  {D : Components G S // D.AffinePairs}

/-- Two inputs are in the same orbit exactly when the indexed vertex data
agree after a single graph relabelling. -/
def orbitSetoid (G : DeltaGN.StableGraph g n) (S : Scheme.{0}) : Setoid (Admissible G S) where
  r A B := ∃ r : Relabelling G, A.val.reindex r = B.val
  iseqv := by
    constructor
    · intro A
      exact ⟨.refl G, A.val.reindex_refl⟩
    · rintro A B ⟨r,hr⟩
      refine ⟨r.symm, ?_⟩
      rw [← hr, ← Components.reindex_trans, Relabelling.symm_trans, Components.reindex_refl]
    · rintro A B C ⟨r,hr⟩ ⟨q,hq⟩
      exact ⟨q.trans r, by rw [Components.reindex_trans, hr, hq]⟩

def gluedScheme (A : Admissible G S) : MarkedScheme n S where
  X := A.val.curve A.property
  π := A.val.toBase A.property
  mark := A.val.gluedMark A.property
  «over» := A.val.mark_over A.property
  disjoint := A.val.marks_disjoint A.property

/-- The map on orbit sets. It forgets the labelling of the nodes, retaining
the base and the ordered leg sections. -/
def clutchOnOrbits (G : DeltaGN.StableGraph g n) (S : Scheme.{0}) :
    Quotient (orbitSetoid G S) → Quotient (markedSetoid n S) :=
  Quotient.lift (fun A => Quotient.mk (markedSetoid n S) (gluedScheme A)) (by
    rintro ⟨D,h⟩ ⟨D',h'⟩ ⟨r,hr⟩
    change D.reindex r = D' at hr
    subst D'
    symm
    apply Quotient.sound
    exact ⟨D.reindexIso r h, D.reindexIso_over r h, D.reindexIso_mark r h⟩)

@[simp] theorem clutchOnOrbits_mk (A : Admissible G S) :
    clutchOnOrbits G S (Quotient.mk (orbitSetoid G S) A) =
      Quotient.mk (markedSetoid n S) (gluedScheme A) := rfl

end Moduli.Curves.Clutching
end
