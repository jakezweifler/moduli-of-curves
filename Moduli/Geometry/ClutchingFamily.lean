module

public import Moduli.Geometry.ClutchingComponents
public import Moduli.Geometry.ClutchingPushout
public import StacksFrontier.AlgebraicGeometry.Morphisms.ProperCoproduct

/-!
# The marked family obtained by simultaneous clutching

This is the scheme construction, before passing to the stack. The universal
property gives the map on isomorphisms, including permutations of edges and
the interchange of the two branches of a loop.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP

namespace Moduli.Curves.Clutching.Components

variable {g n k : ℕ} {G : DeltaGN.StableGraph g n} {S T U : Scheme.{0}}
  (D : Components G S)

instance proper_projection : IsProper D.projection := by
  let _ : ∀ v, IsProper (D.π v) := D.proper
  exact isProper_sigmaDesc D.π

def AffinePairs : Prop :=
  ∀ (e : G.graph.Edge) (s : S), ∃ V : D.total.Opens, IsAffineOpen V ∧
    ∀ t : Fin 2, D.flag (e,t) s ∈ V

/-- The two sections pinched to each node belong to its two flags. -/
abbrev pinch (h : D.AffinePairs) : Pinching D.projection G.graph.Edge where
  flag := D.flag
  section_eq := D.flag_over
  disjoint := D.flags_disjoint
  affine_pair := h

variable {D} (h : D.AffinePairs)

abbrev curve := (D.pinch h).curve
abbrev toBase : D.curve h ⟶ S := (D.pinch h).toBase
abbrev glue : D.total ⟶ D.curve h := (D.pinch h).glue
abbrev node (e : G.graph.Edge) : S ⟶ D.curve h := (D.pinch h).node e
def gluedMark (i : Fin n) : S ⟶ D.curve h := D.leg i ≫ D.glue h
def component (v : G.graph.Vertex) : D.X v ⟶ D.curve h := D.part v ≫ D.glue h

theorem proper_toBase [IsLocallyNoetherian S] : IsProper (D.toBase h) :=
  (D.pinch h).proper

@[reassoc] theorem component_over (v : G.graph.Vertex) :
    D.component h v ≫ D.toBase h = D.π v := by
  rw [component, Category.assoc, Pinching.glue_over, part_projection]

@[reassoc] theorem mark_over (i : Fin n) : D.gluedMark h i ≫ D.toBase h = 𝟙 S := by
  rw [gluedMark, Category.assoc, Pinching.glue_over, leg_over]

@[reassoc] theorem flag_node (e : G.graph.Edge) (t : Fin 2) :
    D.flag (e,t) ≫ D.glue h = D.node h e := (D.pinch h).glue_flag e t

@[reassoc] theorem node_over (e : G.graph.Edge) : D.node h e ≫ D.toBase h = 𝟙 S :=
  (D.pinch h).node_over e

theorem marks_disjoint : Pairwise fun i j =>
    Disjoint (Set.range (D.gluedMark h i)) (Set.range (D.gluedMark h j)) :=
  (D.pinch h).mark_disjoint D.leg D.leg_flag_disjoint D.legs_disjoint

theorem marks_away (i : Fin n) (s : S) : D.gluedMark h i s ∈ (D.pinch h).away :=
  (D.pinch h).mark_away _ (D.leg_flag_disjoint i) s

/-- In particular, any ordering of the edges gives disjoint sections. -/
theorem ordered_nodes (l : Fin k ↪ G.graph.Edge) :
    Pairwise fun i j => Disjoint (Set.range (D.node h (l i))) (Set.range (D.node h (l j))) :=
  fun _ _ ne => (D.pinch h).node_disjoint (fun e => ne (l.injective e))

/-- The universal property stated solely in terms of the family at each vertex. -/
theorem existsUnique_desc (f : ∀ v, D.X v ⟶ U)
    (hf : ∀ e, D.flag (e,0) ≫ Sigma.desc f = D.flag (e,1) ≫ Sigma.desc f) :
    ∃! a : D.curve h ⟶ U, ∀ v, D.component h v ≫ a = f v := by
  refine ⟨(D.pinch h).desc (Sigma.desc f) hf, ?_, ?_⟩
  · intro v
    rw [component, Category.assoc, Pinching.glue_desc]
    exact Sigma.ι_comp_desc _ _
  · intro a ha
    apply (D.pinch h).hom_ext
    rw [Pinching.glue_desc]
    apply Sigma.hom_ext
    intro v
    rw [Sigma.ι_comp_desc, ← Category.assoc]
    exact ha v

variable {D' : Components G T} {D'' : Components G U}

/-- A map of disconnected families over b, allowing the two branches of
each node to be interchanged independently. -/
structure Map (D : Components G S) (D' : Components G T) (b : S ⟶ T) where
  total : D.total ⟶ D'.total
  edge : Equiv.Perm G.graph.Edge
  side : G.graph.Edge → Equiv.Perm (Fin 2)
  «over» : total ≫ D'.projection = D.projection ≫ b
  legs : ∀ i, D.leg i ≫ total = b ≫ D'.leg i
  flags : ∀ e t, D.flag (e,t) ≫ total = b ≫ D'.flag (edge e, side e t)

namespace Map

variable {b : S ⟶ T} {c : T ⟶ U} (F : Map D D' b) (h' : D'.AffinePairs)
  (h'' : D''.AffinePairs)

@[reassoc] theorem to_node (e : G.graph.Edge) (t : Fin 2) :
    D.flag (e,t) ≫ F.total ≫ D'.glue h' = b ≫ D'.node h' (F.edge e) := by
  rw [← Category.assoc, F.flags, Category.assoc, flag_node]

def descend (a : D.AffinePairs) (a' : D'.AffinePairs) : D.curve a ⟶ D'.curve a' :=
  (D.pinch a).desc (F.total ≫ D'.glue a') (fun e =>
    (F.to_node a' e 0).trans (F.to_node a' e 1).symm)

@[reassoc] theorem glue_descend (a : D.AffinePairs) (a' : D'.AffinePairs) :
    D.glue a ≫ F.descend a a' = F.total ≫ D'.glue a' := Pinching.glue_desc ..

@[reassoc] theorem descend_over (a : D.AffinePairs) (a' : D'.AffinePairs) :
    F.descend a a' ≫ D'.toBase a' = D.toBase a ≫ b := by
  apply (D.pinch a).hom_ext
  rw [glue_descend_assoc, Pinching.glue_over, ← Category.assoc, Pinching.glue_over, F.over]

@[reassoc] theorem descend_mark (a : D.AffinePairs) (a' : D'.AffinePairs) (i : Fin n) :
    D.gluedMark a i ≫ F.descend a a' = b ≫ D'.gluedMark a' i := by
  rw [gluedMark, Category.assoc, glue_descend, ← Category.assoc, F.legs, Category.assoc, gluedMark]

@[reassoc] theorem descend_node (a : D.AffinePairs) (a' : D'.AffinePairs) (e : G.graph.Edge) :
    D.node a e ≫ F.descend a a' = b ≫ D'.node a' (F.edge e) := by
  rw [← flag_node a e 0, Category.assoc, glue_descend, F.to_node]

def comp (H : Map D' D'' c) : Map D D'' (b ≫ c) where
  total := F.total ≫ H.total
  edge := F.edge.trans H.edge
  side e := (F.side e).trans (H.side (F.edge e))
  «over» := by rw [Category.assoc, H.over, ← Category.assoc, F.over, Category.assoc]
  legs i := by rw [← Category.assoc, F.legs, Category.assoc, H.legs, Category.assoc]
  flags e t := by
    rw [← Category.assoc, F.flags, Category.assoc, H.flags, Category.assoc]
    rfl

theorem descend_comp (H : Map D' D'' c) (a : D.AffinePairs) (a' : D'.AffinePairs)
    (a'' : D''.AffinePairs) :
    (F.comp H).descend a a'' = F.descend a a' ≫ H.descend a' a'' := by
  apply (D.pinch a).hom_ext
  rw [glue_descend, glue_descend_assoc, glue_descend]
  exact Category.assoc _ _ _

/-- Isomorphisms of the disconnected families descend to isomorphisms,
even when they permute components, edges or the two flags of a loop. -/
def descendIso {c' : T ⟶ S} (H : Map D' D c') (inv₁ : F.total ≫ H.total = 𝟙 _)
    (inv₂ : H.total ≫ F.total = 𝟙 _) (a : D.AffinePairs) (a' : D'.AffinePairs) :
    D.curve a ≅ D'.curve a' where
  hom := F.descend a a'
  inv := H.descend a' a
  hom_inv_id := by
    apply (D.pinch a).hom_ext
    rw [glue_descend_assoc, glue_descend, ← Category.assoc, inv₁,
      Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply (D'.pinch a').hom_ext
    rw [glue_descend_assoc, glue_descend, ← Category.assoc, inv₂,
      Category.id_comp, Category.comp_id]

end Map

/-- The comparison with the original pinching from the family obtained
by pulling back each vertex separately. -/
def fromBaseChange (D : Components G S) (b : T ⟶ S) : Map (D.baseChange b) D b where
  total := D.mapTotal b
  edge := Equiv.refl _
  side _ := Equiv.refl _
  «over» := by
    apply Sigma.hom_ext
    intro v
    rw [part_mapTotal_assoc, part_projection_assoc]
    exact (Category.assoc _ _ _).trans ((congrArg (fun z => pullback.snd b (D.π v) ≫ z)
      (D.part_projection v)).trans (pullback.condition.symm))
  legs _ := D.slot_mapTotal b _
  flags _ _ := D.slot_mapTotal b _

end Moduli.Curves.Clutching.Components
end
