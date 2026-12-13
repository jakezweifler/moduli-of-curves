module

public import Moduli.Geometry.ClutchingFlags
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The disconnected family of normalized components

We use the common base of the vertex curves throughout. Its disjoint union
has one distinguished section for every leg and every half-edge. We record
the union and the pairing before forming the pushout.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP

namespace Moduli.Curves.Clutching

variable {g n : ℕ} {G : DeltaGN.StableGraph g n} {S T : Scheme.{0}}

/-- The data from the vertex families used to construct the gluing diagram.
The construction itself works even if the fibres are singular. -/
structure Components (G : DeltaGN.StableGraph g n) (S : Scheme.{0}) where
  X : G.graph.Vertex → Scheme.{0}
  π : ∀ v, X v ⟶ S
  proper : ∀ v, IsProper (π v)
  mark : ∀ v, Fin (G.arity v) → (S ⟶ X v)
  «over» : ∀ v i, mark v i ≫ π v = 𝟙 _
  distinct : ∀ v (s : S), Function.Injective (fun i => mark v i s)

namespace Components

variable (D : Components G S)

abbrev total := ∐ D.X
abbrev part (v : G.graph.Vertex) : D.X v ⟶ D.total := Sigma.ι D.X v
abbrev projection : D.total ⟶ S := Sigma.desc D.π

@[reassoc (attr := simp)] theorem part_projection (v : G.graph.Vertex) :
    D.part v ≫ D.projection = D.π v := Sigma.ι_comp_desc _ _

/-- An ordered marking of one particular normalized component. -/
def slot (i : G.Slot) : S ⟶ D.total := D.mark i.1 i.2 ≫ D.part i.1

@[reassoc (attr := simp)] theorem slot_over (i : G.Slot) :
    D.slot i ≫ D.projection = 𝟙 S := by
  rw [slot, Category.assoc, part_projection, D.over]

theorem slot_injective (s : S) : Function.Injective (fun i => D.slot i s) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ h
  have e := (sigmaι_eq_iff D.X v w (D.mark v i s) (D.mark w j s)).mp h
  have vw : v = w := congrArg Sigma.fst e
  subst w
  have hij : i = j := D.distinct v s (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  subst j
  rfl

theorem disjoint_slots {i j : G.Slot} (ne : i ≠ j) :
    Disjoint (Set.range (D.slot i)) (Set.range (D.slot j)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨t,e⟩
  have eq : t = s := by
    have he := congrArg (fun z => D.projection z) e
    change D.projection (D.slot j t) = D.projection (D.slot i s) at he
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, slot_over, slot_over] at he
    exact he
  subst t
  exact ne (D.slot_injective s e.symm)

def leg (i : Fin n) := D.slot (G.legSlot i)
def flag (b : G.graph.Edge × Fin 2) := D.slot (G.flagSlot b.1 b.2)

@[reassoc (attr := simp)] theorem leg_over (i : Fin n) :
    D.leg i ≫ D.projection = 𝟙 S := D.slot_over _

@[reassoc (attr := simp)] theorem flag_over (b : G.graph.Edge × Fin 2) :
    D.flag b ≫ D.projection = 𝟙 S := D.slot_over _

theorem flags_disjoint : Pairwise fun b c =>
    Disjoint (Set.range (D.flag b)) (Set.range (D.flag c)) :=
  fun _ _ ne => D.disjoint_slots (fun h => ne (G.flagSlot_injective h))

theorem legs_disjoint : Pairwise fun i j =>
    Disjoint (Set.range (D.leg i)) (Set.range (D.leg j)) :=
  fun _ _ ne => D.disjoint_slots (fun h => ne (G.legSlot_injective h))

theorem leg_flag_disjoint (i : Fin n) (b : G.graph.Edge × Fin 2) :
    Disjoint (Set.range (D.leg i)) (Set.range (D.flag b)) :=
  D.disjoint_slots (G.legSlot_ne_flagSlot i b.1 b.2)

/-- Assemble the input from families over separate chart bases and maps
from any single test scheme to those bases. -/
def along {G : DeltaGN.StableGraph g n}
    {U X : G.graph.Vertex → Scheme.{0}} (f : ∀ v, X v ⟶ U v)
    (proper : ∀ v, IsProper (f v))
    (m : ∀ v, Fin (G.arity v) → (U v ⟶ X v))
    («over» : ∀ v i, m v i ≫ f v = 𝟙 _)
    (dis : ∀ v (u : U v), Function.Injective (fun i => m v i u))
    (p : ∀ v, T ⟶ U v) : Components G T where
  X v := pullback (p v) (f v)
  π v := pullback.fst (p v) (f v)
  proper v := by
    let _ : IsProper (f v) := proper v
    infer_instance
  mark v i := pullback.lift (𝟙 T) (p v ≫ m v i)
    (by rw [Category.id_comp, Category.assoc, «over», Category.comp_id])
  «over» v i := pullback.lift_fst ..
  distinct v t := by
    intro i j eq
    apply dis v (p v t)
    have h := congrArg (fun x => pullback.snd (p v) (f v) x) eq
    simpa only [← Scheme.Hom.comp_apply, pullback.lift_snd] using h

def baseChange (b : T ⟶ S) : Components G T :=
  along D.π D.proper D.mark D.over D.distinct (fun _ => b)

/-- The natural map between disconnected families. -/
def mapTotal (b : T ⟶ S) : (D.baseChange b).total ⟶ D.total :=
  Sigma.desc (fun v => pullback.snd b (D.π v) ≫ D.part v)

@[reassoc] theorem part_mapTotal (b : T ⟶ S) (v : G.graph.Vertex) :
    (D.baseChange b).part v ≫ D.mapTotal b = pullback.snd b (D.π v) ≫ D.part v :=
  Sigma.ι_comp_desc _ _

@[reassoc] theorem slot_mapTotal (b : T ⟶ S) (i : G.Slot) :
    (D.baseChange b).slot i ≫ D.mapTotal b = b ≫ D.slot i := by
  rw [slot, Category.assoc, part_mapTotal]
  simp only [baseChange, along, pullback.lift_snd_assoc, slot, Category.assoc]

end Components
end Moduli.Curves.Clutching
end
