module

public import Moduli.Geometry.DeltaGNNormalForm
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases

/-!
# Numbering the marked sections of the normalized components

At a vertex of G, number first the source flags in edge order, then the
target flags in edge order, then the original markings in leg order. Each
loop therefore contributes two different slots, even on a single component.
-/

@[expose] public noncomputable section

namespace Moduli.CGP.DeltaGN.StableGraph

variable {g n : ℕ}

namespace Slots

/-- Number each fibre in increasing order of the original indices. -/
def number {m : ℕ} {V : Type} [DecidableEq V] (f : Fin m → V) :
    Fin m ≃ (Σ v, Fin (legCount f v)) :=
  (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight fun v =>
    let s := Finset.univ.filter (fun i => f i = v)
    (Equiv.subtypeEquivRight (p := fun i => f i = v) (q := fun i => i ∈ s)
      (fun i => by simp [s])).trans (s.orderIsoOfFin rfl).symm.toEquiv)

/-- Concatenate two lists of slots independently at each vertex. -/
def join {V : Type} (a b : V → ℕ) :
    (Σ v, Fin (a v)) ⊕ (Σ v, Fin (b v)) ≃ (Σ v, Fin (a v + b v)) :=
  (Equiv.sigmaSumDistrib (fun v => Fin (a v)) (fun v => Fin (b v))).symm.trans
    (Equiv.sigmaCongrRight fun _ => finSumFinEquiv)

/-- Separate the source and target flags. -/
def split (E : Type) : E × Fin 2 ≃ E ⊕ E where
  toFun p := if p.2 = 0 then .inl p.1 else .inr p.1
  invFun := Sum.elim (fun e => (e, 0)) (fun e => (e, 1))
  left_inv := by
    rintro ⟨e,t⟩
    fin_cases t <;> rfl
  right_inv := by rintro (e | e) <;> rfl

end Slots

variable (G : StableGraph g n)

/-- All the local marking indices on the normalization, each tagged with
the vertex of the component on which it lies. -/
abbrev Slot := Σ v : G.graph.Vertex, Fin (G.arity v)

/-- Every flag occupies one of the first valence-many slots of a component. -/
def incidentEquiv : G.graph.Edge × Fin 2 ≃ (Σ v, Fin (G.graph.valence v)) :=
  (Slots.split _).trans <|
    (Equiv.sumCongr (Slots.number G.graph.src) (Slots.number G.graph.dst)).trans
      (Slots.join (legCount G.graph.src) (legCount G.graph.dst))

/-- The canonical matching of the original legs and the two ends of
each edge with the ordered markings on all normalized components. -/
def slotEquiv : Fin n ⊕ (G.graph.Edge × Fin 2) ≃ G.Slot :=
  (Equiv.sumComm _ _).trans <|
    (Equiv.sumCongr G.incidentEquiv (Slots.number G.leg)).trans
      (Slots.join G.graph.valence (legCount G.leg))

def legSlot (i : Fin n) : G.Slot := G.slotEquiv (.inl i)

def flagSlot (e : G.graph.Edge) (t : Fin 2) : G.Slot := G.slotEquiv (.inr (e,t))

@[simp] theorem legSlot_fst (i : Fin n) : (G.legSlot i).1 = G.leg i := rfl

@[simp] theorem flagSlot_zero_fst (e : G.graph.Edge) :
    (G.flagSlot e 0).1 = G.graph.src e := rfl

@[simp] theorem flagSlot_one_fst (e : G.graph.Edge) :
    (G.flagSlot e 1).1 = G.graph.dst e := rfl

theorem legSlot_injective : Function.Injective G.legSlot :=
  G.slotEquiv.injective.comp Sum.inl_injective

@[simp] theorem legSlot_inj {i j : Fin n} : G.legSlot i = G.legSlot j ↔ i = j :=
  G.legSlot_injective.eq_iff

theorem flagSlot_injective :
    Function.Injective (fun p : G.graph.Edge × Fin 2 => G.flagSlot p.1 p.2) :=
  G.slotEquiv.injective.comp Sum.inr_injective

@[simp] theorem flagSlot_inj {e f : G.graph.Edge} {i j : Fin 2} :
    G.flagSlot e i = G.flagSlot f j ↔ e = f ∧ i = j :=
  by simp only [flagSlot, Equiv.apply_eq_iff_eq, Sum.inr.injEq, Prod.mk.injEq]

@[simp] theorem legSlot_ne_flagSlot (i : Fin n) (e : G.graph.Edge) (t : Fin 2) :
    G.legSlot i ≠ G.flagSlot e t := fun h => nomatch G.slotEquiv.injective h

@[simp] theorem flagSlot_ne_legSlot (e : G.graph.Edge) (t : Fin 2) (i : Fin n) :
    G.flagSlot e t ≠ G.legSlot i := (G.legSlot_ne_flagSlot i e t).symm

/-- For loops this says the two sections on the same component are distinct. -/
theorem two_flags_ne (e : G.graph.Edge) : G.flagSlot e 0 ≠ G.flagSlot e 1 :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) (G.flagSlot_inj.mp h).2

/-- Recover either an original marking or a flag from any local slot. -/
theorem slot_cases (x : G.Slot) :
    (∃ i, x = G.legSlot i) ∨ (∃ e t, x = G.flagSlot e t) := by
  obtain ⟨i | ⟨e,t⟩,rfl⟩ := G.slotEquiv.surjective x
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨e,t,rfl⟩

end Moduli.CGP.DeltaGN.StableGraph
end
