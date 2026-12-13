module

/-!
# An inverse from representatives of graph classes

The choice of a graph in each quotient class and the choice of a lift
can both be made before proving injectivity. The two inverse laws use
different geometric inputs. This file only uses Lean's core library.
-/

@[expose] public noncomputable section

namespace Moduli.CGP.DeltaGN.ExactStrata

universe u v w
variable {G : Type u} {X : Type v} {Y : Type w} {R : G → G → Prop}
  {full : G → Prop} {graph : X → G} {p : X → Y} {q : Y → Quot R}

/-- Move both source points onto fully labelled strata before comparing them. -/
theorem injective
    (rep : ∀ a, ∃ x, full (graph x) ∧ p x = a)
    (eval : ∀ x, q (p x) = Quot.mk R (graph x))
    (unique : ∀ x y, full (graph x) → full (graph y) →
      Quot.mk R (graph x) = Quot.mk R (graph y) → p x = p y)
    {a b : Y} (e : q a = q b) : a = b := by
  obtain ⟨x, hx, ha⟩ := rep a
  obtain ⟨y, hy, hb⟩ := rep b
  have h := (congrArg q ha).trans (e.trans (congrArg q hb).symm)
  exact ha.symm.trans ((unique x y hx hy
    ((eval x).symm.trans (h.trans (eval y)))).trans hb)

variable (cover : ∀ c : Quot R, ∃ M, full M ∧ Quot.mk R M = c)
  (lift : ∀ M, full M → ∃ x, Quot.mk R (graph x) = Quot.mk R M)

/-- Pick a fully labelled graph in the class, lift it and take its boundary class. -/
def inverse (p : X → Y) (c : Quot R) : Y :=
  p (Classical.choose (lift (Classical.choose (cover c)) (Classical.choose_spec (cover c)).1))

theorem right (eval : ∀ x, q (p x) = Quot.mk R (graph x)) (c : Quot R) :
    q (inverse cover lift p c) = c :=
  (eval _).trans ((Classical.choose_spec
    (lift _ (Classical.choose_spec (cover c)).1)).trans (Classical.choose_spec (cover c)).2)

/-- Every representative with the prescribed image gives the same answer. -/
theorem left (rep : ∀ a, ∃ x, full (graph x) ∧ p x = a)
    (eval : ∀ x, q (p x) = Quot.mk R (graph x))
    (unique : ∀ x y, full (graph x) → full (graph y) →
      Quot.mk R (graph x) = Quot.mk R (graph y) → p x = p y)
    (a : Y) : inverse cover lift p (q a) = a :=
  injective rep eval unique (right cover lift eval (q a))

end Moduli.CGP.DeltaGN.ExactStrata
end
