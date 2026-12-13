module

public import Moduli.Geometry.DeltaGNSmoothStrata
public import Mathlib.Topology.GDelta.Basic

/-!
# The dense smooth locus and the empty label set

Connectedness of the smooth locus modulo its arrows gives a single class
on the entire chart modulo arrows. Only density and local connectedness
of the ambient chart are used.
-/

@[expose] public noncomputable section

namespace Moduli.CGP.DeltaGN

variable {X R Y Z : Type} [TopologicalSpace X]

def openChart (U : Set X) (s t : R → X) : ParameterChart where
  Point := U
  arrow x y := ∃ r, s r = x.val ∧ t r = y.val

theorem bijective_of_dense_openChart [LocallyConnectedSpace X]
    (U : Set X) (s t : R → X) (dense : Dense U)
    (conn : (openChart U s t).Connected)
    (p : ConnectedComponents X → Y) (surj : Function.Surjective p)
    (arrows : ∀ r, p (ConnectedComponents.mk (s r)) = p (ConnectedComponents.mk (t r)))
    (q : Y → Z) (single : ∀ a b : Z, a = b) : Function.Bijective q := by
  let f : U → Y := fun x => p (ConnectedComponents.mk x.val)
  have const : ∀ a b : U, f a = f b := by
    refine conn.2 f ((SmoothStrata.locallyConstant_components p).comp_continuous
      continuous_subtype_val) ?_
    rintro a b ⟨r,ha,hb⟩
    change p (ConnectedComponents.mk a.val) = p (ConnectedComponents.mk b.val)
    rw [← ha,← hb]
    exact arrows r
  have rep (z : Y) : ∃ a : U, f a = z := by
    obtain ⟨c, rfl⟩ := surj z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, hy, eq⟩ := SmoothStrata.representative dense x
    exact ⟨⟨y,hy⟩,congrArg p eq⟩
  constructor
  · intro x y _
    obtain ⟨a, rfl⟩ := rep x
    obtain ⟨b, rfl⟩ := rep y
    exact const a b
  · intro z
    obtain ⟨a⟩ := conn.1
    exact ⟨f a, single _ _⟩

/-- A closed nowhere dense boundary has dense complement. -/
theorem dense_off_boundary {D : Set X} (hc : IsClosed D) (hd : IsNowhereDense D) :
    Dense Dᶜ := by
  rw [← interior_eq_empty_iff_dense_compl, ← hc.closure_eq]
  exact hd

end Moduli.CGP.DeltaGN
end
