module

public import Moduli.Geometry.DeltaGNNormalForm

/-!
# The fully labelled strata

Only smooth components are used. The product argument varies one vertex
at a time. This does not identify the topology of a scheme product with
the product topology on its underlying points.
-/

@[expose] public noncomputable section

namespace Moduli.CGP.DeltaGN

/-- The points of a chart and its overlap relation. -/
structure ParameterChart where
  Point : Type
  [topology : TopologicalSpace Point]
  arrow : Point → Point → Prop

attribute [instance] ParameterChart.topology

/-- Connectedness of a quotient presentation, tested against discrete targets. -/
def ParameterChart.Connected (T : ParameterChart) : Prop :=
  Nonempty T.Point ∧ ∀ {Y : Type} (f : T.Point → Y), IsLocallyConstant f →
    (∀ a b, T.arrow a b → f a = f b) → ∀ a b, f a = f b

namespace SmoothStrata

variable {V : Type} {T : V → ParameterChart}

abbrev Choices (T : V → ParameterChart) := ∀ i, (T i).Point

/-- Two choices can differ only in the indicated coordinate. -/
def Vary (i : V) (a b : Choices T) := ∀ j, j ≠ i → a j = b j

/-- An open set in the space of gluings must give an open set when one
component is varied and all the others are held fixed. -/
def SliceOpen {W : Type} [TopologicalSpace W] (π : W → Choices T) : Prop := by
  classical
  exact ∀ U : Set W, IsOpen U → ∀ (i : V) (a : Choices T),
    IsOpen {z : (T i).Point | Function.update a i z ∈ π '' U}

variable {W X R Y : Type} [TopologicalSpace W] [TopologicalSpace X]

private theorem const_of_vary [Fintype V] (f : Choices T → Y)
    (one : ∀ i a b, Vary i a b → f a = f b) (a b : Choices T) : f a = f b := by
  classical
  suffices ∀ S : Finset V, ∀ u v : Choices T, (∀ j, j ∉ S → u j = v j) → f u = f v from
    this Finset.univ a b (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro u v e
    exact congrArg f (funext fun j => e j (Finset.notMem_empty _))
  | @insert i S _ ih =>
    intro u v e
    let w := Function.update u i (v i)
    have step : Vary i u w := fun j hj => (Function.update_of_ne hj _ _).symm
    refine (one i u w step).trans (ih w v ?_)
    intro j hj
    by_cases eq : j = i
    · subst j
      simp [w]
    · exact (step j eq).symm.trans (e j (by simp [eq, hj]))

/-- Descend an invariant through a space of lifts. It is enough to compare
lifts over equal parameters and over a single arrow in a single factor. -/
theorem const_on_cover [Fintype V] (ht : ∀ i, (T i).Connected)
    (π : W → Choices T) (onto : Function.Surjective π) (op : SliceOpen π)
    (f : W → Y) (loc : IsLocallyConstant f)
    (same : ∀ u v, π u = π v → f u = f v)
    (move : ∀ i u v, Vary i (π u) (π v) →
      (T i).arrow (π u i) (π v i) → f u = f v)
    (u v : W) : f u = f v := by
  classical
  let r := Function.surjInv onto
  have sec : ∀ a, π (r a) = a := Function.rightInverse_surjInv onto
  let F := f ∘ r
  have lift (x : W) : f x = F (π x) := same _ _ (sec _).symm
  have one (i : V) (a b : Choices T) (h : Vary i a b) : F a = F b := by
    let c := fun z => Function.update a i z
    let φ := F ∘ c
    have lc : IsLocallyConstant φ := by
      apply (IsLocallyConstant.iff_exists_open _).2
      intro z
      obtain ⟨U,ho,hz,he⟩ := (IsLocallyConstant.iff_exists_open f).1 loc (r (c z))
      refine ⟨_, op U ho i a, ⟨r (c z),hz,sec _⟩, ?_⟩
      rintro w ⟨x,hx,e⟩
      exact (same _ _ ((sec (c w)).trans e.symm)).trans (he x hx)
    have inv : ∀ z w, (T i).arrow z w → φ z = φ w := by
      intro z w arrow
      apply move i
      · rw [sec,sec]
        intro j hj
        simp [c, Function.update_of_ne hj]
      · simpa only [sec, c, Function.update_self] using arrow
    have ea : c (a i) = a := by simp [c]
    have eb : c (b i) = b := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [c]
      · exact (Function.update_of_ne hj _ _).trans (h j hj)
    have e := (ht i).2 φ lc inv (a i) (b i)
    change F (c (a i)) = F (c (b i)) at e
    rwa [ea,eb] at e
  exact (lift u).trans ((const_of_vary F one _ _).trans (lift v).symm)

theorem locallyConstant_components [LocallyConnectedSpace X]
    (p : ConnectedComponents X → Y) :
    IsLocallyConstant (fun x => p (ConnectedComponents.mk x)) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro x
  refine ⟨connectedComponent x, isOpen_connectedComponent, mem_connectedComponent, ?_⟩
  exact fun y hy => congrArg p (ConnectedComponents.coe_eq_coe'.mpr hy)

variable {g n k : ℕ}

def Full (graph : X → Marked g n k) : Set X := {x | (graph x).FullyLabelled}

/-- The output needed from the clutching construction for a single graph.
The space W allows for the choice of a lift to the given atlas. -/
structure Clutching (graph : X → Marked g n k) (s t : R → ConnectedComponents X)
    (M : Marked g n k) (P : M.graph.graph.Vertex → ParameterChart) where
  W : Type
  [topology : TopologicalSpace W]
  param : W → Choices P
  onto : Function.Surjective param
  slices : SliceOpen param
  tuple : W → X
  continuous : Continuous tuple
  graph_of_gluing : ∀ w, SameType (graph (tuple w)) M
  cut : ∀ x, (graph x).FullyLabelled → SameType (graph x) M → ∃ w, tuple w = x
  same : ∀ u v, param u = param v → Strata.Joined s t (tuple u) (tuple v)
  move : ∀ i u v, Vary i (param u) (param v) →
    (P i).arrow (param u i) (param v i) → Strata.Joined s t (tuple u) (tuple v)

attribute [instance] Clutching.topology

private theorem eq_of_joined {s t : R → ConnectedComponents X}
    (p : ConnectedComponents X → Y) (agree : ∀ r, p (s r) = p (t r))
    {x y : X} (w : Strata.Joined s t x y) :
    p (ConnectedComponents.mk x) = p (ConnectedComponents.mk y) := by
  have e : Function.Coequalizer.mk s t (ConnectedComponents.mk x) =
      Function.Coequalizer.mk s t (ConnectedComponents.mk y) := Quot.eqvGen_sound w
  exact congrArg (Function.Coequalizer.desc s t p (funext agree)) e

variable {graph : X → Marked g n k} {s t : R → ConnectedComponents X}
  {M : Marked g n k} {P : M.graph.graph.Vertex → ParameterChart}

theorem Clutching.realizes (D : Clutching graph s t M P)
    (h : ∀ i, (P i).Connected) : ∃ x, SameType (graph x) M := by
  classical
  obtain ⟨w, _⟩ := D.onto (fun i => Classical.choice (h i).1)
  exact ⟨D.tuple w, D.graph_of_gluing w⟩

theorem Clutching.constant (D : Clutching graph s t M P)
    (h : ∀ i, (P i).Connected) (p : ConnectedComponents X → Y)
    (loc : IsLocallyConstant (fun x => p (ConnectedComponents.mk x)))
    (agree : ∀ r, p (s r) = p (t r))
    {x y : X} (hx : (graph x).FullyLabelled) (hy : (graph y).FullyLabelled)
    (ex : SameType (graph x) M) (ey : SameType (graph y) M) :
    p (ConnectedComponents.mk x) = p (ConnectedComponents.mk y) := by
  obtain ⟨u,rfl⟩ := D.cut _ hx ex
  obtain ⟨v,rfl⟩ := D.cut _ hy ey
  exact const_on_cover h D.param D.onto D.slices
    (fun w => p (ConnectedComponents.mk (D.tuple w))) (loc.comp_continuous D.continuous)
    (fun a b e => eq_of_joined p agree (D.same a b e))
    (fun i a b e l => eq_of_joined p agree (D.move i a b e l)) u v

/-- It suffices to smooth some extra node. No requirement is made about
which unselected nodes remain or what contraction is induced. -/
def CanSmooth (graph : X → Marked g n k) : Prop :=
  ∀ x, k < (graph x).graph.graph.edgeCount →
    ∃ y, y ⤳ x ∧ (graph y).graph.graph.edgeCount < (graph x).graph.graph.edgeCount

theorem fullyLabelled_generization (smooth : CanSmooth graph) (x : X) :
    ∃ y, y ⤳ x ∧ (graph y).FullyLabelled := by
  suffices ∀ m : ℕ, ∀ z, (graph z).graph.graph.edgeCount ≤ m →
      ∃ y, y ⤳ z ∧ (graph y).FullyLabelled from this _ x le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro z bound
    have le : k ≤ (graph z).graph.graph.edgeCount := by
      simpa using Fintype.card_le_of_injective (graph z).label (graph z).label.injective
    rcases le.eq_or_lt with full | extra
    · exact ⟨z, specializes_refl _, (graph z).fullyLabelled_iff.mpr full.symm⟩
    obtain ⟨w, hw, lt⟩ := smooth z extra
    obtain ⟨y, hy, fy⟩ := ih _ (lt_of_lt_of_le lt bound) w le_rfl
    exact ⟨y, hy.trans hw, fy⟩

theorem dense_full (smooth : CanSmooth graph) : Dense (Full graph) := by
  intro x
  obtain ⟨y,hy,fy⟩ := fullyLabelled_generization smooth x
  exact closure_mono (Set.singleton_subset_iff.mpr (show y ∈ Full graph from fy)) (specializes_iff_mem_closure.mp hy)

theorem open_full (near : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, Contracts (graph x) (graph y)) : IsOpen (Full graph) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U,ho,hu,hc⟩ := near x
  refine ⟨U, ?_, ho, hu⟩
  intro y hy
  obtain ⟨c,l⟩ := hc y hy
  intro e
  obtain ⟨i, hi⟩ := (show (graph x).FullyLabelled from hx) (c.keep e)
  exact ⟨i, c.keep.injective ((l i).trans hi)⟩

/-- Each component contains a point in a dense set on a locally connected space. -/
theorem representative [LocallyConnectedSpace X] {S : Set X} (dense : Dense S)
    (x : X) : ∃ y ∈ S, ConnectedComponents.mk y = ConnectedComponents.mk x := by
  obtain ⟨y,hy,h⟩ := dense.exists_mem_open isOpen_connectedComponent
    (show (connectedComponent x).Nonempty from ⟨x,mem_connectedComponent⟩)
  exact ⟨y,hy,ConnectedComponents.coe_eq_coe'.mpr h⟩

/-- Clutching for graphs with exactly k edges suffices for both directions. -/
theorem bijective [LocallyConnectedSpace X] (graph : X → Marked g n k)
    (s t : R → ConnectedComponents X) (p : ConnectedComponents X → Y)
    (onto : Function.Surjective p) (agree : ∀ r, p (s r) = p (t r))
    (q : Y → Cell g n k)
    (eval : ∀ x, q (p (ConnectedComponents.mk x)) = Quot.mk Contracts (graph x))
    (dense : Dense (Full graph))
    (glue : ∀ M : Marked g n k, M.FullyLabelled →
      ∃ P : M.graph.graph.Vertex → ParameterChart,
        (∀ i, (P i).Connected) ∧ Nonempty (Clutching graph s t M P)) :
    Function.Bijective q := by
  have reps (z : Y) : ∃ x, (graph x).FullyLabelled ∧ p (ConnectedComponents.mk x) = z := by
    obtain ⟨c, rfl⟩ := onto z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, hy, e⟩ := representative dense x
    exact ⟨y,hy,congrArg p e⟩
  constructor
  · intro a b e
    obtain ⟨x,hx,rfl⟩ := reps a
    obtain ⟨y,hy,rfl⟩ := reps b
    rw [eval,eval] at e
    obtain ⟨P,hP,⟨D⟩⟩ := glue (graph y) hy
    exact D.constant hP p (locallyConstant_components p) agree hx hy
      ((cell_eq_iff_sameType hx hy).mp e) (SameType.refl _)
  · intro z
    obtain ⟨N,hN,rfl⟩ := exists_fullyLabelled_representative z
    obtain ⟨P,hP,⟨D⟩⟩ := glue N hN
    obtain ⟨x,hx⟩ := D.realizes hP
    exact ⟨p (ConnectedComponents.mk x), (eval x).trans (Quot.sound hx.contracts)⟩

end SmoothStrata
end Moduli.CGP.DeltaGN
end
