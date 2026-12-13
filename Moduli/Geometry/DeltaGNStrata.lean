module

public import Moduli.Geometry.DeltaGNRealization
public import Mathlib.Logic.Function.Coequalizer
public import Mathlib.Topology.Irreducible

/-!
# Recognizing the quotient of ordered graph strata

The sets here use actual graphs, before passing to the quotient by
contractions. An overlap joins two components of the chart. A specialization
takes place in the chart itself and stays in a single component.
-/

@[expose] public noncomputable section

namespace Moduli.CGP.DeltaGN

variable {g n k : ℕ}

/-- A contraction preserving the labels and keeping every edge. The choices
of orientation and of numbering the vertices and unlabelled edges can differ. -/
def SameType (M N : Marked g n k) : Prop :=
  ∃ c : Contraction M.graph N.graph, Function.Surjective c.keep ∧
    ∀ i, c.keep (N.label i) = M.label i

theorem SameType.contracts {M N : Marked g n k} (h : SameType M N) : Contracts M N := by
  obtain ⟨c, _, e⟩ := h
  exact ⟨c, e⟩

theorem SameType.refl (M : Marked g n k) : SameType M M := by
  let P := M.graph.graph
  let e := Function.Embedding.refl P.Edge
  have he : Function.Surjective e := fun i => ⟨i, rfl⟩
  have comp (x y : P.Vertex) : x = y ↔ P.JoinedBy (fun i => i ∉ Set.range e) x y := by
    constructor
    · rintro rfl
      exact Relation.EqvGen.refl _
    · intro h
      exact Relation.EqvGen.rec (motive := fun a b _ => a = b)
        (fun _ _ ⟨i, hi, _, _⟩ => (hi (he i)).elim)
        (fun _ => rfl) (fun _ _ _ z => z.symm)
        (fun _ _ _ _ _ z w => z.trans w) h
  refine ⟨{ vertex := id, onto := Function.surjective_id, keep := e,
            ends := fun _ => Or.inl ⟨rfl, rfl⟩, components := comp,
            weights := ?_, map_leg := fun _ => rfl }, he, fun _ => rfl⟩
  intro y
  have vf : P.vertexFiber (H := P) id y = {y} := by
    ext x
    simp [WeightedGraph.vertexFiber]
  have ef : P.collapsedEdgesAt (H := P) id e y = ∅ := by
    ext i
    simp only [WeightedGraph.collapsedEdgesAt, Finset.mem_filter, Finset.notMem_empty,
      iff_false]
    exact fun h => h.2.1 (he i)
  change P.weight y + (P.vertexFiber (H := P) id y).card =
    (∑ a ∈ P.vertexFiber (H := P) id y, P.weight a) +
      (P.collapsedEdgesAt (H := P) id e y).card + 1
  rw [vf, ef, Finset.card_singleton, Finset.card_empty, Finset.sum_singleton, Nat.add_zero]

namespace Strata

variable {X R Y : Type*}

/-- The exact stratum for M, including any nodes left unlabelled in M. -/
def locus (graph : X → Marked g n k) (M : Marked g n k) : Set X :=
  {x | SameType (graph x) M}

theorem mem_locus (graph : X → Marked g n k) (x : X) : x ∈ locus graph (graph x) :=
  SameType.refl _

def RealizesRational (graph : X → Marked g n k) : Prop :=
  ∀ M, M.graph.AllWeightsZero → (locus graph M).Nonempty

variable [TopologicalSpace X]

/-- For a contraction M → N it suffices to find one degeneration, with
generic graph N and special graph M, whenever M occurs. -/
def HasSpecializations (graph : X → Marked g n k) : Prop :=
  ∀ M N, Contracts M N → (locus graph M).Nonempty →
    ∃ x ∈ locus graph M, ∃ y ∈ locus graph N, y ⤳ x

/-- An overlap component relates its two chart components. -/
def Joined (s t : R → ConnectedComponents X) (x y : X) : Prop :=
  Relation.EqvGen (Function.Coequalizer.Rel s t)
    (ConnectedComponents.mk x) (ConnectedComponents.mk y)

/-- Only the exact stratum has to be connected modulo the overlap. -/
def ConnectedStrata (graph : X → Marked g n k) (s t : R → ConnectedComponents X) : Prop :=
  ∀ M, ∀ x ∈ locus graph M, ∀ y ∈ locus graph M, Joined s t x y

/-- A useful test for a single stratum. For instance T can be the parameter
space of the normalized components with all flags distinguished. Each chart
component meeting the stratum must account for a nonempty open of T, and
two lifts of the same parameter must give an overlap arrow. -/
theorem joined_of_common_parameter {T : Type*} [TopologicalSpace T] [PreirreducibleSpace T]
    {s t : R → ConnectedComponents X} {L : Set X}
    (represents : X → T → Prop)
    (localImage : ∀ x ∈ L, ∃ U : Set T, IsOpen U ∧ U.Nonempty ∧
      ∀ a ∈ U, ∃ u ∈ connectedComponent x, represents u a)
    (compare : ∀ u v a, represents u a → represents v a →
      ∃ r, s r = ConnectedComponents.mk u ∧ t r = ConnectedComponents.mk v)
    (x : X) (hx : x ∈ L) (y : X) (hy : y ∈ L) : Joined s t x y := by
  obtain ⟨U, ho, hn, hu⟩ := localImage x hx
  obtain ⟨V, hp, hm, hv⟩ := localImage y hy
  obtain ⟨a, ha, hb⟩ := nonempty_preirreducible_inter ho hp hn hm
  obtain ⟨u, hux, h₁⟩ := hu a ha
  obtain ⟨v, hvy, h₂⟩ := hv a hb
  obtain ⟨r, hsr, htr⟩ := compare u v a h₁ h₂
  unfold Joined
  rw [← hsr.trans (ConnectedComponents.coe_eq_coe'.mpr hux),
    ← htr.trans (ConnectedComponents.coe_eq_coe'.mpr hvy)]
  exact Relation.EqvGen.rel _ _ (.intro r)

theorem realizes_all {graph : X → Marked g n k} (real : RealizesRational graph)
    (spec : HasSpecializations graph) (M : Marked g n k) : (locus graph M).Nonempty := by
  refine induction_of_zero_weights (fun N => (locus graph N).Nonempty) real ?_ M
  intro N L c hn
  obtain ⟨_, _, y, hy, _⟩ := spec N L c hn
  exact ⟨y, hy⟩

private theorem eq_of_joined {s t : R → ConnectedComponents X}
    (p : ConnectedComponents X → Y) (agree : ∀ r, p (s r) = p (t r))
    {x y : X} (w : Joined s t x y) :
    p (ConnectedComponents.mk x) = p (ConnectedComponents.mk y) := by
  have e : Function.Coequalizer.mk s t (ConnectedComponents.mk x) =
      Function.Coequalizer.mk s t (ConnectedComponents.mk y) := Quot.eqvGen_sound w
  exact congrArg (Function.Coequalizer.desc s t p (funext agree)) e

/-- A single specialization links two strata. The generic point and its
specialization lie in the same component because components are closed. -/
theorem eq_of_contraction {graph : X → Marked g n k}
    {s t : R → ConnectedComponents X} (p : ConnectedComponents X → Y)
    (agree : ∀ r, p (s r) = p (t r))
    (conn : ConnectedStrata graph s t) (spec : HasSpecializations graph)
    {M N : Marked g n k} (c : Contracts M N)
    {x y : X} (hx : x ∈ locus graph M) (hy : y ∈ locus graph N) :
    p (ConnectedComponents.mk x) = p (ConnectedComponents.mk y) := by
  obtain ⟨a, ha, b, hb, e⟩ := spec M N c ⟨x, hx⟩
  have h : ConnectedComponents.mk a = ConnectedComponents.mk b :=
    ConnectedComponents.coe_eq_coe'.mpr
      (e.mem_closed isClosed_connectedComponent mem_connectedComponent)
  exact (eq_of_joined p agree (conn M x hx a ha)).trans
    ((congrArg p h).trans (eq_of_joined p agree (conn N b hb y hy)))

/-- The inverse chooses one lift per exact stratum and then descends
through the *generating* contractions. No choice on quotient classes
or factorization of an arbitrary zigzag is needed. -/
theorem bijective_of_strata (graph : X → Marked g n k) (s t : R → ConnectedComponents X)
    (p : ConnectedComponents X → Y) (onto : Function.Surjective p)
    (agree : ∀ r, p (s r) = p (t r))
    (q : Y → Cell g n k)
    (eval : ∀ x, q (p (ConnectedComponents.mk x)) = Quot.mk Contracts (graph x))
    (real : RealizesRational graph) (spec : HasSpecializations graph)
    (conn : ConnectedStrata graph s t) : Function.Bijective q := by
  classical
  choose lift hlift using realizes_all real spec
  let back : Cell g n k → Y :=
    Quot.lift (fun M => p (ConnectedComponents.mk (lift M)))
      (fun M N c => eq_of_contraction p agree conn spec c (hlift M) (hlift N))
  have leftInv : Function.LeftInverse back q := by
    intro z
    obtain ⟨u, rfl⟩ := onto z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe u
    rw [eval]
    exact eq_of_joined p agree (conn (graph x) _ (hlift _) x (mem_locus graph x))
  have rightInv : Function.RightInverse back q := by
    intro z
    induction z using Quot.inductionOn with
    | _ M =>
      change q (p (ConnectedComponents.mk (lift M))) = Quot.mk Contracts M
      rw [eval]
      exact Quot.sound (SameType.contracts (hlift M))
  exact ⟨leftInv.injective, rightInv.surjective⟩

end Strata
end Moduli.CGP.DeltaGN

end
