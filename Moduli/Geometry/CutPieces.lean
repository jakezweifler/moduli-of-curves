module

public import Moduli.Geometry.BoundaryGraph
public import Moduli.Geometry.GraphSpecialization
public import Moduli.Geometry.PersistentNode
import Moduli.Geometry.NodalGraphGenus
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.IntegralBirational
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.EtaleBaseChange
import StacksFrontier.AlgebraicGeometry.Properties.ReducedSubschemeSmoothPullback
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.Tactic.FinCases

/-!
# From the partial normalization to a contraction

Work over an étale neighbourhood where the pieces of the cut family and
the two flags above each cut section have been separated. The order of the
flags in a geometric fibre need not agree with the order of those sections.
-/

@[expose] public noncomputable section

open Moduli.CGP
open scoped BigOperators

namespace Moduli.Curves.PointedBoundary.FibreNumbering

section Comparison

variable {V E : Type} {g n k : ℕ}

private def verticesIn (P : WeightedGraph) (i : P.Vertex → V) (v : V) : Finset P.Vertex := by
  classical
  exact Finset.univ.filter (fun a => i a = v)

private def nodesIn (P : WeightedGraph) (i : P.Vertex → V) (u : E ↪ P.Edge) (v : V) :
    Finset P.Edge := by
  classical
  exact Finset.univ.filter (fun e => e ∉ Set.range u ∧ i (P.src e) = v)

/-- Output of the fibrewise calculation. The index set is common to the
two geometric fibres even if the vertex sets of their graphs differ. -/
private structure Parts (M : DeltaGN.Marked g n k) (u : E ↪ M.graph.graph.Edge)
    (gen : V → ℕ) where
  idx : M.graph.graph.Vertex → V
  onto : Function.Surjective idx
  path : ∀ a b, idx a = idx b ↔ M.graph.graph.JoinedBy (fun e => e ∉ Set.range u) a b
  genus : ∀ v, gen v + (verticesIn M.graph.graph idx v).card =
    (∑ a ∈ verticesIn M.graph.graph idx v, M.graph.graph.weight a) +
      (nodesIn M.graph.graph idx u v).card + 1

private theorem parts_of_graph {P : WeightedGraph} (i : P.Vertex → V)
    (u : E ↪ P.Edge) (v : V) (T : WeightedGraph)
    (a : T.Vertex ≃ {w // i w = v})
    (b : T.Edge ≃ {e // e ∉ Set.range u ∧ i (P.src e) = v})
    (hw : ∀ j, T.weight j = P.weight (a j).val)
    (hT : T.HasGenus g) :
    g + (verticesIn P i v).card =
      (∑ w ∈ verticesIn P i v, P.weight w) + (nodesIn P i u v).card + 1 := by
  classical
  let A := a.trans (Equiv.subtypeEquivRight (q := fun w => w ∈ verticesIn P i v)
    (fun w => by simp [verticesIn]))
  let B := b.trans (Equiv.subtypeEquivRight (q := fun e => e ∈ nodesIn P i u v)
    (fun e => by simp [nodesIn]))
  have hA : T.vertexCount = (verticesIn P i v).card := by
    simpa only [WeightedGraph.Vertex, Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_congr A
  have hB : T.edgeCount = (nodesIn P i u v).card := by
    simpa only [WeightedGraph.Edge, Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_congr B
  have ht : (∑ j, T.weight j) = ∑ w ∈ verticesIn P i v, P.weight w := calc
    (∑ j, T.weight j) = ∑ w : ↥(verticesIn P i v), P.weight w.val :=
      Fintype.sum_equiv A _ _ hw
    _ = _ := Finset.sum_coe_sort _ _
  unfold WeightedGraph.HasGenus at hT
  rwa [ht, hA, hB] at hT

/-- Cutting all edges gives one piece per vertex, of its original weight. -/
private theorem Parts.full {M : DeltaGN.Marked g n k} {u : E ≃ M.graph.graph.Edge}
    {gen : V → ℕ} (P : Parts M u.toEmbedding gen) :
    Function.Bijective P.idx ∧ ∀ w, gen (P.idx w) = M.graph.graph.weight w := by
  classical
  have kept (e : M.graph.graph.Edge) : e ∈ Set.range u.toEmbedding := u.surjective e
  have hinj : Function.Injective P.idx := by
    intro a b h
    exact Relation.EqvGen.rec (motive := fun i j _ => i = j)
      (fun _ _ ⟨e, he, _, _⟩ => (he (kept e)).elim)
      (fun _ => rfl) (fun _ _ _ ih => ih.symm)
      (fun _ _ _ _ _ ih ij => ih.trans ij) ((P.path a b).mp h)
  refine ⟨⟨hinj, P.onto⟩, fun w => ?_⟩
  have hv : verticesIn M.graph.graph P.idx (P.idx w) = {w} := by
    ext a
    simp [verticesIn, hinj.eq_iff]
  have he : nodesIn M.graph.graph P.idx u.toEmbedding (P.idx w) = ∅ := by
    ext e
    simp [nodesIn]
  simpa only [hv, he, Finset.sum_singleton, Finset.card_singleton, Finset.card_empty,
    Nat.add_zero, Nat.add_right_cancel_iff] using P.genus (P.idx w)

private theorem contracts_of_parts {M H : DeltaGN.Marked g n k}
    {u : E ↪ M.graph.graph.Edge} {t : E ≃ H.graph.graph.Edge}
    {a b : V → ℕ} (P : Parts M u a) (Q : Parts H t.toEmbedding b)
    (gen : ∀ v, a v = b v)
    (legs : ∀ i, P.idx (M.graph.leg i) = Q.idx (H.graph.leg i))
    (ends : ∀ e,
      (P.idx (M.graph.graph.src (u e)) = Q.idx (H.graph.graph.src (t e)) ∧
       P.idx (M.graph.graph.dst (u e)) = Q.idx (H.graph.graph.dst (t e))) ∨
      (P.idx (M.graph.graph.src (u e)) = Q.idx (H.graph.graph.dst (t e)) ∧
       P.idx (M.graph.graph.dst (u e)) = Q.idx (H.graph.graph.src (t e))))
    (labels : ∀ i, u (t.symm (H.label i)) = M.label i) : DeltaGN.Contracts M H := by
  classical
  obtain ⟨bij, hw⟩ := Parts.full Q
  let c := Equiv.ofBijective Q.idx bij
  let p := fun x => c.symm (P.idx x)
  let keep := t.symm.toEmbedding.trans u
  have hp (x w) : p x = w ↔ P.idx x = Q.idx w := c.symm_apply_eq
  have hr : Set.range keep = Set.range u := by
    ext e
    exact ⟨fun ⟨j, hj⟩ => ⟨t.symm j, hj⟩, fun ⟨i, hi⟩ =>
      ⟨t i, by simpa only [keep, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.symm_apply_apply] using hi⟩⟩
  refine ⟨{ vertex := p, onto := c.symm.surjective.comp P.onto, keep := keep, ends := ?_,
            components := ?_, weights := ?_, map_leg := fun i => (hp _ _).mpr (legs i) },
    labels⟩
  · intro e
    simp only [hp, keep, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    simpa only [t.apply_symm_apply] using ends (t.symm e)
  · intro x y
    rw [hr]
    exact c.symm.injective.eq_iff.trans (P.path x y)
  · intro w
    have hv : M.graph.graph.vertexFiber (H := H.graph.graph) p w =
        verticesIn M.graph.graph P.idx (Q.idx w) := by
      ext x
      simp only [WeightedGraph.vertexFiber, verticesIn, Finset.mem_filter, hp]
    have he : M.graph.graph.collapsedEdgesAt (H := H.graph.graph) p keep w =
        nodesIn M.graph.graph P.idx u (Q.idx w) := by
      ext e
      simp only [WeightedGraph.collapsedEdgesAt, nodesIn, Finset.mem_filter, hr, hp]
    rw [hv, he, ← hw, ← gen]
    exact P.genus _

end Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Moduli.Curves.PersistentNode Moduli.Curves.LocalBranches Moduli.CGP.DeltaG
open Moduli.Curves.PointedBoundary.Atlas.CurveModel

/-- An étale chart splitting the Stein pieces and the two branches of every
retained node. The sections are written as maps into the ambient family so
that their piece can be tested on the base. -/
structure SplitCutFamily (S : Scheme.{0}) (V E : Type) (n : ℕ) where
  Y : Scheme.{0}
  p : Y ⟶ S
  W : V → Y.Opens
  cover : sSup (Set.range W) = ⊤
  disjoint : Pairwise (fun v w => Disjoint (W v) (W w))
  proper : ∀ v, IsProper ((W v).ι ≫ p)
  flat : ∀ v, Flat ((W v).ι ≫ p)
  fp : ∀ v, FinitePresentation ((W v).ι ≫ p)
  mark : Fin n → (S ⟶ Y)
  flag : E → Fin 2 → (S ⟶ Y)

namespace SplitCutFamily

variable {S : Scheme.{0}} {V E : Type} {g n k : ℕ} (D : SplitCutFamily S V E n)
  {K : Type} [Field K] (x : Spec (.of K) ⟶ S)
  {X : Scheme.{0}} {f : X ⟶ Spec (.of K)} {m : Fin n → X} {a : Fin k → X}
  (F : FibreNumbering f m a) (kept : E ↪ F.graph.Edge)

/-- Data on a geometric fibre of the *same* split family. There are no
assumptions on the dual graphs or the map of irreducible components.
The last two fields are the pointwise lifting conditions for the sections.
The ordering of the two lifts is entirely free. -/
structure Fibre where
  Z : Scheme.{0}
  z : Z ⟶ D.Y
  q : Z ⟶ Spec (.of K)
  cart : IsPullback z q D.p x
  β : Z ⟶ X
  «over» : β ≫ f = q
  proper : IsProper f
  finite : IsFinite β
  birational : IsBirational β
  off : ∀ b c, β b = β c → (∀ e, β b ≠ (F.nodes (kept e)).val) → b = c
  smooth : ∀ b e, β b = (F.nodes (kept e)).val → (q.stalkMap b).hom.FormallySmooth
  facts : ∀ v, NumberingFibreFacts ((z ⁻¹ᵁ D.W v).ι ≫ q) (genus ((z ⁻¹ᵁ D.W v).ι ≫ q))
  marks : ∀ i, ∃ b, β b = m i ∧ z b = D.mark i (x default)
  flags : ∀ e, ∃ u : Fin 2 ↪ Z, ∀ s, β (u s) = (F.nodes (kept e)).val ∧
    z (u s) = D.flag e s (x default)

variable {D x F kept}

private theorem uniquePiece {v w : V} {z : D.Y} (h : z ∈ D.W v) (h' : z ∈ D.W w) : v = w := by
  by_contra ne
  have hz : z ∈ D.W v ⊓ D.W w := ⟨h, h'⟩
  rw [disjoint_iff.mp (D.disjoint ne)] at hz
  exact hz

namespace Fibre

variable (A : D.Fibre x F kept)

abbrev W (v : V) : A.Z.Opens := A.z ⁻¹ᵁ D.W v
abbrev p (v : V) : (A.W v).toScheme ⟶ Spec (.of K) := (A.W v).ι ≫ A.q

theorem piece_cart (v : V) :
    IsPullback (A.z ∣_ D.W v) (A.p v) ((D.W v).ι ≫ D.p) x :=
  (isPullback_morphismRestrict A.z (D.W v)).paste_vert A.cart

private theorem isoTop (v : V) : IsIso (A.p v).appTop := by
  let _ : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (A.p v).appTop) := (A.facts v).constants
  exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of K)).inv _

private theorem connected (v : V) : ConnectedSpace (A.W v).toScheme := by
  let _ : IsProper (A.p v) := (A.facts v).proper
  let _ : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (A.p v).appTop) := (A.facts v).constants
  exact connectedSpace_of_isIso_globalSections K (A.p v)

private theorem cover (z : A.Z) : ∃ v, z ∈ A.W v := by
  have hz : A.z z ∈ sSup (Set.range D.W) := by rw [D.cover]; trivial
  rwa [sSup_range, TopologicalSpace.Opens.mem_iSup] at hz

private theorem clopen (v : V) : IsClopen (A.W v : Set A.Z) := by
  have hc : (A.W v : Set A.Z)ᶜ = ⋃ w : {w : V // w ≠ v}, (A.W w.val : Set A.Z) := by
    ext z
    constructor
    · intro h
      obtain ⟨w, hw⟩ := A.cover z
      exact Set.mem_iUnion.mpr ⟨⟨w, fun eq => h (eq ▸ hw)⟩, hw⟩
    · intro h hm
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp h
      exact w.property (uniquePiece (D := D) (v := w.val) (w := v) (z := A.z z) hw hm)
  refine ⟨isOpen_compl_iff.mp ?_, (A.W v).isOpen⟩
  rw [hc]
  exact isOpen_iUnion (fun w => (A.W w.val).isOpen)

private abbrev nx (F : FibreNumbering f m a) :=
  @finite_irreducibleComponents_of_isCompact X F.locallyNoetherian

private theorem locN : IsLocallyNoetherian A.Z := by
  let _ := F.locallyNoetherian
  let _ := A.finite
  exact LocallyOfFiniteType.isLocallyNoetherian A.β

private abbrev nz := @finite_irreducibleComponents_of_isCompact A.Z A.locN

/-- Cutting does not change the full normalization. This uses finite
birationality and works for reducible fibres as well. -/
private theorem normalization :
    ∃ e : X.normalizationScheme (nx F) ≅ A.Z.normalizationScheme A.nz,
      e.hom ≫ A.Z.normalization A.nz ≫ A.β = X.normalization (nx F) := by
  let _ := A.finite
  let _ := A.locN
  obtain ⟨_, l, e, hl, he⟩ :=
    exists_normalizationFactorization_of_isIntegralHom_of_isBirational (nx F) A.β
      (fun U hU => A.nz _ (A.β.isCompact_preimage hU)) A.birational
  exact ⟨e, by rw [← Category.assoc, he, hl]⟩

private def normalIso := A.normalization.choose

/-- The full normalization projects to the actual cut fibre. -/
private def lift : X.normalizationScheme (nx F) ⟶ A.Z :=
  A.normalIso.hom ≫ A.Z.normalization A.nz

private theorem lift_over : A.lift ≫ A.β = X.normalization (nx F) :=
  (Category.assoc _ _ _).trans A.normalization.choose_spec

private theorem lift_point (r : X.normalizationScheme (nx F)) :
    A.β (A.lift r) = X.normalization (nx F) r :=
  congrArg (fun t : X.normalizationScheme (nx F) ⟶ X => t r) A.lift_over

private theorem lift_surj : Function.Surjective A.lift := by
  exact (A.Z.normalization A.nz).surjective.comp (Scheme.homeoOfIso A.normalIso).surjective

private theorem lift_inj {r s : X.normalizationScheme (nx F)} (h : A.lift r = A.lift s)
    (hs : (A.q.stalkMap (A.lift r)).hom.FormallySmooth) : r = s := by
  let _ := A.locN
  let _ := A.finite
  let _ := A.proper
  let _ : IsProper A.q := by rw [← A.over]; infer_instance
  let _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
  apply (Scheme.homeoOfIso A.normalIso).injective
  exact normalization_injective_over_smooth A.q (a := A.normalIso.hom r)
    (b := A.normalIso.hom s) h (Scheme.Hom.mem_smoothLocus.mpr hs)

private theorem node_not_kept (e : F.graph.Edge) (h : e ∉ Set.range kept) (j : E) :
    (F.nodes e).val ≠ (F.nodes (kept j)).val :=
  fun he => h ⟨j, (F.nodes.injective (Subtype.ext he)).symm⟩

private theorem uncut_lift (e : F.graph.Edge) (h : e ∉ Set.range kept) (i j : Fin 2) :
    A.lift (F.flags e i).val = A.lift (F.flags e j).val := by
  apply A.off
  · rw [A.lift_point, A.lift_point, (F.flags e i).property, (F.flags e j).property]
  · rw [A.lift_point, (F.flags e i).property]
    exact node_not_kept e h

private theorem vertex_mem (r : X.normalizationScheme (nx F)) :
    r ∈ (F.vertices (F.vertexOf r)).val := by
  unfold vertexOf
  rw [Equiv.apply_symm_apply]
  exact mem_irreducibleComponent

private theorem vertex_eq {i : F.graph.Vertex} {r : X.normalizationScheme (nx F)}
    (h : r ∈ (F.vertices i).val) : F.vertexOf r = i := by
  apply F.vertices.injective
  unfold vertexOf
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (normalization_component_at X (nx F) _ h).symm

private def idx (i : F.graph.Vertex) : V :=
  (A.cover (A.lift (F.vertices i).property.1.nonempty.choose)).choose

/-- A whole normalized component lies in the piece containing any one of
its points. -/
private theorem in_piece {i : F.graph.Vertex} {r : X.normalizationScheme (nx F)}
    (h : r ∈ (F.vertices i).val) : A.lift r ∈ A.W (A.idx i) := by
  let s := (F.vertices i).property.1.nonempty
  have h₀ : A.lift s.choose ∈ A.W (A.idx i) := (A.cover (A.lift s.choose)).choose_spec
  have hc := ((F.vertices i).property.1.isConnected.image A.lift A.lift.continuous.continuousOn)
  exact (A.clopen _).connectedComponent_subset h₀
    (hc.subset_connectedComponent ⟨s.choose, s.choose_spec, rfl⟩ ⟨r, h, rfl⟩)

private theorem idx_iff (r : X.normalizationScheme (nx F)) (v : V) :
    A.idx (F.vertexOf r) = v ↔ A.lift r ∈ A.W v := by
  have hi := A.in_piece (vertex_mem (F := F) r)
  exact ⟨fun h => h ▸ hi, fun h =>
    uniquePiece (D := D) (v := A.idx (F.vertexOf r)) (w := v) (z := A.z (A.lift r)) hi h⟩

private theorem idx_onto : Function.Surjective A.idx := by
  intro v
  obtain ⟨z⟩ := @ConnectedSpace.toNonempty _ _ (A.connected v)
  obtain ⟨r, hr⟩ := A.lift_surj z.val
  exact ⟨F.vertexOf r, (A.idx_iff r v).mpr (by rw [hr]; exact z.property)⟩

private theorem meet {i j : F.graph.Vertex} {r s : X.normalizationScheme (nx F)}
    (hi : r ∈ (F.vertices i).val) (hj : s ∈ (F.vertices j).val)
    (he : A.lift r = A.lift s) :
    F.graph.JoinedBy (fun e => e ∉ Set.range kept) i j := by
  classical
  have eq : X.normalization (nx F) r = X.normalization (nx F) s := by
    rw [← A.lift_point, ← A.lift_point, he]
  rw [← vertex_eq (F := F) hi, ← vertex_eq (F := F) hj]
  by_cases hrs : r = s
  · subst s
    exact Relation.EqvGen.refl _
  let _ := F.locallyNoetherian
  let _ := A.proper
  let _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
  have hn : ¬ (f.stalkMap (X.normalization (nx F) r)).hom.FormallySmooth :=
    fun h => hrs (normalization_injective_over_smooth f eq (Scheme.Hom.mem_smoothLocus.mpr h))
  obtain ⟨e, h⟩ := F.nodes.surjective ⟨_, hn⟩
  have heq : (F.nodes e).val = X.normalization (nx F) r := congrArg Subtype.val h
  have hu : e ∉ Set.range kept := by
    rintro ⟨e', rfl⟩
    exact hrs (A.lift_inj he (A.smooth _ e' ((A.lift_point r).trans heq.symm)))
  obtain ⟨c, hc⟩ := (F.flags e).surjective ⟨r, heq.symm⟩
  obtain ⟨d, hd⟩ := (F.flags e).surjective ⟨s, eq.symm.trans heq.symm⟩
  have edge : F.graph.JoinedBy (fun e => e ∉ Set.range kept)
      (F.vertexOf (F.flags e 0).val) (F.vertexOf (F.flags e 1).val) :=
    Relation.EqvGen.rel _ _ ⟨e, hu, rfl, rfl⟩
  rw [← show (F.flags e c).val = r from congrArg Subtype.val hc,
      ← show (F.flags e d).val = s from congrArg Subtype.val hd]
  fin_cases c <;> fin_cases d
  · exact Relation.EqvGen.refl _
  · exact edge
  · exact Relation.EqvGen.symm _ _ edge
  · exact Relation.EqvGen.refl _

/-- The equivalence relation on the original vertices is recovered by
examining intersections of their images in the cut fibre. -/
private theorem path (i j : F.graph.Vertex) :
    A.idx i = A.idx j ↔ F.graph.JoinedBy (fun e => e ∉ Set.range kept) i j := by
  classical
  let B (a : F.graph.Vertex) := A.lift '' (F.vertices a).val
  have hc (a) : IsClosed (B a) := by
    let _ := A.locN
    let _ := A.finite
    let _ := A.proper
    let _ : IsProper A.q := by rw [← A.over]; infer_instance
    let _ : IsFinite (A.Z.normalization A.nz) := isFinite_normalizationOverField K A.q
    let _ : IsFinite A.lift := by unfold lift; infer_instance
    exact A.lift.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ (F.vertices a).property)
  have hn (a) : _root_.IsConnected (B a) :=
    (F.vertices a).property.1.isConnected.image A.lift A.lift.continuous.continuousOn
  have cover (z : A.Z) : ∃ a, z ∈ B a := by
    obtain ⟨r, hr⟩ := A.lift_surj z
    exact ⟨F.vertexOf r, r, vertex_mem (F := F) r, hr⟩
  have overlap (a b) (h : (B a ∩ B b).Nonempty) :
      F.graph.JoinedBy (fun e => e ∉ Set.range kept) a b := by
    obtain ⟨_, ⟨r, hr, rfl⟩, s, hs, h⟩ := h
    exact A.meet hr hs h.symm
  have uncut (e : F.graph.Edge) (he : e ∉ Set.range kept) :
      (B (F.graph.src e) ∩ B (F.graph.dst e)).Nonempty :=
    ⟨A.lift (F.flags e 0).val,
      ⟨_, vertex_mem (F := F) (F.flags e 0).val, rfl⟩,
      ⟨_, vertex_mem (F := F) (F.flags e 1).val, A.uncut_lift e he 1 0⟩⟩
  obtain ⟨c, hc'⟩ := DeltaGN.cutPieces_equiv_connectedComponents kept B hc hn cover overlap uncut
  obtain ⟨r, hr⟩ := (F.vertices i).property.1.nonempty
  obtain ⟨s, hs⟩ := (F.vertices j).property.1.nonempty
  have hi := hc' i (A.lift r) ⟨r, hr, rfl⟩
  have hj := hc' j (A.lift s) ⟨s, hs, rfl⟩
  have hir := A.in_piece hr
  have hjs := A.in_piece hs
  constructor
  · intro h
    rw [h] at hir
    have conn : _root_.IsConnected (A.W (A.idx j) : Set A.Z) := isConnected_iff_connectedSpace.mpr
      (A.connected _)
    exact Quotient.exact (c.injective (hi.trans
      ((ConnectedComponents.coe_eq_coe'.mpr (conn.subset_connectedComponent hjs hir)).trans
        hj.symm)))
  · intro h
    have same := hi.symm.trans ((congrArg c (Quotient.sound h)).trans hj)
    exact uniquePiece (D := D) (v := A.idx i) (w := A.idx j) (z := A.z (A.lift r)) hir
      ((A.clopen _).connectedComponent_subset hjs (ConnectedComponents.coe_eq_coe'.mp same))

/-- Pull the normalization back to an actual open piece. -/
private abbrev nr (v : V) :=
  finite_irreducibleComponents_of_smooth (A.W v).ι A.nz

private def inc (v : V) :
    (A.W v).toScheme.normalizationScheme (A.nr v) ⟶ X.normalizationScheme (nx F) :=
  normalizationSchemeMap (A.W v).ι (A.nr v) A.nz ≫ A.normalIso.inv

private theorem inc_cart (v : V) :
    IsPullback (A.inc v) ((A.W v).toScheme.normalization (A.nr v)) A.lift (A.W v).ι := by
  let u := normalizationSchemeMap (A.W v).ι (A.nr v) A.nz
  have a : IsPullback u ((A.W v).toScheme.normalization (A.nr v))
      (A.Z.normalization A.nz) (A.W v).ι :=
    isPullback_normalizationSchemeMap_of_etale _ _
  have b : IsPullback A.normalIso.inv (A.Z.normalization A.nz) A.lift (𝟙 A.Z) :=
    IsPullback.of_horiz_isIso ⟨by simp [lift]⟩
  have square := a.paste_horiz b
  rw [Category.comp_id] at square
  exact square

private theorem inc_open (v : V) : IsOpenImmersion (A.inc v) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (A.inc_cart v).flip inferInstance

private theorem inc_image (v : V) (r : X.normalizationScheme (nx F)) :
    r ∈ Set.range (A.inc v) ↔ A.lift r ∈ A.W v := by
  have sq := A.inc_cart v
  have hr : Set.range (A.inc v) = Set.range (pullback.fst A.lift (A.W v).ι) := by
    rw [← sq.isoPullback_hom_fst]
    ext s
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨sq.isoPullback.hom b, rfl⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := (Scheme.homeoOfIso sq.isoPullback).surjective b
      exact ⟨a, congrArg (pullback.fst A.lift (A.W v).ι) ha⟩
  rw [hr, Scheme.Pullback.range_fst, Scheme.Opens.range_ι] ; rfl

private theorem inc_point (v : V) (s : (A.W v).toScheme.normalizationScheme (A.nr v)) :
    A.lift (A.inc v s) = ((A.W v).toScheme.normalization (A.nr v) s).val :=
  congrArg (fun t : (A.W v).toScheme.normalizationScheme (A.nr v) ⟶ A.Z => t s)
    (A.inc_cart v).w

/-- Exactly the components indexed by v occur in the normalization of
the corresponding connected piece. -/
private def vertexIn (v : V) (i : {i // A.idx i = v}) :
    irreducibleComponents ((A.W v).toScheme.normalizationScheme (A.nr v)) := by
  let _ := A.inc_open v
  let r := (F.vertices i.val).property.1.nonempty.choose
  have hr := (F.vertices i.val).property.1.nonempty.choose_spec
  refine ⟨A.inc v ⁻¹' (F.vertices i.val).val, preimage_mem_irreducibleComponents
    (F.vertices i.val).property (A.inc v).isOpenEmbedding ⟨r, hr, (A.inc_image v r).mpr ?_⟩⟩
  rw [← i.property]
  exact A.in_piece hr

private theorem vertex_bijective (v : V) : Function.Bijective (A.vertexIn v) := by
  let _ := A.inc_open v
  constructor
  · intro i j h
    obtain ⟨s, hs⟩ := (A.vertexIn v i).property.1.nonempty
    have ht : s ∈ (A.vertexIn v j).val := h ▸ hs
    exact Subtype.ext ((vertex_eq (F := F) (i := i.val) (r := A.inc v s) hs).symm.trans
      (vertex_eq (F := F) (i := j.val) (r := A.inc v s) ht))
  · intro B
    obtain ⟨s, hs⟩ := B.property.1.nonempty
    let i : {i // A.idx i = v} :=
      ⟨F.vertexOf (A.inc v s), (A.idx_iff _ _).mpr ((A.inc_image _ _).mp ⟨s, rfl⟩)⟩
    have ht : s ∈ (A.vertexIn v i).val := vertex_mem (F := F) (A.inc v s)
    exact ⟨i, Subtype.ext ((normalization_component_at _ (A.nr v) _ ht).trans
      (normalization_component_at _ (A.nr v) _ hs).symm)⟩

/-- Pulling a component back through an open immersion containing the
whole component does not change its reduced scheme, hence not its genus. -/
private theorem component_iso {B C : Scheme.{0}} (j : B ⟶ C) [IsOpenImmersion j]
    (R : irreducibleComponents B) (T : irreducibleComponents C)
    (hr : R.val = j ⁻¹' T.val) (ht : T.val ⊆ Set.range j) :
    let D := Scheme.IdealSheafData.vanishingIdeal
      (X := B) ⟨R.val, isClosed_of_mem_irreducibleComponents _ R.property⟩
    let E := Scheme.IdealSheafData.vanishingIdeal
      (X := C) ⟨T.val, isClosed_of_mem_irreducibleComponents _ T.property⟩
    ∃ i : D.subscheme ≅ E.subscheme, i.hom ≫ E.subschemeι = D.subschemeι ≫ j := by
  intro D E
  have hD : E.comap j = D := by
    apply Scheme.IdealSheafData.comap_vanishingIdeal_of_smooth
    exact hr
  rw [← hD]
  have hsurj : Surjective (pullback.snd j E.subschemeι) := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_snd]
    apply Set.eq_univ_of_forall
    intro r
    change E.subschemeι r ∈ Set.range j
    apply ht
    have hr' : E.subschemeι r ∈ Set.range E.subschemeι := ⟨r, rfl⟩
    rwa [show Set.range E.subschemeι = T.val from
      Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _] at hr'
  let _ : IsIso (pullback.snd j E.subschemeι) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hsurj⟩
  let j' := (E.comapIso j).hom ≫ pullback.snd j E.subschemeι
  exact ⟨asIso j', by
    change ((E.comapIso j).hom ≫ pullback.snd _ _) ≫ E.subschemeι = _
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, E.comapIso_hom_fst]⟩

private theorem component_weight (v : V) (i : {i // A.idx i = v}) :
    SplitFibre.componentGenus (A.p v) (by
      let _ := A.locN
      infer_instance) (A.vertexIn v i) = F.graph.weight i.val := by
  let _ := A.inc_open v
  let _ := A.proper
  let _ := F.locallyNoetherian
  let _ : IsFinite (X.normalization (nx F)) := isFinite_normalizationOverField K f
  have sub : (F.vertices i.val).val ⊆ Set.range (A.inc v) := by
    intro r hr
    apply (A.inc_image v r).mpr
    rw [← i.property]
    exact A.in_piece hr
  obtain ⟨j, hj⟩ := component_iso (A.inc v) (A.vertexIn v i) (F.vertices i.val) rfl sub
  have h : A.inc v ≫ X.normalization (nx F) ≫ f =
      (A.W v).toScheme.normalization (A.nr v) ≫ A.p v := by
    rw [← A.lift_over, Category.assoc, A.over, ← Category.assoc, (A.inc_cart v).w,
        Category.assoc]
  unfold SplitFibre.componentGenus
  change _ = F.weight i.val
  unfold FibreNumbering.weight
  refine genus_baseChange K K j.hom _ _ ?_
  rw [show Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) by simp]
  apply IsPullback.of_horiz_isIso
  constructor
  rw [← Category.assoc j.hom, hj, Category.assoc, h, Category.comp_id]

private theorem different_flags {E : Type} {x : E} {T : Type}
    {f : T → E} (u : Fin 2 ≃ {t // f t = x}) : (u 0).val ≠ (u 1).val :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) (u.injective (Subtype.ext h))

/-- Every uncut node gives a singular point on the corresponding open
piece: its two distinct flags have the same image there. -/
private def pointOfEdge (v : V)
    (i : {e // e ∉ Set.range kept ∧ A.idx (F.graph.src e) = v}) :
    FibreNodes (A.p v) := by
  classical
  let e := i.val
  let r (s : Fin 2) := (F.flags e s).val
  let b : (A.W v).toScheme :=
    ⟨A.lift (r 0), (A.idx_iff _ v).mp i.property.2⟩
  have both (s : Fin 2) : A.lift (r s) = b.val := A.uncut_lift e i.property.1 s 0
  refine ⟨b, fun h => ?_⟩
  have liftExists (s : Fin 2) : ∃ t, A.inc v t = r s :=
    (A.inc_image v _).mpr (by rw [both]; exact b.property)
  choose t ht using liftExists
  have above (s : Fin 2) : (A.W v).toScheme.normalization (A.nr v) (t s) = b := by
    apply Subtype.ext
    exact (A.inc_point v (t s)).symm.trans ((congrArg A.lift (ht s)).trans (both s))
  let _ := A.locN
  let _ : IsProper (A.p v) := (A.facts v).proper
  let _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
  have eq : t 0 = t 1 := normalization_injective_over_smooth (A.p v)
    ((above 0).trans (above 1).symm)
    (Scheme.Hom.mem_smoothLocus.mpr (by rw [above]; exact h))
  exact different_flags (F.flags e)
    ((ht 0).symm.trans ((congrArg (A.inc v) eq).trans (ht 1)))

private theorem pointOfEdge_over (v : V)
    (i : {e // e ∉ Set.range kept ∧ A.idx (F.graph.src e) = v}) :
    A.β (A.pointOfEdge v i).val.val = (F.nodes i.val).val :=
  (A.lift_point (F.flags i.val 0).val).trans (F.flags i.val 0).property

/-- Conversely the two flags of a singular point of the piece map to
distinct flags on the original fibre. A cut node cannot occur here,
since the cut is smooth above all retained nodes. -/
private theorem pointOfEdge_bijective (v : V) (R : SplitFibre (A.p v)) :
    Function.Bijective (A.pointOfEdge v) := by
  let _ := A.inc_open v
  constructor
  · intro i j h
    apply Subtype.ext
    apply F.nodes.injective
    apply Subtype.ext
    rw [← A.pointOfEdge_over v i, ← A.pointOfEdge_over v j, h]
  · rintro b
    obtain ⟨d, rfl⟩ := R.nodes.surjective b
    let z := (R.nodes d).val.val
    let r (s : Fin 2) := A.inc v (R.flags d s).val
    have h (s) : A.lift (r s) = z :=
      (A.inc_point v (R.flags d s).val).trans (congrArg Subtype.val (R.flags d s).property)
    have ne : r 0 ≠ r 1 := fun he =>
      different_flags (R.flags d) ((A.inc v).isOpenEmbedding.injective he)
    have both (s) : X.normalization (nx F) (r s) = A.β z :=
      (A.lift_point _).symm.trans (congrArg A.β (h s))
    let _ := A.proper
    let _ := F.locallyNoetherian
    let _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
    have hn : ¬ (f.stalkMap (A.β z)).hom.FormallySmooth := fun hm =>
      ne (normalization_injective_over_smooth f ((both 0).trans (both 1).symm)
        (Scheme.Hom.mem_smoothLocus.mpr (by rw [both]; exact hm)))
    have off (j : E) : A.β z ≠ (F.nodes (kept j)).val := by
      intro he
      exact ne (A.lift_inj ((h 0).trans (h 1).symm)
        (A.smooth _ j ((congrArg A.β (h 0)).trans he)))
    obtain ⟨e, he⟩ := F.nodes.surjective ⟨_, hn⟩
    have hz : (F.nodes e).val = A.β z := congrArg Subtype.val he
    have hl : A.lift (F.flags e 0).val = z :=
      (A.off z _ (hz.symm.trans ((A.lift_point (F.flags e 0).val).trans (F.flags e 0).property).symm)
        off).symm
    have hu : e ∉ Set.range kept := by
      rintro ⟨j, rfl⟩
      exact off j hz.symm
    have hm : A.idx (F.graph.src e) = v :=
      (A.idx_iff (F.flags e 0).val v).mpr (by rw [hl]; exact (R.nodes d).val.property)
    exact ⟨⟨e, hu, hm⟩, Subtype.ext (Subtype.ext hl)⟩

/-- A choice of numbering on a piece, with no stability condition needed. -/
private def number [IsAlgClosed K] (v : V) : SplitFibre (A.p v) := by
  let C := (A.W v).toScheme
  let p := A.p v
  have H := A.facts v
  let _ : IsProper p := H.proper
  let _ : QuasiCompact p :=
    @instQuasiCompactOfUniversallyClosed _ _ p
      (@IsProper.toUniversallyClosed _ _ p H.proper)
  let _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
  let _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
  let ν := C.normalization (finite_irreducibleComponents_of_isCompact C)
  let _ : IsFinite ν := isFinite_normalizationOverField K p
  let _ : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace p
  let _ : CompactSpace (C.normalizationScheme (finite_irreducibleComponents_of_isCompact C)) :=
    QuasiCompact.compactSpace_of_compactSpace ν
  let _ : IsLocallyNoetherian (C.normalizationScheme (finite_irreducibleComponents_of_isCompact C)) :=
    LocallyOfFiniteType.isLocallyNoetherian ν
  let _ : AlgebraicGeometry.IsNoetherian (C.normalizationScheme
      (finite_irreducibleComponents_of_isCompact C)) := {}
  refine SplitFibre.ofFinite (f := p) (inferInstanceAs (IsLocallyNoetherian C))
    (AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian
      (X := C.normalizationScheme (finite_irreducibleComponents_of_isCompact C))).to_subtype
    (finite_nodes p H.relNodal) ?_
  intro q
  let _ : C.Over (Spec (.of K)) := ⟨p⟩
  let _ : LocallyOfFiniteType (C ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType p)
  have hn := (H.nodal q.val (closed_node p H.relNodal q)).resolve_left
    (fun hs => q.property (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap p q.val hs))
  exact encard_normalizationFiber_eq_two_of_isNode H.dimension
    (finite_irreducibleComponents_of_isCompact C) q.val hn

/-- Applying the normalization-sequence genus formula on the connected
piece counts each uncut node once, including nonseparating nodes. -/
private theorem piece_genus [IsAlgClosed K] (v : V) :
    genus (A.p v) + (verticesIn F.graph A.idx v).card =
      (∑ w ∈ verticesIn F.graph A.idx v, F.graph.weight w) +
        (nodesIn F.graph A.idx kept v).card + 1 := by
  let R := A.number v
  let a := R.vertices.trans (Equiv.ofBijective (A.vertexIn v) (A.vertex_bijective v)).symm
  let b := R.nodes.trans (Equiv.ofBijective (A.pointOfEdge v) (A.pointOfEdge_bijective v R)).symm
  let _ : IsProper (A.p v) := (A.facts v).proper
  let _ : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (A.p v).appTop) := (A.facts v).constants
  refine parts_of_graph A.idx kept v R.graph a b ?_ (R.graph_hasGenus_of_nodal
    (A.facts v).dimension (A.facts v).relNodal (A.facts v).nodal)
  intro j
  have hj : A.vertexIn v (a j) = R.vertices j :=
    (Equiv.ofBijective (A.vertexIn v) (A.vertex_bijective v)).apply_symm_apply _
  have h := A.component_weight v (a j)
  rw [hj] at h
  exact h

private def parts [IsAlgClosed K] (h : F.StableOfGenus g) :
    Parts (F.marked h) kept (fun v => genus (A.p v)) :=
  ⟨A.idx, A.idx_onto, A.path, A.piece_genus⟩

private theorem mark_idx (i : Fin n) (v : V) (hv : D.mark i (x default) ∈ D.W v) :
    A.idx (F.leg i) = v := by
  obtain ⟨b, hb, h⟩ := A.marks i
  obtain ⟨r, rfl⟩ := A.lift_surj b
  have he := F.unique_mark_lift i r ((A.lift_point r).symm.trans hb)
  change A.idx (F.vertexOf (F.liftedMark i)) = _
  rw [← he]
  exact (A.idx_iff _ _).mpr (show A.z (A.lift r) ∈ D.W v from h.symm ▸ hv)

private theorem flag_idx (e : E) (v : Fin 2 → V)
    (hv : ∀ s, D.flag e s (x default) ∈ D.W (v s)) :
    (A.idx (F.graph.src (kept e)) = v 0 ∧ A.idx (F.graph.dst (kept e)) = v 1) ∨
    (A.idx (F.graph.src (kept e)) = v 1 ∧ A.idx (F.graph.dst (kept e)) = v 0) := by
  obtain ⟨u, hu⟩ := A.flags e
  have exists_side (s : Fin 2) : ∃ i, A.lift (F.flags (kept e) i).val = u s := by
    obtain ⟨r, hr⟩ := A.lift_surj (u s)
    have ho := (A.lift_point r).symm.trans ((congrArg A.β hr).trans (hu s).1)
    obtain ⟨i, hi⟩ := (F.flags (kept e)).surjective ⟨r, ho⟩
    exact ⟨i, by rw [hi]; exact hr⟩
  choose side hs using exists_side
  have ne : side 0 ≠ side 1 := by
    intro h
    have he := hs 0
    rw [h, hs 1] at he
    exact (by decide : (1 : Fin 2) ≠ 0) (u.injective he)
  have incidence (s : Fin 2) :
      A.idx (F.vertexOf (F.flags (kept e) (side s)).val) = v s := by
    apply (A.idx_iff _ _).mpr
    change A.z (A.lift _) ∈ D.W (v s)
    rw [hs, (hu s).2]
    exact hv s
  have cases' : (side 0 = 0 ∧ side 1 = 1) ∨ (side 0 = 1 ∧ side 1 = 0) := by omega
  have a := incidence 0
  have b := incidence 1
  rcases cases' with ⟨h, j⟩ | ⟨h, j⟩
  · rw [h] at a
    rw [j] at b
    exact Or.inl ⟨a, b⟩
  · rw [h] at a
    rw [j] at b
    exact Or.inr ⟨b, a⟩

end Fibre

variable (D x F)

/-- Shrink once for all genera, marks, and both flags above each cut node.
For *any* nearby geometric point at which the given cuts exhaust the nodes,
the result is a contraction of the original marked graph. -/
theorem exists_open_contracts_of_split_cut [Finite V] [Finite E] [IsAlgClosed K]
    (hF : F.StableOfGenus g) (kept : E ↪ F.graph.Edge) (A : D.Fibre x F kept) :
    ∃ O : Set S, IsOpen O ∧ x default ∈ O ∧
      ∀ {L : Type} [Field L] [IsAlgClosed L] (y : Spec (.of L) ⟶ S), y default ∈ O →
        ∀ {Y : Scheme.{0}} {q : Y ⟶ Spec (.of L)} {m' : Fin n → Y} {b : Fin k → Y}
          (G : FibreNumbering q m' b) (hG : G.StableOfGenus g) (e : E ≃ G.graph.Edge),
          D.Fibre y G e.toEmbedding → (∀ i, kept (e.symm (G.label i)) = F.label i) →
          DeltaGN.Contracts (F.marked hF) (G.marked hG) := by
  classical
  let p := fun v => (D.W v).ι ≫ D.p
  let _ : ∀ v, IsProper (p v) := D.proper
  let _ : ∀ v, Flat (p v) := D.flat
  obtain ⟨U, hU, hx, hg⟩ := exists_open_equal_piece_genera p D.fp x default
  obtain ⟨a₀, U₀, h₀, hx₀, hm⟩ :=
    exists_open_sections_stay_in_pieces D.W D.cover D.mark (x default)
  obtain ⟨a₁, U₁, h₁, hx₁, hf⟩ :=
    exists_open_sections_stay_in_pieces D.W D.cover
      (fun j : E × Fin 2 => D.flag j.1 j.2) (x default)
  refine ⟨U ∩ (U₀ ∩ U₁), hU.inter (h₀.inter h₁), ⟨hx, hx₀, hx₁⟩, ?_⟩
  intro L _ _ y hy Y q m' b G hG e B labels
  refine contracts_of_parts (M := F.marked hF) (H := G.marked hG) (t := e)
    (A.parts hF) (B.parts hG) ?_ ?_ ?_ labels
  · intro v
    let _ := A.isoTop v
    let _ := B.isoTop v
    exact hg v y default hy.1 _ _ _ _ (A.piece_cart v) (B.piece_cart v)
      (A.facts v).dimension.le (B.facts v).dimension.le
      (ConcreteCategory.bijective_of_isIso _) (ConcreteCategory.bijective_of_isIso _)
  · intro i
    exact (A.mark_idx i (a₀ i) (hm _ hx₀ i)).trans
      (B.mark_idx i (a₀ i) (hm _ hy.2.1 i)).symm
  · intro j
    let v := fun s => a₁ (j, s)
    have ha := A.flag_idx j v (fun s => hf _ hx₁ (j, s))
    have hb := B.flag_idx j v (fun s => hf _ hy.2.2 (j, s))
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl ⟨ha.1.trans hb.1.symm, ha.2.trans hb.2.symm⟩
    · exact Or.inr ⟨ha.1.trans hb.2.symm, ha.2.trans hb.1.symm⟩
    · exact Or.inr ⟨ha.1.trans hb.2.symm, ha.2.trans hb.1.symm⟩
    · exact Or.inl ⟨ha.1.trans hb.1.symm, ha.2.trans hb.2.symm⟩

end SplitCutFamily
end Moduli.Curves.PointedBoundary.FibreNumbering

end
