module

public import Moduli.Geometry.BoundaryClutchingComparison
public import Moduli.Geometry.ClutchingRationalComponents
public import Moduli.Geometry.ClutchingRationalLift
public import Moduli.Geometry.ClutchingRationalPoint
import Mathlib.Tactic.FinCases

/-!
# Incidence and realization of zero-weight graphs

At a geometric lift the normalization is the disjoint union of the vertex
curves. Its marked sections give distinct points indexed by slots. At a
node the two slots may come in either order, including at a self-node.
No ordering is assumed to agree with the numbering chosen by the atlas.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.LocalBranches

namespace Moduli.Curves.PointedBoundary

namespace FibreNumbering

variable {K : Type} [Field K] {Y : Scheme.{0}} {p : Y ⟶ Spec (.of K)}
  {g n k : ℕ} {marks : Fin n → Y} {selected : Fin k → Y}
  (F : FibreNumbering p marks selected)

private theorem numbered_flag (hs : F.StableOfGenus g) (i : Fin k) (t : Fin 2) :
    ((F.marked hs).graph.flagSlot (F.label i) t).1 =
      F.vertexOf (F.flags (F.label i) t).val := by
  fin_cases t <;> rfl

/-- Extract the unordered incidences from distinct points of the normalization.
The component equivalence must record the component containing each point. -/
theorem read_slots (hs : F.StableOfGenus g) (M : DeltaGN.Marked g n k)
    (v : M.graph.graph.Vertex ≃ ↥(irreducibleComponents
      (Y.normalizationScheme (@finite_irreducibleComponents_of_isCompact Y F.locallyNoetherian))))
    (z : M.graph.Slot → Y.normalizationScheme
      (@finite_irreducibleComponents_of_isCompact Y F.locallyNoetherian))
    (inj : Function.Injective z)
    (occurs : ∀ i, z i ∈ (v i.1).val)
    (legs : ∀ i, Y.normalization (@finite_irreducibleComponents_of_isCompact Y
      F.locallyNoetherian) (z (M.graph.legSlot i)) = marks i)
    (ends : ∀ i t, Y.normalization (@finite_irreducibleComponents_of_isCompact Y
      F.locallyNoetherian) (z (M.graph.flagSlot (M.label i) t)) = selected i) :
    ∃ w : (F.marked hs).graph.graph.Vertex ≃ M.graph.graph.Vertex,
      (∀ i, w ((F.marked hs).graph.leg i) = M.graph.leg i) ∧
      ∀ i, ∃ σ : Equiv.Perm (Fin 2), ∀ t,
        w ((F.marked hs).graph.flagSlot ((F.marked hs).label i) t).1 =
          (M.graph.flagSlot (M.label i) (σ t)).1 := by
  let w := F.vertices.trans v.symm
  have atSlot (i : M.graph.Slot) : w (F.vertexOf (z i)) = i.1 := by
    change v.symm (F.vertices (F.vertices.symm _)) = _
    rw [Equiv.apply_symm_apply]
    apply v.symm_apply_eq.mpr
    exact Subtype.ext (normalization_component_at Y _ (v i.1) (occurs i)).symm
  refine ⟨w,?_,?_⟩
  · intro i
    change w (F.vertexOf (F.liftedMark i)) = M.graph.leg i
    rw [← F.unique_mark_lift i _ (legs i)]
    exact atSlot (M.graph.legSlot i)
  intro i
  let flag := F.flags (F.label i)
  let index (t : Fin 2) := flag.symm
    ⟨z (M.graph.flagSlot (M.label i) t), (ends i t).trans (F.selected_eq i).symm⟩
  have ident (t : Fin 2) : (flag (index t)).val = z (M.graph.flagSlot (M.label i) t) := by
    simp only [index, Equiv.apply_symm_apply]
  have injIndex : Function.Injective index := by
    intro a b hab
    have eq := (ident a).symm.trans ((congrArg (fun l => (flag l).val) hab).trans (ident b))
    exact (M.graph.flagSlot_inj.mp (inj eq)).2
  let τ : Equiv.Perm (Fin 2) :=
    Equiv.ofBijective index ⟨injIndex,Finite.surjective_of_injective injIndex⟩
  refine ⟨τ.symm, ?_⟩
  intro t
  have hi : index (τ.symm t) = t := τ.apply_symm_apply t
  have hflag := ident (τ.symm t)
  rw [hi] at hflag
  change w ((F.marked hs).graph.flagSlot (F.label i) t).1 = _
  rw [F.numbered_flag hs i t]
  exact (congrArg (fun a => w (F.vertexOf a)) hflag).trans (atSlot _)

end FibreNumbering

namespace VertexModels

open Moduli.Curves.Clutching

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n k : ℕ}
  {M : DeltaGN.Marked g n k} (P : VertexModels B hZ hC M.graph)
  {K : Type} [Field K] {Y : Scheme.{0}} {p : Y ⟶ Spec (.of K)}

set_option maxHeartbeats 2000000 in
/-- Read an arbitrary numbering of a field fibre of the pinched family.
The vertex points are obtained from the actual sections in the coproduct. -/
theorem fibre_incidence (a : P.components.AffinePairs)
    {j : Y ⟶ P.components.curve a} {b : Spec (.of K) ⟶ P.product}
    (sq : IsPullback j p (P.family a) b)
    (m : Fin n → (Spec (.of K) ⟶ Y)) (s : Fin k → (Spec (.of K) ⟶ Y))
    (hm : ∀ i, m i ≫ p = 𝟙 _) (hs : ∀ i, s i ≫ p = 𝟙 _)
    (mj : ∀ i, m i ≫ j = b ≫ P.components.gluedMark a i)
    (sj : ∀ i, s i ≫ j = b ≫ P.components.node a (M.label i))
    (F : FibreNumbering p (fun i => m i default) (fun i => s i default))
    (stable : F.StableOfGenus g) :
    ∃ v : (F.marked stable).graph.graph.Vertex ≃ M.graph.graph.Vertex,
      (∀ i, v ((F.marked stable).graph.leg i) = M.graph.leg i) ∧
      ∀ i, ∃ σ : Equiv.Perm (Fin 2), ∀ t,
        v ((F.marked stable).graph.flagSlot ((F.marked stable).label i) t).1 =
          (M.graph.flagSlot (M.label i) (σ t)).1 := by
  let _ := F.locallyNoetherian
  let ν := Y.normalization (finite_irreducibleComponents_of_isCompact Y)
  let D := P.components.baseChange b
  obtain ⟨e,v,hj,hp,hrange⟩ := P.normalized_components a sq
  change (e.hom ≫ ν) ≫ j = P.components.mapTotal b ≫ P.components.glue a at hj
  change (e.hom ≫ ν) ≫ p = D.projection at hp
  let z (i : M.graph.Slot) := e.hom (D.slot i default)
  have inj : Function.Injective z :=
    (Scheme.homeoOfIso e).injective.comp (D.slot_injective default)
  have atPart (i : M.graph.Slot) : z i ∈ (v i.1).val := by
    rw [← hrange]
    exact ⟨D.mark i.1 i.2 default,rfl⟩
  have project (i : M.graph.Slot) (u : Spec (.of K) ⟶ Y) (hu : u ≫ p = 𝟙 _)
      (eq : u ≫ j = b ≫ P.components.slot i ≫ P.components.glue a) :
      ν (z i) = u default := by
    have fac : D.slot i ≫ e.hom ≫ ν = u := by
      apply sq.hom_ext
      · rw [Category.assoc, hj, ← Category.assoc,
          P.components.slot_mapTotal b i, Category.assoc, eq]
      · rw [Category.assoc, hp, D.slot_over, hu]
    exact congrArg (fun f : Spec (.of K) ⟶ Y => f default) fac
  apply F.read_slots stable M v z inj atPart
  · intro i
    exact project _ (m i) (hm i) (mj i)
  · intro i t
    apply project _ (s i) (hs i)
    exact (sj i).trans (whisker_eq b (P.components.flag_node a (M.label i) t).symm)

end VertexModels

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}

namespace StablePinching

variable {I : Labelsᵒᵖ} {M : DeltaGN.Marked g n I.unop.card}
  (F : StablePinching B hZ hC M) (C : A.CurveModel) (h : DeltaGN.StableRange g n)

set_option maxHeartbeats 2400000 in
/-- A lift of the stable pinching has the prescribed legs and incidences.
The statement also permits a partial selection of nodes. -/
theorem lift_incidence
    (ft : ∀ i, LocallyOfFiniteType (F.P.atlas i).groupoid.objects.hom)
    (w : (F.lifts C h).space) :
    let N := C.markedGraph h I ((F.lifts C h).value w)
    ∃ v : N.graph.graph.Vertex ≃ M.graph.graph.Vertex,
      (∀ i, v (N.graph.leg i) = M.graph.leg i) ∧
      ∀ i, ∃ σ : Equiv.Perm (Fin 2), ∀ t,
        v (N.graph.flagSlot (N.label i) t).1 = (M.graph.flagSlot (M.label i) (σ t)).1 := by
  let x := (F.lifts C h).value w
  let N := C.nodeNormalization h
  obtain ⟨b,j,sq,marks,nodes⟩ := F.lift_fibre C h ft w
  let R := C.exists_stableNumbering h I x
  exact F.P.fibre_incidence (M := M) F.Q.affine sq
    (C.fibreMark x) (C.fibreNode N x) (C.fibreMark_over x)
    (C.fibreNode_over N x) marks nodes (Classical.choose R) (Classical.choose_spec R)

/-- In particular a fully selected rational pinching realizes its graph.
The weights are forced by the genus and the vertex and edge counts. -/
theorem readsGraph_of_zero
    (ft : ∀ i, LocallyOfFiniteType (F.P.atlas i).groupoid.objects.hom)
    (all : M.FullyLabelled) (zero : M.graph.AllWeightsZero) : F.ReadsGraph C h := by
  obtain ⟨w⟩ := F.exists_lift C h (fun i =>
    (F.P.model i).smooth_open_nonempty_of_genus_zero (M.graph.stable_vertex i) (zero i))
  refine ⟨w, ?_⟩
  obtain ⟨v,legs,ends⟩ := F.lift_incidence C h ft w
  exact ⟨DeltaGN.Marked.Incidence.ofAllWeightsZero
    (F.full C h all w) all zero v legs ends⟩

end StablePinching

namespace Atlas.CurveModel

variable (C : A.CurveModel) (h : DeltaGN.StableRange g n)

/-- Construct the labelled rational lifts from the underlying stable
pinchings. The existence hypothesis contains no lift or incidence test. -/
theorem rationalPinchings_of_stable
    (provide : ∀ G : DeltaGN.StableGraph g n, G.AllWeightsZero → 0 < G.graph.edgeCount →
      ∃ F : StablePinching B hZ hC
        (⟨G, Function.Embedding.refl _⟩ : DeltaGN.Marked g n G.graph.edgeCount),
        ∀ i, LocallyOfFiniteType (F.P.atlas i).groupoid.objects.hom) :
    C.RationalPinchings h := by
  intro G zero pos
  let J := op (⟨G.graph.edgeCount⟩ : Labels)
  let N : DeltaGN.Marked g n J.unop.card := ⟨G, Function.Embedding.refl _⟩
  obtain ⟨F,ft⟩ := provide G zero pos
  obtain ⟨w⟩ := F.exists_lift (I := J) C h (fun i =>
    (F.P.model i).smooth_open_nonempty_of_genus_zero (N.graph.stable_vertex i) (zero i))
  exact ⟨F,w,F.lift_incidence (I := J) C h ft w⟩

end Atlas.CurveModel
end Moduli.Curves.PointedBoundary

end
