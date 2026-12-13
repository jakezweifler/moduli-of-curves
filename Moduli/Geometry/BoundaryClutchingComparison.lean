module

public import Moduli.Geometry.ClutchingConstruction
public import Moduli.Geometry.ClutchingIncidence
public import Moduli.Geometry.ClutchingOverlap

/-!
# The exact-stratum comparison reduced to the pinched families

The family, the ordered tuples, the covering spaces and the two product
projections are fixed constructions. For surjectivity, identifying the
components and their incidence at one lift suffices. For injectivity,
normalizing a tuple only needs to recover a lift up to a marked arrow.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.CGP.DeltaGN.SmoothStrata

namespace Moduli.Curves.PointedBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  {I : Labelsᵒᵖ} {M : DeltaGN.Marked g n I.unop.card}
  {C : A.CurveModel} {h : DeltaGN.StableRange g n}

theorem Atlas.CurveModel.Matched.tupleClass {x y : A.Tuple I} (m : C.Matched h x y) :
    A.tupleClass I x = A.tupleClass I y := by
  obtain ⟨r,hs,ht⟩ := m.overlap
  let π := (coequalizer.π A.sourceMap A.targetMap).app I
  have eq : π (A.sourceMap.app I r) = π (A.targetMap.app I r) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (coequalizer.condition A.sourceMap A.targetMap) I) r
  exact (congrArg (fun z => π z) hs.symm).trans (eq.trans (congrArg (fun z => π z) ht))

namespace StablePinching

variable (F : StablePinching B hZ hC M) (C : A.CurveModel) (h : DeltaGN.StableRange g n)

/-- It suffices to read the weighted, marked incidence at one lift. -/
def ReadsGraph : Prop :=
  ∃ w : (F.lifts C h).space, Nonempty (DeltaGN.Marked.Incidence
    (C.markedGraph h I ((F.lifts C h).value w)) M)

/-- Recover the lift up to an actual comparison on the arrow scheme, for
any numbering and orientation of the normalized components. -/
def Recovers : Prop :=
  ∀ x : A.Tuple I, (C.markedGraph h I x).FullyLabelled →
    DeltaGN.Marked.Splitting (C.markedGraph h I x) M →
    ∃ w : (F.lifts C h).space, C.Matched h x ((F.lifts C h).value w)

/-- Identifying the two families on the product of the vertex arrow schemes
must preserve the ordered sections. This also covers simultaneous identity arrows. -/
def RespectsArrows : Prop :=
  ∀ (z : F.P.arrows.space) (u v : (F.lifts C h).space),
    (F.lifts C h).project u = F.P.arrows.source z →
    (F.lifts C h).project v = F.P.arrows.target z →
    C.Matched h ((F.lifts C h).value u) ((F.lifts C h).value v)

theorem readsGraph_of_all (read : ∀ w : (F.lifts C h).space,
    Nonempty (DeltaGN.Marked.Incidence (C.markedGraph h I ((F.lifts C h).value w)) M)) :
    F.ReadsGraph C h := by
  obtain ⟨w⟩ := F.exists_lift C h (fun i =>
    ((F.P.atlas i).smoothModuli_connected (M.graph.stable_vertex i)).1)
  exact ⟨w,read w⟩

theorem realizes (all : M.FullyLabelled) (read : F.ReadsGraph C h) :
    ∃ x, DeltaGN.SameType (C.markedGraph h I x) M := by
  obtain ⟨w,⟨e⟩⟩ := read
  exact ⟨_,(e.splitting (F.full C h all w) all).sameType⟩

/-- Connectedness of smooth moduli is used at exactly the vertex types.
The invariant takes values in the original boundary coequalizer. -/
theorem same_class (respect : F.RespectsArrows C h) (u v : (F.lifts C h).space) :
    A.tupleClass I ((F.lifts C h).value u) = A.tupleClass I ((F.lifts C h).value v) := by
  have hloc : LocallyConnectedSpace (A.Tuple I) :=
    Atlas.CurveModel.locallyConnected_tuple (A := A) I (C.finite_branchMap h)
  let L := F.lifts C h
  have lc : IsLocallyConstant (A.tupleClass I) :=
    @locallyConstant_components (A.Tuple I) _ _ hloc
      ((coequalizer.π A.sourceMap A.targetMap).app I)
  exact F.P.arrows.constant
    (fun i => (F.P.atlas i).smoothModuli_connected (M.graph.stable_vertex i))
    L.project L.isOpen L.onto (A.tupleClass I ∘ L.value)
    (lc.comp_continuous L.continuous)
    (fun z a b ha hb => (respect z a b ha hb).tupleClass) u v

theorem unique (recover : F.Recovers C h) (respect : F.RespectsArrows C h)
    (x y : A.Tuple I) (hx : (C.markedGraph h I x).FullyLabelled)
    (hy : (C.markedGraph h I y).FullyLabelled)
    (ex : DeltaGN.SameType (C.markedGraph h I x) M)
    (ey : DeltaGN.SameType (C.markedGraph h I y) M) :
    A.tupleClass I x = A.tupleClass I y := by
  obtain ⟨u,hu⟩ := recover x hx (.ofSameType ex)
  obtain ⟨v,hv⟩ := recover y hy (.ofSameType ey)
  exact hu.tupleClass.trans ((F.same_class C h respect u v).trans hv.tupleClass.symm)

end StablePinching

namespace Atlas.CurveModel

variable (C : A.CurveModel) (h : DeltaGN.StableRange g n)

/-- The geometric tasks on the fixed, scheme-theoretic pinchings. -/
def PinchingComparison (I : Labelsᵒᵖ) : Prop :=
  ∀ M : DeltaGN.Marked g n I.unop.card, M.FullyLabelled →
    ∃ F : StablePinching B hZ hC M,
      F.ReadsGraph C h ∧ F.Recovers C h ∧ F.RespectsArrows C h

theorem toDeltaGN_bijective_of_pinchings (I : Labelsᵒᵖ) (pos : 0 < I.unop.card)
    (glue : C.PinchingComparison h I) : Function.Bijective ((C.toDeltaGN h).app I) := by
  have hloc : LocallyConnectedSpace (A.Tuple I) :=
    locallyConnected_tuple (A := A) I (C.finite_branchMap h)
  refine @bijective_of_exact_strata _ (A.Tuple I) _ g n I.unop.card hloc
    (C.markedGraph h I) (A.tupleClass I)
    (tupleClass_surjective A I)
    (fun x y e => congrArg ((coequalizer.π A.sourceMap A.targetMap).app I) e)
    ((C.toDeltaGN h).app I) (A.toDeltaGN_on_tuple C h I)
    (C.dense_fullyLabelled h I pos) ?_ ?_
  · intro M all
    obtain ⟨F,read,_,_⟩ := glue M all
    exact F.realizes C h all read
  · intro x y hx hy e
    obtain ⟨F,_,recover,respect⟩ := glue _ hy
    exact F.unique C h recover respect x y hx hy e (.refl _)

/-- The same morphism of symmetric delta complexes as in BoundaryToDeltaGN.
Only the finitely many potentially nonempty positive levels need clutching. -/
theorem toDeltaGN_isIso_of_pinchings
    (glue : ∀ I : Labelsᵒᵖ, 0 < I.unop.card → I.unop.card + 3 ≤ 3 * g + n →
      C.PinchingComparison h I) : IsIso (C.toDeltaGN h) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro I
  apply (isIso_iff_bijective _).2
  by_cases hz : I.unop.card = 0
  · have eq : I = op (⟨0⟩ : Labels) := by
      apply Opposite.unop_injective
      change I.unop = ⟨0⟩
      exact (show ∀ J : Labels, J.card = 0 → J = ⟨0⟩ from by
        rintro ⟨j⟩ hJ
        exact congrArg Labels.mk hJ) I.unop hz
    rw [eq]
    exact C.toDeltaGN_bijective_augmentation h
  have pos := Nat.pos_of_ne_zero hz
  rcases Nat.lt_or_ge (3 * g + n) (I.unop.card + 3) with hi | hi
  · exact C.toDeltaGN_bijective_above_bound h I hi
  · exact C.toDeltaGN_bijective_of_pinchings h I pos (glue I pos hi)


/-- For injectivity one needs a pinching only for a graph occurring on the
atlas. No identification of the graph of any lift is part of this test. -/
def PinchingRecovery (I : Labelsᵒᵖ) : Prop :=
  ∀ y : A.Tuple I, (C.markedGraph h I y).FullyLabelled →
    ∃ F : StablePinching B hZ hC (C.markedGraph h I y),
      F.Recovers C h ∧ F.RespectsArrows C h

theorem toDeltaGN_injective_of_recovery (I : Labelsᵒᵖ) (pos : 0 < I.unop.card)
    (glue : C.PinchingRecovery h I) : Function.Injective ((C.toDeltaGN h).app I) := by
  have hloc : LocallyConnectedSpace (A.Tuple I) :=
    locallyConnected_tuple (A := A) I (C.finite_branchMap h)
  refine @injective_of_exact_strata _ (A.Tuple I) _ g n I.unop.card hloc
    (C.markedGraph h I) (A.tupleClass I)
    (tupleClass_surjective A I)
    (fun x y e => congrArg ((coequalizer.π A.sourceMap A.targetMap).app I) e)
    ((C.toDeltaGN h).app I) (A.toDeltaGN_on_tuple C h I)
    (C.dense_fullyLabelled h I pos) ?_
  intro x y hx hy e
  obtain ⟨F,recover,respect⟩ := glue y hy
  exact F.unique C h recover respect x y hx hy e (.refl _)

/-- A single fully labelled lift over a rational graph suffices. Only the
underlying incidence, without any vertex genus calculation, is requested. -/
def RationalPinchings : Prop :=
  ∀ G : DeltaGN.StableGraph g n, G.AllWeightsZero → 0 < G.graph.edgeCount →
    let J := op (⟨G.graph.edgeCount⟩ : Labels)
    let N : DeltaGN.Marked g n J.unop.card := ⟨G, Function.Embedding.refl _⟩
    ∃ (F : StablePinching B hZ hC N) (w : (F.lifts (I := J) C h).space),
      let M := C.markedGraph h J ((F.lifts (I := J) C h).value w)
      ∃ v : M.graph.graph.Vertex ≃ G.graph.Vertex,
        (∀ i, v (M.graph.leg i) = G.leg i) ∧
        ∀ i, ∃ σ : Equiv.Perm (Fin 2), ∀ t,
          v (M.graph.flagSlot (M.label i) t).1 = (G.flagSlot i (σ t)).1

theorem toDeltaGN_surjective_of_rational_pinchings (glue : C.RationalPinchings h)
    (I : Labelsᵒᵖ) : Function.Surjective ((C.toDeltaGN h).app I) := by
  apply DeltaGN.surjective_of_zero_weight_graphs (C.toDeltaGN h) _ I
  intro G hG
  by_cases hz : G.graph.edgeCount = 0
  · have onto (k : ℕ) (hk : k = 0) :
        Function.Surjective ((C.toDeltaGN h).app (op ⟨k⟩)) := by
      subst k
      exact (C.toDeltaGN_bijective_augmentation h).2
    exact onto _ hz _
  let J := op (⟨G.graph.edgeCount⟩ : Labels)
  let N : DeltaGN.Marked g n J.unop.card := ⟨G, Function.Embedding.refl _⟩
  have all : N.FullyLabelled := fun i => ⟨i,rfl⟩
  obtain ⟨F,w,v,legs,ends⟩ := glue G hG (Nat.pos_of_ne_zero hz)
  have full := F.full (I := J) C h all w
  let e := DeltaGN.Marked.Incidence.ofAllWeightsZero full all hG v legs ends
  exact ⟨A.tupleClass J ((F.lifts (I := J) C h).value w),
    (A.toDeltaGN_on_tuple C h J _).trans
      (Quot.sound (e.splitting full all).sameType.contracts)⟩

/-- Augmentation and the graph bound leave only the positive levels in
the stable range for the injectivity test. -/
theorem toDeltaGN_isIso_of_rational_and_injective (realize : C.RationalPinchings h)
    (inj : ∀ I : Labelsᵒᵖ, 0 < I.unop.card → I.unop.card + 3 ≤ 3 * g + n →
      Function.Injective ((C.toDeltaGN h).app I)) : IsIso (C.toDeltaGN h) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  rintro ⟨⟨k⟩⟩
  apply (isIso_iff_bijective _).2
  cases k with
  | zero => exact C.toDeltaGN_bijective_augmentation h
  | succ j =>
    let J := op (⟨j+1⟩ : Labels)
    rcases Nat.lt_or_ge (3 * g + n) (J.unop.card + 3) with hi | hi
    · exact C.toDeltaGN_bijective_above_bound h J hi
    exact ⟨inj J (Nat.succ_pos j) hi, C.toDeltaGN_surjective_of_rational_pinchings h realize J⟩

/-- Only rational graphs with at least one edge have to be realized.
Recovery is needed only on graphs that occur in a positive exact stratum. -/
theorem toDeltaGN_isIso_of_rational_pinchings (realize : C.RationalPinchings h)
    (recover : ∀ I : Labelsᵒᵖ, 0 < I.unop.card → I.unop.card + 3 ≤ 3 * g + n →
      C.PinchingRecovery h I) : IsIso (C.toDeltaGN h) := by
  apply C.toDeltaGN_isIso_of_rational_and_injective h realize
  exact fun I pos hi => C.toDeltaGN_injective_of_recovery h I pos (recover I pos hi)

/-- A locally constant invariant on an open cover respects every arrow if
it respects the arrows over a dense set. The two lifts need not be closed
points, and no separatedness hypothesis is imposed on the cover. -/
theorem agree_of_dense_arrows {R T W Y : Type} [TopologicalSpace R]
    [TopologicalSpace T] [TopologicalSpace W] {D : Set R} (dense : Dense D)
    (s t : R → T) (hs : Continuous s) (ht : Continuous t)
    (π : W → T) (ho : IsOpenMap π) (f : W → Y) (lc : IsLocallyConstant f)
    (test : ∀ z ∈ D, ∀ u v, π u = s z → π v = t z → f u = f v)
    (z : R) (u v : W) (hu : π u = s z) (hv : π v = t z) : f u = f v := by
  obtain ⟨U,hU,um,cu⟩ := (IsLocallyConstant.iff_exists_open f).mp lc u
  obtain ⟨V,hV,vm,cv⟩ := (IsLocallyConstant.iff_exists_open f).mp lc v
  obtain ⟨r,hr,⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩⟩ := dense.exists_mem_open
    (((ho U hU).preimage hs).inter ((ho V hV).preimage ht))
    ⟨z,⟨u,um,hu⟩,⟨v,vm,hv⟩⟩
  exact (cu a ha).symm.trans ((test r hr a b ea eb).trans (cv b hb))

/-- Closed tests on the tuple and vertex-arrow schemes are sufficient
when these are Jacobson. The space of lifts need not
itself be Jacobson. -/
def ClosedRecovery (I : Labelsᵒᵖ) : Prop :=
  ∀ y : A.Tuple I, IsClosed ({y} : Set (A.Tuple I)) →
    (C.markedGraph h I y).FullyLabelled →
    ∃ F : StablePinching B hZ hC (C.markedGraph h I y),
      JacobsonSpace F.P.arrows.space ∧
      (∀ x : A.Tuple I, IsClosed ({x} : Set (A.Tuple I)) →
        (C.markedGraph h I x).FullyLabelled →
        DeltaGN.Marked.Splitting (C.markedGraph h I x) (C.markedGraph h I y) →
        ∃ w : (F.lifts C h).space, C.Matched h x ((F.lifts C h).value w)) ∧
      (∀ z : F.P.arrows.space, IsClosed ({z} : Set F.P.arrows.space) →
        ∀ u v : (F.lifts C h).space, (F.lifts C h).project u = F.P.arrows.source z →
          (F.lifts C h).project v = F.P.arrows.target z →
          C.Matched h ((F.lifts C h).value u) ((F.lifts C h).value v))

theorem toDeltaGN_injective_of_closed_pinchings (I : Labelsᵒᵖ) (pos : 0 < I.unop.card)
    [JacobsonSpace (A.Tuple I)] (glue : C.ClosedRecovery h I) :
    Function.Injective ((C.toDeltaGN h).app I) := by
  have hloc : LocallyConnectedSpace (A.Tuple I) :=
    locallyConnected_tuple (A := A) I (C.finite_branchMap h)
  let graph := C.markedGraph h I
  have dense : Dense (Full graph ∩ closedPoints (A.Tuple I)) := by
    intro x
    rw [JacobsonSpace.closure_inter_closedPoints_eq_closure
      (C.isOpen_fullyLabelled h I).isLocallyClosed]
    exact C.dense_fullyLabelled h I pos x
  let p := A.tupleClass I
  have rep (a : A.boundary.obj I) :
      ∃ x, ((graph x).FullyLabelled ∧ IsClosed ({x} : Set (A.Tuple I))) ∧ p x = a := by
    obtain ⟨z,rfl⟩ := tupleClass_surjective A I a
    obtain ⟨x,hx,e⟩ := @representative (A.Tuple I) _ hloc _ dense z
    exact ⟨x,hx,congrArg ((coequalizer.π A.sourceMap A.targetMap).app I) e⟩
  intro a b e
  obtain ⟨x,⟨hx,cx⟩,rfl⟩ := rep a
  obtain ⟨y,⟨hy,cy⟩,rfl⟩ := rep b
  have eq := (A.toDeltaGN_on_tuple C h I x).symm.trans
    (e.trans (A.toDeltaGN_on_tuple C h I y))
  obtain ⟨F,jac,recover,arrows⟩ := glue y cy hy
  obtain ⟨u,hu⟩ := recover x cx hx (.ofSameType ((DeltaGN.cell_eq_iff_sameType hx hy).mp eq))
  obtain ⟨v,hv⟩ := recover y cy hy (.ofSameType (.refl _))
  let L := F.lifts C h
  have lc : IsLocallyConstant p :=
    @locallyConstant_components (A.Tuple I) _ _ hloc
      ((coequalizer.π A.sourceMap A.targetMap).app I)
  have closed : Dense (closedPoints F.P.arrows.space) := by
    intro z
    rw [closure_closedPoints]
    exact Set.mem_univ _
  refine hu.tupleClass.trans (Eq.trans ?_ hv.tupleClass.symm)
  exact F.P.arrows.constant
    (fun i => (F.P.atlas i).smoothModuli_connected ((C.markedGraph h I y).graph.stable_vertex i))
    L.project L.isOpen L.onto (p ∘ L.value) (lc.comp_continuous L.continuous)
    (agree_of_dense_arrows closed _ _ F.P.arrows.source.continuous F.P.arrows.target.continuous
      L.project L.isOpen (p ∘ L.value) (lc.comp_continuous L.continuous)
      (fun z hz a b ha hb => (arrows z hz a b ha hb).tupleClass)) u v

/-- On Jacobson tuple and arrow schemes only closed tests are needed
for injectivity, and only rational graphs are needed for surjectivity. -/
theorem toDeltaGN_isIso_of_closed_pinchings (realize : C.RationalPinchings h)
    (recover : ∀ I : Labelsᵒᵖ, 0 < I.unop.card → I.unop.card + 3 ≤ 3 * g + n →
      JacobsonSpace (A.Tuple I) ∧ C.ClosedRecovery h I) : IsIso (C.toDeltaGN h) := by
  apply C.toDeltaGN_isIso_of_rational_and_injective h realize
  intro I pos hi
  obtain ⟨jac,glue⟩ := recover I pos hi
  exact C.toDeltaGN_injective_of_closed_pinchings h I pos glue

end Atlas.CurveModel
end Moduli.Curves.PointedBoundary
end
