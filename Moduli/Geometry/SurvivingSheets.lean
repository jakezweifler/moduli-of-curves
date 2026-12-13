module

public import Moduli.Geometry.CutComparison

/-!
# Keeping the identities of the nodes

A sheet belongs to the cut exactly when it passes through the nearby point.
On the central fibre it selects a particular edge, even when several parallel
edges or loops occur. This removes any need to extend a permutation of a
subset of the edges.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Moduli.CGP Moduli.CGP.DeltaG Moduli.Curves.LocalBranches
open Moduli.Curves.PersistentNode Moduli.Curves.SheetTransport

namespace Moduli.Curves.PointedBoundary.CutComparison

variable {X S : Scheme.{0}} {K : Type} [Field K] {g n k : ℕ}
    {f : X ⟶ S} {m : Fin n → (S ⟶ X)} {x : Spec (.of K) ⟶ S}
    {A : Curve K g n k}

/-- Split incidence data on the chosen chart, with the map into the curve. -/
structure Sheets (f : X ⟶ S) where
  N : Scheme.{0}
  j : N ⟶ X
  closed : IsClosedImmersion j
  incidence : Set.range j = Set.range (relativeSingularIdeal f).subschemeι
  r : ℕ
  W : Fin r → N.Opens
  cover : sSup (Set.range W) = ⊤
  dis : Pairwise (fun i l => Disjoint (W i) (W l))
  embeds : ∀ i, IsClosedImmersion ((W i).ι ≫ j ≫ f)

/-- Identify the split incidence with the actual node locus after base change. -/
theorem existsSheets (f : X ⟶ S) [IsProper f]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) (x : S) :
    ∃ V : EtaleNeighborhood S x, Nonempty (Sheets (pullback.snd f V.toBase)) := by
  obtain ⟨V, j, hj, left, right, r, W, cover, dis, embeds⟩ := exists_split_node_chart f hf x
  let i := (relativeSingularIdeal f).subschemeι
  let u := V.toBase
  let a := pullback.fst (singularMap f) u
  have sq : IsPullback j a (pullback.fst f u) i := by
    apply IsPullback.of_right _ left (IsPullback.of_hasPullback f u).flip
    rw [right]
    exact (IsPullback.of_hasPullback (singularMap f) u).flip
  refine ⟨V, ⟨⟨_, j, hj, ?_, r, W, cover, dis, embeds⟩⟩⟩
  ext z
  rw [@node_iff_pullback _ _ _ _ f
    (@IsProper.toLocallyOfFiniteType _ _ f ‹IsProper f›)
    _ _ _ (IsPullback.of_hasPullback f u) z]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨a w, congrArg (fun d : pullback (singularMap f) u ⟶ X => d w) sq.w.symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv, _⟩ := Scheme.exists_preimage_of_isPullback sq z w hw.symm
    exact ⟨v, hv⟩

namespace Sheets

variable (D : Sheets f)

abbrev locus (i : Fin D.r) := Set.range ((D.W i).ι ≫ D.j ≫ f)
abbrev image (i : Fin D.r) := Set.range ((D.W i).ι ≫ D.j)

theorem closedLocus (i : Fin D.r) : IsClosed (D.locus i) := by
  let _ := D.embeds i
  exact ((D.W i).ι ≫ D.j ≫ f).isClosedEmbedding.isClosed_range

theorem closedImage [IsSeparated f] (i : Fin D.r) : IsClosed (D.image i) := by
  let l := (D.W i).ι ≫ D.j
  let _ : IsClosedImmersion (l ≫ f) := by
    simpa only [l, Category.assoc] using D.embeds i
  let _ : IsClosedImmersion l := IsClosedImmersion.of_comp l f
  exact l.isClosedEmbedding.isClosed_range

theorem nodeAt [LocallyOfFiniteType f] (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    (P : Placement A f m x) (z : A.Z) :
    ¬ (A.p.stalkMap z).hom.FormallySmooth ↔ P.j z ∈ Set.range D.j := by
  have hp := IsAtWorstNodalOfRelativeDimensionOne.of_isPullback P.cart hf
  let _ : LocallyOfFinitePresentation A.p := locallyOfFinitePresentation hp.1.1
  rw [D.incidence, ← node_iff_pullback P.cart, fibreIdeal_eq A.p hp,
    Scheme.IdealSheafData.range_subschemeι, fibreSingularIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal] ;
    exact not_congr Scheme.Hom.mem_smoothLocus.symm

/-- The same numbered curve over a lift to the closed intersection. Membership
in each sheet is equivalent to equality with its distinguished edge. -/
theorem indexOnIntersection [IsProper f] (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    (P : Placement A f m x) (hm : ∀ i, m i ≫ f = 𝟙 _)
    (J : Finset (Fin D.r)) {T : Scheme.{0}} [IsLocallyNoetherian T]
    (b : T ⟶ S) [IsClosedImmersion b]
    (s : ↥J → (T ⟶ pullback f b)) (hs : ∀ i, s i ≫ pullback.snd f b = 𝟙 _)
    (disj : Pairwise (fun i j => Disjoint (Set.range (s i)) (Set.range (s j))))
    (pt : ∀ i t, pullback.fst f b (s i t) ∈ D.image i.val)
    (t : Spec (.of K) ⟶ T) (ht : t ≫ b = x) :
    ∃ (Q : Placement A (pullback.snd f b) (fun i => baseSection f b (m i) (hm i)) t)
      (keep : ↥J ↪ A.F.graph.Edge), Q.Tracks s keep ∧
      (∀ i : ↥J, ∀ z : A.Z, P.j z ∈ D.image i.val ↔ z = (A.F.nodes (keep i)).val) ∧
      ((∀ i, x default ∈ D.locus i ↔ i ∈ J) → Function.Surjective keep) := by
  let : LocallyOfFiniteType f :=
    @IsProper.toLocallyOfFiniteType _ _ f ‹IsProper f›
  obtain ⟨v, cart, fac⟩ := changeBase P.cart b t ht
  let a := pullback.fst f b
  have hv (z : A.Z) : a (v z) = P.j z := congrArg (fun l : A.Z ⟶ X => l z) fac
  have hbt : b (t default) = x default := congrArg (fun l : Spec (.of K) ⟶ S => l default) ht
  have marks (i) : v (A.marks i) = baseSection f b (m i) (hm i) (t default) := by
    apply a.isClosedEmbedding.injective
    rw [hv, P.marks]
    change m i (x default) = (baseSection f b (m i) (hm i) ≫ pullback.fst f b) (t default)
    rw [baseSection_fst, Scheme.Hom.comp_apply, hbt]
  let Q : Placement A (pullback.snd f b) (fun i => baseSection f b (m i) (hm i)) t :=
    ⟨v, cart, marks⟩
  have onSheet (i : ↥J) (z : A.Z) : v z = s i (t default) ↔ P.j z ∈ D.image i.val := by
    constructor
    · intro h
      rw [← hv, h]
      exact pt i _
    · intro hz
      let _ := D.embeds i.val
      apply a.isClosedEmbedding.injective
      rw [hv]
      apply sameSheet D.j f (D.W i.val) hz (pt i _)
      have hb : (s i ≫ pullback.fst f b) ≫ f = b := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
      exact (P.over z).trans (hbt.symm.trans (congrArg (fun l : T ⟶ S => l (t default)) hb.symm))
  have sing (i : ↥J) (z : A.Z) (hz : v z = s i (t default)) :
      ¬ (A.p.stalkMap z).hom.FormallySmooth := by
    obtain ⟨u, hu⟩ := (onSheet i z).mp hz
    exact (D.nodeAt hf P z).mpr ⟨(D.W i.val).ι u, hu⟩
  obtain ⟨keep, tracks, unique, full⟩ := indexSections cart A.F.nodes s hs disj sing
  refine ⟨Q, keep, tracks, ?_, ?_⟩
  · intro i z
    rw [← onSheet]
    exact ⟨unique i z, fun he => by rw [he]; exact tracks i⟩
  · intro active
    apply full
    intro e
    let z := (A.F.nodes e).val
    obtain ⟨i, hi⟩ := exactSheets D.j f D.W D.cover J (x default) active (P.j z)
      ((D.nodeAt hf P z).mp (A.F.nodes e).property) (P.over z)
    exact ⟨i, (onSheet i z).mpr hi⟩

/-- A nearby label may not switch from one sheet to another. This condition
will be forced by shrinking the pulled-back tuple space. -/
def Compatible (P : Placement A f m x) {L : Type} [Field L] {B : Curve L g n k}
    {y : Spec (.of L) ⟶ S} (Q : Placement B f m y) : Prop :=
  ∀ i j, Q.j (B.selected i) ∈ D.image j → P.j (A.selected i) ∈ D.image j

/-- The comparison when the nearby active set is specified exactly. -/
theorem onePattern [IsLocallyNoetherian S] [IsProper f] [IsAlgClosed K]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) (P : Placement A f m x)
    (hm : ∀ i, m i ≫ f = 𝟙 _)
    (smooth : ∀ i z, m i z ∉ Set.range (relativeSingularIdeal f).subschemeι)
    (J : Finset (Fin D.r)) (through : ∀ i ∈ J, x default ∈ D.locus i) :
    ∃ O : Set S, IsOpen O ∧ x default ∈ O ∧
      ∀ {L : Type} [Field L] [IsAlgClosed L] (y : Spec (.of L) ⟶ S), y default ∈ O →
        (∀ i, y default ∈ D.locus i ↔ i ∈ J) →
        ∀ (B : Curve L g n k) (Q : Placement B f m y), D.Compatible P Q →
          DeltaGN.Contracts A.graph B.graph := by
  classical
  let _ : IsClosedImmersion D.j := D.closed
  let Z := sheetIntersection (D.j ≫ f) D.W D.embeds J
  let C := Scheme.IdealSheafData.vanishingIdeal Z
  let b := C.subschemeι
  let _ : IsLocallyNoetherian C.subscheme := LocallyOfFiniteType.isLocallyNoetherian b
  let _ : IsReduced C.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal Z
  have rb : Set.range b = (Z : Set S) := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Z
  have mem : x default ∈ Set.range b := by
    rw [rb]
    exact Set.mem_iInter.mpr fun i => through i.val i.property
  obtain ⟨t, ht, _⟩ := lift_fieldPoint b x mem
  obtain ⟨s, U, hs, disj, sub, exactU, pts⟩ :=
    exists_open_with_exact_node_sections_and_points D.j f D.W D.cover D.embeds D.dis J
  have pt (i : ↥J) (z : C.subscheme) : pullback.fst f b (s i z) ∈ D.image i.val := by
    obtain ⟨u, hu⟩ := pts i z
    exact ⟨u, hu.symm⟩
  obtain ⟨P', keep, tracks, which, _⟩ :=
    D.indexOnIntersection hf P hm J b s hs disj pt t ht
  let f' := pullback.snd f b
  have hf' := IsAtWorstNodalOfRelativeDimensionOne.of_isPullback
    (IsPullback.of_hasPullback f b) hf
  have exactNodes (z : ↥(pullback f b : Scheme.{0})) (hz : z ∈ U) :
      z ∈ Set.range (relativeSingularIdeal f').subschemeι ↔ z ∈ ⋃ i, Set.range (s i) := by
    rw [node_iff_pullback (IsPullback.of_hasPullback f b), ← D.incidence]
    exact exactU z hz
  have ms (i) (z : C.subscheme) :
      baseSection f b (m i) (hm i) z ∉ Set.range (relativeSingularIdeal f').subschemeι := by
    rw [node_iff_pullback (IsPullback.of_hasPullback f b),
      ← Scheme.Hom.comp_apply (baseSection f b (m i) (hm i)), baseSection_fst]
    exact smooth i _
  obtain ⟨B₀, ho, hx, near⟩ := fixedCut hf' s hs U sub exactNodes
    (fun i => baseSection_snd f b (m i) (hm i)) ms P' keep tracks
  obtain ⟨O, hO, htx, back⟩ := ambientOpen b B₀ ho (t default) hx
  have hcenter : x default ∈ O := by
    rw [← ht]
    exact htx
  refine ⟨O, hO, hcenter, ?_⟩
  intro L _ _ y hy active B Q compat
  have atY : y default ∈ Set.range b := by
    rw [rb]
    exact Set.mem_iInter.mpr fun i => (active i.val).mpr i.property
  obtain ⟨u, hu, _⟩ := lift_fieldPoint b y atY
  have huO : u default ∈ B₀ := back _ (by
    change (u ≫ b) default ∈ O
    rw [hu]
    exact hy)
  obtain ⟨Q', idx, hidx, nearby, full⟩ :=
    D.indexOnIntersection hf Q hm J b s hs disj pt u hu
  let e : ↥J ≃ B.F.graph.Edge := Equiv.ofBijective idx ⟨idx.injective, full active⟩
  apply near u huO B Q' e hidx
  intro i
  let a := e.symm (B.F.label i)
  have hval : idx a = B.F.label i := e.apply_symm_apply _
  have hy' : Q.j (B.selected i) ∈ D.image a.val := by
    apply (nearby a _).mpr
    rw [hval, B.F.selected_eq]
  have hx' := (which a _).mp (compat i a.val hy')
  apply A.F.nodes.injective
  exact Subtype.ext (hx'.symm.trans (A.F.selected_eq i).symm)

/-- Intersect the relative comparisons for all possible surviving sets. -/
theorem near [IsLocallyNoetherian S] [IsProper f] [IsAlgClosed K]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) (P : Placement A f m x)
    (hm : ∀ i, m i ≫ f = 𝟙 _)
    (smooth : ∀ i z, m i z ∉ Set.range (relativeSingularIdeal f).subschemeι) :
    ∃ O : Set S, IsOpen O ∧ x default ∈ O ∧
      ∀ {L : Type} [Field L] [IsAlgClosed L] (y : Spec (.of L) ⟶ S), y default ∈ O →
        ∀ (B : Curve L g n k) (Q : Placement B f m y), D.Compatible P Q →
          DeltaGN.Contracts A.graph B.graph := by
  let Good (z : S) := ∀ {L : Type} [Field L] [IsAlgClosed L] (y : Spec (.of L) ⟶ S),
    y default = z → ∀ (B : Curve L g n k) (Q : Placement B f m y),
      D.Compatible P Q → DeltaGN.Contracts A.graph B.graph
  have one (J : Finset (Fin D.r)) (hj : ∀ i ∈ J, x default ∈ D.locus i) :
      ∃ O : Set S, IsOpen O ∧ x default ∈ O ∧
        ∀ z ∈ O, (∀ i, z ∈ D.locus i ↔ i ∈ J) → Good z := by
    obtain ⟨O, ho, hx, useO⟩ := D.onePattern hf P hm smooth J hj
    refine ⟨O, ho, hx, ?_⟩
    intro z hz active L _ _ y he B Q compat
    subst z
    exact useO y hz active B Q compat
  obtain ⟨O, ho, hx, useO⟩ := openBySurvivingSet D.locus D.closedLocus (x default) Good one
  refine ⟨O, ho, hx, ?_⟩
  intro L _ _ y hy B Q compat
  exact useO _ hy y rfl B Q compat

end Sheets
end Moduli.Curves.PointedBoundary.CutComparison

end
