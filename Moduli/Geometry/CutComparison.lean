module

public import Moduli.Geometry.SteinPieces
public import Moduli.Geometry.SplitFlags
import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint
public import Moduli.Geometry.SheetTransport
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Compare two geometric fibres on a fixed persistence locus

The sections to cut have already been selected. They need not account for
all the nodes of the central fibre. We keep the given numbered fibres under
base change. The geometric points can have different fields.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Moduli.CGP Moduli.Curves.LocalBranches Moduli.Curves.PersistentNode
open Moduli.Curves.SheetTransport

namespace Moduli.Curves.PointedBoundary.CutComparison

open FibreNumbering Atlas.CurveModel

/-- A numbered geometric curve, independently of the base used to exhibit it as a fibre. -/
structure Curve (K : Type) [Field K] (g n k : ℕ) where
  Z : Scheme.{0}
  p : Z ⟶ Spec (.of K)
  marks : Fin n → Z
  selected : Fin k → Z
  F : FibreNumbering p marks selected
  stable : F.StableOfGenus g

variable {X S Y : Scheme.{0}} {K : Type} [Field K] {g n k : ℕ} {E V : Type}

abbrev Curve.graph (A : Curve K g n k) := A.F.marked A.stable

structure Placement (A : Curve K g n k) (f : X ⟶ S) (m : Fin n → (S ⟶ X))
    (x : Spec (.of K) ⟶ S) where
  j : A.Z ⟶ X
  cart : IsPullback j A.p f x
  marks : ∀ i, j (A.marks i) = m i (x default)

variable {f : X ⟶ S} {m : Fin n → (S ⟶ X)} {x : Spec (.of K) ⟶ S}
  {A : Curve K g n k}

def Placement.Tracks (P : Placement A f m x) (s : E → (S ⟶ X))
    (keep : E ↪ A.F.graph.Edge) : Prop :=
  ∀ i, P.j (A.F.nodes (keep i)).val = s i (x default)

theorem Placement.over (P : Placement A f m x) (z : A.Z) : f (P.j z) = x default :=
  (congrArg (fun a : A.Z ⟶ S => a z) P.cart.w).trans
    (congrArg (fun b => x b) (Subsingleton.elim _ _))

theorem Placement.centre (P : Placement A f m x) (s : E → (S ⟶ X))
    (hs : ∀ i, s i ≫ f = 𝟙 _) (keep : E ↪ A.F.graph.Edge) (h : P.Tracks s keep)
    (z : A.Z) : P.j z ∈ ⋃ i, Set.range (s i) ↔ ∃ i, (A.F.nodes (keep i)).val = z := by
  constructor
  · intro hz
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.mp hz
    have ht' : t = x default := calc
      t = f (s i t) := (congrArg (fun a : S ⟶ S => a t) (hs i)).symm
      _ = x default := by rw [ht, P.over]
    exact ⟨i, (sectionPoint P.cart (s i) (hs i)).unique (h i) (by rw [← ht, ht'])⟩
  · rintro ⟨i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, x default, (h i).symm⟩

/-- A split presentation of the given cut family. Its conditions concern
schemes, sections and connected curves only. -/
structure Presentation {T : Scheme.{0}} (b : T ⟶ S) (π : Y ⟶ X) (f : X ⟶ S)
    (s : E → (S ⟶ X)) (m : Fin n → (S ⟶ X)) (D : SplitCutFamily T V E n) where
  toCut : D.Y ⟶ Y
  cart : IsPullback toCut D.p (π ≫ f) b
  mark_sec : ∀ i, D.mark i ≫ D.p = 𝟙 _
  mark_over : ∀ i, D.mark i ≫ toCut ≫ π = b ≫ m i
  flag_sec : ∀ e i, D.flag e i ≫ D.p = 𝟙 _
  flag_over : ∀ e i, D.flag e i ≫ toCut ≫ π = b ≫ s e
  separate : ∀ e (t : T), Function.Injective (fun i => D.flag e i t)
  pieces : ∀ {L : Type} [Field L] [IsAlgClosed L] (t : Spec (.of L) ⟶ T)
    {Z : Scheme.{0}} {z : Z ⟶ D.Y} {p : Z ⟶ Spec (.of L)}, IsPullback z p D.p t →
    ∀ v, NumberingFibreFacts ((z ⁻¹ᵁ D.W v).ι ≫ p) (genus ((z ⁻¹ᵁ D.W v).ι ≫ p))

section FromPresentation

variable [IsAlgClosed K] [IsProper f] {π : Y ⟶ X} {U : Closeds X}
    {T : Scheme.{0}} {b : T ⟶ S} {s : E → (S ⟶ X)}
    {D : SplitCutFamily T V E n}

omit [IsAlgClosed K] [IsProper f] in
private theorem sectionLift (P : Placement A f m x) (R : Presentation b π f s m D)
    {t : Spec (.of K) ⟶ T} (ht : t ≫ b = x) {Z : Scheme.{0}}
    {z : Z ⟶ D.Y} {q : Z ⟶ Spec (.of K)} (cart : IsPullback z q D.p t)
    (β : Z ⟶ A.Z) (eq : (z ≫ R.toCut) ≫ π = β ≫ P.j)
    (a : T ⟶ D.Y) (ha : a ≫ D.p = 𝟙 _) (c : S ⟶ X) (hc : c ≫ f = 𝟙 _)
    (fOver : a ≫ R.toCut ≫ π = b ≫ c) (d : A.Z) (hd : P.j d = c (x default)) :
    ∃ u, β u = d ∧ z u = a (t default) := by
  obtain ⟨u, hu, _⟩ := sectionPoint cart a ha
  refine ⟨u, (sectionPoint P.cart c hc).unique ?_ hd, hu⟩
  change (β ≫ P.j) u = _
  rw [← eq, Category.assoc, Scheme.Hom.comp_apply, hu, ← Scheme.Hom.comp_apply a,
    fOver, Scheme.Hom.comp_apply]
  exact congrArg (fun l : Spec (.of K) ⟶ S => c (l default)) ht

/-- The geometric fibre is a base change of the finite map π. No arbitrary
base change theorem for blow-ups is used here. -/
theorem fibreOfPresentation (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    (H : CutFamily f π U) (hsupp : (U : Set X) = ⋃ i, Set.range (s i))
    (hs : ∀ i, s i ≫ f = 𝟙 _) (hm : ∀ i, m i ≫ f = 𝟙 _)
    (P : Placement A f m x) (keep : E ↪ A.F.graph.Edge) (hkeep : P.Tracks s keep)
    (R : Presentation b π f s m D) (t : Spec (.of K) ⟶ T) (ht : t ≫ b = x) :
    Nonempty (D.Fibre t A.F keep) := by
  classical
  let z := pullback.fst D.p t
  let q := pullback.snd D.p t
  have cart : IsPullback z q D.p t := IsPullback.of_hasPullback _ _
  have total := cart.paste_horiz R.cart
  rw [ht] at total
  obtain ⟨β, hβ₁, hβ⟩ :=
    P.cart.exists_lift ((z ≫ R.toCut) ≫ π) q
      ((Category.assoc (z ≫ R.toCut) π f).trans total.w)
  have eq : (z ≫ R.toCut) ≫ π = β ≫ P.j := hβ₁.symm
  have sq : IsPullback (z ≫ R.toCut) β π P.j := by
    apply IsPullback.of_bot _ eq P.cart
    rw [hβ]
    exact total
  have nodes (a : A.Z) : P.j a ∈ U ↔ ∃ i, (A.F.nodes (keep i)).val = a := by
    change P.j a ∈ (U : Set X) ↔ _
    rw [hsupp]
    exact P.centre s hs keep hkeep a
  obtain ⟨fin, bir, _, off, smooth⟩ := compare_cut_fibre hf H P.cart sq hβ
    (fun i => (A.F.nodes (keep i)).val) nodes
  refine ⟨⟨_, z, q, cart, β, hβ, MorphismProperty.of_isPullback (P := @IsProper)
    P.cart (inferInstanceAs (IsProper f)), fin, bir, off, smooth, R.pieces t cart, ?_, ?_⟩⟩
  · intro i
    exact sectionLift P R ht cart β eq _ (R.mark_sec i) _ (hm i) (R.mark_over i) _ (P.marks i)
  · intro e
    choose u hu using fun i => sectionLift P R ht cart β eq _ (R.flag_sec e i) _
      (hs e) (R.flag_over e i) _ (hkeep e)
    refine ⟨⟨u, ?_⟩, hu⟩
    intro i j hij
    apply R.separate e (t default)
    exact (hu i).2.symm.trans ((congrArg (fun a => z a) hij).trans (hu j).2)

end FromPresentation

theorem liftAway {Y X S : Scheme.{0}} (π : Y ⟶ X) (U : X.Opens)
    [IsIso (π ∣_ U)] (m : S ⟶ X) (hm : ∀ t, m t ∈ U) :
    ∃ l : S ⟶ Y, l ≫ π = m := by
  have hr : Set.range m ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t, rfl⟩
    exact hm t
  let a := IsOpenImmersion.lift U.ι m hr
  refine ⟨a ≫ inv (π ∣_ U) ≫ (π ⁻¹ᵁ U).ι, ?_⟩
  rw [Category.assoc, Category.assoc, ← (isPullback_morphismRestrict π U).w,
    IsIso.inv_hom_id_assoc]
  exact IsOpenImmersion.lift_fac _ _ _

private theorem properOfPartition {Z T : Scheme.{0}} (p : Z ⟶ T) [IsProper p]
    {I : Type} (W : I → Z.Opens) (cover : sSup (Set.range W) = ⊤)
    (dis : Pairwise (fun i j => Disjoint (W i) (W j))) (i : I) :
    IsProper ((W i).ι ≫ p) := by
  classical
  have comp : (W i : Set Z)ᶜ = ⋃ j : {j // j ≠ i}, (W j.val : Set Z) := by
    ext z
    constructor
    · intro hn
      have hz : z ∈ sSup (Set.range W) := by rw [cover]; trivial
      rw [sSup_range, Opens.mem_iSup] at hz
      obtain ⟨j, hj⟩ := hz
      exact Set.mem_iUnion.mpr ⟨⟨j, fun e => hn (e ▸ hj)⟩, hj⟩
    · intro hz hi
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
      have h : z ∈ W j.val ⊓ W i := ⟨hj, hi⟩
      rw [(dis j.property).eq_bot] at h
      exact h
  let _ : IsClosedImmersion (W i).ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι, ← isOpen_compl_iff, comp]
    exact isOpen_iUnion fun j => (W j.val).isOpen)
  infer_instance


local instance (priority := 2000) cutProperQuasiSeparated
    {X Y : Scheme.{0}} (p : X ⟶ Y) [hp : IsProper p] :
    QuasiSeparated p :=
  @IsSeparated.instQuasiSeparated _ _ p
    (@IsProper.toIsSeparated _ _ p hp)
local instance (priority := 2000) cutProperQuasiCompact
    {X Y : Scheme.{0}} (p : X ⟶ Y) [hp : IsProper p] :
    QuasiCompact p :=
  @instQuasiCompactOfUniversallyClosed _ _ p
    (@IsProper.toUniversallyClosed _ _ p hp)
/-- Restrict the split Stein cover to precisely the sheets meeting the centre.
The input family is allowed to have disconnected geometric fibres. -/
private theorem splitPartition {Y S B T : Scheme.{0}} (p : Y ⟶ S) [IsProper p]
    (hp : IsAtWorstNodalOfRelativeDimensionOne p) (hc : GeometricallyConnected p.toNormalization)
    (b : B ⟶ S) {r : ℕ} (W : Fin r → (pullback p.fromNormalization b).Opens)
    (cover : sSup (Set.range W) = ⊤) (dis : Pairwise (fun i j => Disjoint (W i) (W j)))
    (cl : ∀ i, IsClosedImmersion ((W i).ι ≫ pullback.snd p.fromNormalization b))
    (x : B) (t : T ⟶ B)
    (act : ∀ z : T, ∀ i,
      t z ∈ Set.range ((W i).ι ≫ pullback.snd p.fromNormalization b) ↔
      x ∈ Set.range ((W i).ι ≫ pullback.snd p.fromNormalization b)) :
    let q := pullback.snd p (t ≫ b)
    ∃ (I : Type) (_ : Finite I) (R : I → (pullback p (t ≫ b)).Opens),
      sSup (Set.range R) = ⊤ ∧ Pairwise (fun i j => Disjoint (R i) (R j)) ∧
      ∀ {L : Type} [Field L] [IsAlgClosed L] (u : Spec (.of L) ⟶ T) {Z : Scheme.{0}}
        {z : Z ⟶ pullback p (t ≫ b)} {h : Z ⟶ Spec (.of L)}, IsPullback z h q u →
        ∀ i, NumberingFibreFacts ((z ⁻¹ᵁ R i).ι ≫ h) (genus ((z ⁻¹ᵁ R i).ι ≫ h)) := by
  let a := pullback.fst p (t ≫ b)
  let q := pullback.snd p (t ≫ b)
  let ν := p.fromNormalization
  let d := pullback.snd ν b
  have w : (a ≫ p.toNormalization) ≫ ν = (q ≫ t) ≫ b := by
    simp only [ν, Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
    exact pullback.condition
  let l := pullback.lift (a ≫ p.toNormalization) (q ≫ t) w
  have hl : l ≫ pullback.fst ν b = a ≫ p.toNormalization := pullback.lift_fst _ _ _
  have hr : l ≫ d = q ≫ t := pullback.lift_snd _ _ _
  let I := {i : Fin r // x ∈ Set.range ((W i).ι ≫ d)}
  let R (i : I) := l ⁻¹ᵁ W i.val
  refine ⟨I, inferInstance, R, ?_, ?_, ?_⟩
  · apply top_unique
    intro z _
    have hz : l z ∈ sSup (Set.range W) := by rw [cover]; trivial
    rw [sSup_range, Opens.mem_iSup] at hz
    obtain ⟨i, hi⟩ := hz
    have mem : x ∈ Set.range ((W i).ι ≫ d) :=
      (act (q z) i).mp ⟨⟨l z, hi⟩, congrArg (fun v : pullback p (t ≫ b) ⟶ B => v z) hr⟩
    rw [sSup_range, Opens.mem_iSup]
    exact ⟨⟨i, mem⟩, hi⟩
  · intro i j ne
    apply disjoint_iff.mpr
    apply bot_unique
    intro z hz
    have h : l z ∈ W i.val ⊓ W j.val := hz
    rw [(dis (fun e => ne (Subtype.ext e))).eq_bot] at h
    exact h
  · intro L _ _ u Z z h cart i
    let _ := cl i.val
    have total := cart.paste_horiz (IsPullback.of_hasPullback p (t ≫ b))
    rw [← Category.assoc u t b] at total
    have left : (z ≫ l) ≫ pullback.fst ν b = (z ≫ a) ≫ p.toNormalization := by
      rw [Category.assoc, hl, Category.assoc]
    have right : (z ≫ l) ≫ d = h ≫ u ≫ t := by
      rw [Category.assoc, hr, ← Category.assoc z q, cart.w, Category.assoc]
    have facts := steinPieceFacts p hp hc b (W i.val) (u ≫ t)
      ((act (u default) i.val).mpr i.property) total (z ≫ l) left right
    rw [Scheme.Hom.comp_preimage] at facts
    exact facts

/-- Split the cut and its flag sections simultaneously. The lifts of marks
use only the isomorphism away from the centre. -/
theorem existsPresentation [IsLocallyNoetherian S] [IsReduced S] [Finite E]
    (f : X ⟶ S) [IsProper f] (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    (s : E → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (U : X.Opens) (sub : (⋃ i, Set.range (s i)) ⊆ (U : Set X))
    (exactNodes : ∀ z ∈ U, z ∈ Set.range (relativeSingularIdeal f).subschemeι ↔
      z ∈ ⋃ i, Set.range (s i))
    (m : Fin n → (S ⟶ X)) (hm : ∀ i, m i ≫ f = 𝟙 _)
    (smooth : ∀ i t, m i t ∉ Set.range (relativeSingularIdeal f).subschemeι)
    (x : S) :
    let π := AlgebraicGeometry.blowUpToBase (sectionCentre f s hs)
    ∃ (T : Scheme.{0}) (b : T ⟶ S), Etale b ∧ x ∈ Set.range b ∧
      ∃ (I : Type) (_ : Finite I) (D : SplitCutFamily T I E n),
        Nonempty (Presentation b π f s m D) := by
  classical
  let C := sectionCentre f s hs
  let π := AlgebraicGeometry.blowUpToBase C
  let p := π ≫ f
  have H : CutFamily f π C.support := sectionBlowup_cutFamily f hf s hs U sub exactNodes
  let _ : IsFinite π := H.finiteMap
  let _ : IsProper p :=
    MorphismProperty.comp_mem (@IsProper) π f
      (@IsProper.instOfIsFinite _ _ π H.finiteMap) ‹IsProper f›
  let _ : Flat p := flat H.nodal.1.1
  let _ : LocallyOfFinitePresentation p := locallyOfFinitePresentation H.nodal.1.1
  let _ : GeometricallyReduced p := geometricallyReduced_of_isAtWorstNodalOfRelativeDimensionOne p H.nodal
  have fp : FinitePresentation p := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨hc, B, r, W, cover, dis, cl, O, ho, hx, act⟩ := exists_stein_sheet_chart p fp x
  let b := B.toBase
  let _ : Etale b := B.etale_toBase
  obtain ⟨T, t, ht, mem, inside, flag, fs, fo, sep⟩ :=
    exists_split_flags f hf s hs U sub exactNodes b B.point O ho hx
  let _ : Etale t := ht
  let c := t ≫ b
  have xmem : x ∈ Set.range c := by
    obtain ⟨v, hv⟩ := mem
    exact ⟨v, (congrArg (fun w => b w) hv).trans B.map_point⟩
  obtain ⟨I, fin, R, cov, dj, facts⟩ := splitPartition p H.nodal hc b W cover dis
    (fun i => (cl i).1) B.point t (fun z => act (t z) (inside ⟨z, rfl⟩))
  let _ : IsIso (π ∣_ C.support.compl) := H.away
  choose a ha using fun i => liftAway π C.support.compl (m i)
    (fun z h => smooth i z (H.nodes _ h))
  have ap (i) : a i ≫ p = 𝟙 _ := by
    change a i ≫ π ≫ f = _
    rw [← Category.assoc, ha, hm]
  let mark (i) := baseSection p c (a i) (ap i)
  let q := pullback.snd p c
  have proper (v : I) : IsProper ((R v).ι ≫ q) := properOfPartition q R cov dj v
  have finiteP (v : I) : FinitePresentation ((R v).ι ≫ q) := by
    let _ := proper v
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  let D : SplitCutFamily T I E n :=
    ⟨_, q, R, cov, dj, proper, fun v => inferInstanceAs (Flat ((R v).ι ≫ q)), finiteP, mark, flag⟩
  refine ⟨T, c, inferInstanceAs (Etale (t ≫ b)), xmem, I, fin, D, ⟨⟨pullback.fst p c,
    IsPullback.of_hasPullback p c, fun i => baseSection_snd p c (a i) (ap i),
    ?_, fs, fo, sep, facts⟩⟩⟩
  intro i
  change baseSection p c (a i) (ap i) ≫ pullback.fst p c ≫ π = c ≫ m i
  rw [← Category.assoc, baseSection_fst, Category.assoc, ha]

/-- An open around a chosen lift of a geometric point descends through an
étale map. The nearby lift has the field of the nearby point. -/
theorem descendOpen {S T : Scheme.{0}} (b : T ⟶ S) [Etale b]
    {x : Spec (.of K) ⟶ S} (t : Spec (.of K) ⟶ T) (ht : t ≫ b = x)
    (O : Set T) (ho : IsOpen O) (mem : t default ∈ O) :
    ∃ D : Set S, IsOpen D ∧ x default ∈ D ∧
      ∀ {L : Type} [Field L] [IsAlgClosed L] (y : Spec (.of L) ⟶ S), y default ∈ D →
        ∃ v : Spec (.of L) ⟶ T, v ≫ b = y ∧ v default ∈ O := by
  let U : T.Opens := ⟨O, ho⟩
  let p := U.ι ≫ b
  let _ : Etale p := inferInstanceAs (Etale (U.ι ≫ b))
  have hp := Etale.iff_flat_and_formallyUnramified.mp ‹Etale p›
  let _ : UniversallyOpen p :=
    @UniversallyOpen.of_flat _ _ p hp.1 hp.2.2
  refine ⟨Set.range p, p.isOpenMap.isOpen_range,
    ⟨⟨t default, mem⟩, congrArg (fun l : Spec (.of K) ⟶ S => l default) ht⟩, ?_⟩
  intro L _ _ y hy
  obtain ⟨a, ha⟩ := lift_geometricPoint_of_mem_range p y hy
  exact ⟨a ≫ U.ι, (Category.assoc _ _ _).trans ha, (a default).property⟩

/-- A single open on the closed persistence locus works whenever the chosen
sections exhaust the nearby nodes and identify the ordered labels. -/
theorem fixedCut [IsLocallyNoetherian S] [IsReduced S] [Finite E] [IsAlgClosed K]
    [IsProper f] (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    (s : E → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (U : X.Opens) (sub : (⋃ i, Set.range (s i)) ⊆ (U : Set X))
    (exactNodes : ∀ z ∈ U, z ∈ Set.range (relativeSingularIdeal f).subschemeι ↔
      z ∈ ⋃ i, Set.range (s i))
    (hm : ∀ i, m i ≫ f = 𝟙 _)
    (smooth : ∀ i t, m i t ∉ Set.range (relativeSingularIdeal f).subschemeι)
    (P : Placement A f m x) (keep : E ↪ A.F.graph.Edge) (hkeep : P.Tracks s keep) :
    ∃ O : Set S, IsOpen O ∧ x default ∈ O ∧
      ∀ {L : Type} [Field L] [IsAlgClosed L] (y : Spec (.of L) ⟶ S), y default ∈ O →
        ∀ (B : Curve L g n k) (Q : Placement B f m y) (e : E ≃ B.F.graph.Edge),
          Q.Tracks s e.toEmbedding → (∀ i, keep (e.symm (B.F.label i)) = A.F.label i) →
          DeltaGN.Contracts A.graph B.graph := by
  let C := sectionCentre f s hs
  have H : CutFamily f (AlgebraicGeometry.blowUpToBase C) C.support :=
    sectionBlowup_cutFamily f hf s hs U sub exactNodes
  have supp : (C.support : Set X) = ⋃ i, Set.range (s i) :=
    (Scheme.IdealSheafData.range_subschemeι C).symm.trans (range_sectionCentre f s hs)
  obtain ⟨T, b, hb, hx, I, fin, D, ⟨R⟩⟩ :=
    existsPresentation f hf s hs U sub exactNodes m hm smooth (x default)
  let _ : Etale b := hb
  let _ : Finite I := fin
  obtain ⟨t, ht⟩ := lift_geometricPoint_of_mem_range b x hx
  obtain ⟨F⟩ := fibreOfPresentation hf H supp hs hm P keep hkeep R t ht
  obtain ⟨W, hw, htW, near⟩ := D.exists_open_contracts_of_split_cut t A.F A.stable keep F
  obtain ⟨O, ho, hxO, lift⟩ := descendOpen b t ht W hw htW
  refine ⟨O, ho, hxO, ?_⟩
  intro L _ _ y hy B Q e he labels
  obtain ⟨v, hv, hvW⟩ := lift y hy
  obtain ⟨G⟩ := fibreOfPresentation hf H supp hs hm Q e.toEmbedding he R v hv
  exact near v hvW B.F B.stable e G labels

end Moduli.Curves.PointedBoundary.CutComparison

end
