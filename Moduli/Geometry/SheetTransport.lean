module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Data.Finset.Powerset

/-!
# The topology of an exact set of persistent nodes

First work on the closed locus where all the sheets in J survive. Only
when applying the comparison do we require that exactly J survive.
No constructibility of the chosen numberings is needed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Moduli.Curves.SheetTransport

/-- For the labels one uses one closed condition for each (label, sheet) pair. -/
theorem shrinkIncidences {T I : Type*} [TopologicalSpace T] [Finite I]
    (D : I → Set T) (closed : ∀ i, IsClosed (D i)) (x : T) :
    ∃ O : Set T, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, ∀ i, y ∈ D i → x ∈ D i := by
  classical
  let B := {i : I // x ∉ D i}
  refine ⟨⋂ i : B, (D i.val)ᶜ, isOpen_iInter_of_finite (fun i => (closed i.val).isOpen_compl),
    Set.mem_iInter.mpr (fun i => i.property), ?_⟩
  intro y hy i hi
  by_contra hx
  exact (Set.mem_iInter.mp hy (⟨i, hx⟩ : B)) hi

/-- Combine the neighbourhoods for the finitely many possible sets of
surviving sheets. The premise is needed only when all of J pass through x. -/
theorem openBySurvivingSet {T : Type*} [TopologicalSpace T] {r : ℕ}
    (D : Fin r → Set T) (closed : ∀ i, IsClosed (D i)) (x : T) (P : T → Prop)
    (one : ∀ J : Finset (Fin r), (∀ i ∈ J, x ∈ D i) →
      ∃ O : Set T, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, (∀ i, y ∈ D i ↔ i ∈ J) → P y) :
    ∃ O : Set T, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, P y := by
  classical
  obtain ⟨B, hB, hx, hb⟩ := shrinkIncidences D closed x
  let Cases := {J : Finset (Fin r) // ∀ i ∈ J, x ∈ D i}
  choose O ho using fun J : Cases => one J.val J.property
  refine ⟨B ∩ ⋂ J, O J, hB.inter (isOpen_iInter_of_finite fun J => (ho J).1),
    ⟨hx, Set.mem_iInter.mpr fun J => (ho J).2.1⟩, ?_⟩
  intro y hy
  let A := Finset.univ.filter fun i => y ∈ D i
  have eqA (i) : y ∈ D i ↔ i ∈ A := by simp [A]
  let J : Cases := ⟨A, fun i hi => hb y hy.1 i ((eqA i).mpr hi)⟩
  exact (ho J).2.2 y (Set.mem_iInter.mp hy.2 J) eqA

theorem ambientOpen {S T : Scheme.{0}} (b : T ⟶ S) [IsClosedImmersion b]
    (O : Set T) (ho : IsOpen O) (x : T) (hx : x ∈ O) :
    ∃ W : Set S, IsOpen W ∧ b x ∈ W ∧ ∀ y, b y ∈ W → y ∈ O := by
  have hc := b.isClosedEmbedding.isClosedMap Oᶜ ho.isClosed_compl
  refine ⟨(b '' Oᶜ)ᶜ, hc.isOpen_compl, ?_, ?_⟩
  · rintro ⟨z, hz, he⟩
    exact hz (b.isClosedEmbedding.injective he ▸ hx)
  · intro y hy
    by_contra hn
    exact hy ⟨y, hn, rfl⟩

/-- Base-changing a section to a field gives a unique point over its image.
The point map to a fibre product need not be injective in general. -/
theorem sectionPoint {X S A : Scheme.{0}} {K : Type} [Field K]
    {f : X ⟶ S} {x : Spec (.of K) ⟶ S} {q : A ⟶ X} {g : A ⟶ Spec (.of K)}
    (cart : IsPullback q g f x) (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) :
    ∃! z : A, q z = s (x default) := by
  let t := cart.lift (x ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have tq : t ≫ q = x ≫ s := cart.lift_fst _ _ _
  have tg : t ≫ g = 𝟙 _ := cart.lift_snd _ _ _
  have top : IsPullback x t s q := by
    apply IsPullback.of_bot _ tq.symm cart
    rw [tg, hs]
    exact IsPullback.id_vert x
  refine ⟨t default, congrArg (fun u : Spec (.of K) ⟶ X => u default) tq, ?_⟩
  intro z hz
  obtain ⟨a, _, ha⟩ := Scheme.exists_preimage_of_isPullback top (x default) z hz.symm
  exact ha.symm.trans (congrArg (fun u => t u) (Subsingleton.elim _ _))

/-- Keep the numbered fibre and its projection under a change of base. -/
theorem changeBase {A X S T P : Scheme.{0}} {u : A ⟶ X} {f : X ⟶ S}
    {g : A ⟶ P} {x : P ⟶ S} (cart : IsPullback u g f x)
    (b : T ⟶ S) (t : P ⟶ T) (ht : t ≫ b = x) :
    ∃ v : A ⟶ pullback f b, IsPullback v g (pullback.snd f b) t ∧
      v ≫ pullback.fst f b = u := by
  let v := pullback.lift u (g ≫ t) (cart.w.trans (by rw [Category.assoc, ht]))
  have e : v ≫ pullback.fst f b = u := pullback.lift_fst _ _ _
  refine ⟨v, ?_, e⟩
  apply IsPullback.of_right _ (show v ≫ pullback.snd f b = g ≫ t from
    pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f b)
  rw [e, ht]
  exact cart

def baseSection {X S T : Scheme.{0}} (f : X ⟶ S) (b : T ⟶ S)
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) : T ⟶ pullback f b :=
  pullback.lift (b ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

theorem baseSection_fst {X S T : Scheme.{0}} (f : X ⟶ S) (b : T ⟶ S)
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) :
    baseSection f b s hs ≫ pullback.fst f b = b ≫ s := pullback.lift_fst _ _ _

theorem baseSection_snd {X S T : Scheme.{0}} (f : X ⟶ S) (b : T ⟶ S)
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) :
    baseSection f b s hs ≫ pullback.snd f b = 𝟙 _ := pullback.lift_snd _ _ _

/-- Index the section points by their actual edges. On a fibre where the
sections exhaust the nodes this injection is a bijection. -/
theorem indexSections {X S A : Scheme.{0}} {K : Type} [Field K]
    {f : X ⟶ S} {x : Spec (.of K) ⟶ S} {q : A ⟶ X} {g : A ⟶ Spec (.of K)}
    (cart : IsPullback q g f x) {E I : Type} {P : A → Prop}
    (nodes : E ≃ {z : A // P z}) (s : I → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (disj : Pairwise (fun i j => Disjoint (Set.range (s i)) (Set.range (s j))))
    (singular : ∀ i z, q z = s i (x default) → P z) :
    ∃ keep : I ↪ E, (∀ i, q (nodes (keep i)).val = s i (x default)) ∧
      (∀ i z, q z = s i (x default) → z = (nodes (keep i)).val) ∧
      ((∀ e, ∃ i, q (nodes e).val = s i (x default)) → Function.Surjective keep) := by
  classical
  choose z hz using fun i => (sectionPoint cart (s i) (hs i)).exists
  let e (i) := nodes.symm ⟨z i, singular i _ (hz i)⟩
  have pe (i) : (nodes (e i)).val = z i := congrArg Subtype.val (nodes.apply_symm_apply _)
  have mapped (i) : q (nodes (e i)).val = s i (x default) := by rw [pe, hz]
  have inj : Function.Injective e := by
    intro i j hij
    by_contra ne
    apply Set.disjoint_left.mp (disj ne) (show s i (x default) ∈ Set.range (s i) from ⟨_, rfl⟩)
    exact ⟨x default, (mapped j).symm.trans (by rw [← hij, mapped])⟩
  have unique (i) (a : A) (ha : q a = s i (x default)) : a = (nodes (e i)).val :=
    (sectionPoint cart (s i) (hs i)).unique ha (mapped i)
  refine ⟨⟨e, inj⟩, mapped, unique, ?_⟩
  intro full j
  obtain ⟨i, hi⟩ := full j
  exact ⟨i, nodes.injective (Subtype.ext (unique i _ hi).symm)⟩

theorem sameSheet {X S N : Scheme.{0}} (j : N ⟶ X) (f : X ⟶ S)
    (W : N.Opens) [IsClosedImmersion (W.ι ≫ j ≫ f)]
    {x y : X} (hx : x ∈ Set.range (W.ι ≫ j)) (hy : y ∈ Set.range (W.ι ≫ j))
    (hxy : f x = f y) : x = y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact congrArg (fun z => (W.ι ≫ j) z) ((W.ι ≫ j ≫ f).isClosedEmbedding.injective hxy)

theorem exactSheets {X S N : Scheme.{0}} (j : N ⟶ X) (f : X ⟶ S)
    {r : ℕ} (W : Fin r → N.Opens) (cover : sSup (Set.range W) = ⊤)
    (J : Finset (Fin r)) (y : S)
    (active : ∀ i, y ∈ Set.range ((W i).ι ≫ j ≫ f) ↔ i ∈ J)
    (z : X) (hz : z ∈ Set.range j) (hy : f z = y) :
    ∃ a : ↥J, z ∈ Set.range ((W a.val).ι ≫ j) := by
  obtain ⟨p, rfl⟩ := hz
  have hp : p ∈ sSup (Set.range W) := by rw [cover]; trivial
  rw [sSup_range, Opens.mem_iSup] at hp
  obtain ⟨i, hi⟩ := hp
  let u : (W i).toScheme := ⟨p, hi⟩
  exact ⟨⟨i, (active i).mp ⟨u, hy⟩⟩, u, rfl⟩

end Moduli.Curves.SheetTransport

end
