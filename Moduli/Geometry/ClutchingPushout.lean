module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Curves.Pushout
public import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.FiniteCoproduct
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Basic
public import StacksFrontier.AlgebraicGeometry.Pushout.Gluing
public import StacksFrontier.AlgebraicGeometry.Pushout.Separation
public import StacksFrontier.AlgebraicGeometry.Pushout.FiniteType
public import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections
import Mathlib.Tactic.FinCases

/-!
# Simultaneous clutching of paired sections

Let X be the disjoint union of the vertex families over S. For each edge we
identify its two sections, using the scheme pushout of Stacks Tag 0E25. Both
branches can lie on a single component. The construction includes the empty
edge set. The common affine neighbourhood condition is automatic for a
separated curve locally of finite type over a field.

The term "node" below denotes the section created by the identification.
Statements about singularity types require further hypotheses on X.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order TopologicalSpace

namespace Moduli.Curves.Clutching

/-- Paired, mutually disjoint sections of the family before identification. -/
structure Pinching {X S : Scheme.{0}} (π : X ⟶ S) (E : Type) [Finite E] where
  flag : E × Fin 2 → (S ⟶ X)
  section_eq : ∀ i, flag i ≫ π = 𝟙 S
  disjoint : Pairwise fun i j => Disjoint (Set.range (flag i)) (Set.range (flag j))
  affine_pair : ∀ (e : E) (s : S), ∃ U : X.Opens, IsAffineOpen U ∧
    ∀ k : Fin 2, flag (e, k) s ∈ U

namespace Pinching

variable {X S : Scheme.{0}} {π : X ⟶ S} {E : Type} [Finite E]

/-- Over a field, the affine-neighbourhood hypothesis follows from dimension ≤ 1. -/
def ofField {K : Type} [Field K] {p : X ⟶ Spec (.of K)}
    [IsSeparated p] [LocallyOfFiniteType p] (hdim : topologicalKrullDim X ≤ 1)
    (f : E × Fin 2 → (Spec (.of K) ⟶ X)) (hf : ∀ i, f i ≫ p = 𝟙 _)
    (hdis : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) :
    Pinching p E where
  flag := f
  section_eq := hf
  disjoint := hdis
  affine_pair e s := by
    have : Scheme.IsSeparated X := by
      refine ⟨?_⟩
      rw [← terminal.comp_from p]
      infer_instance
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    have hcomp : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite := by
      intro U hU
      have : CompactSpace U := isCompact_iff_compactSpace.mp hU
      have : IsNoetherian U.toScheme := ⟨⟩
      exact finite_irreducibleComponents_of_isNoetherian
    refine exists_isAffineOpen_containing_of_stalk_krullDimLE_one_of_finite_components
      X hcomp (fun k : Fin 2 => f (e, k) s) (fun _ => inferInstance) ?_
    intro k
    refine krullDimLE_of_coheight_le (n := 1) ?_
    exact_mod_cast (coheight_le_topologicalKrullDim (f (e, k) s)).trans hdim

/-- A separate copy of the base for each label. -/
abbrev copies (S : Scheme.{0}) (I : Type) : Scheme.{0} := ∐ fun _ : I => S

abbrev incl (S : Scheme.{0}) {I : Type} (i : I) : S ⟶ copies S I :=
  Sigma.ι (fun _ : I => S) i

abbrev fold (S : Scheme.{0}) (I : Type) : copies S I ⟶ S :=
  Sigma.desc (fun _ : I => 𝟙 S)

/-- Send each branch to the copy of the base indexed by its edge. -/
abbrev forgetSide (S : Scheme.{0}) (E : Type) : copies S (E × Fin 2) ⟶ copies S E :=
  Sigma.desc (fun i : E × Fin 2 => incl S i.1)

lemma exists_incl {I : Type} (x : copies S I) : ∃ (i : I) (s : S), incl S i s = x := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (sigmaMk (fun _ : I => S)).surjective x
  exact ⟨i, s, (sigmaMk_mk (fun _ : I => S) i s).symm⟩

lemma incl_eq {I : Type} {i j : I} {s t : S} (h : incl S i s = incl S j t) :
    i = j ∧ s = t := by
  have e : (⟨i, s⟩ : Σ _ : I, ↥S) = ⟨j, t⟩ := by
    apply (sigmaMk (fun _ : I => S)).injective
    rw [sigmaMk_mk, sigmaMk_mk]
    exact h
  exact ⟨congrArg (fun a : Σ _ : I, ↥S => a.1) e, congrArg (fun a : Σ _ : I, ↥S => a.2) e⟩

lemma forgetSide_over (S : Scheme.{0}) (E : Type) :
    forgetSide S E ≫ fold S E = fold S (E × Fin 2) := by
  apply Sigma.hom_ext
  intro i
  simp only [forgetSide, fold, incl, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]

lemma forgetSide_finite (S : Scheme.{0}) (E : Type) [Finite E] :
    IsFinite (forgetSide S E) := by
  have : IsFinite (forgetSide S E ≫ fold S E) := by rw [forgetSide_over]; infer_instance
  exact IsFinite.of_comp _ (fold S E)

lemma forgetSide_surjective (S : Scheme.{0}) (E : Type) :
    Surjective (forgetSide S E) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨i, s, rfl⟩ := exists_incl y
  refine ⟨incl S (i, (0 : Fin 2)) s, ?_⟩
  simp only [← Scheme.Hom.comp_apply, incl, forgetSide, Sigma.ι_comp_desc]

variable (D : Pinching π E)

/-- The closed subscheme of all flags, prior to identification. -/
abbrev flags : copies S (E × Fin 2) ⟶ X := Sigma.desc D.flag

lemma flags_over : D.flags ≫ π = fold S (E × Fin 2) := by
  apply Sigma.hom_ext
  intro i
  simp only [flags, fold, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, D.section_eq]

lemma flags_fibre (y : copies S E) :
    ∃ U : X.Opens, IsAffineOpen U ∧
      ∀ z : copies S (E × Fin 2), forgetSide S E z = y → D.flags z ∈ U := by
  obtain ⟨e, s, rfl⟩ := exists_incl y
  obtain ⟨U, hU, hmem⟩ := D.affine_pair e s
  refine ⟨U, hU, fun z hz => ?_⟩
  obtain ⟨⟨e', k⟩, t, rfl⟩ := exists_incl z
  have h : incl S e' t = incl S e s := by
    simpa only [← Scheme.Hom.comp_apply, incl, forgetSide, Sigma.ι_comp_desc] using hz
  obtain ⟨rfl, rfl⟩ := incl_eq h
  simpa only [← Scheme.Hom.comp_apply, incl, flags, Sigma.ι_comp_desc] using hmem k

section Separated

variable [IsSeparated π]

lemma flags_closed : IsClosedImmersion D.flags := by
  have hflag (i : E × Fin 2) : IsClosedImmersion (D.flag i) := by
    have : IsClosedImmersion (D.flag i ≫ π) := by rw [D.section_eq]; infer_instance
    exact IsClosedImmersion.of_comp _ π
  have : IsFinite D.flags := isFinite_sigmaDesc (f := D.flag)
  have : SurjectiveOnStalks D.flags :=
    IsZariskiLocalAtSource.sigmaDesc (P := @SurjectiveOnStalks) (f := D.flag)
      fun _ => inferInstance
  refine ⟨Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    D.flags.continuous ?_ D.flags.isClosedMap⟩
  intro p q hpq
  obtain ⟨i, s, rfl⟩ := exists_incl p
  obtain ⟨j, t, rfl⟩ := exists_incl q
  have h : D.flag i s = D.flag j t := by
    simpa only [← Scheme.Hom.comp_apply, incl, flags, Sigma.ι_comp_desc] using hpq
  obtain rfl : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (D.disjoint hne) ⟨s, rfl⟩ ⟨t, h.symm⟩
  rw [(D.flag i).isClosedEmbedding.injective h]

/-- Input to the Ferrand pushout theorem, with all its hypotheses proved. -/
def situation : PushoutAlongClosedImmersionAndIntegralSituation.{0} where
  S := S
  X := X
  Y := copies S E
  Z := copies S (E × Fin 2)
  pX := π
  pY := fold S E
  pZ := fold S (E × Fin 2)
  i := D.flags
  j := forgetSide S E
  i_over := D.flags_over
  j_over := forgetSide_over S E
  isClosedImmersion_i := D.flags_closed
  isIntegralHom_j := by
    have := forgetSide_finite S E
    infer_instance
  fiber_preimage_subset_affine := D.flags_fibre

abbrev curve : Scheme.{0} := pushoutScheme D.situation
abbrev glue : X ⟶ D.curve := pushoutInl D.situation
abbrev nodes : copies S E ⟶ D.curve := pushoutInr D.situation
abbrev toBase : D.curve ⟶ S := pushoutToBase D.situation

/-- The section on the pinched curve indexed by an edge. -/
def node (e : E) : S ⟶ D.curve := incl S e ≫ D.nodes

theorem isPushout : IsPushout D.flags (forgetSide S E) D.glue D.nodes :=
  (pushoutAlongClosedImmersionAndIntegral D.situation).isPushout

theorem isPullback : IsPullback D.flags (forgetSide S E) D.glue D.nodes :=
  pushoutSquare_isPullback D.situation

@[reassoc (attr := simp)]
theorem glue_over : D.glue ≫ D.toBase = π :=
  D.isPushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem nodes_over : D.nodes ≫ D.toBase = fold S E :=
  D.isPushout.inr_desc _ _ _

@[reassoc (attr := simp)]
theorem node_over (e : E) : D.node e ≫ D.toBase = 𝟙 S := by
  rw [node, Category.assoc, D.nodes_over]
  exact Sigma.ι_comp_desc _ _

@[reassoc (attr := simp)]
theorem glue_flag (e : E) (k : Fin 2) : D.flag (e, k) ≫ D.glue = D.node e := by
  simpa only [flags, forgetSide, incl, node, Sigma.ι_comp_desc_assoc] using
    congrArg (fun f => incl S (e, k) ≫ f) D.isPushout.w

theorem nodes_closed : IsClosedImmersion D.nodes :=
  pushoutInr_isClosedImmersion D.situation

theorem node_disjoint : Pairwise fun i j => Disjoint (Set.range (D.node i))
    (Set.range (D.node j)) := by
  have := D.nodes_closed
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, h⟩
  have h' : D.nodes (incl S j t) = D.nodes (incl S i s) := h
  exact hij (incl_eq (D.nodes.isClosedEmbedding.injective h')).1.symm

/-- At a base point the new section has exactly the two prescribed branches. -/
theorem glue_eq_node_iff (x : X) (e : E) (s : S) :
    D.glue x = D.node e s ↔ ∃ k : Fin 2, x = D.flag (e, k) s := by
  constructor
  · intro h
    obtain ⟨z, hx, hz⟩ := Scheme.exists_preimage_of_isPullback D.isPullback x (incl S e s) h
    obtain ⟨⟨e', k⟩, t, rfl⟩ := exists_incl z
    have he : incl S e' t = incl S e s := by
      simpa only [← Scheme.Hom.comp_apply, incl, forgetSide, Sigma.ι_comp_desc] using hz
    obtain ⟨rfl, rfl⟩ := incl_eq he
    refine ⟨k, ?_⟩
    simpa only [← Scheme.Hom.comp_apply, incl, flags, Sigma.ι_comp_desc] using hx.symm
  · rintro ⟨k, rfl⟩
    rw [← Scheme.Hom.comp_apply, D.glue_flag]

def node_fibre (e : E) (s : S) :
    {x : X // D.glue x = D.node e s} ≃ Fin 2 := by
  let branch : Fin 2 → {x : X // D.glue x = D.node e s} :=
    fun k => ⟨D.flag (e, k) s, (D.glue_eq_node_iff _ e s).mpr ⟨k, rfl⟩⟩
  refine (Equiv.ofBijective branch ⟨?_, ?_⟩).symm
  · intro i j hij
    by_contra hne
    have ne : (e, i) ≠ (e, j) := fun h => hne (congrArg Prod.snd h)
    have hval : D.flag (e, i) s = D.flag (e, j) s := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (D.disjoint ne) ⟨s, rfl⟩ ⟨s, hval.symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨k, rfl⟩ := (D.glue_eq_node_iff x e s).mp hx
    exact ⟨k, rfl⟩

/-- The open complement of the node sections. -/
def away : D.curve.Opens := by
  have := D.nodes_closed
  exact ⟨(Set.range D.nodes)ᶜ, D.nodes.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem away_iso : IsIso (D.glue ∣_ D.away) := by
  refine pushoutInl_isIso_morphismRestrict D.situation D.away ?_
  refine Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
  exact hy ⟨y, rfl⟩

/-- Precisely the original flag sections map into the node locus. -/
theorem glue_mem_away_iff (x : X) : D.glue x ∈ D.away ↔ x ∉ Set.range D.flags := by
  change D.glue x ∉ Set.range D.nodes ↔ _
  apply not_congr
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback D.isPullback x y hy.symm
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    refine ⟨forgetSide S E z, ?_⟩
    exact congrArg (fun f => f z) D.isPushout.w.symm

theorem glue_injOn : Set.InjOn D.glue (Set.range D.flags)ᶜ := by
  have := D.away_iso
  intro x hx y hy h
  let x' : (D.glue ⁻¹ᵁ D.away).toScheme := ⟨x, (D.glue_mem_away_iff x).mpr hx⟩
  let y' : (D.glue ⁻¹ᵁ D.away).toScheme := ⟨y, (D.glue_mem_away_iff y).mpr hy⟩
  have e : (D.glue ∣_ D.away) x' = (D.glue ∣_ D.away) y' := by
    apply Subtype.ext
    rw [morphismRestrict_base_coe, morphismRestrict_base_coe]
    exact h
  exact congrArg Subtype.val ((Scheme.Hom.homeomorph (D.glue ∣_ D.away)).injective e)

/-- A section disjoint from the flags remains disjoint from the new nodes. -/
theorem mark_away (m : S ⟶ X)
    (hm : ∀ i, Disjoint (Set.range m) (Set.range (D.flag i))) (s : S) :
    (m ≫ D.glue) s ∈ D.away := by
  rw [Scheme.Hom.comp_apply, D.glue_mem_away_iff]
  rintro ⟨z, hz⟩
  obtain ⟨i, t, rfl⟩ := exists_incl z
  have h : D.flag i t = m s := by
    simpa only [← Scheme.Hom.comp_apply, flags, incl, Sigma.ι_comp_desc] using hz
  exact Set.disjoint_left.mp (hm i) ⟨s, rfl⟩ ⟨t, h⟩

/-- Pairwise disjoint unglued sections descend to pairwise disjoint sections. -/
theorem mark_disjoint {I : Type} (m : I → (S ⟶ X))
    (hm : ∀ j i, Disjoint (Set.range (m j)) (Set.range (D.flag i)))
    (hdis : Pairwise fun i j => Disjoint (Set.range (m i)) (Set.range (m j))) :
    Pairwise fun i j => Disjoint (Set.range (m i ≫ D.glue)) (Set.range (m j ≫ D.glue)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, h⟩
  have e : m j t = m i s := D.glue_injOn
    ((D.glue_mem_away_iff _).mp (D.mark_away _ (hm j) t))
    ((D.glue_mem_away_iff _).mp (D.mark_away _ (hm i) s)) h
  exact Set.disjoint_left.mp (hdis hij) ⟨s, rfl⟩ ⟨t, e⟩

/-- A map constant on each pair descends through the clutching. -/
def desc {T : Scheme.{0}} (f : X ⟶ T)
    (hf : ∀ e, D.flag (e, 0) ≫ f = D.flag (e, 1) ≫ f) : D.curve ⟶ T :=
  D.isPushout.desc f (Sigma.desc (fun e : E => D.flag (e, 0) ≫ f)) (by
    apply Sigma.hom_ext
    rintro ⟨e, k⟩
    simp only [flags, forgetSide, incl, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    fin_cases k
    · rfl
    · exact (hf e).symm)

@[reassoc (attr := simp)]
theorem glue_desc {T : Scheme.{0}} (f : X ⟶ T)
    (hf : ∀ e, D.flag (e, 0) ≫ f = D.flag (e, 1) ≫ f) :
    D.glue ≫ D.desc f hf = f := D.isPushout.inl_desc _ _ _

/-- Uniqueness of descent. The images of the node sections are forced by the flags. -/
theorem hom_ext {T : Scheme.{0}} {f g : D.curve ⟶ T} (h : D.glue ≫ f = D.glue ≫ g) :
    f = g := by
  refine D.isPushout.hom_ext h ?_
  apply Sigma.hom_ext
  intro e
  change incl S e ≫ D.nodes ≫ f = incl S e ≫ D.nodes ≫ g
  rw [← Category.assoc, ← Category.assoc, ← node, ← D.glue_flag e 0,
    Category.assoc, Category.assoc, h]

theorem glue_epi : Epi D.glue := ⟨fun _ _ h => D.hom_ext h⟩

/-- For pinching, every point of the pushout already comes from the original scheme. -/
theorem glue_surjective : Surjective D.glue := by
  have aux (s : PushoutAlongClosedImmersionAndIntegralSituation.{0}) [Surjective s.j] :
      Surjective (pushoutInl s) := by
    refine ⟨fun p => ?_⟩
    obtain ⟨w, rfl⟩ := (pushoutCoprodDesc_surjective s).surj p
    obtain ⟨(y | x), rfl⟩ := (coprodMk s.Y s.X).surjective w
    · obtain ⟨z, rfl⟩ := ‹Surjective s.j›.surj y
      refine ⟨s.i z, ?_⟩
      rw [coprodMk_inl, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        ← Scheme.Hom.comp_apply, coprod.inl_desc]
      exact congrArg (fun f : s.Z ⟶ pushoutScheme s => f z)
        (pushoutAlongClosedImmersionAndIntegral s).isPushout.w
    · refine ⟨x, ?_⟩
      rw [coprodMk_inr, ← Scheme.Hom.comp_apply, coprod.inr_desc]
  have : Surjective D.situation.j := forgetSide_surjective S E
  exact aux D.situation

theorem glue_finite [LocallyOfFiniteType π] : IsFinite D.glue := by
  have : LocallyOfFiniteType (D.glue ≫ D.toBase) := by rw [D.glue_over]; infer_instance
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨pushoutInl_isIntegralHom D.situation, locallyOfFiniteType_of_comp _ D.toBase⟩

theorem separated : IsSeparated D.toBase := by
  have : IsSeparated D.situation.pX := inferInstanceAs (IsSeparated π)
  have : IsSeparated D.situation.pY := inferInstanceAs (IsSeparated (fold S E))
  exact pushoutToBase_isSeparated D.situation

theorem locallyOfFiniteType [IsLocallyNoetherian S] [LocallyOfFiniteType π] :
    LocallyOfFiniteType D.toBase := by
  have : IsLocallyNoetherian D.situation.S := inferInstanceAs (IsLocallyNoetherian S)
  have : LocallyOfFiniteType D.situation.pX := inferInstanceAs (LocallyOfFiniteType π)
  have : LocallyOfFiniteType D.situation.pY := inferInstanceAs (LocallyOfFiniteType (fold S E))
  have : LocallyOfFiniteType D.situation.pZ :=
    inferInstanceAs (LocallyOfFiniteType (fold S (E × Fin 2)))
  exact pushoutToBase_locallyOfFiniteType D.situation

end Separated

theorem proper [IsLocallyNoetherian S] [IsProper π] : IsProper D.toBase := by
  have := D.glue_surjective
  have := D.separated
  have := D.locallyOfFiniteType
  exact isProper_of_isProper_of_surjective D.glue D.toBase π D.glue_over

end Pinching
end Moduli.Curves.Clutching
