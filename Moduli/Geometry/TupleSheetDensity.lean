module

public import Moduli.Geometry.SelectedSheets
public import Moduli.Geometry.BoundaryComplex
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

/-!
# Generizations of ordered tuples in a transverse chart

Lift the marked tuple to a split chart. Take the reduced closure of the
generic point of the chosen sheet intersection. It lies on every chosen
sheet and hence maps to the whole fibre power, with the specified ordering.
Openness keeps the entries distinct. Counting the remaining sheets gives
a bound valid over every algebraically closed field.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Moduli.CGP Moduli.CGP.BoundaryComplex

namespace Moduli.Curves.LocalBranches

namespace SheetSelection

variable {V N U D : Scheme.{0}} {r k : ℕ}

/-- A reduced scheme whose set-theoretic image lies in a closed subscheme
has a unique factorization there. Only existence will be needed. -/
private theorem factor {T Z : Scheme.{0}} [IsReduced T] (s : Z ⟶ V)
    [IsClosedImmersion s] (f : T ⟶ V) (hf : Set.range f ⊆ Set.range s) :
    ∃ g : T ⟶ Z, g ≫ s = f := by
  let p := pullback.fst f s
  let _ : Surjective p := ⟨fun t => by
    change t ∈ Set.range (pullback.fst f s)
    rw [Scheme.Pullback.range_fst]
    exact hf ⟨t,rfl⟩⟩
  let _ : IsIso p := isIso_of_isClosedImmersion_of_surjective p
  exact ⟨inv p ≫ pullback.snd f s, by
    rw [Category.assoc, ← pullback.condition]
    exact IsIso.inv_hom_id_assoc p f⟩

/-- Simultaneously lift each coordinate to a closed sheet on the split chart. -/
private theorem select {B : Scheme.{0}} (π : B ⟶ V) (W : Fin r → B.Opens)
    (cover : sSup (Set.range W) = ⊤) {K : Type} [Field K]
    (a : Spec (.of K) ⟶ B) :
    ∃ i, ∃ b : Spec (.of K) ⟶ (W i).toScheme, b ≫ (W i).ι = a := by
  have h : a default ∈ sSup (Set.range W) :=
    cover ▸ (show a default ∈ (⊤ : B.Opens) from trivial)
  rw [sSup_range, Opens.mem_iSup] at h
  obtain ⟨i, hi⟩ := h
  have incl : Set.range a ⊆ Set.range (W i).ι := by
    rw [(W i).range_ι]
    rintro _ ⟨t,rfl⟩
    change a t ∈ W i
    rw [Subsingleton.elim t default]
    exact hi
  exact ⟨i, IsOpenImmersion.lift _ _ incl, IsOpenImmersion.lift_fac _ _ _⟩

/-- At most k points of the finite incidence over any geometric lifting of u. -/
def AtMost (n : N ⟶ U) (k : ℕ) (u : U) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ U), b default = u →
    ∀ {m : ℕ}, (Fin m ↪ {a : Spec (.of K) ⟶ N // a ≫ n = b}) → m ≤ k

private theorem bound (n : N ⟶ U) (p : V ⟶ U) [Etale p]
    (W : Fin r → (pullback n p).Opens) (cov : sSup (Set.range W) = ⊤)
    (dis : Pairwise fun i j => Disjoint (W i) (W j))
    (hc : ∀ i, IsClosedImmersion ((W i).ι ≫ pullback.snd n p))
    (σ : Fin k → Fin r) (w : V)
    (hw : ∀ i, w ∈ Set.range ((W i).ι ≫ pullback.snd n p) ↔ i ∈ Set.range σ) :
    AtMost n k (p w) := by
  classical
  let π := pullback.snd n p
  let good : V.Opens :=
    ⟨⋂ j : {i // i ∉ Set.range σ}, (Set.range ((W j.val).ι ≫ π))ᶜ,
      isOpen_iInter_of_finite fun j => by
        let _ : IsClosedImmersion ((W j.val).ι ≫ π) := hc _
        exact ((W j.val).ι ≫ π).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hg : w ∈ good := Set.mem_iInter.mpr fun j h => j.property ((hw j.val).mp h)
  intro K _ _ b hb m a
  obtain ⟨v,hv⟩ := lift_geometricPoint_of_mem_range (good.ι ≫ p) b ⟨⟨w,hg⟩,hb.symm⟩
  let z := v ≫ good.ι
  have hz : z ≫ p = b := (Category.assoc ..).trans hv
  let lifts := fun i =>
    (⟨pullback.lift (a i).val z ((a i).property.trans hz.symm), pullback.lift_snd ..⟩ :
      {f : Spec (.of K) ⟶ pullback n p // f ≫ π = z})
  let e := sheetsOverPoint π W cov dis hc z
  let index := fun i => e.symm (lifts i)
  have used (i : Fin m) : (index i).val ∈ Set.range σ := by
    by_contra h
    have inside : z default ∈ good := (v default).property
    exact Set.mem_iInter.mp inside ⟨_,h⟩ (index i).property
  choose f hf using used
  have hinj : Function.Injective f := by
    intro i j eq
    have he : index i = index j := Subtype.ext
      ((hf i).symm.trans ((congrArg σ eq).trans (hf j)))
    have hl : lifts i = lifts j := e.symm.injective he
    apply a.injective
    apply Subtype.ext
    exact (pullback.lift_fst ..).symm.trans
      ((congrArg (fun t => t ≫ pullback.fst n p) (congrArg Subtype.val hl)).trans
        (pullback.lift_fst ..))
  simpa using Fintype.card_le_of_injective f hinj

private theorem tuple_generization (n : N ⟶ U) (ν : D ⟶ U) [IsSeparated ν]
    (e : D ≅ N) (he : e.hom ≫ n = ν) (p : V ⟶ U) [Etale p]
    (W : Fin r → (pullback n p).Opens) (cov : sSup (Set.range W) = ⊤)
    (dis : Pairwise fun i j => Disjoint (W i) (W j))
    (hc : ∀ i, IsClosedImmersion ((W i).ι ≫ pullback.snd n p))
    (tests : HasMarkedSheetTests (pullback.snd n p) W)
    (hk : 0 < k) (x : OrderedBranches ν k)
    {K : Type} [Field K] (ξ : Spec (.of K) ⟶ Power ν k) (hx : ξ default = x.val)
    (v : Spec (.of K) ⟶ V) (hv : v ≫ p = ξ ≫ base ν k) :
    ∃ y : OrderedBranches ν k, y ⤳ x ∧ AtMost n k (base ν k y.val) := by
  classical
  let π := pullback.snd n p
  let ρ := pullback.fst n p
  let b (i : Fin k) := ξ ≫ coord ν i ≫ e.hom
  have hb (i : Fin k) : b i ≫ n = v ≫ p := by
    simp only [b, Category.assoc, he, hv, coord, BoundaryComplex.base, WidePullback.π_arrow]
  let l (i : Fin k) := pullback.lift (b i) v (hb i)
  choose σ a ha using fun i => select π W cov (l i)
  let s (i : Fin r) := (W i).ι ≫ π
  have fac (i) : a i ≫ s (σ i) = v := by
    rw [show s (σ i) = (W (σ i)).ι ≫ π from rfl, ← Category.assoc, ha]
    exact pullback.lift_snd ..
  have inside (j) (hj : j ∈ Set.range σ) : v default ∈ Set.range (s j) := by
    obtain ⟨i,rfl⟩ := hj
    exact ⟨a i default,congrArg (fun f : Spec (.of K) ⟶ V => f default) (fac i)⟩
  obtain ⟨w,sp,hw⟩ := generization_selected_sheets π W hc tests (v default)
    (Set.range σ) ⟨_,⟨⟨0,hk⟩,rfl⟩⟩ inside
  let Z : Closeds V := ⟨closure {w},isClosed_closure⟩
  let J := Scheme.IdealSheafData.vanishingIdeal (X := V) Z
  let j := J.subschemeι
  have ran : Set.range j = closure {w} :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Z
  let _ : IsReduced J.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal Z
  have through (i) : Set.range j ⊆ Set.range (s (σ i)) := by
    rw [ran]
    let _ : IsClosedImmersion (s (σ i)) := hc _
    exact closure_minimal (Set.singleton_subset_iff.mpr ((hw _).mpr ⟨i,rfl⟩))
      (s (σ i)).isClosedEmbedding.isClosed_range
  let _ (i) : IsClosedImmersion (s i) := hc i
  choose f hf using fun i => factor (s (σ i)) j (through i)
  let branch (i) := f i ≫ (W (σ i)).ι ≫ ρ ≫ e.inv
  have hie : e.inv ≫ ν = n := (Iso.inv_comp_eq e).mpr he.symm
  have «over» (i) : branch i ≫ ν = j ≫ p := by
    have square : ρ ≫ n = π ≫ p := pullback.condition
    have eq : f i ≫ (W (σ i)).ι ≫ π = j := hf i
    simp only [branch, Category.assoc, hie, square]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (f i), eq]
  let F : J.subscheme ⟶ Power ν k := WidePullback.lift (j ≫ p) branch «over»
  have Fbase : F ≫ base ν k = j ≫ p := WidePullback.lift_base ..
  have Fcoord (i : Fin k) : F ≫ coord ν i = branch i := WidePullback.lift_π ..
  have zmem : v default ∈ Set.range j := by rw [ran]; exact specializes_iff_mem_closure.mp sp
  obtain ⟨u,hu⟩ := (lift_fieldPoint j v zmem).exists
  have central : u ≫ F = ξ := by
    apply WidePullback.hom_ext
    · intro i
      have eq : u ≫ f i = a i := by
        apply (cancel_mono (s (σ i))).mp
        rw [Category.assoc, hf, hu, fac]
      change (u ≫ F) ≫ coord ν i = ξ ≫ coord ν i
      rw [Category.assoc, Fcoord]
      change u ≫ f i ≫ (W (σ i)).ι ≫ ρ ≫ e.inv = _
      rw [← Category.assoc, eq, ← Category.assoc, ha, ← Category.assoc]
      simp [l, ρ, b]
    · change (u ≫ F) ≫ base ν k = ξ ≫ base ν k
      rw [Category.assoc, Fbase, ← Category.assoc, hu, hv]
  have win : w ∈ Set.range j := by rw [ran]; exact subset_closure rfl
  obtain ⟨w',hw'⟩ := win
  have spec : w' ⤳ u default := by
    apply j.isClosedEmbedding.toIsInducing.specializes_iff.mp
    rw [hw', ← Scheme.Hom.comp_apply, hu]
    exact sp
  have fy : F w' ⤳ x.val := (spec.map F.continuous).trans (specializes_of_eq (by
    rw [← Scheme.Hom.comp_apply, central, hx]))
  let y : OrderedBranches ν k := ⟨F w',fy.mem_open (isOpen_orderedBranches ν k) x.property⟩
  refine ⟨y,(subtype_specializes_iff y x).mpr fy,?_⟩
  change AtMost n k ((base ν k) (F w'))
  rw [← Scheme.Hom.comp_apply, Fbase, Scheme.Hom.comp_apply, hw']
  exact bound n p W cov dis hc σ w hw

end SheetSelection

theorem generize_ordered_branches {N D U : Scheme.{0}} (n : N ⟶ U)
    (ν : D ⟶ U) [IsSeparated ν] (e : D ≅ N) (he : e.hom ≫ n = ν)
    (charts : HasTransverseNodeCharts n) {k : ℕ} (hk : 0 < k) (x : OrderedBranches ν k)
    {K : Type} [Field K] [IsAlgClosed K] (ξ : Spec (.of K) ⟶ Power ν k)
    (hx : ξ default = x.val) :
    ∃ y : OrderedBranches ν k, y ⤳ x ∧ SheetSelection.AtMost n k (base ν k y.val) := by
  obtain ⟨V,r,W,cov,dis,hc,tests⟩ := charts ((ξ ≫ base ν k) default)
  let _ := V.etale_toBase
  obtain ⟨v,hv⟩ := lift_geometricPoint_of_mem_range V.toBase (ξ ≫ base ν k)
    ⟨V.point,V.map_point⟩
  exact SheetSelection.tuple_generization n ν e he V.toBase W cov dis hc tests hk x ξ hx v hv

end Moduli.Curves.LocalBranches
end
