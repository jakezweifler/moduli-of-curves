module

public import Moduli.Curves.LocalBranches
import StacksFrontier.AlgebraicGeometry.ClosedCoverGlue.Basic
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.Reduced
import StacksFrontier.AlgebraicGeometry.Curves.LinearSeries
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.GenusDisjointUnion
import StacksFrontier.AlgebraicGeometry.Curves.NodalGenusNormalization
import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType
import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.GlobalSections

/-! # Genus of a split geometric nodal curve

The normalization-sequence calculation adapts the argument in
`StacksFrontier.AlgebraicGeometry.Curves.NodalGenusNormalization` to reducible curves.
Taking Euler characteristics in this sequence counts every node once.
The normalization has one copy of the ground field in degree zero per component.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.NormalizationQuotient Stacks.AlgebraicGeometry.ComponentDegrees
open Moduli.Curves.LocalBranches
open scoped BigOperators

namespace Moduli.CGP.DeltaG.SplitFibre

variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}

/-- Cohomology of the normalization splits over its disjoint components. -/
private theorem normalizationRanks (S : SplitFibre f) [IsProper f] :
    let h := @finite_irreducibleComponents_of_isCompact X S.locallyNoetherian
    let ν := X.normalization h
    Module.finrank k (cohomologyOverField k (ν ≫ f)
      (SheafOfModules.unit (X.normalizationScheme h).ringCatSheaf) 0) = S.vertexCount ∧
      genus (ν ≫ f) = ∑ v, S.weight v := by
  classical
  let := S.locallyNoetherian
  let h := finite_irreducibleComponents_of_isCompact X
  let Y := X.normalizationScheme h
  let ν := X.normalization h
  let p := ν ≫ f
  let : IsFinite ν := isFinite_normalizationOverField k f
  let : IsProper p := inferInstanceAs (IsProper (ν ≫ f))
  let : IsNormal Y := X.isNormal_normalizationScheme h
  let Z (i : Fin S.vertexCount) : Closeds Y :=
    ⟨(S.vertices i).val, isClosed_of_mem_irreducibleComponents _ (S.vertices i).property⟩
  let D (i : Fin S.vertexCount) := Scheme.IdealSheafData.vanishingIdeal (X := Y) (Z i)
  let T (i : Fin S.vertexCount) := (D i).subscheme
  let j (i : Fin S.vertexCount) : T i ⟶ Y := (D i).subschemeι
  have ran (i) : Set.range (j i) = (Z i : Set Y) :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have cover (y : Y) : ∃ i t, j i t = y := by
    obtain ⟨i, hi⟩ := S.vertices.surjective
      ⟨_root_.irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
    refine ⟨i, ?_⟩
    change y ∈ Set.range (j i)
    rw [ran]
    change y ∈ (S.vertices i).val
    rw [hi]
    exact mem_irreducibleComponent
  have disj : Pairwise fun i l => Disjoint (Set.range (j i)) (Set.range (j l)) := by
    intro i l hil
    apply Set.disjoint_left.mpr
    intro y hi hl
    rw [ran] at hi hl
    exact hil (S.vertices.injective (Subtype.ext
      ((normalization_component_at X h (S.vertices i) hi).trans
        (normalization_component_at X h (S.vertices l) hl).symm)))
  have allRanges : (⋃ i, Set.range (j i)) = Set.univ := Set.eq_univ_of_forall fun y => by
    obtain ⟨i, t, rfl⟩ := cover y
    exact Set.mem_iUnion.mpr ⟨i, t, rfl⟩
  let (i : Fin S.vertexCount) : IsClosedImmersion (j i) :=
    inferInstanceAs (IsClosedImmersion (D i).subschemeι)
  let (i : Fin S.vertexCount) : IsOpenImmersion (j i) :=
    StacksTag09NE.isOpenImmersion_of_closedImmersion_of_open_range (j i)
      (StacksTag09NE.isOpen_of_finite_disjoint_closed_cover_piece _
        (fun v => (j v).isClosedEmbedding.isClosed_range) disj allRanges i)
  let (i : Fin S.vertexCount) : IsIntegral (T i) := by
    change IsIntegral (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme
    have : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal (Z i)).subscheme :=
      Scheme.IdealSheafData.irreducibleSpace_subscheme Y _ (by
        rw [Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
        exact (S.vertices i).property.1)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have (i : Fin S.vertexCount) : IsProper (j i ≫ p) := inferInstance
  constructor
  · let M (i : Fin S.vertexCount) := (Scheme.Modules.pushforward (j i)).obj
        (SheafOfModules.unit (T i).ringCatSheaf)
    have E := structureSheafDisjointCoverIso T j cover disj
    have e (i) := cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k (j i) p
      (SheafOfModules.unit (T i).ringCatSheaf) 0
    have ranks (i) : Module.finrank k (cohomologyOverField k p (M i) 0) = 1 := by
      let : IsVariety k (j i ≫ p) := {}
      let : IsProperVariety k (j i ≫ p) := {}
      let : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ (j i ≫ p).appTop) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr
          (Stacks.AlgebraicGeometry.UnitsNormalProper.bijective_structMap k (j i ≫ p))
      exact (e i).toLinearEquiv.finrank_eq.symm.trans
        (finrank_cohomologyOverField_unit_zero_eq_one (j i ≫ p))
    have finiteRanks (i) : FiniteDimensional k (cohomologyOverField k p (M i) 0) :=
      Module.finite_of_finrank_eq_succ (ranks i)
    change Module.finrank k (cohomologyOverField k p _ 0) = _
    exact ((cohomologyOverFieldIso k p E 0).toLinearEquiv.finrank_eq).trans
      ((finrank_cohomologyOverField_pi k p M 0 finiteRanks).trans
        ((Finset.sum_congr rfl fun i _ => ranks i).trans (by simp)))
  · exact genus_eq_sum_of_disjoint_cover j cover disj p

/-- Every node contributes one to the normalization quotient, including a self-node. -/
theorem graph_hasGenus_of_nodal (S : SplitFibre f) [IsProper f]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (hdim1 : topologicalKrullDim X = 1)
    (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    (hnodal : letI : X.Over (Spec (.of k)) := ⟨f⟩
              Stacks.Curves.HasAtWorstNodalSingularities k X) :
    S.graph.HasGenus (genus f) := by
  classical
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType f)
  let : IsReduced X := Stacks.Curves.isReduced_of_hasAtWorstNodalSingularities k X hnodal
  let := S.locallyNoetherian
  let hX := finite_irreducibleComponents_of_locallyOfFiniteType k f
  let hdim := hdim1.le
  let : IsFinite (normalizationOverField k f) := isFinite_normalizationOverField k f
  let : IsLocallyNoetherian (normalizationSchemeOverField k f) :=
    LocallyOfFiniteType.isLocallyNoetherian (normalizationOverField k f)
  have regular (x : X) : InfinitesimalLifting.SmoothAt f x ↔
      IsRegularLocalRing (X.presheaf.stalk x) := Set.ext_iff.mp (smoothAt_locus_eq_regular_locus k f) x
  have node (x : X) : x ∈ singularLocus X ↔ ¬ (f.stalkMap x).hom.FormallySmooth := by
    change (¬ IsRegularLocalRing (X.presheaf.stalk x)) ↔ _
    exact not_congr ((regular x).symm.trans
      ⟨InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f x,
        InfinitesimalLifting.formallySmooth_stalkMap_smoothAt f x⟩)
  have hsing (x : X) (hx : x ∈ singularLocus X) : Stacks.Curves.IsNode k X x :=
    (hnodal x (closed_node f hf ⟨x, (node x).mp hx⟩)).resolve_left
      (fun hs => hx ((regular x).mp hs))
  have edges : (singularLocus X).ncard = S.edgeCount := by
    let e : ↥(singularLocus X) ≃ FibreNodes f := Equiv.subtypeEquivRight (fun x => node x)
    exact (Nat.card_congr (e.trans S.nodes.symm)).trans (Nat.card_fin _)
  have hsupp : _root_.SheafOfModules.supp (normalizationQuotient X hX) = singularLocus X := by
    ext x
    refine (_root_.SheafOfModules.mem_supp_iff_nontrivial_stalk _ x).trans ?_
    rw [← normalizationQuotientStalk_nonzero_iff_mem_singularLocus X
      (isNagataScheme_of_locallyOfFiniteType_over_field k f) hdim1 x,
      ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
    rfl
  have hOX := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
  let : (SheafOfModules.unit (normalizationSchemeOverField k f).ringCatSheaf).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit
  let : (SheafOfModules.unit (normalizationSchemeOverField k f).ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have hP : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward (normalizationOverField k f)).obj
      (SheafOfModules.unit (normalizationSchemeOverField k f).ringCatSheaf)) :=
    Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite _ _
  have hQcoh : (normalizationQuotient X hX).IsCoherent :=
    @AlgebraicGeometry.isCoherent_cokernel X _ _ _ hOX hP (normalizationModuleMap X hX)
  have hQsupp : topologicalKrullDim (_root_.SheafOfModules.supp (normalizationQuotient X hX)) ≤ 0 := by
    refine topologicalKrullDim_supp_le_zero_of_forall_notMem_genericPointsOne hdim _ hQcoh
      (fun x hx hs => ?_)
    rw [hsupp] at hs
    exact hs (Stacks.AlgebraicGeometry.NormalizationQuotientDirectSum.mem_regularLocus_of_mem_genericPoints
      X x (mem_genericPointsOne_iff.mp hx).1)
  have hS : (ShortComplex.cokernelSequence (normalizationModuleMap X hX)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _, mono_f := mono_normalizationModuleMap X _ }
  have hvan : ∀ (F : X.Modules) (m : ℕ), 2 ≤ m → IsZero (cohomologyOverField k f F m) :=
    fun F m hm => isZero_cohomologyOverField_two_le k f hdim F m hm
  have hsum := finsum_alternating_finrank_cohomologyOverField_add_of_shortExact_of_outer k f hS 2
    (fun n _ => @finiteDimensional_cohomologyOverField_of_isProper k _ X f _ _ hOX n)
    (fun n _ => @finiteDimensional_cohomologyOverField_of_isProper k _ X f _ _ hQcoh n)
    (hvan _) (hvan _)
  simp only [finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k f _ (hvan _)]
    at hsum
  -- `H¹(X, 𝒬) = 0`
  have h1Q : Module.finrank k (cohomologyOverField k f (normalizationQuotient X hX) 1) = 0 := by
    have := ModuleCat.subsingleton_of_isZero
      (@isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero k _ X f _ _ hQcoh hQsupp 1
        Nat.one_pos)
    exact Module.finrank_zero_of_subsingleton
  have h1P : Module.finrank k (cohomologyOverField k f ((Scheme.Modules.pushforward
      (normalizationOverField k f)).obj
      (SheafOfModules.unit (normalizationSchemeOverField k f).ringCatSheaf)) 1) =
      genus (normalizationOverField k f ≫ f) :=
    (finrank_cohomologyOverField_pushforward_of_isAffineHom k (normalizationOverField k f) f
      _ 1).symm.trans (finrank_cohomologyOverField_one_unit_eq_genus k _)
  have h1O := finrank_cohomologyOverField_one_unit_eq_genus k f
  -- `dim_k H⁰(X, 𝒬)` is the number of nodes
  have hQ0 : Module.finrank k (cohomologyOverField k f (normalizationQuotient X hX) 0) =
      (singularLocus X).ncard := by
    classical
    let : Fintype ↥(_root_.SheafOfModules.supp (normalizationQuotient X hX)) :=
      (finite_supp_of_supp_le_zero k f _ hQsupp).fintype
    rw [@finrank_cohomologyOverField_zero_eq_sum_finrank_stalk k _ X f _ _ hQcoh hQsupp]
    have hterm : ∀ x : ↥(_root_.SheafOfModules.supp (normalizationQuotient X hX)),
        Module.finrank k ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫
          f.appLE ⊤ ⊤ (by simp) ≫ X.presheaf.germ ⊤ x.val trivial).hom).obj
          (OXModule.stalk (normalizationQuotient X hX) x.val)) = 1 := fun x => by
      have hφ : ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp) ≫
          X.presheaf.germ ⊤ x.val trivial).hom = ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
          X.presheaf.germ ⊤ x.val trivial).hom :=
        congrArg (fun t => ((Scheme.ΓSpecIso (.of k)).inv ≫ t ≫
          X.presheaf.germ ⊤ x.val trivial).hom) (appLE_top_top_eq_appTop f _)
      rw [congrArg (fun ψ : k →+* X.presheaf.stalk x.val => Module.finrank k
        ((ModuleCat.restrictScalars ψ).obj (OXModule.stalk (normalizationQuotient X hX) x.val))) hφ]
      have hx : x.val ∈ singularLocus X := hsupp ▸ x.property
      exact finrank_normalizationQuotientStalk_eq_one_of_isNode k X hdim1 x.val (hsing x.val hx)
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card', hsupp]
  have key : (Module.finrank k (cohomologyOverField k f ((Scheme.Modules.pushforward
        (normalizationOverField k f)).obj
        (SheafOfModules.unit (normalizationSchemeOverField k f).ringCatSheaf)) 0) : ℤ) -
      (Module.finrank k (cohomologyOverField k f ((Scheme.Modules.pushforward
        (normalizationOverField k f)).obj
        (SheafOfModules.unit (normalizationSchemeOverField k f).ringCatSheaf)) 1) : ℤ) =
      ((Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 0) : ℤ) -
        (Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 1) : ℤ)) +
      ((Module.finrank k (cohomologyOverField k f (normalizationQuotient X hX) 0) : ℤ) -
        (Module.finrank k (cohomologyOverField k f (normalizationQuotient X hX) 1) : ℤ)) :=
    hsum
  rw [h1Q, h1P, h1O, hQ0] at key
  have hconst := finrank_cohomologyOverField_unit_zero_eq_one f
  have ranks := normalizationRanks S
  have h0P := (finrank_cohomologyOverField_pushforward_of_isAffineHom k (normalizationOverField k f) f
    (SheafOfModules.unit (normalizationSchemeOverField k f).ringCatSheaf) 0).symm.trans ranks.1
  rw [h0P, hconst, edges, ranks.2] at key
  change genus f + S.vertexCount = (∑ v, S.weight v) + S.edgeCount + 1
  omega

end Moduli.CGP.DeltaG.SplitFibre
end
