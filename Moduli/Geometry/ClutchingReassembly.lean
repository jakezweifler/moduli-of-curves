module

public import Moduli.Geometry.ClutchingFibreDescent
public import Moduli.Geometry.ClutchingRecoveryData
public import Moduli.Geometry.SteinPieces
public import Moduli.Geometry.ClutchingConstruction
public import Moduli.Geometry.ClutchingGenus
import StacksFrontier.AlgebraicGeometry.Curves.NodalGenusNormalization
import StacksFrontier.AlgebraicGeometry.Curves.LinearSeries
import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import all StacksFrontier.AlgebraicGeometry.Curves.NodeFieldExtension

/-!
# Recovering a nodal curve from its pointed normalization

A cartesian comparison on the normalization, matching the paired branches,
descends to a cartesian comparison on the nodal curves. This argument only
uses the normalizations of field fibres. There is no assumption about
commutation of the scheme pushout with a nonflat change of base.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP Opposite
open Moduli.Curves.PointedBoundary Moduli.Curves.LocalBranches
open Moduli.Curves.PointedBoundary.VertexModels.PinchingData
open Moduli.Curves.PointedBoundary.Atlas.CurveModel
open Stacks.AlgebraicGeometry.NormalizationQuotient Stacks.AlgebraicGeometry.ComponentDegrees

namespace Moduli.Curves.Clutching.FibreDescent

variable {K : Type} [Field K] [IsAlgClosed K] {X Y N : Scheme.{0}} {g : ℕ}

/-- Effectiveness of the equivalence relation on the underlying points
for morphisms over an algebraically closed field. -/
def Effective (q : N ⟶ X) (f : X ⟶ Spec (.of K)) : Prop :=
  Epi q ∧ ∀ {Z : Scheme.{0}} (p : Z ⟶ Spec (.of K)) (u : N ⟶ Z),
    u ≫ p = q ≫ f → (∀ x y : N, q x = q y → u x = u y) → ∃ v : X ⟶ Z, q ≫ v = u

open Stacks.Curves in
theorem effective_normalization {f : X ⟶ Spec (.of K)} (facts : NumberingFibreFacts f g)
    [IsLocallyNoetherian X] :
    Effective (X.normalization (finite_irreducibleComponents_of_isCompact X)) f := by
  let _ : X.Over (Spec (.of K)) := ⟨f⟩
  let _ : IsProper f := facts.proper
  let _ : LocallyOfFiniteType (X ↘ Spec (.of K)) :=
    @IsProper.toLocallyOfFiniteType _ _ f facts.proper
  let _ : QuasiCompact (X ↘ Spec (.of K)) := inferInstanceAs (QuasiCompact f)
  have hn : HasAtWorstNodalSingularities K X := facts.nodal
  let _ : IsReduced X := isReduced_of_hasAtWorstNodalSingularities K X hn
  have chain := isGlueingChain_normalizationOver_of_forall_isMulticrossSingularity
    K X facts.dimension.le (by
      intro x hs
      have hc := isClosed_singleton_of_not_isRegularLocalRing
        (isNagataScheme_of_locallyOfFiniteType_over_field K f) facts.dimension.le hs
      have regular : InfinitesimalLifting.SmoothAt f x ↔
          IsRegularLocalRing (X.presheaf.stalk x) :=
        Set.ext_iff.mp (smoothAt_locus_eq_regular_locus K f) x
      have node := (hn x hc).resolve_left (fun h => hs (regular.mp h))
      exact IsOrdinaryDoublePoint.isMulticrossSingularity
        ((isNode_iff_isOrdinaryDoublePoint_of_isAlgClosed K X x).mp node))
  exact ⟨(chain_surj_epi chain).2, fun {_} p u overK ker => through_chain chain p u overK ker⟩

theorem Effective.precompose {q : N ⟶ X} {f : X ⟶ Spec (.of K)}
    (d : Effective q f) (i : Y ≅ N) : Effective (i.hom ≫ q) f := by
  have : Epi q := d.1
  refine ⟨inferInstance, ?_⟩
  intro Z p u h ker
  obtain ⟨v,hv⟩ := d.2 p (i.inv ≫ u) (by rw [Category.assoc, h, ← Category.assoc,
    Iso.inv_hom_id_assoc]) (by
      intro x y e
      apply ker (i.inv x) (i.inv y)
      simpa only [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc] using e)
  exact ⟨v, by rw [Category.assoc, hv, Iso.hom_inv_id_assoc]⟩

theorem iso_of_same_fibres {a : N ⟶ X} {b : N ⟶ Y} {f : X ⟶ Spec (.of K)}
    {p : Y ⟶ Spec (.of K)} (da : Effective a f) (db : Effective b p)
    (base : a ≫ f = b ≫ p) (same : ∀ x y : N, a x = a y ↔ b x = b y) :
    ∃ e : X ≅ Y, a ≫ e.hom = b ∧ e.hom ≫ p = f := by
  have : Epi a := da.1
  have : Epi b := db.1
  obtain ⟨s,hs⟩ := da.2 p b base.symm (fun x y => (same x y).mp)
  obtain ⟨t,ht⟩ := db.2 f a base (fun x y => (same x y).mpr)
  have st : s ≫ t = 𝟙 X := (cancel_epi a).mp (by rw [← Category.assoc, hs, ht, Category.comp_id])
  have ts : t ≫ s = 𝟙 Y := (cancel_epi b).mp (by rw [← Category.assoc, ht, hs, Category.comp_id])
  exact ⟨⟨s,t,st,ts⟩,hs, (show s ≫ p = f from
    (cancel_epi a).mp (by rw [← Category.assoc, hs, base]))⟩

/-- Points in a field fibre lying over a section coincide. In particular
we do not assume injectivity of a base change on all topological points. -/
theorem over_section {S V : Scheme.{0}} {p : V ⟶ S} [IsSeparated p]
    {j : X ⟶ V} {q : X ⟶ Spec (.of K)} {a : Spec (.of K) ⟶ S}
    (cart : IsPullback j q p a) (s : S ⟶ V) (hs : s ≫ p = 𝟙 _)
    {x y : X} (hx : j x = s (a default)) (hy : j y = s (a default)) : x = y := by
  let t := cart.lift (a ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hit (z : X) (hz : j z = s (a default)) : t default = z := by
    apply point_on_section cart s hs t (cart.lift_snd ..) (cart.lift_fst ..)
    have e : p (s (a default)) = a default :=
      congrArg (fun u : S ⟶ S => u (a default)) hs
    rw [hz, e]
  exact (hit x hx).symm.trans (hit y hy)

end Moduli.Curves.Clutching.FibreDescent

namespace Moduli.Curves.PointedBoundary

open Moduli.Curves.Clutching Moduli.Curves.Clutching.FibreDescent

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
  {g n k : ℕ} {G : DeltaGN.StableGraph g n}
  {B : BigFppfSite.{0}} {hZ : B.Contains integerBase} {hC : B.Contains (Spec (.of ℂ))}
  {P : VertexModels B hZ hC G} (Q : P.PinchingData)
  {f : X ⟶ Spec (.of K)} {m : Fin n → X} {l : Fin k → X} (D : FibreNumbering f m l)

namespace VertexModels.PinchingData

/-- A normalized curve over a point of the product, with a labelling of all
flags. The two branches at a loop may be interchanged independently. -/
structure NormalizedInput (D : FibreNumbering f m l) (P : VertexModels B hZ hC G) where
  p : Spec (.of K) ⟶ P.product
  j : X.normalizationScheme (@finite_irreducibleComponents_of_isCompact X D.locallyNoetherian) ⟶
    P.components.total
  cart : IsPullback j
    (X.normalization (@finite_irreducibleComponents_of_isCompact X D.locallyNoetherian) ≫ f)
    P.components.projection p
  edge : Fin D.edgeCount ≃ G.graph.Edge
  side : Fin D.edgeCount → Equiv.Perm (Fin 2)
  flags : ∀ e t, j (D.flags e t).val = P.components.flag (edge e, side e t) (p default)
  legs : ∀ i, j (D.liftedMark i) = P.components.leg i (p default)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reassemble (facts : NumberingFibreFacts f g) (R : NormalizedInput D P) :
    ∃ b : X ⟶ P.components.curve Q.affine, IsPullback b f (P.family Q.affine) R.p ∧
      (∀ i, b (m i) = P.components.gluedMark Q.affine i (R.p default)) ∧
      ∀ e, b (D.nodes e).val = P.components.node Q.affine (R.edge e) (R.p default) := by
  let _ : IsLocallyNoetherian X := D.locallyNoetherian
  let _ : IsProper f := facts.proper
  let _ : LocallyOfFinitePresentation f := locallyOfFinitePresentation facts.relNodal.1.1
  let ν := X.normalization (finite_irreducibleComponents_of_isCompact X)
  let π := P.family Q.affine
  let q := pullback.snd π R.p
  let b := pullback.fst π R.p
  let L := P.components.pinch Q.affine
  have sq : IsPullback b q π R.p := IsPullback.of_hasPullback _ _
  let _ : IsProper π := Q.proper
  let _ : Flat π := flat Q.nodal.1.1
  let _ : LocallyOfFinitePresentation π := locallyOfFinitePresentation Q.nodal.1.1
  let _ : GeometricallyConnected π := P.family_connected Q.affine
  let _ : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) sq Q.proper
  let _ : GeometricallyConnected q := MorphismProperty.of_isPullback
    (P := @GeometricallyConnected) sq (P.family_connected Q.affine)
  have nodal := IsAtWorstNodalOfRelativeDimensionOne.of_isPullback sq Q.nodal
  let _ : LocallyOfFinitePresentation q := locallyOfFinitePresentation nodal.1.1
  let _ : LocallyOfFiniteType q := @IsProper.toLocallyOfFiniteType _ _ q ‹IsProper q›
  let _ : IsLocallyNoetherian (pullback π R.p) := LocallyOfFiniteType.isLocallyNoetherian q
  let _ := P.projection_smooth_one
  let _ : IsProper P.components.projection := P.components.proper_projection
  have comm : (R.j ≫ L.glue) ≫ π = (ν ≫ f) ≫ R.p := by
    change (R.j ≫ L.glue) ≫ L.toBase = _
    rw [Category.assoc, L.glue_over]
    exact R.cart.w
  let a := sq.lift (R.j ≫ L.glue) (ν ≫ f) comm
  have ab : a ≫ b = R.j ≫ L.glue := sq.lift_fst ..
  have aq : a ≫ q = ν ≫ f := sq.lift_snd ..
  have sz : IsPullback R.j a L.glue b := by
    apply IsPullback.of_bot _ ab.symm sq
    rw [aq]
    change IsPullback R.j (ν ≫ f) (L.glue ≫ L.toBase) R.p
    rw [L.glue_over]
    exact R.cart
  obtain ⟨e,he⟩ := L.normalization_after_field sq sz
  have eff : Effective a q := by
    rw [← he]
    exact (effective_normalization (CutComparison.numberingFactsOfNodal q nodal)).precompose e
  have flag (i t) : b (a (D.flags i t).val) = L.node (R.edge i) (R.p default) := by
    rw [← Scheme.Hom.comp_apply, ab, Scheme.Hom.comp_apply, R.flags]
    exact congrArg (fun u : P.product ⟶ P.components.curve Q.affine => u (R.p default)) (L.glue_flag (R.edge i) (R.side i t))
  have same (x y) : ν x = ν y ↔ a x = a y := by
    constructor
    · intro h
      by_cases sm : ν x ∈ f.smoothLocus
      · exact congrArg a (normalization_injective_over_smooth f h sm)
      obtain ⟨i,hi⟩ := D.nodes.surjective
        ⟨ν x, fun t => sm (Scheme.Hom.mem_smoothLocus.mpr t)⟩
      have ni : (D.nodes i).val = ν x := congrArg Subtype.val hi
      obtain ⟨s,hs⟩ := (D.flags i).surjective ⟨x,ni.symm⟩
      obtain ⟨t,ht⟩ := (D.flags i).surjective ⟨y,h.symm.trans ni.symm⟩
      rw [← show (D.flags i s).val = x from congrArg Subtype.val hs,
          ← show (D.flags i t).val = y from congrArg Subtype.val ht]
      exact over_section sq (L.node (R.edge i)) (L.node_over _) (flag i s) (flag i t)
    · intro h
      by_cases sm : a x ∈ q.smoothLocus
      · have he' (z) : (pullback π R.p).normalization
            (finite_irreducibleComponents_of_isCompact _) (e.hom z) = a z :=
          congrArg (fun u : X.normalizationScheme (finite_irreducibleComponents_of_isCompact X) ⟶
            pullback π R.p => u z) he
        have eq := normalization_injective_over_smooth q
          ((he' x).trans (h.trans (he' y).symm)) (by rw [he']; exact sm)
        exact congrArg ν ((Scheme.homeoOfIso e).injective eq)
      have bad : b (a x) ∉ π.smoothLocus := by
        rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq
          (Or.inl (inferInstanceAs (Flat π)))] at sm
        exact sm
      obtain ⟨d,hd,_⟩ := P.components.singular_is_node Q.affine P.smooth bad
      have base : π (b (a x)) = R.p default := by
        rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, Subsingleton.elim (q _) default]
      change L.node d (π (b (a x))) = b (a x) at hd
      rw [base] at hd
      obtain ⟨i,rfl⟩ := R.edge.surjective d
      have hit (z) (hz : a z = a x) : ν z = (D.nodes i).val := by
        have hh : L.glue (R.j z) = L.node (R.edge i) (R.p default) := by
          rw [← Scheme.Hom.comp_apply, ← ab, Scheme.Hom.comp_apply, hz]
          exact hd.symm
        obtain ⟨t,ht⟩ := (L.glue_eq_node_iff _ _ _).mp hh
        obtain ⟨s,rfl⟩ := (R.side i).surjective t
        have eq := over_section R.cart (P.components.flag (R.edge i, R.side i s))
          (P.components.flag_over _) ht (R.flags i s)
        exact (congrArg ν eq).trans (D.flags i s).property
      exact (hit x rfl).trans (hit y h.symm).symm
  obtain ⟨u,hu,up⟩ := iso_of_same_fibres (effective_normalization facts) eff aq.symm same
  have top : IsPullback u.hom f q (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨up.trans (Category.comp_id _).symm⟩
  have outer := top.paste_horiz sq
  rw [Category.id_comp] at outer
  have calcMap : ν ≫ u.hom ≫ b = R.j ≫ L.glue := by rw [← Category.assoc, hu, ab]
  refine ⟨u.hom ≫ b, outer, ?_, ?_⟩
  · intro i
    rw [← D.mark_over i, ← Scheme.Hom.comp_apply, calcMap, Scheme.Hom.comp_apply, R.legs]
    rfl
  · intro i
    have hi : ν (D.flags i 0).val = (D.nodes i).val := (D.flags i 0).property
    rw [← hi, ← Scheme.Hom.comp_apply, calcMap, Scheme.Hom.comp_apply, R.flags]
    exact congrArg (fun u : P.product ⟶ P.components.curve Q.affine => u (R.p default))
      (L.glue_flag (R.edge i) (R.side i 0))

end VertexModels.PinchingData
end Moduli.Curves.PointedBoundary
end
