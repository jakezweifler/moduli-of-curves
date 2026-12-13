module

public import Moduli.Geometry.ClutchingPinchGenus
public import Moduli.Geometry.SteinPieces
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Curves.NodalVectorFieldsVanishing
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyBaseChange

/-!
# Stability on the pointed pinched family

A slot on a vertex curve becomes either one of the surviving markings or
a branch of a node. This lets us transport the point stabilizer of the
special points to a subgroup of the stabilizer on the smooth vertex.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Moduli.CGP
open Moduli.Curves.Clutching Moduli.Curves.StablePair
open Moduli.Curves.LocalBranches Moduli.CGP.DeltaG

namespace Moduli.Curves.PointedBoundary.VertexModels

open Atlas.CurveModel ComponentAutomorphisms Stacks.Curves

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
    {G : DeltaGN.StableGraph g n} {K : Type} [Field K]

/-- The automorphisms to test on each individual smooth factor. -/
def FiniteVertexAut (P : VertexModels B hZ hC G) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L], B.Contains (Spec (.of L)) →
    ∀ (b : Spec (.of L) ⟶ P.product) (i : G.graph.Vertex),
      let D := P.components.baseChange b
      Finite (FixedAut (D.π i) (D.mark i))

namespace PinchingData

variable {P : VertexModels B hZ hC G} (Q : PinchingData P)

section Field

variable {X : Scheme.{0}} {p : X ⟶ Spec (.of K)}
  {b : Spec (.of K) ⟶ P.product} {j : X ⟶ P.components.curve Q.affine}

/-- Number the components by the very equivalence coming from the pinching.
No selected edges are needed for the automorphism argument. -/
private theorem number_fibre [IsAlgClosed K] [LocallyOfFinitePresentation p]
    (facts : NumberingFibreFacts p (genus p)) (L : IsLocallyNoetherian X)
    (v : G.graph.Vertex ≃ ↥(irreducibleComponents
      (X.normalizationScheme (@finite_irreducibleComponents_of_isCompact X L))))
    (nodes : G.graph.Edge ≃ FibreNodes p)
    (m : Fin n → X) (hm : ∀ i, m i ∈ p.smoothLocus) :
    Nonempty (FibreNumbering p m (Fin.elim0 : Fin 0 → X)) := by
  classical
  let _ := L
  let H := finite_irreducibleComponents_of_isCompact X
  let ν := X.normalization H
  let _ : X.Over (Spec (.of K)) := ⟨p⟩
  let _ : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType p)
  let _ : IsProper p := facts.proper
  have two (q : FibreNodes p) : Set.encard {z | ν z = q.val} = (2 : ℕ) := by
    have node := (facts.nodal q.val (closed_node p facts.relNodal q)).resolve_left
      (fun hs => q.property (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap p q.val hs))
    exact encard_normalizationFiber_eq_two_of_isNode facts.dimension H q.val node
  let _ : Surjective ν := X.surjective_normalization _
  choose t ht using fun i => ν.surjective (m i)
  refine ⟨{ locallyNoetherian := L
            vertexCount := G.graph.vertexCount
            edgeCount := G.graph.edgeCount
            vertices := v
            nodes := nodes
            flags := ?_
            liftedMark := t
            mark_over := ht
            unique_mark_lift := fun i z hz => normalization_injective_over_smooth p
              (hz.trans (ht i).symm) (by rw [hz]; exact hm i)
            label := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
            selected_eq := fun i => Fin.elim0 i }⟩
  intro i
  let Z : Set (X.normalizationScheme H) := {z | ν z = (nodes i).val}
  have hZ : Z.encard = (2 : ℕ) := two (nodes i)
  letI := (Set.finite_of_encard_eq_coe hZ).fintype
  exact (Fintype.equivFinOfCardEq (ENat.natCast_inj.mp ((Set.coe_fintypeCard Z).trans hZ))).symm

/-- The marked points on each vertex land in the special set after pinching.
For a leg the two section maps coincide by the cartesian square. -/
theorem slot_special [LocallyOfFinitePresentation p]
    (sq : IsPullback j p (P.family Q.affine) b)
    (m : Fin n → (Spec (.of K) ⟶ X)) (hm : ∀ i, m i ≫ p = 𝟙 _)
    (hj : ∀ i, m i ≫ j = b ≫ P.components.gluedMark Q.affine i)
    (a : (P.components.baseChange b).total ⟶ X)
    (ha : a ≫ j = P.components.mapTotal b ≫ P.components.glue Q.affine)
    (hp : a ≫ p = (P.components.baseChange b).projection)
    (x : G.Slot) :
    let r := (P.components.baseChange b).slot x ≫ a
    ¬ (p.stalkMap (r default)).hom.FormallySmooth ∨ ∃ i, r default = m i default := by
  intro r
  have hr : r ≫ j = b ≫ P.components.slot x ≫ P.components.glue Q.affine := by
    change ((P.components.baseChange b).slot x ≫ a) ≫ j = _
    rw [Category.assoc, ha, ← Category.assoc,
      P.components.slot_mapTotal, Category.assoc]
  rcases G.slot_cases x with ⟨i,hx⟩ | ⟨e,t,hx⟩
  · right
    have he : r = m i := by
      apply sq.hom_ext
      · rw [hr, hx, hj]
        rfl
      · change ((P.components.baseChange b).slot x ≫ a) ≫ p = _
        rw [Category.assoc, hp, Clutching.Components.slot_over, hm]
    exact ⟨i, congrArg (fun q : Spec (.of K) ⟶ X => q default) he⟩
  · left
    let _ : LocallyOfFinitePresentation (P.family Q.affine) :=
      locallyOfFinitePresentation Q.nodal.1.1
    have hnode : r ≫ j = b ≫ P.components.node Q.affine e := by
      rw [hr, hx, ← P.components.flag_node Q.affine e t]
      rfl
    intro hs
    have hsm := Scheme.Hom.mem_smoothLocus.mpr hs
    rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (.inl (flat Q.nodal.1.1))] at hsm
    change j (r default) ∈ (P.family Q.affine).smoothLocus at hsm
    rw [← Scheme.Hom.comp_apply, hnode, Scheme.Hom.comp_apply] at hsm
    exact Q.singular e _ hsm

set_option maxHeartbeats 2400000 in
/-- The finite stabilizers of the smooth factors suffice for the fibre,
including loops and parallel edges. -/
theorem finite_at_field [IsAlgClosed K] (hk : B.Contains (Spec (.of K)))
    (aut : P.FiniteVertexAut) (sq : IsPullback j p (P.family Q.affine) b)
    (m : Fin n → (Spec (.of K) ⟶ X)) (hm : ∀ i, m i ≫ p = 𝟙 _)
    (hj : ∀ i, m i ≫ j = b ≫ P.components.gluedMark Q.affine i) :
    Finite (FixedAut p m) := by
  let _ : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) sq Q.proper
  let _ : IsSeparated p := @IsProper.toIsSeparated _ _ p ‹IsProper p›
  let hn := IsAtWorstNodalOfRelativeDimensionOne.of_isPullback sq Q.nodal
  let _ : GeometricallyConnected p :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq (P.family_connected Q.affine)
  let facts := CutComparison.numberingFactsOfNodal p hn
  let _ : LocallyOfFinitePresentation p := locallyOfFinitePresentation hn.1.1
  let _ : LocallyOfFinitePresentation (P.family Q.affine) :=
    locallyOfFinitePresentation Q.nodal.1.1
  let _ : Flat (P.family Q.affine) := flat Q.nodal.1.1
  let _ : IsSeparated (P.family Q.affine) :=
    @IsProper.toIsSeparated _ _ (P.family Q.affine) Q.proper
  let _ : X.Over (Spec (.of K)) := ⟨p⟩
  let _ : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType p)
  let _ : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let _ : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  let _ : IsReduced X := isReduced_of_hasAtWorstNodalSingularities K X facts.nodal
  let H := finite_irreducibleComponents_of_isCompact X
  let D := P.components.baseChange b
  obtain ⟨e,v,ha,hp,hr⟩ := P.normalized_components Q.affine sq
  obtain ⟨nodes⟩ := node_bijection sq (P.components.node Q.affine)
    (P.components.node_over Q.affine) Q.singular
    (fun _ hx => P.components.singular_is_node Q.affine P.smooth hx)
  have smooth (i : Fin n) : m i default ∈ p.smoothLocus := by
    rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (.inl ‹Flat (P.family Q.affine)›)]
    change j (m i default) ∈ (P.family Q.affine).smoothLocus
    rw [← Scheme.Hom.comp_apply, hj, Scheme.Hom.comp_apply]
    exact P.components.gluedMark_smooth Q.affine P.smooth i _
  obtain ⟨N⟩ := number_fibre (G := G) facts ‹IsLocallyNoetherian X› v nodes
    (fun i => m i default) smooth
  refine finite_fixedAut_of_numbering m N ?_
  intro w
  obtain ⟨i, hi⟩ := v.surjective (N.vertices w)
  let _ : IsOpenImmersion (D.part i) := (sigmaOpenCover D.X).map_prop i
  obtain ⟨d,hd⟩ := normalized_piece_iso H (N.vertices w) (D.part i ≫ e.hom)
    ((hr i).trans (congrArg Subtype.val hi))
  change d.hom ≫ (pieceIdeal N w).subschemeι = D.part i ≫ e.hom at hd
  let a := e.hom ≫ X.normalization H
  have hw : d.hom ≫ pieceMap N w = D.part i ≫ a := by
    exact (Category.assoc d.hom (pieceIdeal N w).subschemeι _).symm.trans
      ((congrArg (· ≫ X.normalization H) hd).trans (Category.assoc _ _ _))
  have hw' : d.hom ≫ pieceMap N w ≫ p = D.π i := by
    exact (Category.assoc d.hom (pieceMap N w) p).symm.trans
      ((congrArg (· ≫ p) hw).trans ((Category.assoc _ _ _).trans
        ((congrArg (D.part i ≫ ·) hp).trans (D.part_projection i))))
  have hd' : d.inv ≫ D.π i = pieceMap N w ≫ p := d.inv_comp_eq.mpr hw'.symm
  apply finite_pointStabilizer_of_iso _ (D.π i) d.symm hd' _
    (Set.range (fun t => D.mark i t default))
  · rintro ⟨_,t,rfl⟩
    have he : pieceMap N w (d.hom (D.mark i t default)) = (D.slot ⟨i,t⟩ ≫ a) default :=
      congrArg (fun z : D.X i ⟶ X => z (D.mark i t default)) hw
    change ¬ (p.stalkMap (pieceMap N w (d.hom (D.mark i t default)))).hom.FormallySmooth ∨
      ∃ r, pieceMap N w (d.hom (D.mark i t default)) = m r default
    rw [he]
    exact Q.slot_special sq m hm hj a ha hp ⟨i,t⟩
  · exact finite_pointStabilizer_of_sections (D.mark i) (D.over i) _
      (fun t => ⟨t,rfl⟩) (aut K hk b i)

end Field

set_option maxHeartbeats 2500000 in
/-- Represent the cartesian fibre of the pointed object by the scheme
pullback. Its marks are precisely the pullbacks of the surviving legs. -/
theorem finite_vertical [IsAlgClosed K] (aut : P.FiniteVertexAut)
    (Y : Pointed.Family B hZ n) (β : Y.curve.base.left.1 ≅ Spec (.of K))
    (u : Y ⟶ Q.pointed) : Finite Y.VerticalAut := by
  let F := schemeSpaceFunctor B integerBase hZ
  let T := BigFppfOver.toScheme B integerBase hZ
  let t : Y.curve.base ⟶ Q.absoluteBase := u.val.baseMap
  let V := pullback Q.projection t
  let j := pullback.fst Q.projection t
  let p := pullback.snd Q.projection t
  let m (i : Fin n) := pullback.lift (t ≫ Q.sectionMap i) (𝟙 Y.curve.base)
    (by rw [Category.assoc, Q.section_over, Category.comp_id, Category.id_comp] :
      (t ≫ Q.sectionMap i) ≫ Q.projection = 𝟙 _ ≫ t)
  have mj (i : Fin n) : m i ≫ j = t ≫ Q.sectionMap i := pullback.lift_fst ..
  have mp (i : Fin n) : m i ≫ p = 𝟙 _ := pullback.lift_snd ..
  have orig : IsPullback u.val.totalMap Y.curve.toBase (F.map Q.projection) (F.map t) :=
    u.val.cartesian
  have rep : IsPullback (F.map j) (F.map p) (F.map Q.projection) (F.map t) :=
    isPullback_schemeSpaceMap_iff.mpr (IsPullback.of_hasPullback Q.projection t)
  let e : Y.curve.total ≅ F.obj V := orig.isoIsPullback _ _ rep
  have ej : e.hom ≫ F.map j = u.val.totalMap := orig.isoIsPullback_hom_fst _ _ rep
  have ep : e.hom ≫ F.map p = Y.curve.toBase := orig.isoIsPullback_hom_snd _ _ rep
  have he : F.map p = e.inv ≫ Y.curve.toBase := (e.inv_comp_eq.mpr ep.symm).symm
  have hm (i : Fin n) : F.map (m i) = Y.mark i ≫ e.hom := by
    apply rep.hom_ext
    · erw [← F.map_comp, mj, F.map_comp, Category.assoc, ej]
      exact (u.property i).symm
    · erw [← F.map_comp, mp, F.map_id, Category.assoc, ep, Y.section_comp]; rfl
  apply finite_vertical_of_scheme Y β e p m he hm
  let _ := Space.preservesLimitsOfShape_walkingCospan_toScheme B integerBase hZ
  have sq : IsPullback (T.map j) (T.map p) (P.family Q.affine) (T.map t) :=
    (IsPullback.of_hasPullback Q.projection t).map T
  have field : IsPullback (T.map j) (T.map p ≫ β.hom) (P.family Q.affine)
      (β.inv ≫ T.map t) := by
    apply sq.of_iso' (Iso.refl _) (Iso.refl _) β.symm (Iso.refl _)
    · simp
    · simp
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · simp
  have hk : B.Contains (Spec (.of K)) := B.contains_of_mono β.inv Y.curve.base.left.2
  refine Q.finite_at_field hk aut field (fun i => β.inv ≫ T.map (m i)) ?_ ?_
  · intro i
    rw [Category.assoc, ← Category.assoc (T.map (m i)), ← T.map_comp, mp,
      T.map_id, Category.id_comp, Iso.inv_hom_id]
  · intro i
    erw [Category.assoc, ← T.map_comp, mj, T.map_comp, Category.assoc]
    rfl

/-- Positive marking number. The product, scheme pinching, and its node and
marking sections are the ones in the original definition of StablePinching. -/
theorem pointed_stable {m : ℕ} {G : DeltaGN.StableGraph g (m+1)}
    {P : VertexModels B hZ hC G} (Q : PinchingData P)
    (h : DeltaGN.StableRange g (m+1)) (aut : P.FiniteVertexAut) :
    Pointed.IsStable g Q.pointed := by
  refine Q.stable ⟨Q.prestable, Q.fibreGenus Q.genus_eq, ?_⟩
  intro K _ _ Y β u
  exact ⟨fun _ => h, fun _ => Q.finite_vertical aut Y β u⟩

end PinchingData
end Moduli.Curves.PointedBoundary.VertexModels
end
