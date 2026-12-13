module

public import Moduli.Geometry.BoundarySmoothModuli
public import Moduli.Geometry.TupleSheetDensity
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.RegularGerm
import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
import StacksFrontier.Topology.Noetherian.LocallyConnected

/-!
# Density of the exact node count in the actual boundary chart

The Fitting incidence agrees with the normalization of the boundary.
Use it to count all nodes after generizing the given tuple. The auxiliary
local arguments are included here because the corresponding helpers in
BoundaryFibre and BoundaryGraphCompatibility are private to those files.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP

namespace Moduli.Curves.PointedBoundary.Atlas.CurveModel

open LocalBranches PointedFamilyBoundary Stacks.Divisors

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)

namespace TupleDensity

/-- Every finite power of a finite branch map is finite over the chart. -/
theorem finite_tuple_power {D U : Scheme.{0}} (ν : D ⟶ U)
    [IsFinite ν] (k : ℕ) : IsFinite (BoundaryComplex.base ν k) := by
  induction k with
  | zero =>
    let F := fun _ : Fin 0 => ν
    let back := WidePullback.lift (arrows := F) (𝟙 U) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    let e : BoundaryComplex.Power ν 0 ≅ U :=
      { hom := WidePullback.base F
        inv := back
        hom_inv_id := WidePullback.hom_ext F _ _ (fun i => i.elim0) (by simp [back])
        inv_hom_id := WidePullback.lift_base F _ _ _ }
    let _ : IsIso e.hom := e.isIso_hom
    exact inferInstanceAs (IsFinite e.hom)
  | succ k ih =>
    let F := fun _ : Fin k => ν
    let G := fun _ : Fin (k + 1) => ν
    let b := WidePullback.base F
    let rest := WidePullback.lift (arrows := F) (WidePullback.base G)
      (fun i : Fin k => WidePullback.π G i.succ) (fun _ => WidePullback.π_arrow _ _)
    let splitMap : BoundaryComplex.Power ν (k + 1) ⟶ pullback ν b :=
      pullback.lift (WidePullback.π G 0) rest (by
        simpa only [rest, b, WidePullback.lift_base] using WidePullback.π_arrow G 0)
    let parts : Fin (k+1) → (pullback ν b ⟶ D) := Fin.cases (pullback.fst ν b)
      (fun i => pullback.snd ν b ≫ WidePullback.π F i)
    have hparts (i : Fin (k+1)) : parts i ≫ ν = pullback.snd ν b ≫ b := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact pullback.condition
      · exact (Category.assoc _ _ _).trans (congrArg (pullback.snd ν b ≫ ·) (WidePullback.π_arrow F j))
    let back := WidePullback.lift (arrows := G) (pullback.snd ν b ≫ b) parts hparts
    let e : BoundaryComplex.Power ν (k+1) ≅ pullback ν b :=
      { hom := splitMap
        inv := back
        hom_inv_id := by
          apply WidePullback.hom_ext
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [splitMap, back, parts, b, F, G]
            · simp [splitMap, back, parts, rest, b, F, G]
          · simp [splitMap, back, rest, b, F, G]
        inv_hom_id := by
          apply pullback.hom_ext
          · simp [splitMap, back, parts, b, F, G]
          · apply WidePullback.hom_ext
            · intro j
              simp [splitMap, rest, back, parts, b, F, G]
            · simp [splitMap, rest, back, b, F, G] }
    let _ : IsFinite b := ih
    have w : e.hom ≫ pullback.snd ν b ≫ b = BoundaryComplex.base ν (k+1) := by
      simp [e, splitMap, rest, b, F, G, BoundaryComplex.base]
    let _ : IsIso e.hom := e.isIso_hom
    let _ : IsFinite e.hom := inferInstance
    exact w ▸ inferInstanceAs (IsFinite (e.hom ≫ pullback.snd ν b ≫ b))

private theorem support_eq_of_geometric_tests (B : BigFppfSite.{0}) {U : Scheme.{0}}
(hU : B.Contains U) (D E : U.IdealSheafData)
(test : ∀ {k : Type} [Field k] [IsAlgClosed k], B.Contains (Spec (.of k)) →
∀ p : Spec (.of k) ⟶ U, (∀ z, p z ∉ D.support) ↔ (∀ z, p z ∉ E.support)) :
(D.support : Set U) = (E.support : Set U) := by
  classical
  apply Set.ext
  intro u
  let K := AlgebraicClosure (U.residueField u)
  let p : Spec (.of K) ⟶ U :=
  Spec.map (CommRingCat.ofHom (algebraMap (U.residueField u) K)) ≫ U.fromSpecResidueField u
  have ht := test (chartPointField_in_site B hU (𝟙 U) u) p
  have hp (z : Spec (.of K)) : p z = u :=
  Scheme.fromSpecResidueField_apply (X := U) u _
  change u ∈ D.support ↔ u ∈ E.support
  simpa only [hp, forall_const, not_not] using (not_congr ht)

/-- Test both smooth-complement criteria on the same geometric points of the chart. -/
private theorem presentation_support_eq (h : DeltaGN.StableRange g n) :
(A.presentation.divisor.support : Set A.presentation.U.left.1) =
(A.divisor.support : Set A.groupoid.objects.left) := by
  let P := A.presentation
  apply support_eq_of_geometric_tests B (U := P.U.left.1) A.objects_in_site P.divisor A.divisor
  intro k _ _ hk p
  let T : BigFppfOver B (DeltaG.complexBaseObject B hZ hC).left.1
    (DeltaG.complexBaseObject B hZ hC).left.2 :=
    Over.mk (ObjectProperty.homMk (p ≫ P.U.hom.hom) :
    B.obj hk ⟶ (DeltaG.complexBaseObject B hZ hC).left)
  let a : T ⟶ P.U := Over.homMk (ObjectProperty.homMk p) rfl
  exact (P.smoothComplement h a).trans (A.smoothComplement T a).symm

theorem incidence_support (h : DeltaGN.StableRange g n) :
    Set.range (singularMap C.π) = A.divisor.support := by
  let P := A.presentation
  let Q := globalNodeModel C
  let _ : IsLocallyNoetherian P.U.left.1 := A.locallyNoetherian
  have base_id : Q.toBase.left.hom ≫
      (P.testBaseIso (Over.mk (𝟙 P.U))).hom =
      𝟙 P.U.left.1 := by
    let L := BigFppfOver.toScheme B integerBase hZ
    change L.map (eqToHom A.family_base.symm) ≫
      L.map (eqToHom A.family_base) = 𝟙 _
    rw [← L.map_comp, eqToHom_trans, eqToHom_refl, L.map_id]
  have hid := (congrArg
    (fun f : P.U.left.1 ⟶ P.U.left.1 => P.divisor.comap f)
    base_id).trans P.divisor.comap_id
  exact (P.node_image Q).symm.trans
    ((congrArg
      (fun D : P.U.left.1.IdealSheafData =>
        (D.support : Set P.U.left.1)) hid).trans
      (presentation_support_eq (A := A) h))

/-- Regularity is needed only at points on the divisor. It descends from the
strict normal-crossings neighbourhood supplied by the atlas. -/
private theorem regularAtBoundary {U : Scheme.{0}} [IsLocallyNoetherian U]
    {D : U.IdealSheafData} (hD : IsNormalCrossingsDivisor D) (u : U)
    (hu : u ∈ D.support) : IsRegularLocalRing (U.presheaf.stalk u) := by
  change u ∈ (D.support : Set U) at hu
  rw [← Scheme.IdealSheafData.range_subschemeι] at hu
  obtain ⟨y, rfl⟩ := hu
  obtain ⟨V, p, hV, he, ⟨v, hv⟩, hstrict⟩ := hD.2 y
  let _ : Etale p := he
  have hvD : v ∈ (D.comap p).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change p v ∈ (D.support : Set U)
    rw [hv, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨y, rfl⟩
  change v ∈ ((D.comap p).support : Set V) at hvD
  rw [← Scheme.IdealSheafData.range_subschemeι] at hvD
  obtain ⟨w, rfl⟩ := hvD
  rw [← hv]
  exact (isRegularLocalRing_stalk_iff_of_etale p _).mp (hstrict.2 w).1

theorem charts (h : DeltaGN.StableRange g n) :
HasTransverseNodeCharts (singularMap C.π) := by
  let P := A.presentation
  let Q := globalNodeModel C
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : IsProper C.π := Q.proper
  let _ : LocallyOfFinitePresentation C.π := Q.locallyFP
  have hn : IsAtWorstNodalOfRelativeDimensionOne C.π := Q.nodal
  intro u
  obtain ⟨V, r, W, cov, dis, closed⟩ := separate_nodes C.π hn u
  let _ : Etale V.toBase := V.etale_toBase
  let _ : IsLocallyNoetherian V.scheme := LocallyOfFiniteType.isLocallyNoetherian V.toBase
  refine ⟨V, r, W, cov, dis, closed, markedSheetTests_of_arcs _ W closed ?_ ?_ ?_⟩
  · intro z hz
    obtain ⟨⟨j, hj⟩⟩ := hz
    have him : z ∈ V.toBase ⁻¹' Set.range (singularMap C.π) := by
      rw [range_on_separated_chart _ _ W cov]
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    rw [incidence_support C h] at him
    exact (isRegularLocalRing_stalk_iff_of_etale V.toBase z).mpr
      (regularAtBoundary A.normalCrossings (V.toBase z) him)
  · intro j z
    let _ := closed j
    exact principal_on_separated_node_sheet C.π V.toBase (W j)
      (equationChart _ (IsAtWorstNodalOfRelativeDimensionOne.of_isPullback
      (IsPullback.of_hasPullback C.π V.toBase) hn)) z
  · exact separateNodeArcs_of_curveArcs C.π (equationChart _ hn) V.toBase
      (fun z => P.chart_arcs Q (chartPointField_in_site B A.objects_in_site V.toBase z) _)
      W dis closed

/-- The Fitting incidence of a transverse family is normal, hence already
recovers the same normalized boundary with its map to the atlas. -/
theorem incidence_iso {X U : Scheme.{0}}
    [IsLocallyNoetherian U]
    (f : X ⟶ U) [IsProper f] [LocallyOfFinitePresentation f]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) (D : U.IdealSheafData)
    [IsReduced D.subscheme] (hs : Set.range (singularMap f) = D.support)
    (ht : HasTransverseNodeCharts (singularMap f)) :
    ∃ e : divisorNormalizationScheme D ≅ (relativeSingularIdeal f).subscheme,
      e.hom ≫ singularMap f = BoundaryComplex.normalizationToAmbient D := by
  let n := singularMap f
  let _ : IsFinite n := finite_singularMap f hf
  let _ : Unramified n := hf.2
  let _ : IsLocallyNoetherian (relativeSingularIdeal f).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian n
  let _ : IsNormal (relativeSingularIdeal f).subscheme :=
    normal_of_smoothable_sheets (smoothableSheets_of_transverse n ht)
  have hgen := genericSingle_of_unique_over_generic D n hs (by
    intro x hx
    apply (mem_atMostOneNodeOpen_iff n _).mpr
    intro k _ _ a b hab ha
    exact unique_geometric_lifts_at_generic n ht x hx a b hab ha)
  obtain ⟨e, he⟩ := incidence_is_normalization D n hs
    (birational_incidenceToDivisor D n hs hgen)
  have w : e.hom ≫ BoundaryComplex.normalizationToAmbient D = n := by
    change e.hom ≫ divisorNormalization D ≫ D.subschemeι = n
    rw [← Category.assoc, he, incidenceToDivisor_comp]
  exact ⟨e.symm, (Iso.inv_comp_eq e).mpr w.symm⟩

end TupleDensity

theorem locallyConnected_tuple (I : Labelsᵒᵖ)
    (finite : IsFinite A.branchMap) : LocallyConnectedSpace (A.Tuple I) := by
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : IsFinite A.branchMap := finite
  let _ : IsFinite (BoundaryComplex.base A.branchMap I.unop.card) :=
    TupleDensity.finite_tuple_power A.branchMap _
  let _ : IsLocallyNoetherian (BoundaryComplex.Power A.branchMap I.unop.card) :=
    LocallyOfFiniteType.isLocallyNoetherian (BoundaryComplex.base A.branchMap I.unop.card)
  let _ : LocallyConnectedSpace (BoundaryComplex.Power A.branchMap I.unop.card) :=
    TopologicalSpace.IsLocallyNoetherianSpace.locallyConnectedSpace _
      (isLocallyNoetherianSpace_of_isLocallyNoetherian _)
  exact (BoundaryComplex.isOpen_orderedBranches A.branchMap I.unop.card).locallyConnectedSpace

private theorem tuple_base_value {I : Labelsᵒᵖ} (x : A.Tuple I) :
    tuplePoint x default = x.val := by
  rw [tuplePoint, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply (X := BoundaryComplex.Power A.branchMap I.unop.card) x.val _

/-- Every tuple with at least one label admits a generization that has
exactly the labelled nodes. In particular it stays in the same component. -/
theorem exists_fullyLabelled_generization (I : Labelsᵒᵖ) (pos : 0 < I.unop.card)
    (x : A.Tuple I) :
    ∃ y : A.Tuple I, y ⤳ x ∧ (C.markedGraph h I y).FullyLabelled := by
  let Q := globalNodeModel C
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : IsReduced A.divisor.subscheme := A.reduced
  let _ : IsProper C.π := Q.proper
  let _ : LocallyOfFinitePresentation C.π := Q.locallyFP
  let _ : IsFinite A.branchMap := finite_branchMap C h
  have charts := TupleDensity.charts C h
  obtain ⟨e,he⟩ := TupleDensity.incidence_iso C.π Q.nodal A.divisor
    (TupleDensity.incidence_support C h) charts
  obtain ⟨y,hy,bound⟩ := generize_ordered_branches (singularMap C.π) A.branchMap e he
    charts pos x (tuplePoint x) (tuple_base_value x)
  refine ⟨y,hy,?_⟩
  let F := Classical.choose (C.exists_stableNumbering h I y)
  have hn := (tupleFibreFacts C y).relNodal
  let eq := branchNodeEquiv (C.fibreMap y) hn
    (fibreIncidence (C.fibreMap y) hn (IsPullback.of_hasPullback (basePoint y) C.π).flip)
  have hbase : basePoint y default = BoundaryComplex.base A.branchMap I.unop.card y.val := by
    rw [basePoint, Scheme.Hom.comp_apply, tuple_base_value]
  have le : F.edgeCount ≤ I.unop.card := bound (basePoint y) hbase
    (F.nodes.trans eq.symm).toEmbedding
  have ge : I.unop.card ≤ F.edgeCount := by
    simpa using Fintype.card_le_of_injective F.label F.label.injective
  exact (C.markedGraph h I y).fullyLabelled_iff.mpr (Nat.le_antisymm le ge)

/-- The locus with exactly the labelled nodes is dense. -/
theorem dense_fullyLabelled (I : Labelsᵒᵖ) (pos : 0 < I.unop.card) :
    Dense (DeltaGN.SmoothStrata.Full (C.markedGraph h I)) := by
  intro x
  obtain ⟨y,hy,full⟩ := C.exists_fullyLabelled_generization h I pos x
  exact closure_mono (Set.singleton_subset_iff.mpr
    (show y ∈ DeltaGN.SmoothStrata.Full (C.markedGraph h I) from full))
      (specializes_iff_mem_closure.mp hy)

/-- Openness is the forward local contraction theorem. -/
theorem isOpen_fullyLabelled (I : Labelsᵒᵖ) :
    IsOpen (DeltaGN.SmoothStrata.Full (C.markedGraph h I)) :=
  DeltaGN.SmoothStrata.open_full (C.local_contractions h I)

end Moduli.Curves.PointedBoundary.Atlas.CurveModel
end
