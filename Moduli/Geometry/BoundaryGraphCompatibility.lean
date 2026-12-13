module

public import Moduli.Geometry.BoundaryGraph

/-!
# Compatibility of the marked graph with restriction and étale overlap

Compare the graphs of isomorphic geometric fibres, keeping track of the markings
and the selected nodes. Apply the comparison to face maps and the two chart projections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open scoped BigOperators

namespace Moduli.Curves.PointedBoundary

namespace Atlas.CurveModel

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)

/-- A change of numbering and orientations is a contraction keeping every edge. -/
private theorem contracts_of_graph_iso {g n k : ℕ} {M N : DeltaGN.Marked g n k}
    (v : M.graph.graph.Vertex ≃ N.graph.graph.Vertex)
    (e : M.graph.graph.Edge ≃ N.graph.graph.Edge)
    (ends : ∀ i,
      (v (M.graph.graph.src i) = N.graph.graph.src (e i) ∧
        v (M.graph.graph.dst i) = N.graph.graph.dst (e i)) ∨
      (v (M.graph.graph.src i) = N.graph.graph.dst (e i) ∧
        v (M.graph.graph.dst i) = N.graph.graph.src (e i)))
    (weights : ∀ i, M.graph.graph.weight i = N.graph.graph.weight (v i))
    (legs : ∀ i, v (M.graph.leg i) = N.graph.leg i)
    (labels : ∀ i, e (M.label i) = N.label i) : DeltaGN.Contracts M N := by
  classical
  have kept (i : M.graph.graph.Edge) : i ∈ Set.range e.symm.toEmbedding :=
    ⟨e i, e.symm_apply_apply i⟩
  refine ⟨{ vertex := v, onto := v.surjective, keep := e.symm.toEmbedding,
            ends := ?_, components := ?_, weights := ?_, map_leg := legs }, ?_⟩
  · intro i
    simpa using ends (e.symm i)
  · intro x y
    constructor
    · intro h
      obtain rfl := v.injective h
      exact Relation.EqvGen.refl x
    · intro h
      have hxy : x = y := Relation.EqvGen.rec
        (motive := fun a b _ => a = b)
        (fun _ _ ⟨i, hi, _, _⟩ => (hi (kept i)).elim)
        (fun _ => rfl) (fun _ _ _ ih => ih.symm)
        (fun _ _ _ _ _ ih ij => ih.trans ij) h
      exact congrArg v hxy
  · intro y
    have hv : M.graph.graph.vertexFiber (H := N.graph.graph) v y = {v.symm y} := by
      ext i
      simp [WeightedGraph.vertexFiber, Equiv.eq_symm_apply]
    have he : M.graph.graph.collapsedEdgesAt (H := N.graph.graph) v e.symm.toEmbedding y = ∅ := by
      ext i
      simp [WeightedGraph.collapsedEdgesAt]
    simpa [hv, he] using (weights (v.symm y)).symm
  · intro i
    exact e.symm_apply_eq.mpr (labels i).symm

private def componentImage {X Y : Scheme.{0}} (e : X ≅ Y) :
    irreducibleComponents X ≃ irreducibleComponents Y :=
  let t := Scheme.homeoOfIso e
  (irreducibleComponentsEquivOfIsPreirreducibleFiber t t.continuous t.isOpenMap
    (fun _ => (Set.subsingleton_singleton.preimage t.injective).isPreirreducible)
    t.surjective).toEquiv.symm

/-- A scheme isomorphism identifies the reduced closed component subschemes. -/
private theorem reducedComponentsOverIso {X Y : Scheme.{0}} (e : X ≅ Y)
    (Z : irreducibleComponents X) (W : irreducibleComponents Y)
    (hw : e.hom '' Z.val = W.val) :
    let D := Scheme.IdealSheafData.vanishingIdeal
      (X := X) ⟨Z.val, isClosed_of_mem_irreducibleComponents _ Z.property⟩
    let E := Scheme.IdealSheafData.vanishingIdeal
      (X := Y) ⟨W.val, isClosed_of_mem_irreducibleComponents _ W.property⟩
    ∃ i : D.subscheme ≅ E.subscheme, i.hom ≫ E.subschemeι = D.subschemeι ≫ e.hom := by
  intro D E
  have hD : E.comap e.hom = D := by
    apply Scheme.IdealSheafData.comap_vanishingIdeal_of_etale
    change Z.val = e.hom ⁻¹' W.val
    rw [← hw]
    exact (Set.preimage_image_eq _ (f := fun x => e.hom x) (Scheme.homeoOfIso e).injective).symm
  rw [← hD]
  let j := (E.comapIso e.hom).hom ≫ pullback.snd e.hom E.subschemeι
  exact ⟨asIso j, by
    change ((E.comapIso e.hom).hom ≫ pullback.snd _ _) ≫ E.subschemeι = _
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, E.comapIso_hom_fst]⟩

/-- Compare two independently numbered pointed curves over isomorphic ground fields. -/
private theorem numberedContractsOfIso {K L : Type} [Field K] [Field L]
    {X Y : Scheme.{0}} {f : X ⟶ Spec (.of K)} {p : Y ⟶ Spec (.of L)}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation p] [IsProper p]
    {g n k : ℕ} {m : Fin n → X} {a : Fin k → X} {m' : Fin n → Y} {b : Fin k → Y}
    (F : FibreNumbering f m a) (G : FibreNumbering p m' b)
    (hF : F.StableOfGenus g) (hG : G.StableOfGenus g)
    (hfin : IsFinite (Y.normalization (@finite_irreducibleComponents_of_isCompact Y G.locallyNoetherian)))
    (φ : L ≃+* K) (d : X ≅ Y)
    (sq : d.hom ≫ p = f ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    (marks : ∀ i, d.hom (m i) = m' i) (nodes : ∀ i, d.hom (a i) = b i) :
    DeltaGN.Contracts (F.marked hF) (G.marked hG) := by
  classical
  let _ := F.locallyNoetherian
  let _ := G.locallyNoetherian
  let hX := finite_irreducibleComponents_of_isCompact X
  let hY := finite_irreducibleComponents_of_isCompact Y
  let ν := X.normalization hX
  let μ := Y.normalization hY
  let l := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let _ : IsIso l := inferInstanceAs (IsIso (Spec.map (φ.toCommRingCatIso.hom)))
  have cart : IsPullback d.hom f p l := IsPullback.of_horiz_isIso ⟨sq⟩
  let z := normalizationSchemeMap d.hom hX hY
  have nz : IsPullback z ν μ d.hom := isPullback_normalizationSchemeMap_of_etale d.hom hY
  let _ : IsIso z := nz.isIso_fst_of_isIso
  let ez := asIso z
  let v := F.vertices.trans ((componentImage ez).trans G.vertices.symm)
  have vw (i) : z '' (F.vertices i).val = (G.vertices (v i)).val := by
    change ((componentImage ez) (F.vertices i)).val = _
    simp only [v, Equiv.trans_apply, Equiv.apply_symm_apply]
  have vz (t : X.normalizationScheme hX) : v (F.vertexOf t) = G.vertexOf (z t) := by
    apply G.vertices.injective
    apply Subtype.ext
    rw [show G.vertices (G.vertexOf (z t)) =
      ⟨_root_.irreducibleComponent (z t), irreducibleComponent_mem_irreducibleComponents _⟩ from
      G.vertices.apply_symm_apply _]
    apply LocalBranches.normalization_component_at Y hY
    rw [← vw]
    refine ⟨t, ?_, rfl⟩
    change t ∈ (F.vertices (F.vertices.symm _)).val
    simpa only [Equiv.apply_symm_apply] using mem_irreducibleComponent (x := t)
  have locus := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback cart (Or.inr (inferInstanceAs (Flat l)))
  have atNode (q : X) : (¬ (f.stalkMap q).hom.FormallySmooth) ↔
      ¬ (p.stalkMap (d.hom q)).hom.FormallySmooth := by
    apply not_congr
    rw [← Scheme.Hom.mem_smoothLocus, ← Scheme.Hom.mem_smoothLocus]
    rw [locus]
    rfl
  let de := (Scheme.homeoOfIso d).toEquiv.subtypeEquiv
    (p := fun q => ¬ (f.stalkMap q).hom.FormallySmooth)
    (q := fun r => ¬ (p.stalkMap r).hom.FormallySmooth) atNode
  let e := F.nodes.trans (de.trans G.nodes.symm)
  have nodeEq (i) : (G.nodes (e i)).val = d.hom (F.nodes i).val := by
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have comm (t : X.normalizationScheme hX) : μ (z t) = d.hom (ν t) :=
    congrArg (fun j : X.normalizationScheme hX ⟶ Y => j t) nz.w
  apply contracts_of_graph_iso (M := F.marked hF) (N := G.marked hG) v e
  · change ∀ i : Fin F.edgeCount,
      (v (F.vertexOf (F.flags i 0).val) = G.vertexOf (G.flags (e i) 0).val ∧
        v (F.vertexOf (F.flags i 1).val) = G.vertexOf (G.flags (e i) 1).val) ∨
      (v (F.vertexOf (F.flags i 0).val) = G.vertexOf (G.flags (e i) 1).val ∧
        v (F.vertexOf (F.flags i 1).val) = G.vertexOf (G.flags (e i) 0).val)
    intro i
    let ze := (Scheme.homeoOfIso ez).toEquiv.subtypeEquiv
      (p := fun t => ν t = (F.nodes i).val) (q := fun s => μ s = (G.nodes (e i)).val)
      (fun t => by
        change ν t = _ ↔ μ (z t) = _
        exact ⟨fun h => (comm t).trans ((congrArg d.hom h).trans (nodeEq i).symm),
          fun h => (Scheme.homeoOfIso d).injective ((comm t).symm.trans (h.trans (nodeEq i)))⟩)
    let σ := (F.flags i).trans (ze.trans (G.flags (e i)).symm)
    have side (j : Fin 2) :
        v (F.vertexOf (F.flags i j).val) = G.vertexOf (G.flags (e i) (σ j)).val := by
      rw [vz]
      simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]
      rfl
    have distinct := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    have choices : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by omega
    rcases choices with ⟨s,t⟩ | ⟨s,t⟩
    · exact Or.inl ⟨by simpa only [s] using side 0, by simpa only [t] using side 1⟩
    · exact Or.inr ⟨by simpa only [s] using side 0, by simpa only [t] using side 1⟩
  · change ∀ i : Fin F.vertexCount, F.weight i = G.weight (v i)
    intro i
    obtain ⟨j, hj⟩ := reducedComponentsOverIso ez (F.vertices i) (G.vertices (v i)) (vw i)
    let _ : IsFinite μ := hfin
    let : Algebra L K := φ.toRingHom.toAlgebra
    apply genus_baseChange L K j.hom _ _
    apply IsPullback.of_horiz_isIso
    constructor
    change j.hom ≫ _ ≫ μ ≫ p = (_ ≫ ν ≫ f) ≫ l
    rw [← Category.assoc j.hom, hj, Category.assoc]
    change _ ≫ z ≫ μ ≫ p = (_ ≫ ν ≫ f) ≫ l
    rw [← Category.assoc z, nz.w, Category.assoc, sq, Category.assoc, Category.assoc]
  · intro i
    change v (F.vertexOf _) = G.vertexOf _
    rw [vz]
    exact congrArg G.vertexOf (G.unique_mark_lift i _ ((comm _).trans
      ((congrArg d.hom (F.mark_over i)).trans (marks i))))
  · intro i
    apply G.nodes.injective
    apply Subtype.ext
    exact (nodeEq _).trans ((congrArg d.hom (F.selected_eq i)).trans
      ((nodes i).trans (G.selected_eq i).symm))

/-- Every finite power of a finite branch map is finite over the chart. -/
private theorem branchPower_finite {D U : Scheme.{0}} (ν : D ⟶ U)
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

/-- Extend a finite residue-field inclusion to an isomorphism of its two algebraic closures. -/
private theorem finiteClosureEquiv {K L : Type} [Field K] [Field L]
    (p : K →+* L) (hp : letI := p.toAlgebra; Module.Finite K L) :
    ∃ e : AlgebraicClosure K ≃+* AlgebraicClosure L,
      e.toRingHom.comp (algebraMap K _) = (algebraMap L _).comp p := by
  let : Algebra K L := p.toAlgebra
  let _ : Module.Finite K L := hp
  let e := (IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) (AlgebraicClosure K)).symm
  exact ⟨e.toRingEquiv, RingHom.ext fun r =>
    (e.commutes r).trans (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) r)⟩

private theorem tupleFaceField {I J : Labelsᵒᵖ} (u : I ⟶ J) (x : A.Tuple I)
    (hν : IsFinite A.branchMap) :
    let y : A.Tuple J := ((BoundaryComplex.branchSpaces A.branchMap).map u) x
    let p := BoundaryComplex.powerMap (BoundaryComplex.idSquare A.branchMap) u.unop
    ∃ e : TupleField y ≃+* TupleField x,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ tuplePoint y = tuplePoint x ≫ p := by
  let ν := A.branchMap
  let p := BoundaryComplex.powerMap (BoundaryComplex.idSquare ν) u.unop
  let y : A.Tuple J := ((BoundaryComplex.branchSpaces ν).map u) x
  let _ : IsFinite ν := hν
  have fac : p ≫ BoundaryComplex.base ν J.unop.card = BoundaryComplex.base ν I.unop.card := by
    simp [p, BoundaryComplex.powerMap, BoundaryComplex.base]
  let _ : IsFinite (p ≫ BoundaryComplex.base ν J.unop.card) := by
    rw [fac]
    exact branchPower_finite ν I.unop.card
  let _ : LocallyQuasiFinite (p ≫ BoundaryComplex.base ν J.unop.card) :=
    AlgebraicGeometry.instLocallyQuasiFiniteOfIsFinite _
  let _ : LocallyQuasiFinite p := LocallyQuasiFinite.of_comp p (BoundaryComplex.base ν J.unop.card)
  obtain ⟨e, he⟩ := finiteClosureEquiv (p.residueFieldMap x.val).hom
    (residueField_finite_of_locallyQuasiFinite p x.val)
  refine ⟨e, ?_⟩
  let a := CommRingCat.ofHom
    (algebraMap ((BoundaryComplex.Power ν I.unop.card).residueField x.val) (TupleField x))
  let b := CommRingCat.ofHom
    (algebraMap ((BoundaryComplex.Power ν J.unop.card).residueField y.val) (TupleField y))
  let m := CommRingCat.ofHom e.toRingHom
  have w : b ≫ m = p.residueFieldMap x.val ≫ a := CommRingCat.hom_ext he
  let t := (BoundaryComplex.Power ν J.unop.card).fromSpecResidueField (p x.val)
  calc
    _ = (Spec.map m ≫ Spec.map b) ≫ t := (Category.assoc _ _ t).symm
    _ = Spec.map (b ≫ m) ≫ t := congrArg (· ≫ t) (Spec.map_comp b m).symm
    _ = Spec.map (p.residueFieldMap x.val ≫ a) ≫ t := congrArg (fun k => Spec.map k ≫ t) w
    _ = _ := (congrArg (· ≫ t) (Spec.map_comp (p.residueFieldMap x.val) a)).trans
      ((Category.assoc _ _ t).trans ((congrArg (Spec.map a ≫ ·)
        (p.SpecMap_residueFieldMap_fromSpecResidueField x.val)).trans (Category.assoc _ _ _).symm))

/-- An isomorphism of geometric base points induces an isomorphism of the two fibres. -/
private def faceFibreIso {T S U V : Scheme.{0}} {a : T ⟶ U} {b : S ⟶ U}
    (π : V ⟶ U) (e : T ≅ S) (w : e.hom ≫ b = a) :
    pullback a π ≅ pullback b π where
  hom := pullback.lift (pullback.fst a π ≫ e.hom) (pullback.snd a π)
    (by rw [Category.assoc, w, pullback.condition])
  inv := pullback.lift (pullback.fst b π ≫ e.inv) (pullback.snd b π)
    (by rw [Category.assoc, ← w, e.inv_hom_id_assoc, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

/-- Forgetting or permuting selected branches preserves the pointed dual graph up to
renumbering. The comparison of the geometric fibres is over the residue-field inclusion. -/
theorem restrict_contraction {I J : Labelsᵒᵖ} (u : I ⟶ J) (x : A.Tuple I) :
    DeltaGN.Contracts (DeltaGN.Marked.restrict u.unop (C.markedGraph h I x))
      (C.markedGraph h J (((BoundaryComplex.branchSpaces A.branchMap).map u) x)) := by
  let ν := A.branchMap
  let y : A.Tuple J := ((BoundaryComplex.branchSpaces ν).map u) x
  let ι : Fin J.unop.card ↪ Fin I.unop.card := u.unop
  let p := BoundaryComplex.powerMap (BoundaryComplex.idSquare ν) ι
  let _ : IsFinite ν := finite_branchMap C h
  obtain ⟨φ, hφ⟩ := tupleFaceField u x (inferInstanceAs (IsFinite ν))
  let l := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let _ : IsIso l := inferInstanceAs (IsIso (Spec.map φ.toCommRingCatIso.hom))
  have hb : l ≫ basePoint y = basePoint x := by
    change l ≫ tuplePoint y ≫ _ = _
    rw [← Category.assoc, hφ, Category.assoc]
    simp [BoundaryComplex.powerMap, BoundaryComplex.base, basePoint]
  have hc (i : Fin J.unop.card) :
      l ≫ tuplePoint y ≫ BoundaryComplex.coord ν i =
        tuplePoint x ≫ BoundaryComplex.coord ν (ι i) := by
    let c := BoundaryComplex.coord ν i
    have hw : p ≫ c = BoundaryComplex.coord ν (ι i) := by
      simp [p, c, BoundaryComplex.powerMap, BoundaryComplex.coord]
    exact (Category.assoc l (tuplePoint y) c).symm.trans
      ((congrArg (· ≫ c) hφ).trans ((Category.assoc _ _ c).trans (congrArg (tuplePoint x ≫ ·) hw)))
  let d := faceFibreIso C.π (asIso l) hb
  have df : d.hom ≫ C.fibreMap y = C.fibreMap x ≫ l := pullback.lift_fst _ _ _
  have ds : d.hom ≫ pullback.snd (basePoint y) C.π = pullback.snd (basePoint x) C.π :=
    pullback.lift_snd _ _ _
  let N := C.nodeNormalization h
  have marks (i : Fin n) : C.fibreMark x i ≫ d.hom = l ≫ C.fibreMark y i := by
    apply pullback.hom_ext
    · simp only [Category.assoc, df, fibreMark_over_assoc, fibreMark_over]
      exact (Category.comp_id l).symm
    · simp only [Category.assoc, ds, fibreMark, pullback.lift_snd, reassoc_of% hb]
  have selected (i : Fin J.unop.card) :
      C.fibreNode N x (ι i) ≫ d.hom = l ≫ C.fibreNode N y i := by
    apply pullback.hom_ext
    · simp only [Category.assoc, df, fibreNode_over_assoc, fibreNode_over]
      exact (Category.comp_id l).symm
    · simp only [Category.assoc, ds, fibreNode, pullback.lift_snd]
      simpa only [Category.assoc] using (congrArg (· ≫ N.node) (hc i)).symm
  let F := Classical.choose (C.exists_stableNumbering h I x)
  let G := Classical.choose (C.exists_stableNumbering h J y)
  let hF := Classical.choose_spec (C.exists_stableNumbering h I x)
  let hG := Classical.choose_spec (C.exists_stableNumbering h J y)
  change DeltaGN.Contracts (DeltaGN.Marked.restrict u.unop (F.marked hF)) (G.marked hG)
  rw [F.marked_restrict]
  let _ : IsProper (C.fibreMap x) := (tupleFibreFacts C x).proper
  let _ : IsProper (C.fibreMap y) := (tupleFibreFacts C y).proper
  let _ : LocallyOfFinitePresentation (C.fibreMap x) :=
    locallyOfFinitePresentation (tupleFibreFacts C x).relNodal.1.1
  let _ : LocallyOfFinitePresentation (C.fibreMap y) :=
    locallyOfFinitePresentation (tupleFibreFacts C y).relNodal.1.1
  let : LocallyOfFiniteType (C.fibreMap y) := IsProper.toLocallyOfFiniteType
  apply numberedContractsOfIso (F.restrict u.unop) G _ hG
    (isFinite_normalizationOverField (TupleField y) (C.fibreMap y)) φ d df
  · intro i
    simpa only [Scheme.Hom.comp_apply, Subsingleton.elim (l default) default] using
      congrArg (fun t : Spec (.of (TupleField x)) ⟶ C.fibre y => t default) (marks i)
  · intro i
    simpa only [Scheme.Hom.comp_apply, Subsingleton.elim (l default) default] using
      congrArg (fun t : Spec (.of (TupleField x)) ⟶ C.fibre y => t default) (selected i)



section OverlapFamily

open Moduli.Curves.StablePair

private theorem overlapMapOfIdentityLift
    {D V W : Type*} [Category* D] [Category* V] [Category* W]
    {G : D ⥤ W} {p : D ⥤ V} (F : V ⥤ W) (e : G = p ⋙ F)
    {x y : D} {R : V} (m : x ⟶ y) (hm : p.IsHomLift (𝟙 R) m)
    (hs : G.obj x = F.obj R) (ht : G.obj y = F.obj R) :
    eqToHom hs.symm ≫ G.map m = eqToHom ht.symm := by
  subst G
  let _ := hm
  change eqToHom hs.symm ≫ F.map (p.map m) = eqToHom ht.symm
  rw [IsHomLift.fac' p (𝟙 R) m]
  simp [eqToHom_map]

private theorem overlapBaseNaturality
    {D V : Type*} [Category* D] [Category* V] {F G : D ⥤ V}
    (e : F = G) {x y : D} (k : x ⟶ y) :
    eqToHom (Functor.congr_obj e x).symm ≫ F.map k =
      G.map k ≫ eqToHom (Functor.congr_obj e y).symm := by
  subst G
  simp

private theorem overlapClassifiedArrows {S : BigFppfOver B integerBase hZ}
    (P : EtalePresentation B hZ S g n) :
    ∃ (X : Pointed.Family B hZ n) (b : (Over.map S.hom).obj P.R ≅ X.curve.base)
      (asrc atgt : X ⟶ P.marked (Over.mk (𝟙 P.U))),
      b.hom ≫ asrc.val.baseMap = (Over.map S.hom).map P.source ≫
        eqToHom (Functor.congr_obj P.family_over (Over.mk (𝟙 P.U))).symm ∧
      b.hom ≫ atgt.val.baseMap = (Over.map S.hom).map P.target ≫
        eqToHom (Functor.congr_obj P.family_over (Over.mk (𝟙 P.U))).symm := by
  let Q := Stack.quotientStack P.realization
  let p := (restrictToBase S (Pointed.moduliStableCurves B hZ g n)).val.p
  let z : (Stack.fibredCategory B S.left.1 S.left.2 P.realization.arrows.obj).val.obj :=
    ⟨P.R, ⟨𝟙 P.R⟩⟩
  let α := Stack.quotientStackTwoArrow P.realization
  let arrow (s t : P.R ⟶ P.U) : Prop :=
    ∃ m : P.toStable.toFunctor.obj (Over.mk s) ⟶ P.toStable.toFunctor.obj (Over.mk t),
      p.IsHomLift (𝟙 P.R) m
  have hh : arrow ((𝟙 P.R) ≫ P.source) ((𝟙 P.R) ≫ P.target) := by
    refine ⟨P.presents.hom.functor.map (α.app z), ?_⟩
    exact (Functor.isHomLift_map_iff_of_comp_eq Q.p p P.presents.hom.functor P.presents.hom.w
      (𝟙 P.R) (α.app z)).2 (α.isHomLift' z)
  have hh' : arrow P.source P.target := by simpa only [Category.id_comp] using hh
  obtain ⟨m, hm⟩ := hh'
  let K := Pointed.markedFamilyOver S g n
  let H := P.toStable.toFunctor ⋙ K
  let c (a : P.R ⟶ P.U) : Over.mk a ⟶ Over.mk (𝟙 P.U) := Over.homMk a (Category.comp_id _)
  let b (a : P.R ⟶ P.U) := eqToIso (Functor.congr_obj P.family_over (Over.mk a)).symm
  let β := K.map m
  have vert : (b P.source).hom ≫ β.val.baseMap = (b P.target).hom :=
    overlapMapOfIdentityLift (p := p) (Over.map S.hom)
      (EtalePresentation.official_family_over S g n) m hm
      (Functor.congr_obj P.family_over (Over.mk P.source))
      (Functor.congr_obj P.family_over (Over.mk P.target))
  have baseCompat (a : P.R ⟶ P.U) : (b a).hom ≫ (H.map (c a)).val.baseMap =
      (Over.map S.hom).map a ≫ eqToHom (Functor.congr_obj P.family_over (Over.mk (𝟙 P.U))).symm :=
    overlapBaseNaturality P.family_over (c a)
  refine ⟨P.marked (Over.mk P.source), b P.source, H.map (c P.source), β ≫ H.map (c P.target),
    baseCompat P.source, ?_⟩
  let k := (H.map (c P.target)).val.baseMap
  exact (Category.assoc (b P.source).hom β.val.baseMap k).symm.trans
    ((congrArg (fun f => f ≫ k) vert).trans (baseCompat P.target))

private theorem overlapTransferSquare {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) [F.Full] [F.Faithful] {P T R U : D} {n : ℕ}
    (a : P ⟶ T) (b : P ⟶ R) (π : T ⟶ U) (s t : R ⟶ U) (m : Fin n → (U ⟶ T))
    (rep : IsPullback (F.map a) (F.map b) (F.map π) (F.map s))
    {X : E} (asrc atgt : X ⟶ F.obj T) (r : X ⟶ F.obj R)
    (hs : IsPullback asrc r (F.map π) (F.map s)) (ht : IsPullback atgt r (F.map π) (F.map t))
    (μ : Fin n → (F.obj R ⟶ X)) (hμ : ∀ i, μ i ≫ r = 𝟙 _)
    (ms : ∀ i, μ i ≫ asrc = F.map s ≫ F.map (m i))
    (mt : ∀ i, μ i ≫ atgt = F.map t ≫ F.map (m i)) :
    ∃ (q : P ⟶ T) (l : Fin n → (R ⟶ P)), IsPullback q b π t ∧
      (∀ i, l i ≫ b = 𝟙 _) ∧ (∀ i, l i ≫ a = s ≫ m i) ∧ (∀ i, l i ≫ q = t ≫ m i) := by
  let e := rep.isoIsPullback _ _ hs
  have ea : e.hom ≫ asrc = F.map a := rep.isoIsPullback_hom_fst _ _ hs
  have eb : e.hom ≫ r = F.map b := rep.isoIsPullback_hom_snd _ _ hs
  let q := F.preimage (e.hom ≫ atgt)
  let l (i : Fin n) := F.preimage (μ i ≫ e.inv)
  have eq₁ : F.map q = e.hom ≫ atgt := F.map_preimage _
  have eq₂ (i : Fin n) : F.map (l i) = μ i ≫ e.inv := F.map_preimage _
  have cart : IsPullback (F.map q) (F.map b) (F.map π) (F.map t) := by
    apply ht.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simpa only [Iso.refl_hom, Category.comp_id] using eq₁.symm
    · simpa only [Iso.refl_hom, Category.comp_id] using eb
    · simp
    · simp
  refine ⟨q, l, IsPullback.of_map_of_faithful F cart, ?_, ?_, ?_⟩
  · intro i
    apply F.map_injective
    simpa only [Functor.map_comp, F.map_id, eq₂, ← eb, Category.assoc,
      Iso.inv_hom_id_assoc] using hμ i
  · intro i
    apply F.map_injective
    simpa only [Functor.map_comp, eq₂, ← ea, Category.assoc, Iso.inv_hom_id_assoc] using ms i
  · intro i
    apply F.map_injective
    simpa only [Functor.map_comp, eq₂, eq₁, Category.assoc, Iso.inv_hom_id_assoc] using mt i

private theorem overlapCurveSquare {S : BigFppfOver B integerBase hZ}
    {A : Atlas B hZ S g n} (C : A.CurveModel) :
    ∃ (Z : Scheme.{0}) (ρ : Z ⟶ A.groupoid.arrows.left) (qs qt : Z ⟶ C.total.left.1)
      (m : Fin n → (A.groupoid.arrows.left ⟶ Z)),
      IsPullback qs ρ C.π A.groupoid.source.left ∧ IsPullback qt ρ C.π A.groupoid.target.left ∧
      (∀ i, m i ≫ ρ = 𝟙 _) ∧ (∀ i, m i ≫ qs = A.groupoid.source.left ≫ C.mark i) ∧
      (∀ i, m i ≫ qt = A.groupoid.target.left ≫ C.mark i) := by
  let P := A.presentation
  let R := (Over.map S.hom).obj P.R
  let s : R ⟶ A.absoluteChart := (Over.map S.hom).map P.source
  let t : R ⟶ A.absoluteChart := (Over.map S.hom).map P.target
  let F := schemeSpaceFunctor B integerBase hZ
  obtain ⟨X, b, fs, ft, hs, ht⟩ := overlapClassifiedArrows P
  let bu : A.absoluteChart ≅ A.family.curve.base := eqToIso A.family_base.symm
  let e := F.mapIso b
  let r : X.curve.total ⟶ F.obj R := X.curve.toBase ≫ e.inv
  let q (a : X ⟶ A.family) := a.val.totalMap ≫ C.represents.inv
  let μ (i : Fin n) := e.hom ≫ X.mark i
  have mapped (a : X ⟶ A.family) (j : R ⟶ A.absoluteChart)
      (w : b.hom ≫ a.val.baseMap = j ≫ bu.hom) :
      F.map b.hom ≫ F.map a.val.baseMap = F.map j ≫ F.map bu.hom :=
    (F.map_comp _ _).symm.trans ((congrArg F.map w).trans (F.map_comp _ _))
  have square (a : X ⟶ A.family) (j : R ⟶ A.absoluteChart)
      (w : b.hom ≫ a.val.baseMap = j ≫ bu.hom) :
      IsPullback (q a) r (F.map C.projection) (F.map j) := by
    apply a.val.cartesian.of_iso' (Iso.refl _) C.represents e (F.mapIso bu)
    · exact (Category.id_comp a.val.totalMap).trans (C.represents.comp_inv_eq.mp rfl)
    · exact (Category.id_comp X.curve.toBase).trans (e.comp_inv_eq.mp rfl)
    · exact C.over_base
    · exact mapped a j w
  have mOver (i : Fin n) : μ i ≫ r = 𝟙 _ := by
    have hsec : X.mark i ≫ r = e.inv :=
      (Category.assoc (X.mark i) X.curve.toBase e.inv).symm.trans
        ((eq_whisker (X.section_comp i) e.inv).trans (Category.id_comp e.inv))
    exact (Category.assoc e.hom (X.mark i) r).trans
      ((whisker_eq e.hom hsec).trans e.hom_inv_id)
  have mProj (a : X ⟶ A.family) (j : R ⟶ A.absoluteChart)
      (w : b.hom ≫ a.val.baseMap = j ≫ bu.hom) (i : Fin n) :
      μ i ≫ q a = F.map j ≫ F.map (C.sectionMap i) := by
    have hmark : μ i ≫ a.val.totalMap = F.map j ≫ F.map bu.hom ≫ A.family.mark i := by
      calc
        _ = e.hom ≫ X.mark i ≫ a.val.totalMap := Category.assoc _ _ _
        _ = e.hom ≫ F.map a.val.baseMap ≫ A.family.mark i :=
          whisker_eq e.hom (a.property i)
        _ = (F.map b.hom ≫ F.map a.val.baseMap) ≫ A.family.mark i :=
          (Category.assoc _ _ _).symm
        _ = (F.map j ≫ F.map bu.hom) ≫ A.family.mark i :=
          eq_whisker (mapped a j w) (A.family.mark i)
        _ = _ := Category.assoc _ _ _
    have hsection : F.map (C.sectionMap i) ≫ C.represents.hom =
        F.map bu.hom ≫ A.family.mark i := C.marks_agree i
    have hcomp : μ i ≫ a.val.totalMap =
        (F.map j ≫ F.map (C.sectionMap i)) ≫ C.represents.hom :=
      hmark.trans ((whisker_eq (F.map j) hsection.symm).trans
        (Category.assoc (F.map j) (F.map (C.sectionMap i)) C.represents.hom).symm)
    exact (Category.assoc (μ i) a.val.totalMap C.represents.inv).symm.trans
      (C.represents.comp_inv_eq.mpr hcomp)
  let a := pullback.fst C.projection s
  let b' := pullback.snd C.projection s
  have rep : IsPullback (F.map a) (F.map b') (F.map C.projection) (F.map s) :=
    isPullback_schemeSpaceMap_iff.mpr (IsPullback.of_hasPullback C.projection s)
  obtain ⟨qt, μ', cart, ov, ms, mt⟩ := overlapTransferSquare F a b' C.projection s t
    C.sectionMap rep (q fs) (q ft) r (square fs s hs) (square ft t ht) μ mOver
    (mProj fs s hs) (mProj ft t ht)
  let L := BigFppfOver.toScheme B integerBase hZ
  let _ := Space.preservesLimitsOfShape_walkingCospan_toScheme B integerBase hZ
  refine ⟨L.obj (pullback C.projection s), L.map b', L.map a, L.map qt, fun i => L.map (μ' i),
    (IsPullback.of_hasPullback C.projection s).map L, cart.map L, ?_, ?_, ?_⟩
  · intro i
    exact (L.map_comp _ _).symm.trans ((congrArg L.map (ov i)).trans (L.map_id _))
  · intro i
    exact (L.map_comp _ _).symm.trans ((congrArg L.map (ms i)).trans (L.map_comp _ _))
  · intro i
    exact (L.map_comp _ _).symm.trans ((congrArg L.map (mt i)).trans (L.map_comp _ _))

end OverlapFamily

section OverlapComparison

open Stacks.Divisors

/-- Present either of the two overlap maps by an actual map of ordered tuples.
The equality of divisors also covers the transport in the target projection. -/
private theorem overlapChartSquare {R U : Scheme.{0}} [IsLocallyNoetherian R]
    [IsLocallyNoetherian U] (a : R ⟶ U) [Etale a] (D : U.IdealSheafData)
    (E : R.IdealSheafData) (he : E = D.comap a) :
    ∃ (b : divisorNormalizationScheme E ⟶ divisorNormalizationScheme D)
      (sq : IsPullback (BoundaryComplex.normalizationToAmbient E) b a
        (BoundaryComplex.normalizationToAmbient D)),
      eqToHom (congrArg (fun H : R.IdealSheafData =>
        BoundaryComplex.ofNormalization (BoundaryComplex.normalizationToAmbient H)) he) ≫
        BoundaryComplex.etaleChartMap a D = BoundaryComplex.mapOfPullback sq := by
  subst E
  let sq := (isPullback_comapNormalizationMap a D).flip.paste_horiz
    (isPullback_comapSubschemeMap a D)
  exact ⟨comapNormalizationMap a D, sq, Category.id_comp _⟩

/-- Local quasi-finiteness passes to the map on equal-length tuples. -/
private theorem overlapPowerQuasiFinite {W R D U : Scheme.{0}}
    {δ : W ⟶ R} {ν : D ⟶ U} {a : R ⟶ U} {b : W ⟶ D}
    (sq : IsPullback δ b a ν) [IsFinite ν] [Etale a] (k : ℕ) :
    LocallyQuasiFinite (BoundaryComplex.powerMap sq (Function.Embedding.refl (Fin k))) := by
  let _ : IsFinite δ := MorphismProperty.of_isPullback (P := @IsFinite) sq.flip
    (inferInstanceAs (IsFinite ν))
  let q := BoundaryComplex.powerMap sq (Function.Embedding.refl (Fin k))
  let _ : IsFinite (BoundaryComplex.base δ k) := branchPower_finite δ k
  let _ : LocallyQuasiFinite (BoundaryComplex.base δ k) :=
    AlgebraicGeometry.instLocallyQuasiFiniteOfIsFinite _
  let _ : LocallyQuasiFinite a := (locallyQuasiFinite_of_etale a).2
  have w : q ≫ BoundaryComplex.base ν k = BoundaryComplex.base δ k ≫ a :=
    WidePullback.lift_base ..
  let _ : LocallyQuasiFinite (q ≫ BoundaryComplex.base ν k) := by
    rw [w]
    exact MorphismProperty.comp_mem (@LocallyQuasiFinite) _ _ ‹_› ‹_›
  exact LocallyQuasiFinite.of_comp q (BoundaryComplex.base ν k)

private abbrev overlapField {T : Scheme.{0}} (r : T) := AlgebraicClosure (T.residueField r)

private def overlapPoint {T : Scheme.{0}} (r : T) : Spec (.of (overlapField r)) ⟶ T :=
  Spec.map (CommRingCat.ofHom (algebraMap (T.residueField r) (overlapField r))) ≫
    T.fromSpecResidueField r

/-- Compare the chosen geometric points, including at nonclosed points. -/
private theorem overlapPoint_map {T V : Scheme.{0}} (q : T ⟶ V) [LocallyQuasiFinite q]
    (r : T) :
    ∃ e : overlapField (q r) ≃+* overlapField r,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ overlapPoint (q r) =
        overlapPoint r ≫ q := by
  obtain ⟨e, he⟩ := finiteClosureEquiv (q.residueFieldMap r).hom
    (residueField_finite_of_locallyQuasiFinite q r)
  refine ⟨e, ?_⟩
  let a := CommRingCat.ofHom (algebraMap (T.residueField r) (overlapField r))
  let b := CommRingCat.ofHom (algebraMap (V.residueField (q r)) (overlapField (q r)))
  let m := CommRingCat.ofHom e.toRingHom
  let t := V.fromSpecResidueField (q r)
  have w : b ≫ m = q.residueFieldMap r ≫ a := CommRingCat.hom_ext he
  calc
    _ = (Spec.map m ≫ Spec.map b) ≫ t := (Category.assoc _ _ t).symm
    _ = Spec.map (b ≫ m) ≫ t := congrArg (· ≫ t) (Spec.map_comp b m).symm
    _ = Spec.map (q.residueFieldMap r ≫ a) ≫ t := congrArg (fun k => Spec.map k ≫ t) w
    _ = _ := (congrArg (· ≫ t) (Spec.map_comp (q.residueFieldMap r) a)).trans
      ((Category.assoc _ _ t).trans ((congrArg (Spec.map a ≫ ·)
        (q.SpecMap_residueFieldMap_fromSpecResidueField r)).trans (Category.assoc _ _ _).symm))

/-- The reduced nodal locus commutes with étale base change. -/
private theorem overlapNodalSquare {Z X R U : Scheme.{0}}
    {q : Z ⟶ X} {ρ : Z ⟶ R} {π : X ⟶ U} {a : R ⟶ U}
    [LocallyOfFinitePresentation π] [LocallyOfFinitePresentation ρ] [Etale a]
    (sq : IsPullback q ρ π a) :
    ∃ j, IsPullback j (nodalIdeal ρ).subschemeι (nodalIdeal π).subschemeι q := by
  let _ : Etale q := MorphismProperty.of_isPullback (P := @Etale) sq.flip
    (inferInstanceAs (Etale a))
  have eqIdeal : (nodalIdeal π).comap q = nodalIdeal ρ := by
    apply Scheme.IdealSheafData.comap_vanishingIdeal_of_etale
    change (ρ.smoothLocus : Set Z)ᶜ = q ⁻¹' (π.smoothLocus : Set X)ᶜ
    rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq
      (Or.inr (inferInstanceAs (Flat a)))] ; rfl
  rw [← eqIdeal]
  exact ⟨_, (isPullback_comapSubschemeMap q (nodalIdeal π)).flip⟩

/-- A branch determines the same section of the relative node locus for the
two descriptions of the overlap family. Uniqueness of the normalization lift
is used before passing to individual geometric fibres. -/
private theorem overlapNodeMap {W R Z X U : Scheme.{0}} [IsLocallyNoetherian U] [IsNormal W]
    (D : U.IdealSheafData) {π : X ⟶ U} {ρ : Z ⟶ R} {δ : W ⟶ R}
    {s t : R ⟶ U} [Etale s] [Etale t] {qs qt : Z ⟶ X}
    (ss : IsPullback qs ρ π s) (st : IsPullback qt ρ π t)
    (N : NodeNormalization π (BoundaryComplex.normalizationToAmbient D))
    {bs bt : W ⟶ divisorNormalizationScheme D}
    (hs : IsPullback δ bs s (BoundaryComplex.normalizationToAmbient D))
    (ht : IsPullback δ bt t (BoundaryComplex.normalizationToAmbient D)) :
    ∃ j : W ⟶ Z, j ≫ ρ = δ ∧ j ≫ qs = bs ≫ N.node ∧ j ≫ qt = bt ≫ N.node := by
  let _ : LocallyOfFinitePresentation π := N.lfp
  let _ : LocallyOfFinitePresentation ρ := MorphismProperty.of_isPullback
    (P := @LocallyOfFinitePresentation) ss N.lfp
  obtain ⟨us, hus⟩ := overlapNodalSquare ss
  obtain ⟨ut, hut⟩ := overlapNodalSquare st
  let ix := (nodalIdeal π).subschemeι
  let iz := (nodalIdeal ρ).subschemeι
  have ps := hus.paste_vert ss
  have pt := hut.paste_vert st
  have ws : (bs ≫ N.identifies.hom) ≫ (ix ≫ π) = δ ≫ s := by
    rw [Category.assoc, N.over_chart]
    exact hs.w.symm
  let k := ps.lift (bs ≫ N.identifies.hom) δ ws
  have ks : k ≫ us = bs ≫ N.identifies.hom := ps.lift_fst ..
  have kr : k ≫ (iz ≫ ρ) = δ := ps.lift_snd ..
  let c := k ≫ ut
  have wc : c ≫ (ix ≫ π) = δ ≫ t := by
    change (k ≫ ut) ≫ (ix ≫ π) = _
    rw [Category.assoc, pt.w, ← Category.assoc k, kr]
  have back : N.identifies.inv ≫ BoundaryComplex.normalizationToAmbient D = ix ≫ π :=
    (Iso.inv_comp_eq N.identifies).mpr N.over_chart.symm
  have unique : c ≫ N.identifies.inv = bt := by
    apply LocalBranches.normalizedBranchMap_unique D t δ ht.flip
    exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) back).trans wc)
  have kt : k ≫ ut = bt ≫ N.identifies.hom := by
    rw [← unique]
    simp [c, Category.assoc]
  refine ⟨k ≫ iz, (Category.assoc _ _ _).trans kr, ?_, ?_⟩
  · change (k ≫ iz) ≫ qs = bs ≫ N.identifies.hom ≫ ix
    rw [Category.assoc, ← hus.w, ← Category.assoc k, ks, Category.assoc]
  · change (k ≫ iz) ≫ qt = bt ≫ N.identifies.hom ≫ ix
    rw [Category.assoc, ← hut.w, ← Category.assoc k, kt, Category.assoc]

/-- Read an overlap tuple in one chart, recording its base and each normalized
branch after extending the residue-field map to algebraic closures. -/
private theorem overlapTupleImage {W R D U : Scheme.{0}}
    {δ : W ⟶ R} {ν : D ⟶ U} {a : R ⟶ U} {b : W ⟶ D}
    [IsFinite ν] [Etale a] (sq : IsPullback δ b a ν) (I : Labelsᵒᵖ)
    (r : BoundaryComplex.OrderedBranches δ I.unop.card) :
    ∃ (x : BoundaryComplex.OrderedBranches ν I.unop.card)
      (φ : overlapField x.val ≃+* overlapField r.val),
      (BoundaryComplex.mapOfPullback sq).app I (ConnectedComponents.mk r) =
        ConnectedComponents.mk x ∧
      let l := Spec.map (CommRingCat.ofHom φ.toRingHom)
      (l ≫ overlapPoint x.val ≫ BoundaryComplex.base ν I.unop.card =
        (overlapPoint r.val ≫ BoundaryComplex.base δ I.unop.card) ≫ a) ∧
      ∀ i : Fin I.unop.card,
        l ≫ overlapPoint x.val ≫ BoundaryComplex.coord ν i =
          (overlapPoint r.val ≫ BoundaryComplex.coord δ i) ≫ b := by
  let q := BoundaryComplex.powerMap sq (Function.Embedding.refl (Fin I.unop.card))
  let x := BoundaryComplex.tupleMap sq (Function.Embedding.refl (Fin I.unop.card)) r
  let _ : LocallyQuasiFinite q := overlapPowerQuasiFinite sq I.unop.card
  obtain ⟨φ, hφ⟩ := overlapPoint_map q r.val
  have pointSq : CommSq (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (overlapPoint r.val) (overlapPoint (q r.val)) q := ⟨hφ⟩
  refine ⟨x, φ, rfl, ?_, ?_⟩
  · have baseSq : CommSq q (BoundaryComplex.base δ I.unop.card)
        (BoundaryComplex.base ν I.unop.card) a := ⟨WidePullback.lift_base ..⟩
    exact (pointSq.vert_comp baseSq).w
  · intro i
    have coordSq : CommSq q (BoundaryComplex.coord δ i) (BoundaryComplex.coord ν i) b :=
      ⟨WidePullback.lift_π ..⟩
    exact (pointSq.vert_comp coordSq).w

/-- Compare the common geometric fibre with the chart fibre; both projections
are recorded so sections can be compared by pullback extensionality. -/
private theorem overlapFibreSquare {T S R U Z X : Scheme.{0}}
    {w : T ⟶ R} {v : S ⟶ U} {a : R ⟶ U} {ρ : Z ⟶ R} {π : X ⟶ U} {q : Z ⟶ X}
    (sq : IsPullback q ρ π a) (l : T ≅ S) (hl : l.hom ≫ v = w ≫ a) :
    ∃ d : pullback w ρ ≅ pullback v π,
      d.hom ≫ pullback.fst v π = pullback.fst w ρ ≫ l.hom ∧
      d.hom ≫ pullback.snd v π = pullback.snd w ρ ≫ q := by
  have upper := (IsPullback.of_hasPullback w ρ).flip.paste_horiz sq
  have lower : IsPullback (w ≫ a) l.hom (𝟙 U) v :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans hl.symm⟩
  have big : IsPullback (pullback.fst w ρ ≫ l.hom) (pullback.snd w ρ ≫ q) v π := by
    simpa only [Category.comp_id] using (upper.paste_vert lower).flip
  exact ⟨big.isoPullback, big.isoPullback_hom_fst, big.isoPullback_hom_snd⟩

/-- A common section agrees in the two geometric fibres, on underlying points. -/
private theorem overlapSectionPoint {K L M : Type} [Field K] [Field L] [Field M]
    {R U Z X : Scheme.{0}} {w : Spec (.of M) ⟶ R} {ρ : Z ⟶ R} {π : X ⟶ U}
    {vx : Spec (.of K) ⟶ U} {vy : Spec (.of L) ⟶ U}
    {qs qt : Z ⟶ X} {ls : Spec (.of M) ⟶ Spec (.of K)} {lt : Spec (.of M) ⟶ Spec (.of L)}
    (ds : pullback w ρ ≅ pullback vx π) (dt : pullback w ρ ≅ pullback vy π)
    (df₀ : ds.hom ≫ pullback.fst vx π = pullback.fst w ρ ≫ ls)
    (df₁ : dt.hom ≫ pullback.fst vy π = pullback.fst w ρ ≫ lt)
    (dq₀ : ds.hom ≫ pullback.snd vx π = pullback.snd w ρ ≫ qs)
    (dq₁ : dt.hom ≫ pullback.snd vy π = pullback.snd w ρ ≫ qt)
    (sx : Spec (.of K) ⟶ pullback vx π) (sy : Spec (.of L) ⟶ pullback vy π)
    (hx : sx ≫ pullback.fst vx π = 𝟙 _) (hy : sy ≫ pullback.fst vy π = 𝟙 _)
    (k : Spec (.of M) ⟶ Z) (hk : k ≫ ρ = w)
    (hks : k ≫ qs = ls ≫ sx ≫ pullback.snd vx π)
    (hkt : k ≫ qt = lt ≫ sy ≫ pullback.snd vy π) :
    (ds.symm ≪≫ dt).hom (sx default) = sy default := by
  let f := pullback.lift (𝟙 _) k ((Category.id_comp w).trans hk.symm)
  have fs : f ≫ ds.hom = ls ≫ sx := by
    apply pullback.hom_ext
    · simp only [Category.assoc, df₀, f, pullback.lift_fst_assoc, hx,
        Category.comp_id, Category.id_comp]
    · simpa only [Category.assoc, dq₀, f, pullback.lift_snd_assoc] using hks
  have ft : f ≫ dt.hom = lt ≫ sy := by
    apply pullback.hom_ext
    · simp only [Category.assoc, df₁, f, pullback.lift_fst_assoc, hy,
        Category.comp_id, Category.id_comp]
    · simpa only [Category.assoc, dq₁, f, pullback.lift_snd_assoc] using hkt
  have pair : (ls ≫ sx) ≫ (ds.symm ≪≫ dt).hom = lt ≫ sy := by
    rw [← fs, ← ft]
    simp [Category.assoc]
  simpa only [Scheme.Hom.comp_apply, Subsingleton.elim (ls default) default,
    Subsingleton.elim (lt default) default] using
    congrArg (fun e : Spec (.of M) ⟶ pullback vy π => e default) pair

/-- Two geometric tuples related by a section-preserving fibre isomorphism
have the same labelled graph up to renumbering. -/
private theorem overlapGraphOfIso {I : Labelsᵒᵖ} (x y : A.Tuple I)
    (φ : TupleField y ≃+* TupleField x) (d : C.fibre x ≅ C.fibre y)
    (df : d.hom ≫ C.fibreMap y = C.fibreMap x ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    (marks : ∀ i, d.hom (C.fibreMark x i default) = C.fibreMark y i default)
    (nodes : ∀ i, d.hom (C.fibreNode (C.nodeNormalization h) x i default) =
      C.fibreNode (C.nodeNormalization h) y i default) :
    DeltaGN.Contracts (C.markedGraph h I x) (C.markedGraph h I y) := by
  let F := Classical.choose (C.exists_stableNumbering h I x)
  let G := Classical.choose (C.exists_stableNumbering h I y)
  let _ : IsProper (C.fibreMap y) := (tupleFibreFacts C y).proper
  let _ : LocallyOfFiniteType (C.fibreMap y) := IsProper.toLocallyOfFiniteType
  let _ : LocallyOfFinitePresentation (C.fibreMap x) :=
    locallyOfFinitePresentation (tupleFibreFacts C x).relNodal.1.1
  let _ : LocallyOfFinitePresentation (C.fibreMap y) :=
    locallyOfFinitePresentation (tupleFibreFacts C y).relNodal.1.1
  exact numberedContractsOfIso F G (Classical.choose_spec (C.exists_stableNumbering h I x))
    (Classical.choose_spec (C.exists_stableNumbering h I y))
    (isFinite_normalizationOverField (TupleField y) (C.fibreMap y)) φ d df marks nodes

/-- The two projections of an overlap tuple have isomorphic labelled geometric fibres. -/
theorem overlap_contraction (I : Labelsᵒᵖ)
    (r : (BoundaryComplex.branchSpaces A.overlapMap).obj I) :
    ∃ x y : A.Tuple I,
      A.sourceMap.app I (ConnectedComponents.mk r) = ConnectedComponents.mk x ∧
      A.targetMap.app I (ConnectedComponents.mk r) = ConnectedComponents.mk y ∧
      DeltaGN.Contracts (C.markedGraph h I x) (C.markedGraph h I y) := by
  let s := A.groupoid.source.left
  let t := A.groupoid.target.left
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : Etale s := A.etaleSource
  let _ : Etale t := A.etaleTarget
  let _ : IsLocallyNoetherian A.groupoid.arrows.left := LocallyOfFiniteType.isLocallyNoetherian s
  let E := A.divisor.comap s
  let _ : IsFinite A.branchMap := finite_branchMap C h
  let _ : IsNormal (divisorNormalizationScheme E) :=
    Scheme.isNormal_normalizationScheme E.subscheme _
  obtain ⟨bs, hs, es⟩ := overlapChartSquare s A.divisor E rfl
  obtain ⟨bt, ht, et⟩ := overlapChartSquare t A.divisor E A.invariant.symm
  have sm : A.sourceMap = BoundaryComplex.mapOfPullback hs :=
    (Category.id_comp A.sourceMap).symm.trans es
  have tm : A.targetMap = BoundaryComplex.mapOfPullback ht := et
  obtain ⟨x, φs, hx, bx, cx⟩ := overlapTupleImage hs I r
  obtain ⟨y, φt, hy, by', cy⟩ := overlapTupleImage ht I r
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [sm]
    exact hx
  · rw [tm]
    exact hy
  obtain ⟨Z, ρ, qs, qt, m, ss, st, mover, ms, mt⟩ := overlapCurveSquare C
  let N := C.nodeNormalization h
  obtain ⟨j, jover, js, jt⟩ := overlapNodeMap A.divisor ss st N hs ht
  let w := overlapPoint r.val ≫ BoundaryComplex.base A.overlapMap I.unop.card
  let ls := Spec.map (CommRingCat.ofHom φs.toRingHom)
  let lt := Spec.map (CommRingCat.ofHom φt.toRingHom)
  let _ : IsIso ls := inferInstanceAs (IsIso (Spec.map φs.toCommRingCatIso.hom))
  let _ : IsIso lt := inferInstanceAs (IsIso (Spec.map φt.toCommRingCatIso.hom))
  have bxs : ls ≫ basePoint (A := A) x = w ≫ s := bx
  have byt : lt ≫ basePoint (A := A) y = w ≫ t := by'
  obtain ⟨ds, dfs, dqs⟩ := overlapFibreSquare ss (asIso ls) bxs
  obtain ⟨dt, dft, dqt⟩ := overlapFibreSquare st (asIso lt) byt
  let φ : TupleField (A := A) y ≃+* TupleField (A := A) x := φt.trans φs.symm
  let l := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have fields : ls ≫ l = lt := by
    change Spec.map (CommRingCat.ofHom φs.toRingHom) ≫
      Spec.map (CommRingCat.ofHom φ.toRingHom) = Spec.map (CommRingCat.ofHom φt.toRingHom)
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => φs.apply_symm_apply (φt a)
  apply overlapGraphOfIso C h x y φ (ds.symm ≪≫ dt)
  · apply (cancel_epi ds.hom).1
    change ds.hom ≫ (ds.inv ≫ dt.hom) ≫ C.fibreMap y =
      ds.hom ≫ C.fibreMap x ≫ l
    calc
      _ = dt.hom ≫ C.fibreMap y := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = pullback.fst w ρ ≫ lt := dft
      _ = (pullback.fst w ρ ≫ ls) ≫ l := by rw [Category.assoc, fields]
      _ = _ := (eq_whisker dfs.symm l).trans (Category.assoc ds.hom (C.fibreMap x) l)
  · intro i
    apply overlapSectionPoint ds dt dfs dft dqs dqt (C.fibreMark x i) (C.fibreMark y i)
      (C.fibreMark_over x i) (C.fibreMark_over y i) (w ≫ m i)
    · rw [Category.assoc, mover, Category.comp_id]
    · have baseSq : CommSq ls w (basePoint (A := A) x) s := ⟨bxs⟩
      have markSq : CommSq s (m i) (C.mark i) qs := ⟨(ms i).symm⟩
      have proj : C.fibreMark x i ≫ pullback.snd (basePoint x) C.π =
          basePoint x ≫ C.mark i := pullback.lift_snd ..
      exact (baseSq.vert_comp markSq).w.symm.trans (whisker_eq ls proj.symm)
    · have baseSq : CommSq lt w (basePoint (A := A) y) t := ⟨byt⟩
      have markSq : CommSq t (m i) (C.mark i) qt := ⟨(mt i).symm⟩
      have proj : C.fibreMark y i ≫ pullback.snd (basePoint y) C.π =
          basePoint y ≫ C.mark i := pullback.lift_snd ..
      exact (baseSq.vert_comp markSq).w.symm.trans (whisker_eq lt proj.symm)
  · intro i
    let c := overlapPoint r.val ≫ BoundaryComplex.coord A.overlapMap i
    apply overlapSectionPoint ds dt dfs dft dqs dqt (C.fibreNode N x i) (C.fibreNode N y i)
      (C.fibreNode_over N x i) (C.fibreNode_over N y i) (c ≫ j)
    · change (c ≫ j) ≫ ρ = w
      rw [Category.assoc, jover]
      exact (Category.assoc _ _ _).trans
        (congrArg (overlapPoint r.val ≫ ·) (WidePullback.π_arrow _ i))
    · let v := tuplePoint (A := A) x ≫ BoundaryComplex.coord A.branchMap i
      have coordSq : CommSq ls c v bs := ⟨cx i⟩
      have nodeSq : CommSq bs j N.node qs := ⟨js.symm⟩
      have proj : C.fibreNode N x i ≫ pullback.snd (basePoint x) C.π =
          v ≫ N.node := pullback.lift_snd ..
      exact (coordSq.vert_comp nodeSq).w.symm.trans (whisker_eq ls proj.symm)
    · let v := tuplePoint (A := A) y ≫ BoundaryComplex.coord A.branchMap i
      have coordSq : CommSq lt c v bt := ⟨cy i⟩
      have nodeSq : CommSq bt j N.node qt := ⟨jt.symm⟩
      have proj : C.fibreNode N y i ≫ pullback.snd (basePoint y) C.π =
          v ≫ N.node := pullback.lift_snd ..
      exact (coordSq.vert_comp nodeSq).w.symm.trans (whisker_eq lt proj.symm)

end OverlapComparison

end Atlas.CurveModel
end Moduli.Curves.PointedBoundary

end
