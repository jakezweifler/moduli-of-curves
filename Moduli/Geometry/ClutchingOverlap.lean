module

public import Moduli.Geometry.BoundaryDeltaGNClutching

/-!
# Matching two ordered tuples along an atlas arrow

Use an actual point of the arrow scheme and sections of the common curve.
They may be defined over a larger field than either residue field. Descent
to the ordered overlap uses the relative diagonal of the branch morphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Stacks.Divisors

namespace Moduli.Curves.PointedBoundary.Atlas.CurveModel

namespace GeometricMatching

open BoundaryComplex

section Powers

variable {W R U D E X Z : Scheme.{0}} {k : ℕ} {ν : D ⟶ U} {δ : E ⟶ R}
  {s t : R ⟶ U} {bs bt : E ⟶ D}

/-- Distinctness at a projected point implies distinctness at its lift.
The diagonal tests equality of residue-field morphisms, including when the
two underlying points of the branch scheme coincide. -/
theorem distinct_of_image [IsSeparated ν] (sq : IsPullback δ bs s ν)
    (z : Power δ k) (x : OrderedBranches ν k)
    (hx : powerMap sq (Function.Embedding.refl (Fin k)) z = x.val) :
    Function.Injective (fun i : Fin k => (Power δ k).fromSpecResidueField z ≫ coord δ i) := by
  let p := powerMap sq (Function.Embedding.refl (Fin k))
  let l := (Power δ k).fromSpecResidueField z ≫ p
  have proj (i : Fin k) : p ≫ coord ν i = coord δ i ≫ bs := WidePullback.lift_π ..
  intro i j he
  have e : l ≫ coord ν i = l ≫ coord ν j := by
    simp only [l, Category.assoc, proj]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun a => a ≫ bs) he).trans (Category.assoc _ _ _))
  have eq : (l ≫ coord ν i) ≫ pullback.diagonal ν = l ≫ coordPair ν i j := by
    apply pullback.hom_ext <;> simp [coordPair, e]
  apply x.property
  apply (coords_eq_iff_on_diagonal ν x.val i j).mpr
  refine ⟨(l ≫ coord ν i) default, ?_⟩
  change p z = x.val at hx
  rw [← hx]
  simpa only [l, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using
    congrArg (fun a : Spec ((Power δ k).residueField z) ⟶ pullback ν ν => a default) eq

/-- A map to a fibre power is determined by its base and its ordered coordinates. -/
theorem lift_powerMap (sq : IsPullback δ bs s ν)
    (a : W ⟶ R) (c : Fin k → (W ⟶ E)) (hc : ∀ i, c i ≫ δ = a)
    (u : W ⟶ Power ν k) (hu : u ≫ base ν k = a ≫ s)
    (hcu : ∀ i, c i ≫ bs = u ≫ coord ν i) :
    (WidePullback.lift a c hc : W ⟶ Power δ k) ≫
      powerMap sq (Function.Embedding.refl (Fin k)) = u := by
  let l := (WidePullback.lift a c hc : W ⟶ Power δ k)
  let p := powerMap sq (Function.Embedding.refl (Fin k))
  apply WidePullback.hom_ext
  · intro i
    have proj : p ≫ coord ν i = coord δ i ≫ bs := WidePullback.lift_π ..
    have co : l ≫ coord δ i = c i := WidePullback.lift_π ..
    change (l ≫ p) ≫ coord ν i = u ≫ coord ν i
    rw [Category.assoc, proj, ← Category.assoc, co, hcu]
  · have proj : p ≫ base ν k = base δ k ≫ s := WidePullback.lift_base ..
    have ba : l ≫ base δ k = a := WidePullback.lift_base ..
    change (l ≫ p) ≫ base ν k = u ≫ base ν k
    rw [Category.assoc, proj, ← Category.assoc, ba, hu]

/-- Lift each source branch. Its image in the common curve agrees with the
given section by the source pullback. The node embedding then identifies
the target branch too. -/
theorem lift_both {π : X ⟶ U} {ρ : Z ⟶ R} {qs qt : Z ⟶ X}
    (ss : IsPullback qs ρ π s) (hs : IsPullback δ bs s ν) (ht : IsPullback δ bt t ν)
    (node : D ⟶ X) [Mono node] (j : E ⟶ Z) (jo : j ≫ ρ = δ)
    (js : j ≫ qs = bs ≫ node) (jt : j ≫ qt = bt ≫ node)
    (a : W ⟶ R) (u v : W ⟶ Power ν k)
    (hu : u ≫ base ν k = a ≫ s) (hv : v ≫ base ν k = a ≫ t)
    (sections : ∀ i : Fin k, ∃ l : W ⟶ Z, l ≫ ρ = a ∧
      l ≫ qs = u ≫ coord ν i ≫ node ∧ l ≫ qt = v ≫ coord ν i ≫ node) :
    ∃ b : W ⟶ Power δ k,
      b ≫ powerMap hs (Function.Embedding.refl (Fin k)) = u ∧
      b ≫ powerMap ht (Function.Embedding.refl (Fin k)) = v := by
  have comm (i : Fin k) : a ≫ s = (u ≫ coord ν i) ≫ ν := by
    rw [Category.assoc, WidePullback.π_arrow]
    exact hu.symm
  let c (i : Fin k) := hs.lift a (u ≫ coord ν i) (comm i)
  have co (i) : c i ≫ δ = a := hs.lift_fst ..
  have cs (i) : c i ≫ bs = u ≫ coord ν i := hs.lift_snd ..
  have ct (i) : c i ≫ bt = v ≫ coord ν i := by
    obtain ⟨l,lo,ls,lt⟩ := sections i
    have eq : c i ≫ j = l := by
      apply ss.hom_ext
      · rw [Category.assoc, js, ← Category.assoc, cs, Category.assoc, ls]
      · rw [Category.assoc, jo, co, lo]
    apply (cancel_mono node).mp
    rw [Category.assoc, ← jt, ← Category.assoc, eq, lt, Category.assoc]
  exact ⟨WidePullback.lift a c co, lift_powerMap hs a c co u hu cs,
    lift_powerMap ht a c co v hv ct⟩

/-- Produce the overlap point itself before passing to connected components. -/
theorem common_point [IsSeparated ν] (hs : IsPullback δ bs s ν)
    (ht : IsPullback δ bt t ν) {I : Labelsᵒᵖ}
    (x y : OrderedBranches ν I.unop.card) (z : Power δ I.unop.card)
    (hx : powerMap hs (Function.Embedding.refl (Fin I.unop.card)) z = x.val)
    (hy : powerMap ht (Function.Embedding.refl (Fin I.unop.card)) z = y.val) :
    ∃ r, (mapOfPullback hs).app I r = ConnectedComponents.mk x ∧
      (mapOfPullback ht).app I r = ConnectedComponents.mk y := by
  let r : OrderedBranches δ I.unop.card := ⟨z, distinct_of_image hs z x hx⟩
  have sx : tupleMap hs (Function.Embedding.refl (Fin I.unop.card)) r = x :=
    Subtype.ext hx
  have ty : tupleMap ht (Function.Embedding.refl (Fin I.unop.card)) r = y :=
    Subtype.ext hy
  exact ⟨ConnectedComponents.mk r, congrArg ConnectedComponents.mk sx,
    congrArg ConnectedComponents.mk ty⟩

end Powers

/-- Present either of the two overlap maps by an actual map of ordered tuples.
The equality of divisors also covers the transport in the target projection. -/
theorem overlapChartSquare {R U : Scheme.{0}} [IsLocallyNoetherian R]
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

/-- The reduced nodal locus commutes with étale base change. -/
theorem overlapNodalSquare {Z X R U : Scheme.{0}}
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
theorem overlapNodeMap {W R Z X U : Scheme.{0}} [IsLocallyNoetherian U] [IsNormal W]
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

end GeometricMatching

open BoundaryComplex

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}

/-- Two tuples are matched when they are images of the same point of a test
scheme over the atlas arrow scheme, and their chosen nodes come from the
same ordered sections of the common curve. The lifts are morphisms of schemes,
so coincidences of underlying topological points alone do not suffice. -/
def Matched (C : A.CurveModel) (h : DeltaGN.StableRange g n)
    {I : Labelsᵒᵖ} (x y : A.Tuple I) : Prop :=
  ∃ (W : Scheme.{0}) (w : W) (a : W ⟶ A.groupoid.arrows.left)
    (u v : W ⟶ Power A.branchMap I.unop.card),
    u w = x.val ∧ v w = y.val ∧
    u ≫ base A.branchMap I.unop.card = a ≫ A.groupoid.source.left ∧
    v ≫ base A.branchMap I.unop.card = a ≫ A.groupoid.target.left ∧
    ∃ (Z : Scheme.{0}) (ρ : Z ⟶ A.groupoid.arrows.left)
      (qs qt : Z ⟶ C.total.left.1),
      IsPullback qs ρ C.π A.groupoid.source.left ∧
      IsPullback qt ρ C.π A.groupoid.target.left ∧
      ∀ i : Fin I.unop.card, ∃ l : W ⟶ Z, l ≫ ρ = a ∧
        l ≫ qs = u ≫ coord A.branchMap i ≫ (C.nodeNormalization h).node ∧
        l ≫ qt = v ≫ coord A.branchMap i ≫ (C.nodeNormalization h).node

open GeometricMatching

set_option maxHeartbeats 2600000 in
/-- Geometric matching yields one edge of the actual coequalizer relation. -/
theorem Matched.overlap {C : A.CurveModel} {h : DeltaGN.StableRange g n}
    {I : Labelsᵒᵖ} {x y : A.Tuple I} (m : C.Matched h x y) :
    ∃ r, A.sourceMap.app I r = ConnectedComponents.mk x ∧
      A.targetMap.app I r = ConnectedComponents.mk y := by
  obtain ⟨W,w,a,u,v,hx,hy,hu,hv,Z,ρ,qs,qt,ss,st,sections⟩ := m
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
  have sm : A.sourceMap = mapOfPullback hs :=
    (Category.id_comp A.sourceMap).symm.trans es
  have tm : A.targetMap = mapOfPullback ht := et
  let N := C.nodeNormalization h
  letI : Mono N.node := by
    unfold NodeNormalization.node
    infer_instance
  obtain ⟨j,jo,js,jt⟩ := overlapNodeMap A.divisor ss st N hs ht
  obtain ⟨b,bu,bv⟩ := lift_both ss hs ht N.node j jo js jt a u v hu hv sections
  rw [sm, tm]
  apply common_point hs ht x y (b w)
  · exact (congrArg (fun e : W ⟶ Power A.branchMap I.unop.card => e w) bu).trans hx
  · exact (congrArg (fun e : W ⟶ Power A.branchMap I.unop.card => e w) bv).trans hy

end Moduli.Curves.PointedBoundary.Atlas.CurveModel

end
