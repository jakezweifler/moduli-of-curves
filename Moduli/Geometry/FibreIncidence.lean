module

public import Moduli.Geometry.DeltaG
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Nodes and normalized components of a geometric fibre

`FibreIncidence` identifies the branches over a field-valued point with the
singular subscheme of its curve. `SplitFibre` numbers the components, nodes and
flags. An unmarked stable-curve atlas supplies the field-valued curve on which
these constructions are used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace Moduli.CGP.DeltaG

/-- On a geometric fibre, the nonsmooth points of a stable curve are its nodes. -/
abbrev FibreNodes {k : Type} [Field k] {C : Scheme.{0}} (f : C ⟶ Spec (.of k)) :=
  {q : C // ¬ (f.stalkMap q).hom.FormallySmooth}

/-- Two sections over a field with the same image point are equal. Each
factors through its residue field, and the two factorizations are inverses
to the same map of field spectra. -/
theorem field_sections_ext {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (.of k))
    {a b : Spec (.of k) ⟶ X} (ha : a ≫ p = 𝟙 _) (hb : b ≫ p = 𝟙 _)
    (hx : a default = b default) : a = b := by
  obtain ⟨⟨x, i⟩, rfl⟩ := (Scheme.SpecToEquivOfField k X).symm.surjective a
  obtain ⟨⟨y, j⟩, rfl⟩ := (Scheme.SpecToEquivOfField k X).symm.surjective b
  change (Spec.map i ≫ X.fromSpecResidueField x) default =
    (Spec.map j ≫ X.fromSpecResidueField y) default at hx
  simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at hx
  subst y
  let u := Spec.map i
  let v := Spec.map j
  let t := X.fromSpecResidueField x ≫ p
  have hu : u ≫ t = 𝟙 _ := (Category.assoc _ _ _).symm.trans ha
  have hv : v ≫ t = 𝟙 _ := (Category.assoc _ _ _).symm.trans hb
  have : Flat u := Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
  have : Surjective u := ⟨fun z => ⟨default, Subsingleton.elim _ z⟩⟩
  have : Epi u := Flat.epi_of_flat_of_surjective _
  have ht : t ≫ u = 𝟙 _ := (cancel_epi u).1 (by rw [← Category.assoc, hu, Category.id_comp, Category.comp_id])
  have huv : u = v := calc
    u = (v ≫ t) ≫ u := by rw [hv, Category.id_comp]
    _ = v ≫ (t ≫ u) := Category.assoc _ _ _
    _ = v := by rw [ht, Category.comp_id]
  exact congrArg (· ≫ X.fromSpecResidueField x) huv

/-- The reduced singular subscheme of a geometric fibre. -/
def fibreSingularIdeal {k : Type} [Field k] {C : Scheme.{0}} (f : C ⟶ Spec (.of k))
    [LocallyOfFinitePresentation f] : C.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨(f.smoothLocus : Set C)ᶜ, f.smoothLocus.isOpen.isClosed_compl⟩

/-- The scheme-theoretic input from the local equations of a stable family.
Pulling the normalized moduli boundary back to the geometric point gives the
reduced singular subscheme of its curve, over that same field. -/
structure FibreIncidence {k : Type} [Field k] {C D U : Scheme.{0}} (f : C ⟶ Spec (.of k))
    (ν : D ⟶ U) (u : Spec (.of k) ⟶ U) where
  [locallyFP : LocallyOfFinitePresentation f]
  identifies : pullback u ν ≅ (fibreSingularIdeal f).subscheme
  hom_over_field : identifies.hom ≫ (fibreSingularIdeal f).subschemeι ≫ f = pullback.fst u ν

namespace FibreIncidence
variable {k : Type} [Field k] {C D U : Scheme.{0}} {f : C ⟶ Spec (.of k)}
  {ν : D ⟶ U} {u : Spec (.of k) ⟶ U} (R : FibreIncidence f ν u)

abbrev ideal := @fibreSingularIdeal k _ C f R.locallyFP

/-- The node section picked out by a geometric branch of the boundary. -/
def sectionOf (b : {v : Spec (.of k) ⟶ D // v ≫ ν = u}) :
    Spec (.of k) ⟶ R.ideal.subscheme :=
  pullback.lift (𝟙 _) b.val (by rw [Category.id_comp, b.property]) ≫ R.identifies.hom

theorem section_over (b : {v : Spec (.of k) ⟶ D // v ≫ ν = u}) :
    R.sectionOf b ≫ R.ideal.subschemeι ≫ f = 𝟙 _ := by
  simp only [sectionOf, Category.assoc, R.hom_over_field, pullback.lift_fst]

/-- The branch-to-node injection is evaluated from the incidence isomorphism.
It is enough to label edges even on a curve with additional nodes. -/
def toNodes : {v : Spec (.of k) ⟶ D // v ≫ ν = u} ↪ FibreNodes f where
  toFun b :=
    let z := R.sectionOf b default
    ⟨z.val, z.property⟩
  inj' := by
    intro a b h
    have hs : R.sectionOf a = R.sectionOf b := field_sections_ext
      (R.ideal.subschemeι ≫ f) (R.section_over a) (R.section_over b)
      (Subtype.ext (congrArg Subtype.val h))
    have recover (t : {v : Spec (.of k) ⟶ D // v ≫ ν = u}) :
        R.sectionOf t ≫ R.identifies.inv ≫ pullback.snd u ν = t.val := by
      simp [sectionOf]
    apply Subtype.ext
    exact (recover a).symm.trans
      ((congrArg (· ≫ R.identifies.inv ≫ pullback.snd u ν) hs).trans (recover b))

end FibreIncidence

/-- Enumerations of the components of the normalization and of the nodes.
Each node also has two distinct preimages. Ordering them allows both orientations
of every edge, including an edge with both ends on the same component. -/
structure SplitFibre {k : Type} [Field k] {C : Scheme.{0}} (f : C ⟶ Spec (.of k)) where
  locallyNoetherian : IsLocallyNoetherian C
  vertexCount : ℕ
  edgeCount : ℕ
  vertices : Fin vertexCount ≃ ↥(irreducibleComponents
    (C.normalizationScheme (@finite_irreducibleComponents_of_isCompact C locallyNoetherian)))
  nodes : Fin edgeCount ≃ FibreNodes f
  flags : ∀ e : Fin edgeCount, Fin 2 ≃
    {z : C.normalizationScheme (@finite_irreducibleComponents_of_isCompact C locallyNoetherian) //
      C.normalization (@finite_irreducibleComponents_of_isCompact C locallyNoetherian) z =
        (nodes e).val}

namespace SplitFibre

variable {k : Type} [Field k] {C : Scheme.{0}} {f : C ⟶ Spec (.of k)} (F : SplitFibre f)

/-- Build the finite indices from finiteness of components and nodes. The last
hypothesis is the numerical conclusion of
`AlgebraicGeometry.encard_normalizationFiber_eq_two_of_isNode`. -/
def ofFinite (hC : IsLocallyNoetherian C)
    (hv : Finite ↥(irreducibleComponents
      (C.normalizationScheme (@finite_irreducibleComponents_of_isCompact C hC))))
    (hn : Finite (FibreNodes f))
    (h2 : ∀ q : FibreNodes f, Set.encard {z |
      C.normalization (@finite_irreducibleComponents_of_isCompact C hC) z = q.val} = 2) :
    SplitFibre f := by
  classical
  letI := Fintype.ofFinite ↥(irreducibleComponents
    (C.normalizationScheme (@finite_irreducibleComponents_of_isCompact C hC)))
  letI := Fintype.ofFinite (FibreNodes f)
  refine { locallyNoetherian := hC, vertexCount := _, edgeCount := _,
           vertices := (Fintype.equivFin _).symm, nodes := (Fintype.equivFin _).symm,
           flags := ?_ }
  intro e
  let q := (Fintype.equivFin (FibreNodes f)).symm e
  let Z : Set _ := {z | C.normalization (@finite_irreducibleComponents_of_isCompact C hC) z = q.val}
  have hZ : Z.encard = (2 : ℕ) := h2 q
  letI := (Set.finite_of_encard_eq_coe hZ).fintype
  exact (Fintype.equivFinOfCardEq (ENat.natCast_inj.mp ((Set.coe_fintypeCard Z).trans hZ))).symm

/-- The component containing the chosen preimage of the node. -/
def endpoint (e : Fin F.edgeCount) (side : Fin 2) : Fin F.vertexCount :=
  let z := (F.flags e side).val
  F.vertices.symm ⟨_root_.irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩

/-- Arithmetic genus of a component of the normalization, with its reduced structure. -/
def componentGenus (f : C ⟶ Spec (.of k)) (hC : IsLocallyNoetherian C)
    (Z : ↥(irreducibleComponents
      (C.normalizationScheme (@finite_irreducibleComponents_of_isCompact C hC)))) : ℕ :=
  letI := hC
  let D := Scheme.IdealSheafData.vanishingIdeal
    (X := C.normalizationScheme (finite_irreducibleComponents_of_isCompact C))
    ⟨Z.val, isClosed_of_mem_irreducibleComponents _ Z.property⟩
  genus (D.subschemeι ≫ C.normalization (finite_irreducibleComponents_of_isCompact C) ≫ f)

/-- The weight of a numbered vertex. -/
def weight (v : Fin F.vertexCount) : ℕ := componentGenus f F.locallyNoetherian (F.vertices v)

/-- The full weighted dual multigraph. Different nodes give different edges. -/
def graph : WeightedGraph where
  vertexCount := F.vertexCount
  edgeCount := F.edgeCount
  src e := F.endpoint e 0
  dst e := F.endpoint e 1
  weight := F.weight

/-- The three curve-theoretic identities and nonemptiness for this specific graph. -/
structure StableOfGenus (g : ℕ) : Prop where
  nonempty_vertices : 0 < F.vertexCount
  connected : ∀ v w, F.graph.JoinedBy (fun _ => True) v w
  genus_eq : F.graph.HasGenus g
  stable : ∀ v, 3 ≤ 2 * F.weight v + F.graph.valence v

/-- Mark actual nodes of the fibre. All the other nodes remain unlabelled. -/
def mark {g n : ℕ} (h : F.StableOfGenus g) (l : Fin n ↪ FibreNodes f) : Marked g n :=
  ⟨⟨F.graph, h.nonempty_vertices, h.connected, h.genus_eq, h.stable⟩,
    l.trans F.nodes.symm.toEmbedding⟩

/-- Forgetting labels on a single fibre keeps exactly the selected nodes. -/
theorem mark_restrict {g m n : ℕ} (h : F.StableOfGenus g) (l : Fin n ↪ FibreNodes f)
    (ι : Fin m ↪ Fin n) : Marked.restrict ι (F.mark h l) = F.mark h (ι.trans l) := rfl

end SplitFibre

namespace StableCurveBoundaryAtlas

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g : ℕ} (A : StableCurveBoundaryAtlas B hZ S g)

/-- The object scheme of the groupoid, as a test scheme over the chosen base. -/
abbrev chartSite := Space.schemeSiteObject B S.left.2 (X := A.groupoid.objects) A.objects_in_site

/-- Evaluate the quotient presentation at the identity of the object scheme. -/
abbrev chartObject :=
  (A.presents.hom.functor.obj
    ((Stack.quotientStackProjection (A.groupoid.realization B S.left.2 A.objects_in_site
      A.arrows_in_site A.pairs_in_site)).obj ⟨A.chartSite, ⟨𝟙 A.chartSite⟩⟩)).y

/-- The curve family supplied by the upstream stable stack. -/
abbrev chartFamily : CurveFamily B hZ :=
  (CatFiberedInGroupoids.homFunctor (moduliStableCurvesOfGenusInclusion B hZ g)).obj A.chartObject

theorem chartFamily_stable : IsStableCurveFamilyOfFibreGenus B hZ g A.chartFamily :=
  A.chartObject.property

/-- Identify the base of the upstream family with the scheme on which the
chosen groupoid presents the moduli problem. -/
theorem chartFamily_base : A.chartFamily.base = (Over.map S.hom).obj A.chartSite := by
  let G := A.groupoid.realization B S.left.2 A.objects_in_site A.arrows_in_site A.pairs_in_site
  let P := Stack.quotientStackProjection G
  let u : (AlgebraicGeometry.Stack.fibredCategory B S.left.1 S.left.2 G.objects.obj).val.obj :=
    ⟨A.chartSite, ⟨𝟙 A.chartSite⟩⟩
  let z := A.presents.hom.functor.obj (P.obj u)
  calc
    A.chartFamily.base = (moduliStableCurvesOfGenus B hZ g).val.p.obj z.y := rfl
    _ = z.base := z.hy
    _ = (Over.map S.hom).obj z.x := z.hx.symm
    _ = _ := congrArg (Over.map S.hom).obj
      ((Functor.congr_obj A.presents.hom.w (P.obj u)).trans (Functor.congr_obj P.w u))

/-- Normalization of the reduced boundary on the object scheme, mapped to that scheme. -/
abbrev branchMap :=
  letI := A.locallyNoetherian
  BoundaryComplex.normalizationToAmbient A.divisor

abbrev Tuple (I : Labelsᵒᵖ) := BoundaryComplex.OrderedBranches A.branchMap I.unop.card

/-- All lifts of a geometric base point to the normalization of the boundary. -/
abbrev BranchAt {T : Scheme.{0}} (u : T ⟶ A.groupoid.objects.left) :=
  {b : T ⟶ _ // b ≫ A.branchMap = u}

/-- A geometric lift of an ordered tuple, with field spectrum in the project site. -/
structure GeometricLift (I : Labelsᵒᵖ) (x : A.Tuple I) where
  k : Type
  [field : Field k]
  [algClosed : IsAlgClosed k]
  contained : B.Contains (Spec (.of k))
  extend : ((BoundaryComplex.Power A.branchMap I.unop.card).residueField x.val) →+* k

attribute [instance] GeometricLift.field GeometricLift.algClosed

/-- Use the algebraic closure of the residue field when its spectrum belongs
to the chosen big site. -/
def geometricLiftOfClosure (I : Labelsᵒᵖ) (x : A.Tuple I)
    (hc : B.Contains (Spec (.of (AlgebraicClosure
      ((BoundaryComplex.Power A.branchMap I.unop.card).residueField x.val))))) :
    A.GeometricLift I x where
  k := AlgebraicClosure ((BoundaryComplex.Power A.branchMap I.unop.card).residueField x.val)
  contained := hc
  extend := algebraMap _ _

namespace GeometricLift

variable {A} {I : Labelsᵒᵖ} {x : A.Tuple I} (l : A.GeometricLift I x)

abbrev extensionMap := Spec.map (CommRingCat.ofHom l.extend)

abbrev toPower :=
  l.extensionMap ≫ (BoundaryComplex.Power A.branchMap I.unop.card).fromSpecResidueField x.val

abbrev toChart := l.toPower ≫ BoundaryComplex.base A.branchMap I.unop.card

/-- Read the labels from the actual projections of the wide pullback. Distinct
coordinate morphisms stay distinct over the extension of residue fields. -/
def selectedBranches : Fin I.unop.card ↪ A.BranchAt l.toChart where
  toFun i := ⟨l.toPower ≫ BoundaryComplex.coord A.branchMap i, by
    simp only [Category.assoc, BoundaryComplex.coord, WidePullback.π_arrow,
      toChart, BoundaryComplex.base]⟩
  inj' := by
    intro i j hij
    have : Flat l.extensionMap := Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
    have : Surjective l.extensionMap := ⟨fun y => ⟨default, Subsingleton.elim _ y⟩⟩
    have : Epi l.extensionMap := Flat.epi_of_flat_of_surjective _
    apply x.property
    apply (cancel_epi l.extensionMap).1
    simpa only [toPower, Category.assoc] using congrArg Subtype.val hij

/-- Pull a geometric lift through a face or relabelling using the very same field. -/
def restrict {J : Labelsᵒᵖ} (u : I ⟶ J) :
    A.GeometricLift J (((BoundaryComplex.branchSpaces A.branchMap).map u) x) where
  k := l.k
  contained := l.contained
  extend := l.extend.comp
    ((BoundaryComplex.powerMap (BoundaryComplex.idSquare A.branchMap) u.unop).residueFieldMap x.val).hom

theorem restrict_toPower {J : Labelsᵒᵖ} (u : I ⟶ J) :
    (l.restrict u).toPower =
      l.toPower ≫ BoundaryComplex.powerMap (BoundaryComplex.idSquare A.branchMap) u.unop := by
  let p := BoundaryComplex.powerMap (BoundaryComplex.idSquare A.branchMap) u.unop
  change Spec.map ((p.residueFieldMap x.val) ≫ CommRingCat.ofHom l.extend) ≫
    (BoundaryComplex.Power A.branchMap J.unop.card).fromSpecResidueField (p x.val) =
    (l.extensionMap ≫ (BoundaryComplex.Power A.branchMap I.unop.card).fromSpecResidueField x.val) ≫ p
  let t := (BoundaryComplex.Power A.branchMap J.unop.card).fromSpecResidueField (p x.val)
  exact (congrArg (· ≫ t) (Spec.map_comp (p.residueFieldMap x.val) (CommRingCat.ofHom l.extend))).trans
    ((Category.assoc _ _ t).trans ((congrArg (l.extensionMap ≫ ·)
      (p.SpecMap_residueFieldMap_fromSpecResidueField x.val)).trans (Category.assoc _ _ _).symm))

/-- Forgetting labels preserves the underlying geometric point of the atlas. -/
theorem restrict_toChart {J : Labelsᵒᵖ} (u : I ⟶ J) : (l.restrict u).toChart = l.toChart := by
  let p := BoundaryComplex.powerMap (BoundaryComplex.idSquare A.branchMap) u.unop
  let b := BoundaryComplex.base A.branchMap J.unop.card
  have h : p ≫ b = BoundaryComplex.base A.branchMap I.unop.card := by
    simp [p, b, BoundaryComplex.powerMap, BoundaryComplex.base]
  exact (congrArg (· ≫ b) (l.restrict_toPower u)).trans
    ((Category.assoc _ _ b).trans (congrArg (l.toPower ≫ ·) h))

/-- The geometric branch with the surviving label is literally the old branch. -/
theorem selectedBranches_restrict {J : Labelsᵒᵖ} (u : I ⟶ J) (i : Fin J.unop.card) :
    ((l.restrict u).selectedBranches i).val =
      (l.selectedBranches ((show Fin J.unop.card ↪ Fin I.unop.card from u.unop) i)).val := by
  let ι : Fin J.unop.card ↪ Fin I.unop.card := u.unop
  let p := BoundaryComplex.powerMap (BoundaryComplex.idSquare A.branchMap) ι
  let c := BoundaryComplex.coord A.branchMap i
  have h : p ≫ c = BoundaryComplex.coord A.branchMap (ι i) := by
    simp [p, c, BoundaryComplex.powerMap, BoundaryComplex.coord]
  exact (congrArg (· ≫ c) (l.restrict_toPower u)).trans
    ((Category.assoc _ _ c).trans (congrArg (l.toPower ≫ ·) h))

/-- The field-valued point fed to the fibre-genus clause of the upstream family. -/
def fieldPoint : Space.FieldValuedPoint B integerBase hZ (schemeSpace A.chartFamily.base).obj :=
  let e := congrArg (fun T : BigFppfOver B integerBase hZ => T.left.1) A.chartFamily_base
  let p := l.toChart ≫ eqToHom e.symm
  { carrier := l.k
    contained := l.contained
    toBase := p ≫ A.chartFamily.base.hom.hom
    value := Over.homMk (⟨p⟩ : B.obj l.contained ⟶ A.chartFamily.base.left)
      (ObjectProperty.hom_ext _ rfl) }

/-- Scheme presentation of the actual geometric fibre, retaining its cartesian square. -/
structure Fibre where
  schemeObject : BigFppfOver B integerBase hZ
  proj : schemeObject ⟶ l.fieldPoint.siteObject
  toFamily : yoneda.obj schemeObject ⟶ A.chartFamily.total.obj
  cartesian : IsPullback toFamily (yoneda.map proj) A.chartFamily.toBase.hom
    (yonedaEquiv.symm l.fieldPoint.value)
  genus_eq : genus ((BigFppfOver.toScheme B integerBase hZ).map proj) = g

/-- Genus membership in Stacks supplies the scheme and the two maps in this square. -/
def fibre : l.Fibre := Classical.choice (show Nonempty l.Fibre from by
  obtain ⟨V, v, q, hq, hg⟩ := A.chartFamily_stable.2 l.fieldPoint
  exact ⟨⟨V, v, q, hq, hg⟩⟩)

abbrev fibreMap : l.fibre.schemeObject.left.1 ⟶ Spec (.of l.k) :=
  (BigFppfOver.toScheme B integerBase hZ).map l.fibre.proj

theorem fibreMap_genus : genus l.fibreMap = g := l.fibre.genus_eq

end GeometricLift

end StableCurveBoundaryAtlas

end Moduli.CGP.DeltaG

end
