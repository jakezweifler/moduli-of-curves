module

public import Moduli.Geometry.BoundaryDeltaGNClutching
public import Moduli.Geometry.ClutchingOpen
public import Moduli.Geometry.ClutchingProductCover
public import Moduli.Geometry.ClutchingAffine
public import Moduli.Geometry.ClutchingFamily
public import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize

/-!
# Clutching over the product of smooth vertex charts

For a fixed stable graph, the factors have genus equal to the vertex weight
and as many markings as there are incident flags and labelled legs. Use the
smooth open of each chart. Pull the represented curves back to the actual
scheme product before forming their coproduct.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.CGP.DeltaGN.SmoothStrata Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}

namespace Atlas.CurveModel

variable {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n} (C : A.CurveModel)

attribute [local instance] Space.pointTopology

/-- Transfer disjointness from the pointed stack object to the scheme chart. -/
theorem chartMark_injective (u : A.groupoid.objects.left) :
    Function.Injective (fun i => C.mark i u) := by
  let Q := globalNodeModel C
  let eu := Space.schemePointsHomeomorph B integerBase hZ A.absoluteChart
  let ev := Space.schemePointsHomeomorph B integerBase hZ C.total
  let p := eu.symm u
  let y (i) := Space.pointsMap B integerBase hZ _ (yoneda.map (C.sectionMap i)) p
  have inj := (A.presentation.chartObject.property.1
    (Space.pointsMap B integerBase hZ _ (schemeSpaceMap Q.toBase).hom p)).1
  have comm (i) := Space.pointsMap_apply_comm B integerBase hZ
    (congrArg (fun t : schemeSpace A.absoluteChart ⟶ A.family.curve.total => t.hom)
      (C.marks_agree i)) p
  have how (i) : y i = ev.symm (C.mark i u) :=
    Space.schemePointsHomeomorph_symm_naturality B integerBase hZ (C.sectionMap i) u
  intro i j e
  apply inj
  have eq : y i = y j := (how i).trans ((congrArg ev.symm e).trans (how j).symm)
  exact (comm i).symm.trans ((congrArg
    (Space.pointsMap B integerBase hZ _ C.represents.hom.hom) eq).trans (comm j))

/-- On any test scheme mapping to the complement of the boundary the
pulled-back curve is smooth. -/
theorem smooth_off_boundary (h : DeltaGN.StableRange g n) {T : Scheme.{0}}
    (f : T ⟶ A.groupoid.objects.left) (off : ∀ t, f t ∉ A.divisor.support) :
    Smooth (pullback.fst f C.π) := by
  let N := C.nodeNormalization h
  let _ : LocallyOfFinitePresentation C.π := N.lfp
  have flatπ : Flat C.π := flat (globalNodeModel C).nodal.1.1
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
    (IsPullback.of_hasPullback f C.π).flip (.inl flatπ)]
  apply top_unique
  intro x _
  change pullback.snd f C.π x ∈ C.π.smoothLocus
  by_contra hn
  have mem : pullback.snd f C.π x ∈ Set.range (nodalIdeal C.π).subschemeι := by
    rw [nodalIdeal, Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
    exact hn
  obtain ⟨y,hy⟩ := mem
  have hy' : N.node (N.identifies.inv y) = pullback.snd f C.π x := by
    rw [NodeNormalization.node, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
    exact hy
  apply off (pullback.fst f C.π x)
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, ← hy',
    ← Scheme.Hom.comp_apply, N.node_over]
  change A.branchMap (N.identifies.inv y) ∈ (A.divisor.support : Set _)
  rw [← Scheme.IdealSheafData.range_subschemeι]
  let _ := A.locallyNoetherian
  exact Set.range_comp_subset_range _ _ ⟨_, rfl⟩

end Atlas.CurveModel

/-- The atlas and represented universal curve at each vertex. -/
structure VertexModels (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (G : DeltaGN.StableGraph g n) where
  atlas : ∀ v : G.graph.Vertex, Atlas B hZ (DeltaG.complexBaseObject B hZ hC)
    (G.graph.weight v) (G.arity v)
  model : ∀ v, (atlas v).CurveModel

namespace VertexModels

open Moduli.Curves.Clutching

variable {G : DeltaGN.StableGraph g n} (P : VertexModels B hZ hC G)

/-- Factor the projections through an iterated binary pullback and
construct a retraction onto the wide pullback. The predicate records
a property preserved at each step of the construction. -/
private theorem widePullback_factor {I : Type} [Finite I] {S : Scheme.{0}}
    {X : I → Scheme.{0}} (f : ∀ i, X i ⟶ S)
    (F : ∀ {Y : Scheme.{0}}, (Y ⟶ S) → Prop) (start : F (𝟙 S))
    (add : ∀ {Y : Scheme.{0}} (b : Y ⟶ S) (i : I), F b → F (pullback.snd (f i) b ≫ b)) :
    ∃ (Y : Scheme.{0}) (b : Y ⟶ S) (u : widePullback S X f ⟶ Y)
      (r : Y ⟶ widePullback S X f), F b ∧ u ≫ b = WidePullback.base f ∧ u ≫ r = 𝟙 _ := by
  classical
  let _ := Fintype.ofFinite I
  let T := widePullback S X f
  have step (s : Finset I) :
      ∃ (Y : Scheme.{0}) (b : Y ⟶ S) (u : T ⟶ Y), F b ∧
        u ≫ b = WidePullback.base f ∧
        ∀ i ∈ s, ∃ p : Y ⟶ X i, p ≫ f i = b ∧ u ≫ p = WidePullback.π f i := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨S, 𝟙 _, WidePullback.base f, start,
        Category.comp_id _, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | insert i s _ ih =>
      obtain ⟨Y, b, u, hb, hu, hp⟩ := ih
      let p := pullback.fst (f i) b
      let q := pullback.snd (f i) b
      let w := pullback.lift (WidePullback.π f i) u ((WidePullback.π_arrow f i).trans hu.symm)
      have wp : w ≫ p = WidePullback.π f i := pullback.lift_fst ..
      have wq : w ≫ q = u := pullback.lift_snd ..
      refine ⟨_, q ≫ b, w, add b i hb, by rw [← Category.assoc, wq, hu], ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨p, pullback.condition, wp⟩
      · obtain ⟨v, hv, he⟩ := hp j hj
        exact ⟨q ≫ v, by rw [Category.assoc, hv], by rw [← Category.assoc, wq, he]⟩
  obtain ⟨Y, b, u, hb, hu, hp⟩ := step Finset.univ
  choose p «over» leg using fun i => hp i (Finset.mem_univ i)
  let r : Y ⟶ T := WidePullback.lift b p «over»
  have split : u ≫ r = 𝟙 T := by
    apply WidePullback.hom_ext
    · intro i
      rw [Category.assoc, show r ≫ WidePullback.π f i = p i from WidePullback.lift_π ..,
        leg, Category.id_comp]
    · rw [Category.assoc, show r ≫ WidePullback.base f = b from WidePullback.lift_base ..,
        hu, Category.id_comp]
  exact ⟨Y, b, u, r, hb, hu, split⟩

/-- A finite product of schemes locally of finite type is locally of
finite type over the base. -/
theorem widePullback_locallyOfFiniteType {I : Type} [Finite I]
    {S : Scheme.{0}} {X : I → Scheme.{0}} (f : ∀ i, X i ⟶ S)
    (h : ∀ i, LocallyOfFiniteType (f i)) :
    LocallyOfFiniteType (WidePullback.base f) := by
  obtain ⟨Y, b, u, r, hb, hu, split⟩ := widePullback_factor f
    (fun {_} b => LocallyOfFiniteType b) inferInstance (fun b i hb => by
      have : LocallyOfFiniteType b := hb
      infer_instance)
  have : LocallyOfFiniteType (u ≫ r) := by rw [split]; infer_instance
  have : LocallyOfFiniteType u := locallyOfFiniteType_of_comp u r
  rw [← hu]
  infer_instance

abbrev locus (v : G.graph.Vertex) : (P.atlas v).groupoid.objects.left.Opens :=
  (P.atlas v).divisor.support.compl
abbrev factor (v : G.graph.Vertex) := (P.locus v).toScheme
abbrev baseMap (v : G.graph.Vertex) : P.factor v ⟶ Spec (.of ℂ) :=
  (P.locus v).ι ≫ (P.atlas v).groupoid.objects.hom
abbrev product := ProductChart.T P.factor P.baseMap
abbrev restriction (v : G.graph.Vertex) :
    P.product ⟶ (P.atlas v).groupoid.objects.left :=
  WidePullback.π P.baseMap v ≫ (P.locus v).ι

/-- The binary pullback size bound and closure under monomorphisms
suffice for every finite family, even with no finiteness assumptions
on the structure maps. -/
theorem widePullback_mem {I : Type} [Finite I] {S : Scheme.{0}}
    {X : I → Scheme.{0}} (f : ∀ i, X i ⟶ S) (hS : B.Contains S)
    (h : ∀ i, B.Contains (X i)) : B.Contains (widePullback S X f) := by
  obtain ⟨Y, b, u, r, hY, _, split⟩ := widePullback_factor f
    (fun {Y} _ => B.Contains Y) hS (fun b i hb => Scheme.size_pullback_lt (f i) b (h i) hb)
  have : Mono u := ⟨fun {Z} a c eq => by
    have t := congrArg (fun g => g ≫ r) eq
    simpa only [Category.assoc, split, Category.comp_id] using t⟩
  exact B.contains_of_mono u hY

theorem product_mem : B.Contains P.product :=
  widePullback_mem P.baseMap hC (fun v =>
    B.contains_of_mono (P.locus v).ι (P.atlas v).objects_in_site)

/-- In the locally finite type case the common base of the gluing is
locally Noetherian, also for charts with infinitely many components. -/
theorem product_locallyNoetherian
    (h : ∀ v, LocallyOfFiniteType (P.atlas v).groupoid.objects.hom) :
    IsLocallyNoetherian P.product := by
  have : IsLocallyNoetherian (Spec (.of ℂ)) := isLocallyNoetherian_Spec.mpr inferInstance
  have : LocallyOfFiniteType (WidePullback.base P.baseMap) :=
    widePullback_locallyOfFiniteType P.baseMap (fun v =>
      @locallyOfFiniteType_comp _ _ _ (P.locus v).ι _ inferInstance (h v))
  exact LocallyOfFiniteType.isLocallyNoetherian (WidePullback.base P.baseMap)

def components : Components G P.product :=
  Components.along (G := G) (fun v => (P.model v).π)
    (fun v => (P.model v).globalNodeModel.proper)
    (fun v => (P.model v).mark) (fun v => (P.model v).mark_over)
    (fun v => (P.model v).chartMark_injective) P.restriction

theorem smooth (v : G.graph.Vertex) : Smooth (P.components.π v) := by
  apply (P.model v).smooth_off_boundary (G.stable_vertex v) (P.restriction v)
  intro t
  exact (WidePullback.π P.baseMap v t).property

/-- The two projections in this product use the actual restricted
groupoids of the smooth charts. -/
def arrows : ProductChart.Arrows P.factor P.baseMap
    (fun v => (P.atlas v).smoothChart.arrow) :=
  ProductChart.openArrows P.locus (fun v => (P.atlas v).groupoid.objects.hom)
    (fun v => (P.atlas v).groupoid.source.left) (fun v => (P.atlas v).groupoid.target.left)
    (fun v => (Over.w (P.atlas v).groupoid.target).trans (Over.w (P.atlas v).groupoid.source).symm)
    (fun v => (P.atlas v).groupoid.identity.left)
    (fun v => congrArg (fun m => m.left) (P.atlas v).groupoid.source_identity)
    (fun v => congrArg (fun m => m.left) (P.atlas v).groupoid.target_identity)

/-- The product of the restricted overlap schemes also lies in the
chosen site, so both endpoint maps can be used on that site. -/
theorem arrows_mem : B.Contains P.arrows.space := by
  apply widePullback_mem P.arrows.base hC
  intro v
  let A := P.atlas v
  let V : A.groupoid.arrows.left.Opens :=
    (A.groupoid.source.left ⁻¹ᵁ P.locus v) ⊓ (A.groupoid.target.left ⁻¹ᵁ P.locus v)
  have hV : B.Contains V.toScheme := B.contains_of_mono V.ι A.arrows_in_site
  exact hV

/-- This family retains every leg of G. Edges have separate node sections. -/
abbrev family (a : P.components.AffinePairs) := P.components.toBase a

theorem affine_of_no_loops (h : ∀ e, G.graph.src e ≠ G.graph.dst e) :
    P.components.AffinePairs := fun e s => P.components.affine_pair_of_ne e (h e) s

end VertexModels
end Moduli.Curves.PointedBoundary
end
