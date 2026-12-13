module

public import Moduli.Geometry.ClutchingConstruction
public import Moduli.Geometry.ClutchingVertexConnected
import Mathlib.Topology.Connected.Clopen
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedIrreducible

/-!
# Components of the normalization of a pinched fibre

Coproducts of schemes commute with pullback. On a field fibre each summand is
connected and smooth, hence irreducible. This identifies the actual normalized
components by their inclusions, so one can read both markings and flags on them.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP

namespace Moduli.Curves.Clutching.Components

variable {g n : ℕ} {G : DeltaGN.StableGraph g n} {S T : Scheme.{0}} (D : Components G S)

/-- The disjoint union of the pulled-back components is the pullback of the union. -/
theorem mapTotal_cartesian (b : T ⟶ S) :
    IsPullback (D.mapTotal b) (D.baseChange b).projection D.projection b := by
  let h := FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct D.X)
  exact (h.isPullback_of_isColimit_left D.π (Sigma.desc D.π) b
    (fun i => pullback.fst b (D.π i)) (fun i => pullback.snd b (D.π i))
    (fun i => IsPullback.of_hasPullback b (D.π i)) (coproductIsCoproduct _) (by simp)).flip

/-- The base-changed normalization map, with the target given by any
cartesian square defining the fibre of the pinching. -/
theorem glue_cartesian (a : D.AffinePairs) {Y : Scheme.{0}} {j : Y ⟶ D.curve a}
    {p : Y ⟶ T} {b : T ⟶ S} (sq : IsPullback j p (D.toBase a) b) :
    ∃ r : (D.baseChange b).total ⟶ Y, IsPullback (D.mapTotal b) r (D.glue a) j ∧
      r ≫ p = (D.baseChange b).projection := by
  have h := D.mapTotal_cartesian b
  have comm : (D.mapTotal b ≫ D.glue a) ≫ D.toBase a = (D.baseChange b).projection ≫ b := by
    rw [Category.assoc, (D.pinch a).glue_over]
    exact h.w
  let r := sq.lift (D.mapTotal b ≫ D.glue a) (D.baseChange b).projection comm
  have hr : r ≫ j = D.mapTotal b ≫ D.glue a := sq.lift_fst ..
  have hp : r ≫ p = (D.baseChange b).projection := sq.lift_snd ..
  refine ⟨r, IsPullback.of_bot ?_ hr.symm sq, hp⟩
  rw [hp, (D.pinch a).glue_over]
  exact h

/-- The summands, viewed through a chosen isomorphism, are precisely the
irreducible components. -/
theorem irreducible_parts {Y : Scheme.{0}} (e : D.total ≅ Y)
    (irr : ∀ v, IrreducibleSpace (D.X v)) :
    ∃ v : G.graph.Vertex ≃ ↥(irreducibleComponents Y),
      ∀ i, Set.range (D.part i ≫ e.hom) = (v i).val := by
  let R (i) := Set.range (D.part i ≫ e.hom)
  have closed_open (i) : IsClopen (R i) := by
    let f := (sigmaMk D.X).trans (Scheme.homeoOfIso e)
    have h : R i = f '' Set.range (fun x : D.X i => (⟨i,x⟩ : Σ j, D.X j)) := by
      rw [← Set.range_comp]
      apply congrArg Set.range
      funext x
      change e.hom (D.part i x) = e.hom (sigmaMk D.X ⟨i,x⟩)
      exact congrArg (fun y => e.hom y) (sigmaMk_mk D.X i x).symm
    rw [h]
    have cl : IsClopen (Set.range (fun x : D.X i => (⟨i,x⟩ : Σ j, D.X j))) :=
      isClopen_range_sigmaMk
    exact ⟨f.isClosedMap _ cl.isClosed, f.isOpenMap _ cl.isOpen⟩
  have component (i) : R i ∈ irreducibleComponents Y := by
    let _ : IrreducibleSpace (D.X i) := irr i
    have h : IsIrreducible (R i) := by
      simpa only [Set.image_univ] using
        ((IrreducibleSpace.isIrreducible_univ (D.X i)).image (D.part i ≫ e.hom)
          (D.part i ≫ e.hom).continuous.continuousOn)
    refine ⟨h, ?_⟩
    intro U hU hsub
    obtain ⟨z,hz⟩ := h.1
    exact hU.2.isPreconnected.subset_isClopen (closed_open i) ⟨z,hsub hz,hz⟩
  let v (i) : irreducibleComponents Y := ⟨R i,component i⟩
  have inj : Function.Injective v := by
    intro i j hij
    obtain ⟨x⟩ := (irr i).toNonempty
    have mem : (D.part i ≫ e.hom) x ∈ (v j).val := by
      rw [← hij]
      exact ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := mem
    have eq : D.part j y = D.part i x := (Scheme.homeoOfIso e).injective hy
    exact congrArg Sigma.fst ((sigmaι_eq_iff D.X j i y x).mp eq).symm
  have onto : Function.Surjective v := by
    intro Z
    obtain ⟨z,hz⟩ := Z.property.1.1
    obtain ⟨⟨i,x⟩,hx⟩ := ((sigmaMk D.X).trans (Scheme.homeoOfIso e)).surjective z
    have mem : z ∈ R i := by
      refine ⟨x,?_⟩
      change e.hom (sigmaMk D.X ⟨i,x⟩) = z at hx
      rw [sigmaMk_mk] at hx
      exact hx
    have sub : Z.val ⊆ R i :=
      Z.property.1.2.isPreconnected.subset_isClopen (closed_open i) ⟨z,hz,mem⟩
    exact ⟨i, Subtype.ext (Set.Subset.antisymm (Z.property.2 (component i).1 sub) sub)⟩
  exact ⟨Equiv.ofBijective v ⟨inj,onto⟩,fun _ => rfl⟩

end Moduli.Curves.Clutching.Components

namespace Moduli.Curves.PointedBoundary.VertexModels

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {G : DeltaGN.StableGraph g n} (P : VertexModels B hZ hC G)

variable {K : Type} [Field K]

theorem irreducible_vertex_fibre (b : Spec (.of K) ⟶ P.product) (i : G.graph.Vertex) :
    IrreducibleSpace ((P.components.baseChange b).X i) := by
  let D := P.components
  let q := pullback.fst b (D.π i)
  have cart : IsPullback (pullback.snd b (D.π i)) q (D.π i) b :=
    (IsPullback.of_hasPullback _ _).flip
  let _ : GeometricallyConnected (D.π i) := P.connected i
  let hconn : ConnectedSpace ↥(pullback b (D.π i)) :=
    GeometricallyConnected.geometrically_connectedSpace (f := D.π i) b _ _ cart
  let hsm : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) cart (P.smooth i)
  let qp : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) cart (D.proper i)
  have irr {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p] [Smooth p]
      [ConnectedSpace X] : IrreducibleSpace X := by
    let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
    exact irreducibleSpace_of_smooth_of_connectedSpace_of_compactSpace p
  exact @irr _ q qp hsm hconn

/-- Every component in the normalization is an actual vertex curve,
with both its map to the pinched family and its field projection. -/
theorem normalized_components (a : P.components.AffinePairs)
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] {j : Y ⟶ P.components.curve a}
    {p : Y ⟶ Spec (.of K)} {b : Spec (.of K) ⟶ P.product}
    (sq : IsPullback j p (P.family a) b) :
    let D := P.components.baseChange b
    let H := finite_irreducibleComponents_of_isCompact Y
    ∃ (e : D.total ≅ Y.normalizationScheme H)
      (v : G.graph.Vertex ≃ ↥(irreducibleComponents (Y.normalizationScheme H))),
      (e.hom ≫ Y.normalization H) ≫ j = P.components.mapTotal b ≫ P.components.glue a ∧
      (e.hom ≫ Y.normalization H) ≫ p = D.projection ∧
      ∀ i, Set.range (D.part i ≫ e.hom) = (v i).val := by
  obtain ⟨r,cart,hp⟩ := P.components.glue_cartesian a sq
  let _ := P.projection_smooth_one
  obtain ⟨e,he⟩ := (P.components.pinch a).normalization_after_field sq cart
  obtain ⟨v,hv⟩ := (P.components.baseChange b).irreducible_parts e
    (P.irreducible_vertex_fibre b)
  exact ⟨e,v,(eq_whisker he j).trans cart.w.symm,(eq_whisker he p).trans hp,hv⟩

end Moduli.Curves.PointedBoundary.VertexModels

end
