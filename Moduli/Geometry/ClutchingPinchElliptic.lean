module

public import Moduli.Geometry.ClutchingPinchAssembly
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.AutomorphismSchemeDimension
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Point stabilizers on an elliptic component

Evaluation at the first marking on the genus-one automorphism scheme is
finite. Inject the point stabilizer into the fibre over this marking.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Moduli.CGP
open Moduli.Curves.Clutching Moduli.Curves.StablePair
open Moduli.Curves.PointedBoundary.ComponentAutomorphisms

namespace Moduli.Curves.PointedBoundary.VertexModels

section Elliptic

open GenusOne ModuliEllipticCurves

variable {K : Type} [Field K] [IsAlgClosed K] {Y : Scheme.{0}}

set_option maxHeartbeats 2400000 in
theorem finite_fixedAut_elliptic (f : Y ⟶ Spec (.of K)) [IsProper f] [Smooth f]
    [IsCurve K f] (hg : genus f = 1)
    {r : ℕ} (hr : 0 < r) (m : Fin r → (Spec (.of K) ⟶ Y))
    (hm : ∀ i, m i ≫ f = 𝟙 _) : Finite (FixedAut f m) := by
  let _ := smoothOfRelativeDimension_one_of_isCurve K f
  let _ := isIso_globalSections_of_isAlgClosed f
  have h0 := finrank_structureSheafCohomology_zero_of_isAlgClosed f
  let i : Fin r := ⟨0,hr⟩
  let p := m i
  have hp : p ≫ f = 𝟙 _ := hm i
  obtain ⟨A,⟨rep⟩⟩ := exists_representsComparisons (pointedFamily f p hp) (diagonalFamily f)
    (isElliptic_pointedFamily f h0 hg p hp) (isElliptic_diagonalFamily f h0 hg p hp)
  let S := Spec (.of K)
  let T := Over.mk (𝟙 S)
  let U := (Over.pullback T.hom).obj (Over.mk f)
  let G := autSchemeOver f p hp rep
  let ev : G.left ⟶ Y := pullback.snd (comparisonProjection f p hp rep) (graphOf f)
  let _ : IsFinite ev := isFinite_autScheme_toCurve f h0 hg p hp rep
  let t : U.left ⟶ Y := pullback.fst f T.hom
  let _ : IsIso t := inferInstanceAs (IsIso (pullback.fst f (𝟙 S)))
  have tf : t ≫ f = U.hom := by
    change pullback.fst f T.hom ≫ f = pullback.snd f T.hom
    rw [pullback.condition]
    exact Category.comp_id _
  let ψ (a : FixedAut f m) : U ≅ U :=
    Over.isoMk (asIso t ≪≫ a.val ≪≫ (asIso t).symm) (by
      change (t ≫ a.val.hom ≫ inv t) ≫ U.hom = U.hom
      rw [← tf,Category.assoc,Category.assoc,IsIso.inv_hom_id_assoc,a.property.1])
  have ψt (a : FixedAut f m) : (ψ a).hom.left ≫ t = t ≫ a.val.hom := by
    change (t ≫ a.val.hom ≫ inv t) ≫ t = _
    rw [Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  let g (a : FixedAut f m) : T ⟶ G := (autSchemeHomEquiv f p hp rep T).symm (ψ a)
  have ge (a : FixedAut f m) : (g a).left ≫ ev = p := by
    have hx : (g a).left ≫ ev = autPoint f p hp (T := T) (ψ a) :=
      pullback.lift_snd _ _ _
    rw [hx, autPoint]
    change basePointAt f p hp T ≫ (ψ a).hom.left ≫ t = _
    rw [ψt, ← Category.assoc]
    have e : basePointAt f p hp T ≫ t = p := by
      simp [basePointAt, t, T, pointedFamily]
    rw [e]
    exact a.property.2 i
  let F : Set G.left := ev ⁻¹' {p default}
  have fin {X : Scheme.{0}} (q : X ⟶ Y) [IsFinite q] (y : Y) :
      Finite ↥(q ⁻¹' {y}) := (q.finite_preimage_singleton y).to_subtype
  let _ : Finite F := fin ev (p default)
  let y (a : FixedAut f m) : F := ⟨(g a).left (default : Spec (.of K)), by
    exact congrArg (fun u : S ⟶ Y => u (default : Spec (.of K))) (ge a)⟩
  apply Finite.of_injective y
  intro a b hab
  have he : g a = g b := by
    apply Over.OverMorphism.ext
    exact DeltaG.field_sections_ext G.hom (Over.w (g a)) (Over.w (g b)) (congrArg Subtype.val hab)
  have hψ : ψ a = ψ b := (autSchemeHomEquiv f p hp rep T).symm.injective he
  apply Subtype.ext
  apply Iso.ext
  let _ : Epi t := IsIso.epi_of_iso t
  apply (cancel_epi t).mp
  rw [← ψt, ← ψt, hψ]

end Elliptic

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n k : ℕ} {G : DeltaGN.StableGraph g n}

/-- There is no geometric hypothesis at vertices of weight at most one. -/
def HigherGenusAut (P : VertexModels B hZ hC G) : Prop :=
  ∀ (i : G.graph.Vertex), 2 ≤ G.graph.weight i →
    ∀ (L : Type) [Field L] [IsAlgClosed L], B.Contains (Spec (.of L)) →
      ∀ b : Spec (.of L) ⟶ P.product,
        let D := P.components.baseChange b
        Finite (FixedAut (D.π i) (D.mark i))

theorem finite_vertex_aut (P : VertexModels B hZ hC G) (high : P.HigherGenusAut) :
    P.FiniteVertexAut := by
  intro K _ _ hk b i
  let D := P.components.baseChange b
  have sq : IsPullback (pullback.snd b (P.components.π i)) (D.π i) (P.components.π i) b :=
    (IsPullback.of_hasPullback _ _).flip
  have right : IsPullback (pullback.snd (P.restriction i) (P.model i).π)
      (P.components.π i) (P.model i).π (P.restriction i) :=
    (IsPullback.of_hasPullback _ _).flip
  let _ : IsProper (D.π i) := D.proper i
  let _ : Smooth (D.π i) := MorphismProperty.of_isPullback (P := @Smooth) sq (P.smooth i)
  let _ : GeometricallyConnected (D.π i) :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq (P.connected i)
  let _ : ConnectedSpace (D.X i) := GeometricallyConnected.connectedSpace_of_subsingleton (D.π i)
  let _ : IsIntegral (D.X i) := isIntegral_of_smooth_of_connectedSpace (D.π i)
  have hn := IsAtWorstNodalOfRelativeDimensionOne.of_isPullback
    (sq.paste_horiz right) (P.model i).globalNodeModel.nodal
  have dim := (CutComparison.numberingFactsOfNodal (D.π i) hn).dimension
  let _ : IsCurve K (D.π i) := { topologicalKrullDim_eq_one := dim }
  have hv := G.stable_vertex i
  unfold DeltaGN.StableRange at hv
  have hg := P.vertex_genus hk b i
  by_cases ht : 2 ≤ G.graph.weight i
  · exact high i ht K hk b
  by_cases hz : G.graph.weight i = 0
  · exact finite_fixedAut_rational (D.π i) (hg.trans hz) (by omega)
      (D.mark i) (D.over i) (D.distinct i default)
  · exact finite_fixedAut_elliptic (D.π i) (hg.trans (by omega)) (by omega)
      (D.mark i) (D.over i)

/-- All weight-zero and weight-one components, including self-intersections. -/
theorem finite_vertex_aut_of_le_one (P : VertexModels B hZ hC G)
    (small : ∀ i, G.graph.weight i ≤ 1) : P.FiniteVertexAut :=
  P.finite_vertex_aut (fun i hi => False.elim ((Nat.not_succ_le_self 1) (hi.trans (small i))))

def PinchingData.stablePinchingOfHigherGenus {M : DeltaGN.Marked g n k}
    {P : VertexModels B hZ hC M.graph} (Q : PinchingData P)
    (h : DeltaGN.StableRange g n) (high : 0 < n → P.HigherGenusAut) :
    StablePinching B hZ hC M :=
  Q.stablePinching (M := M) h (fun hn => P.finite_vertex_aut (high hn))

end Moduli.Curves.PointedBoundary.VertexModels
end
