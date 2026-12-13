module

public import Moduli.Geometry.ClutchingPinchStability
import StacksFrontier.AlgebraicGeometry.Curves.GenusZero.AutomorphismSchemeSmoothCurve
import StacksFrontier.AlgebraicGeometry.Curves.ProjectiveLinesGluedAtDoublePointsAffinePart
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral

/-!
# Three distinct flags rigidify a rational vertex

Move a point outside the finite set of flags to infinity. All the marked
sections then have affine coordinates and the three-point rigidity theorem
on the first chart applies.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Moduli.CGP
open Moduli.Curves.Clutching Moduli.Curves.StablePair
open Moduli.Curves.PointedBoundary.ComponentAutomorphisms

namespace Moduli.Curves.PointedBoundary.VertexModels

section Coordinates

open Polynomial

variable {K : Type} [Field K]

private abbrev lineMap (k : Type) [Field k] := projectiveLine k ↘ Spec (.of k)

private def infinity (k : Type) [Field k] : SectionsOver (lineMap k) :=
  ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) ≫ projectiveLineYChart k, by
    unfold lineMap
    rw [Category.assoc, projectiveLineYChart_comp_structureMorphism,
      projectiveLineAffineStructureMorphism, Spec_map_ofHom_comp_Spec_map_ofHom]
    have hh : (Polynomial.evalRingHom (0 : k)).comp (Polynomial.C : k →+* k[X]) =
        RingHom.id k := by ext; simp
    rw [hh, CommRingCat.ofHom_id, Spec.map_id]⟩

private theorem infinity_apply (k : Type) [Field k] :
    (infinity k).val default = projectiveLineInfinity k := by
  let t := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
  have vanishes (z : PrimeSpectrum k) :
      (Polynomial.X : k[X]) ∈ (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : k)) z).asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    simp
  have ht : t default = affineLineOrigin k :=
    eq_affineLineOrigin_of_X_mem _ (by
      dsimp only [t]
      rw [Spec.map_apply]
      exact vanishes (default : Spec (.of k)))
  exact congrArg (projectiveLineYChart k) ht

private theorem affine_point_injective :
    Function.Injective (projectiveLineXChartPoint (R := K)) := by
  intro a b h
  rw [projectiveLineXChartPoint, projectiveLineXChartPoint, cancel_mono] at h
  have he := congrArg (fun φ : CommRingCat.of K[X] ⟶ CommRingCat.of K => φ.hom X)
    (Spec.map_injective h)
  simpa using he

private theorem affine_coordinate (s : Spec (.of K) ⟶ projectiveLine K)
    (hs : s ≫ lineMap K = 𝟙 _) (hne : s ≠ (infinity K).val) :
    ∃ a : K, s = projectiveLineXChartPoint a := by
  have h : Set.range s ⊆ Set.range (projectiveLineXChart K) := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z default]
    apply (mem_range_projectiveLineXChart_iff K _).mpr
    intro hz
    exact hne (DeltaG.field_sections_ext _ hs (infinity K).property (hz.trans (infinity_apply K).symm))
  let ψ := Spec.preimage (IsOpenImmersion.lift (projectiveLineXChart K) s h)
  have e : Spec.map ψ ≫ projectiveLineXChart K = s := by
    dsimp only [ψ]
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac ..
  have hψ : ψ.hom.comp C = RingHom.id K := by
    unfold lineMap at hs
    rw [← e, Category.assoc, projectiveLineXChart_comp_structureMorphism,
      projectiveLineAffineStructureMorphism, ← Spec.map_comp, ← Spec.map_id] at hs
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)
  have eq : ψ = CommRingCat.ofHom (evalRingHom (ψ.hom X)) := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      have hc := DFunLike.congr_fun hψ c
      simpa using hc
    · simp
  refine ⟨ψ.hom X, ?_⟩
  exact e.symm.trans (congrArg (fun f => Spec.map f ≫ projectiveLineXChart K) eq)

set_option maxHeartbeats 1200000 in
private theorem move_infinity [IsAlgClosed K] (s t : Spec (.of K) ⟶ projectiveLine K)
    (hs : s ≫ lineMap K = 𝟙 _) (ht : t ≫ lineMap K = 𝟙 _) (hst : s ≠ t) :
    ∃ e : projectiveLine K ≅ projectiveLine K,
      e.hom ≫ lineMap K = lineMap K ∧ s ≫ e.hom = (infinity K).val := by
  let d := projectiveLineIsoProjectiveSpaceOver K
  let p := projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)
  have hd : d.hom ≫ p = lineMap K := projectiveLineIsoProjectiveSpaceOver_hom_fst K
  have hd' : d.inv ≫ lineMap K = p := by rw [← hd, Iso.inv_hom_id_assoc]
  let z := projectiveLineXChartPoint (0 : K)
  have hz : (infinity K).val ≠ z := by
    intro he
    have he' := congrArg (fun m : Spec (.of K) ⟶ projectiveLine K => m default) he
    rw [infinity_apply] at he'
    exact (mem_range_projectiveLineXChart_iff K (z default)).mp
      ⟨Spec.map (CommRingCat.ofHom (evalRingHom (0 : K))) default,rfl⟩ he'.symm
  obtain ⟨M, hM, _⟩ := exists_comp_matrixToAut_hom_eq_and_eq K 1
    (s ≫ d.hom) (t ≫ d.hom) ((infinity K).val ≫ d.hom) (z ≫ d.hom)
    (by rw [Category.assoc, hd, hs]) (by rw [Category.assoc, hd, ht])
    (by rw [Category.assoc, hd, (infinity K).property])
    (by rw [Category.assoc, hd]; exact projectiveLineXChartPoint_comp_structureMorphism _)
    (fun e => hst ((cancel_mono d.hom).mp e)) (fun e => hz ((cancel_mono d.hom).mp e))
  let u := (projectiveSpaceMatrixToAut K 1 M).asIso
  refine ⟨d ≪≫ u ≪≫ d.symm, ?_, ?_⟩
  · change (d.hom ≫ u.hom ≫ d.inv) ≫ lineMap K = _
    have hu : u.hom ≫ p = p := projectiveSpaceMatrixToAut_hom_comp_structureMorphism K 1 M
    rw [Category.assoc, Category.assoc, hd', hu, hd]
  · change s ≫ d.hom ≫ u.hom ≫ d.inv = _
    change (s ≫ d.hom) ≫ u.hom = _ at hM
    rw [← Category.assoc, ← Category.assoc, hM, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

set_option maxHeartbeats 1500000 in
private theorem coordinates [IsAlgClosed K] {r : ℕ} (hr : 3 ≤ r)
    (m : Fin r → (Spec (.of K) ⟶ projectiveLine K)) (hm : ∀ i, m i ≫ lineMap K = 𝟙 _) :
    ∃ (e : projectiveLine K ≅ projectiveLine K) (a : Fin r → K),
      e.hom ≫ lineMap K = lineMap K ∧ ∀ i, m i ≫ e.hom = projectiveLineXChartPoint (a i) := by
  have hspare : ¬ Set.range (projectiveLineXChartPoint (R := K)) ⊆ Set.range m :=
    fun h => Set.infinite_range_of_injective affine_point_injective ((Set.finite_range m).subset h)
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := Set.not_subset.mp hspare
  let i₀ : Fin r := ⟨0, by omega⟩
  obtain ⟨e,he,he'⟩ := move_infinity (projectiveLineXChartPoint z) (m i₀)
    (projectiveLineXChartPoint_comp_structureMorphism _) (hm _) (fun h => hz ⟨_,h.symm⟩)
  have coord (i : Fin r) : ∃ a : K, m i ≫ e.hom = projectiveLineXChartPoint a := by
    refine affine_coordinate _ (by rw [Category.assoc, he, hm]) ?_
    intro hi
    exact hz ⟨i,(cancel_mono e.hom).mp (hi.trans he'.symm)⟩
  choose a ha using coord
  exact ⟨e,a,he,ha⟩

/-- No coordinates, or choices of the three labels on the component, are
required as data of the graph. -/
theorem finite_fixedAut_rational [IsAlgClosed K] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of K)) [IsProper p] [Smooth p] [IsCurve K p] (hg : genus p = 0)
    {r : ℕ} (hr : 3 ≤ r) (m : Fin r → (Spec (.of K) ⟶ Y))
    (hm : ∀ i, m i ≫ p = 𝟙 _) (hi : Function.Injective (fun i => m i default)) :
    Finite (FixedAut p m) := by
  obtain ⟨e⟩ := GenusZero.nonempty_iso_projectiveLineOver_of_genus_eq_zero p hg
  let d := (Over.forget (Spec (.of K))).mapIso e
  have hd : d.hom ≫ lineMap K = p := Over.w e.hom
  obtain ⟨u,a,hu,ha⟩ := coordinates hr (fun i => m i ≫ d.hom)
    (fun i => by rw [Category.assoc, hd, hm])
  let w : Y ≅ projectiveLine K := d ≪≫ u
  have hw : w.hom ≫ lineMap K = p := by
    change (d.hom ≫ u.hom) ≫ _ = _
    rw [Category.assoc, hu, hd]
  have hw' : w.inv ≫ p = lineMap K := by rw [← hw, Iso.inv_hom_id_assoc]
  have ma (i : Fin r) : m i ≫ w.hom = projectiveLineXChartPoint (a i) :=
    (Category.assoc _ _ _).symm.trans (ha i)
  have inj : Function.Injective a := by
    intro i j h
    have eq : m i = m j := (cancel_mono w.hom).mp (by rw [ma,ma,h])
    exact hi (congrArg (fun s : Spec (.of K) ⟶ Y => s default) eq)
  apply finite_fixedAut_of_iso _ _ w (Iso.refl _)
  simp only [Iso.refl_hom, Category.comp_id, Iso.refl_inv, Category.id_comp, hw', ma]
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  let k : Fin r := ⟨2,by omega⟩
  let F := FixedAut (lineMap K) (fun l => projectiveLineXChartPoint (a l))
  have id (d : F) : d.val.hom = 𝟙 _ :=
    eq_id_of_fix_three d.property.1
      (inj.ne (show i ≠ j by simp [i,j])) (inj.ne (show i ≠ k by simp [i,k]))
      (inj.ne (show j ≠ k by simp [j,k])) (d.property.2 i) (d.property.2 j) (d.property.2 k)
  let _ : Subsingleton F := ⟨fun x y => Subtype.ext (Iso.ext ((id x).trans (id y).symm))⟩
  exact inferInstanceAs (Finite F)

end Coordinates

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ} {G : DeltaGN.StableGraph g n}

theorem rational_vertex_aut (P : VertexModels B hZ hC G) (zero : G.AllWeightsZero) :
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
  have har : 3 ≤ G.arity i := by
    have hv := G.stable_vertex i
    rw [DeltaGN.StableRange, zero i] at hv
    omega
  exact finite_fixedAut_rational (D.π i) ((P.vertex_genus hk b i).trans (zero i))
    har (D.mark i) (D.over i) (D.distinct i default)

end Moduli.Curves.PointedBoundary.VertexModels
end
