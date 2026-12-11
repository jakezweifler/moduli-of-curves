module

public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.MatrixTwoTransitive
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineProjModel
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineRigidity

/-! # Automorphisms fixing at most two special points on a rational component -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Moduli.Curves.PointedBoundary.ComponentAutomorphisms

abbrev FixedAut {D : Type*} [Category D] {X S : D} {ι : Type*}
    (p : X ⟶ S) (m : ι → (S ⟶ X)) :=
  {e : X ≅ X // e.hom ≫ p = p ∧ ∀ i, m i ≫ e.hom = m i}

section GluingAutomorphisms

/-- A family of automorphisms of one component which fix the intersection
and the marked sections on that component acts faithfully on the union. -/
private theorem finite_component_parameters {D : Type*} [Category D]
    {Z L R X S : D} {u : Z ⟶ L} {v : Z ⟶ R} {i : L ⟶ X} {j : R ⟶ X}
    (H : IsPushout u v i j) [Mono i] (p : X ⟶ S)
    {ι T : Type*} (m : ι → (S ⟶ X)) (e : T → (L ≅ L)) (he : Function.Injective e)
    (fix : ∀ t, u ≫ (e t).hom = u)
    (hproj : ∀ t, (e t).hom ≫ i ≫ p = i ≫ p)
    (marks : ∀ r, (∃ a : S ⟶ L, a ≫ i = m r ∧ ∀ t, a ≫ (e t).hom = a) ∨
                   (∃ b : S ⟶ R, b ≫ j = m r))
    (finite : Finite (FixedAut p m)) : Finite T := by
  let extend (a : L ⟶ L) (ha : u ≫ a = u) : X ⟶ X :=
    H.desc (a ≫ i) j (by rw [← Category.assoc, ha]; exact H.w)
  have left (a : L ⟶ L) (ha : u ≫ a = u) : i ≫ extend a ha = a ≫ i :=
    H.inl_desc _ _ _
  have right (a : L ⟶ L) (ha : u ≫ a = u) : j ≫ extend a ha = j :=
    H.inr_desc _ _ _
  have invFix (t : T) : u ≫ (e t).inv = u := by
    simpa [Category.assoc] using (congrArg (fun q => q ≫ (e t).inv) (fix t)).symm
  have comp (a b : L ⟶ L) (ha : u ≫ a = u) (hb : u ≫ b = u) (hab : a ≫ b = 𝟙 _) :
      extend a ha ≫ extend b hb = 𝟙 X := by
    apply H.hom_ext
    · rw [← Category.assoc, left a ha, Category.assoc, left b hb, ← Category.assoc, hab,
        Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, right a ha, right b hb, Category.comp_id]
  let E (t : T) : X ≅ X :=
    { hom := extend (e t).hom (fix t)
      inv := extend (e t).inv (invFix t)
      hom_inv_id := comp _ _ (fix t) (invFix t) (e t).hom_inv_id
      inv_hom_id := comp _ _ (invFix t) (fix t) (e t).inv_hom_id }
  let φ (t : T) : FixedAut p m := ⟨E t, by
    apply H.hom_ext
    · change i ≫ extend (e t).hom (fix t) ≫ p = i ≫ p
      rw [← Category.assoc, left _ (fix t), Category.assoc, hproj t]
    · change j ≫ extend (e t).hom (fix t) ≫ p = j ≫ p
      rw [← Category.assoc, right _ (fix t)], by
    intro r
    change m r ≫ extend (e t).hom (fix t) = m r
    rcases marks r with ⟨a, ha, hf⟩ | ⟨b, hb⟩
    · rw [← ha, Category.assoc, left _ (fix t), ← Category.assoc, hf t]
    · rw [← hb, Category.assoc, right _ (fix t)]⟩
  let := finite
  apply Finite.of_injective φ
  intro s t hst
  apply he
  apply Iso.ext
  apply (cancel_mono i).mp
  have hst' := congrArg (fun d : FixedAut p m => i ≫ d.val.hom) hst
  change i ≫ extend (e s).hom (fix s) = i ≫ extend (e t).hom (fix t) at hst'
  simpa only [left _ (fix s), left _ (fix t)] using hst'

end GluingAutomorphisms

section RationalComponents

open Polynomial

private abbrev chartZero {k : Type} [Field k]
    (j : Spec (.of (Polynomial k)) ⟶ projectiveLine k) : Spec (.of k) ⟶ projectiveLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) ≫ j

private theorem scaling_fixes_chartZeros {k : Type} [Field k] (u : kˣ) :
    chartZero (projectiveLineXChart k) ≫ projectiveLineScaling u = chartZero (projectiveLineXChart k) ∧
    chartZero (projectiveLineYChart k) ≫ projectiveLineScaling u = chartZero (projectiveLineYChart k) := by
  constructor
  · change projectiveLineXChartPoint (0 : k) ≫ projectiveLineScaling u = projectiveLineXChartPoint 0
    simpa using projectiveLineXChartPoint_comp_projectiveLineScaling (0 : k) u
  · dsimp only [chartZero]
    rw [Category.assoc, projectiveLineScaling, projectiveLineYChart_comp_projectiveLineHom,
      ← Category.assoc, Spec_map_ofHom_comp_Spec_map_ofHom]
    congr 3
    exact Polynomial.ringHom_ext (fun r => by simp) (by simp)

private theorem scaling_injective {k : Type} [Field k] :
    Function.Injective (fun u : kˣ => projectiveLineScalingIso u) := by
  intro a b hab
  have h := congrArg (fun e : projectiveLine k ≅ projectiveLine k =>
    projectiveLineXChartPoint (1 : k) ≫ e.hom) hab
  change projectiveLineXChartPoint (1 : k) ≫ projectiveLineScaling a =
    projectiveLineXChartPoint (1 : k) ≫ projectiveLineScaling b at h
  simp only [projectiveLineXChartPoint_comp_projectiveLineScaling, mul_one] at h
  have he : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (a : k))) =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (b : k))) :=
    (cancel_mono (projectiveLineXChart k)).mp h
  have hp := congrArg (fun φ : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of k =>
    φ.hom Polynomial.X) (Spec.map_injective he)
  apply Units.ext
  simpa using hp

end RationalComponents

section Coordinates

open Polynomial

abbrev SectionsOver {S L : Scheme.{0}} (p : L ⟶ S) :=
  {a : S ⟶ L // a ≫ p = 𝟙 S}

private theorem cover_by_two {D : Type*} [Nontrivial D] (T : Set D) (hc : T.encard ≤ 2) :
    ∃ a b : D, a ≠ b ∧ ∀ c ∈ T, c = a ∨ c = b := by
  classical
  by_cases h : ∃ a ∈ T, ∃ b ∈ T, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    refine ⟨a, b, hab, fun c hcin => ?_⟩
    by_contra! hn
    have h3 : ({a, b, c} : Set D).encard = 3 :=
      Set.encard_eq_three.mpr ⟨a, b, c, hab, hn.1.symm, hn.2.symm, rfl⟩
    have sub : ({a, b, c} : Set D) ⊆ T := by
      rintro d (rfl | rfl | rfl) <;> assumption
    have hh := (Set.encard_le_encard sub).trans hc
    rw [h3] at hh
    exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hh
  · by_cases non : T.Nonempty
    · obtain ⟨a, ha⟩ := non
      obtain ⟨b, hb⟩ := exists_ne a
      exact ⟨a, b, hb.symm, fun c hc => Or.inl (by
        by_contra hn
        exact h ⟨c, hc, a, ha, hn⟩)⟩
    · obtain ⟨a, b, hab⟩ := exists_pair_ne D
      exact ⟨a, b, hab, fun c hc => (non ⟨c, hc⟩).elim⟩

private def zeroSection (k : Type) [Field k] :
    SectionsOver (projectiveLine k ↘ Spec (.of k)) :=
  ⟨chartZero (projectiveLineXChart k), projectiveLineXChartPoint_comp_structureMorphism 0⟩

private def infinitySection (k : Type) [Field k] :
    SectionsOver (projectiveLine k ↘ Spec (.of k)) :=
  ⟨chartZero (projectiveLineYChart k), by
    rw [chartZero, Category.assoc, projectiveLineYChart_comp_structureMorphism,
      projectiveLineAffineStructureMorphism, Spec_map_ofHom_comp_Spec_map_ofHom]
    have hh : (Polynomial.evalRingHom (0 : k)).comp (Polynomial.C : k →+* k[X]) =
        RingHom.id k := by ext; simp
    rw [hh, CommRingCat.ofHom_id, Spec.map_id]⟩

private theorem zeroSection_ne_infinitySection (k : Type) [Field k] :
    zeroSection k ≠ infinitySection k := by
  intro he
  apply projectiveLineZero_ne_projectiveLineInfinity k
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
  have hh := congrArg (fun a : SectionsOver (projectiveLine k ↘ Spec (.of k)) => a.val default) he
  change projectiveLineXChart k (t default) = projectiveLineYChart k (t default) at hh
  rwa [ht] at hh

private def transportSections {L R S : Scheme.{0}} (p : L ⟶ S) (q : R ⟶ S)
    (e : L ≅ R) (he : e.hom ≫ q = p) : SectionsOver p ≃ SectionsOver q where
  toFun a := ⟨a.val ≫ e.hom, by rw [Category.assoc, he, a.property]⟩
  invFun a := ⟨a.val ≫ e.inv, by rw [← he, Category.assoc, Iso.inv_hom_id_assoc, a.property]⟩
  left_inv a := Subtype.ext (by simp)
  right_inv a := Subtype.ext (by simp)

/-- Choose coordinates taking every member of a set of at most two rational sections
of a projective line to zero or infinity. -/
private theorem special_coordinates {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}}
    (p : C ⟶ Spec (.of k)) (e : C ≅ projectiveSpaceOver 1 (Spec (.of k)))
    (he : e.hom ≫ (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) = p)
    (T : Set (SectionsOver p)) (hc : T.encard ≤ 2) :
    ∃ b : C ≅ projectiveLine k, b.hom ≫ (projectiveLine k ↘ Spec (.of k)) = p ∧
      ∀ a ∈ T, a.val ≫ b.hom = (zeroSection k).val ∨ a.val ≫ b.hom = (infinitySection k).val := by
  let modelIso := projectiveLineIsoProjectiveSpaceOver k
  let over₁ := projectiveLineIsoProjectiveSpaceOver_hom_fst k
  let L := transportSections p _ e he
  let P := transportSections _ _ modelIso over₁
  have h01 := zeroSection_ne_infinitySection k
  let : Nontrivial (SectionsOver p) :=
    ⟨⟨(P.trans L.symm) (zeroSection k), (P.trans L.symm) (infinitySection k),
      fun h => h01 ((P.trans L.symm).injective h)⟩⟩
  obtain ⟨a, b, hab, cover⟩ := cover_by_two T hc
  let z := P (zeroSection k)
  let i := P (infinitySection k)
  obtain ⟨m, hm, hn⟩ := exists_comp_matrixToAut_hom_eq_and_eq k 1
    (L a).val (L b).val z.val i.val (L a).property (L b).property z.property i.property
    (fun h => hab (L.injective (Subtype.ext h))) (fun h => h01 (P.injective (Subtype.ext h)))
  let M := (projectiveSpaceMatrixToAut k 1 m).asIso
  refine ⟨e ≪≫ M ≪≫ modelIso.symm, ?_, ?_⟩
  · change (e.hom ≫ M.hom ≫ modelIso.inv) ≫ _ = p
    have hi : modelIso.inv ≫ (projectiveLine k ↘ Spec (.of k)) =
        (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) := by
      rw [← over₁, Iso.inv_hom_id_assoc]
    simp only [Category.assoc, hi]
    rw [show M.hom ≫ _ = _ from projectiveSpaceMatrixToAut_hom_comp_structureMorphism k 1 m, he]
  · intro c hT
    rcases cover c hT with hc | hc <;> subst c
    · left
      change a.val ≫ e.hom ≫ M.hom ≫ modelIso.inv = _
      change (a.val ≫ e.hom) ≫ M.hom = (zeroSection k).val ≫ modelIso.hom at hm
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
        congrArg (fun φ => φ ≫ modelIso.inv) hm
    · right
      change b.val ≫ e.hom ≫ M.hom ≫ modelIso.inv = _
      change (b.val ≫ e.hom) ≫ M.hom = (infinitySection k).val ≫ modelIso.hom at hn
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
        congrArg (fun φ => φ ≫ modelIso.inv) hn

end Coordinates

section RationalComponentAutomorphisms

theorem infinite_aut_of_two_special_sections
    {k : Type} [Field k] [IsAlgClosed k] {Z L R X : Scheme.{0}}
    {u : Z ⟶ L} {v : Z ⟶ R} {i : L ⟶ X} {j : R ⟶ X}
    (H : IsPushout u v i j) [Mono i] (p : X ⟶ Spec (.of k))
    (e : L ≅ projectiveSpaceOver 1 (Spec (.of k)))
    (he : e.hom ≫ (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) = i ≫ p)
    (T : Set (SectionsOver (i ≫ p))) (hT : T.encard ≤ 2)
    {ι : Type*} (m : ι → (Spec (.of k) ⟶ X))
    (detect : ∀ a b : Z ⟶ L,
      (∀ σ : SectionsOver (u ≫ i ≫ p), σ.val ≫ a = σ.val ≫ b) → a = b)
    (attach : ∀ σ : SectionsOver (u ≫ i ≫ p),
      (⟨σ.val ≫ u, by rw [Category.assoc, σ.property]⟩ : SectionsOver (i ≫ p)) ∈ T)
    (marks : ∀ r, (∃ a ∈ T, a.val ≫ i = m r) ∨ (∃ b, b ≫ j = m r)) :
    ¬ Finite (FixedAut p m) := by
  obtain ⟨b, hb, hits⟩ := special_coordinates (i ≫ p) e he T hT
  let E (t : kˣ) := b ≪≫ projectiveLineScalingIso t ≪≫ b.symm
  have law (t : kˣ) : (E t).hom ≫ b.hom = b.hom ≫ (projectiveLineScalingIso t).hom := by
    simp [E]
  have inj : Function.Injective E := by
    intro s t hst
    apply scaling_injective
    apply Iso.ext
    apply (cancel_epi b.hom).mp
    rw [← law s, ← law t, hst]
  have fixed (t : kˣ) (a : SectionsOver (i ≫ p)) (h : a ∈ T) :
      a.val ≫ (E t).hom = a.val := by
    apply (cancel_mono b.hom).mp
    rw [Category.assoc, law, ← Category.assoc]
    rcases hits a h with h0 | h1
    · rw [h0]; exact (scaling_fixes_chartZeros t).1
    · rw [h1]; exact (scaling_fixes_chartZeros t).2
  have hu (t : kˣ) : u ≫ (E t).hom = u := by
    apply detect
    intro σ
    rw [← Category.assoc]
    exact fixed t _ (attach σ)
  have hproj (t : kˣ) : (E t).hom ≫ i ≫ p = i ≫ p := by
    rw [← hb, ← Category.assoc, law t, Category.assoc,
      show (projectiveLineScalingIso t).hom ≫ _ = _ from projectiveLineScaling_comp_structureMorphism t]
  intro hfin
  have hh := finite_component_parameters H p m E inj hu hproj (by
    intro r
    rcases marks r with ⟨a, hmem, ha⟩ | h
    · exact Or.inl ⟨a.val, ha, fun t => fixed t a hmem⟩
    · exact Or.inr h) hfin
  let : Infinite {a : k // a ≠ 0} := (Set.finite_singleton (0 : k)).infinite_compl.to_subtype
  have hu' : Infinite kˣ := Infinite.of_injective _ unitsEquivNeZero.symm.injective
  exact hu'.not_finite hh

end RationalComponentAutomorphisms

end Moduli.Curves.PointedBoundary.ComponentAutomorphisms
end
