module

public import Moduli.Geometry.BoundaryFibre
public import Moduli.Geometry.PointedComponentAutomorphisms
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.EtaleBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.UniversalHomeomorphism
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

/-!
# Automorphisms after clutching

The special points on a normalized component are the preimages of the nodes
and the lifted markings. An automorphism can permute these points and the
components. After fixing those finite choices, the remaining ambiguity on
each component lies in its pointwise stabilizer.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.PointedBoundary Moduli.Curves.PointedBoundary.ComponentAutomorphisms
open Moduli.Curves.StablePair

namespace Moduli.Curves.Clutching

section Automorphisms

variable {X Y S : Scheme.{0}}

/-- Automorphisms over the base fixing the underlying points individually. -/
abbrev PointStabilizer (f : X ⟶ S) (P : Set X) :=
  { e : X ≅ X // e.hom ≫ f = f ∧ ∀ x : P, e.hom x.val = x.val }

/-- A section over the spectrum of a field is a closed immersion. Fixing
its image point over the field therefore fixes the section as a morphism. -/
theorem fix_section {K : Type} [Field K] {f : X ⟶ Spec (.of K)} {P : Set X}
    (d : PointStabilizer f P) (s : Spec (.of K) ⟶ X) (hs : s ≫ f = 𝟙 _)
    (h : s default ∈ P) : s ≫ d.val.hom = s := by
  let _ := isClosedImmersion_of_comp_eq_id f s hs
  let l := s ≫ d.val.hom
  let p := pullback.fst l s
  let _ : Surjective p := ⟨fun x => by
    change x ∈ Set.range (pullback.fst l s)
    rw [Scheme.Pullback.range_fst]
    rw [Subsingleton.elim x default]
    exact ⟨default, (d.property.2 ⟨_,h⟩).symm⟩⟩
  let _ : IsIso p := isIso_of_isClosedImmersion_of_surjective p
  let q := inv p ≫ pullback.snd l s
  have eq : q ≫ s = l := by
    change (inv p ≫ pullback.snd l s) ≫ s = l
    rw [Category.assoc, ← pullback.condition]
    exact IsIso.inv_hom_id_assoc p l
  have hq : q = 𝟙 _ := by
    calc
      q = q ≫ s ≫ f := by rw [hs, Category.comp_id]
      _ = l ≫ f := by rw [← Category.assoc, eq]
      _ = 𝟙 _ := by simp [l, d.property.1, hs]
  change l = s
  rw [← eq, hq, Category.id_comp]

theorem finite_pointStabilizer_of_sections {K : Type} [Field K] {f : X ⟶ Spec (.of K)}
    {ι : Type} (m : ι → (Spec (.of K) ⟶ X)) (hm : ∀ i, m i ≫ f = 𝟙 _)
    (P : Set X) (h : ∀ i, m i default ∈ P) (hf : Finite (FixedAut f m)) :
    Finite (PointStabilizer f P) := by
  let map (d : PointStabilizer f P) : FixedAut f m :=
    ⟨d.val, d.property.1, fun i => fix_section d (m i) (hm i) (h i)⟩
  letI := hf
  apply Finite.of_injective map
  intro a b e
  have eq := congrArg Subtype.val e
  exact Subtype.ext eq

/-- Transport the pointwise criterion along an isomorphism, allowing
additional special points on the source. -/
theorem finite_pointStabilizer_of_iso (f : X ⟶ S) (g : Y ⟶ S) (e : X ≅ Y)
    (he : e.hom ≫ g = f) (P : Set X) (Q : Set Y) (h : ∀ y : Q, e.inv y.val ∈ P)
    (hf : Finite (PointStabilizer g Q)) : Finite (PointStabilizer f P) := by
  have hi : e.inv ≫ f = g := by
    rw [← he, Iso.inv_hom_id_assoc]
  let conjugate (d : PointStabilizer f P) : PointStabilizer g Q := by
    refine ⟨e.symm ≪≫ d.val ≪≫ e, ?_, ?_⟩
    · change (e.inv ≫ d.val.hom ≫ e.hom) ≫ g = g
      rw [Category.assoc, Category.assoc, he, d.property.1, hi]
    · intro y
      have hy : d.val.hom (e.inv y.val) = e.inv y.val := d.property.2 ⟨_,h y⟩
      change e.hom (d.val.hom (e.inv y.val)) = y.val
      rw [hy]
      exact congrArg (fun z : Y ⟶ Y => z y.val) e.inv_hom_id
  letI := hf
  apply Finite.of_injective conjugate
  intro a b hab
  have eq : e.inv ≫ a.val.hom ≫ e.hom = e.inv ≫ b.val.hom ≫ e.hom :=
    congrArg (fun d : PointStabilizer g Q => d.val.hom) hab
  exact Subtype.ext (Iso.ext ((cancel_mono e.hom).mp ((cancel_epi e.inv).mp eq)))

/-- A rational component in coordinates with three special points in the
first affine chart has trivial pointwise stabilizer. -/
theorem finite_pointStabilizer_line {K : Type} [Field K]
    (P : Set (projectiveLine K)) {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : projectiveLineXChartPoint a default ∈ P)
    (hb : projectiveLineXChartPoint b default ∈ P)
    (hc : projectiveLineXChartPoint c default ∈ P) :
    Finite (PointStabilizer (projectiveLine K ↘ Spec (.of K)) P) := by
  have hd (d : PointStabilizer (projectiveLine K ↘ Spec (.of K)) P) :
      d.val.hom = 𝟙 _ :=
    eq_id_of_fix_three d.property.1 hab hac hbc
      (fix_section d _ (projectiveLineXChartPoint_comp_structureMorphism a) ha)
      (fix_section d _ (projectiveLineXChartPoint_comp_structureMorphism b) hb)
      (fix_section d _ (projectiveLineXChartPoint_comp_structureMorphism c) hc)
  letI : Subsingleton (PointStabilizer (projectiveLine K ↘ Spec (.of K)) P) :=
    ⟨fun d e => Subtype.ext (Iso.ext ((hd d).trans (hd e).symm))⟩
  infer_instance

/-- Isomorphisms over the base carrying the distinguished points into the target set. -/
abbrev PointIso (f : X ⟶ S) (g : Y ⟶ S) (P : Set X) (Q : Set Y) :=
  { e : X ≅ Y // e.hom ≫ g = f ∧ ∀ x : P, e.hom x.val ∈ Q }

theorem finite_pointIso (f : X ⟶ S) (g : Y ⟶ S) (P : Set X) (Q : Set Y)
    [Finite P] [Finite Q] (hf : Finite (PointStabilizer f P)) :
    Finite (PointIso f g P Q) := by
  classical
  let action (e : PointIso f g P Q) : P → Q :=
    fun x => ⟨e.val.hom x.val, e.property.2 x⟩
  let idx (e : PointIso f g P Q) : Set.range action := ⟨action e, e, rfl⟩
  let rep (t : Set.range action) := Classical.choose t.property
  have hr (e : PointIso f g P Q) : action (rep (idx e)) = action e :=
    Classical.choose_spec (idx e).property
  let difference (e : PointIso f g P Q) : PointStabilizer f P := by
    let d := rep (idx e)
    refine ⟨e.val ≪≫ d.val.symm, ?_, ?_⟩
    · change (e.val.hom ≫ d.val.inv) ≫ f = f
      have hi : d.val.inv ≫ f = g := by
        simpa using (congrArg (fun q => d.val.inv ≫ q) d.property.1).symm
      rw [Category.assoc, hi, e.property.1]
    · intro x
      have hx : d.val.hom x.val = e.val.hom x.val :=
        congrArg Subtype.val (congrFun (hr e) x)
      change d.val.inv (e.val.hom x.val) = x.val
      rw [← hx]
      exact congrArg (fun z : X ⟶ X => z x.val) d.val.hom_inv_id
  letI := hf
  apply Finite.of_injective (fun e => (idx e, difference e))
  intro a b h
  have ha : idx a = idx b := congrArg Prod.fst h
  have hb : a.val.hom ≫ (rep (idx a)).val.inv = b.val.hom ≫ (rep (idx b)).val.inv :=
    congrArg (fun p : Set.range action × PointStabilizer f P => p.2.val.hom) h
  rw [ha] at hb
  exact Subtype.ext (Iso.ext ((cancel_mono _).mp hb))

/-- Joint surjectivity detects equality on a reduced scheme over a separated target. -/
theorem hom_ext_of_component_cover {V : Type} {C : V → Scheme.{0}}
    (ν : ∀ v, C v ⟶ X) (cover : ∀ x : X, ∃ v, ∃ y : C v, ν v y = x)
    [IsReduced X] (g : Y ⟶ S) [IsSeparated g] {a b : X ⟶ Y}
    («over» : a ≫ g = b ≫ g) (h : ∀ v, ν v ≫ a = ν v ≫ b) : a = b := by
  let l := pullback.lift a b «over»
  let δ := pullback.diagonal g
  let p := pullback.fst l δ
  let _ : Surjective p := ⟨fun x => by
    change x ∈ Set.range (pullback.fst l δ)
    rw [Scheme.Pullback.range_fst]
    obtain ⟨v,y,rfl⟩ := cover x
    have eq : ν v ≫ l = (ν v ≫ a) ≫ δ := by
      apply pullback.hom_ext <;> simp [δ, l, h v]
    exact ⟨(ν v ≫ a) y, congrArg (fun z : C v ⟶ pullback g g => z y) eq.symm⟩⟩
  let _ : IsIso p := isIso_of_isClosedImmersion_of_surjective p
  have eq : (inv p ≫ pullback.snd l δ) ≫ δ = l := by
    rw [Category.assoc, ← pullback.condition]
    exact IsIso.inv_hom_id_assoc p l
  have h₁ := congrArg (fun z => z ≫ pullback.fst g g) eq
  have h₂ := congrArg (fun z => z ≫ pullback.snd g g) eq
  simp [δ, l] at h₁ h₂
  have epiOfIso {U V : Scheme.{0}} (u : U ⟶ V) [IsIso u] : Epi u := inferInstance
  let _ : Epi p := epiOfIso p
  exact (cancel_epi p).mp (h₁.symm.trans h₂)

/-- Each automorphism is determined by one target component and one pointed
isomorphism for each source component. No ordering of the special points
is required to be preserved. -/
theorem finite_fixedAut_of_component_lifts {V : Type} [Finite V] {C : V → Scheme.{0}}
    {ι : Type} (f : X ⟶ S) [IsReduced X] [IsSeparated f] (m : ι → (S ⟶ X))
    (ν : ∀ v, C v ⟶ X) (cover : ∀ x : X, ∃ v, ∃ y : C v, ν v y = x)
    (P : ∀ v, Set (C v)) (points : ∀ v, Finite (P v))
    (hf : ∀ v, Finite (PointStabilizer (ν v ≫ f) (P v)))
    (lift : ∀ d : FixedAut f m, ∀ i, ∃ j, ∃ e : C i ≅ C j,
      e.hom ≫ ν j = ν i ≫ d.val.hom ∧ ∀ x : P i, e.hom x.val ∈ P j) :
    Finite (FixedAut f m) := by
  classical
  letI : ∀ v, Finite (P v) := points
  let A (i j : V) := PointIso (ν i ≫ f) (ν j ≫ f) (P i) (P j)
  letI : ∀ i j, Finite (A i j) := fun i j =>
    finite_pointIso (ν i ≫ f) (ν j ≫ f) (P i) (P j) (hf i)
  let R (i : V) (t : Σ j, A i j) := t.2.val.hom ≫ ν t.1
  have lifts (d : FixedAut f m) (i : V) :
      ∃ t : Σ j, A i j, R i t = ν i ≫ d.val.hom := by
    obtain ⟨j,e,he,hp⟩ := lift d i
    have ho : e.hom ≫ ν j ≫ f = ν i ≫ f := by
      rw [← Category.assoc, he, Category.assoc, d.property.1]
    exact ⟨⟨j, e, ho, hp⟩, he⟩
  choose code hc using lifts
  apply Finite.of_injective code
  intro d e he
  refine Subtype.ext (Iso.ext (hom_ext_of_component_cover ν cover f
    (d.property.1.trans e.property.1.symm) ?_))
  intro i
  rw [← hc d i, ← hc e i, he]

end Automorphisms

def componentImage {X Y : Scheme.{0}} (e : X ≅ Y) :
    irreducibleComponents X ≃ irreducibleComponents Y :=
  let t := Scheme.homeoOfIso e
  (irreducibleComponentsEquivOfIsPreirreducibleFiber t t.continuous t.isOpenMap
    (fun _ => (Set.subsingleton_singleton.preimage t.injective).isPreirreducible)
    t.surjective).toEquiv.symm

/-- A scheme isomorphism identifies the reduced closed component subschemes. -/
theorem reducedComponentsOverIso {X Y : Scheme.{0}} (e : X ≅ Y)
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

section Numbered

variable {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ Spec (.of K)}
  {n k : ℕ} {marks : Fin n → X} {selected : Fin k → X}
  (F : FibreNumbering f marks selected)

/-- The reduced closed component of the normalization corresponding to a vertex. -/
def pieceIdeal (v : Fin F.vertexCount) :=
  Scheme.IdealSheafData.vanishingIdeal
    (X := X.normalizationScheme (@finite_irreducibleComponents_of_isCompact X F.locallyNoetherian))
    ⟨(F.vertices v).val, isClosed_of_mem_irreducibleComponents _ (F.vertices v).property⟩

abbrev piece (v : Fin F.vertexCount) := (pieceIdeal F v).subscheme

def pieceMap (v : Fin F.vertexCount) : piece F v ⟶ X :=
  (pieceIdeal F v).subschemeι ≫
    X.normalization (@finite_irreducibleComponents_of_isCompact X F.locallyNoetherian)

def special (v : Fin F.vertexCount) : Set (piece F v) :=
  {x | ¬ (f.stalkMap (pieceMap F v x)).hom.FormallySmooth ∨ ∃ i, pieceMap F v x = marks i}

theorem finite_special (v : Fin F.vertexCount) : Finite (special F v) := by
  let _ := F.locallyNoetherian
  let hX := finite_irreducibleComponents_of_isCompact X
  let ν := X.normalization hX
  let j := (pieceIdeal F v).subschemeι
  let branch (t : Fin F.edgeCount × Fin 2) := (F.flags t.1 t.2).val
  have H := ((Set.finite_range branch).union (Set.finite_range F.liftedMark)).preimage
    j.isClosedEmbedding.injective.injOn
  have sub : special F v ⊆ j ⁻¹' (Set.range branch ∪ Set.range F.liftedMark) := by
    intro x hx
    rcases hx with hn | ⟨i, hi⟩
    · obtain ⟨e, he⟩ := F.nodes.surjective ⟨_, hn⟩
      have ho : ν (j x) = (F.nodes e).val := (congrArg Subtype.val he).symm
      obtain ⟨t, ht⟩ := (F.flags e).surjective ⟨j x, ho⟩
      exact Or.inl ⟨(e,t), congrArg Subtype.val ht⟩
    · exact Or.inr ⟨i, (F.unique_mark_lift i (j x) hi).symm⟩
  exact (H.subset sub).to_subtype

theorem pieceMap_cover (x : X) : ∃ v, ∃ y : piece F v, pieceMap F v y = x := by
  let _ := F.locallyNoetherian
  let hX := finite_irreducibleComponents_of_isCompact X
  let _ := X.surjective_normalization hX
  obtain ⟨z,hz⟩ := (X.normalization hX).surjective x
  let v := F.vertexOf z
  have hr : Set.range (pieceIdeal F v).subschemeι = (F.vertices v).val :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hm : z ∈ Set.range (pieceIdeal F v).subschemeι := by
    rw [hr]
    change z ∈ (F.vertices (F.vertices.symm _)).val
    simpa only [Equiv.apply_symm_apply] using mem_irreducibleComponent (x := z)
  obtain ⟨y,hy⟩ := hm
  exact ⟨v,y,(congrArg (fun w => X.normalization hX w) hy).trans hz⟩

/-- Every pointed automorphism lifts to the normalization, restricts to the
reduced components, and preserves the union of the branches and the marks. -/
theorem component_lifts [LocallyOfFinitePresentation f]
    (d : X ≅ X) (hd : d.hom ≫ f = f) (hm : ∀ i, d.hom (marks i) = marks i)
    (i : Fin F.vertexCount) :
    ∃ j, ∃ e : piece F i ≅ piece F j, e.hom ≫ pieceMap F j = pieceMap F i ≫ d.hom ∧
      ∀ x : special F i, e.hom x.val ∈ special F j := by
  let _ := F.locallyNoetherian
  let hX := finite_irreducibleComponents_of_isCompact X
  let ν := X.normalization hX
  let z := normalizationSchemeMap d.hom hX hX
  have nz : IsPullback z ν ν d.hom := isPullback_normalizationSchemeMap_of_etale d.hom hX
  let _ : IsIso z := nz.isIso_fst_of_isIso
  let ez := asIso z
  let j := F.vertices.symm (componentImage ez (F.vertices i))
  have hz : z '' (F.vertices i).val = (F.vertices j).val := by
    change (componentImage ez (F.vertices i)).val = _
    simp only [j, Equiv.apply_symm_apply]
  obtain ⟨e,he⟩ := reducedComponentsOverIso ez (F.vertices i) (F.vertices j) hz
  change e.hom ≫ (pieceIdeal F j).subschemeι = (pieceIdeal F i).subschemeι ≫ z at he
  have eq : e.hom ≫ pieceMap F j = pieceMap F i ≫ d.hom := by
    change e.hom ≫ (pieceIdeal F j).subschemeι ≫ ν = ((pieceIdeal F i).subschemeι ≫ ν) ≫ d.hom
    erw [← Category.assoc, he, Category.assoc, nz.w, Category.assoc]
    rfl
  refine ⟨j,e,eq,?_⟩
  intro x
  have heq : pieceMap F j (e.hom x.val) = d.hom (pieceMap F i x.val) :=
    congrArg (fun l : piece F i ⟶ X => l x.val) eq
  rcases x.property with hn | ⟨r, hr⟩
  · left
    erw [heq]
    have cart : IsPullback d.hom f f (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨hd.trans (Category.comp_id _).symm⟩
    have locus := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback cart
      (Or.inr (inferInstanceAs (Flat (𝟙 (Spec (.of K))))))
    have atNode (q : X) : (¬ (f.stalkMap q).hom.FormallySmooth) ↔
        ¬ (f.stalkMap (d.hom q)).hom.FormallySmooth := by
      apply not_congr
      rw [← Scheme.Hom.mem_smoothLocus, ← Scheme.Hom.mem_smoothLocus]
      exact Iff.of_eq (congrArg (fun U : X.Opens => q ∈ U) locus)
    exact (atNode _).mp hn
  · exact Or.inr ⟨r, heq.trans ((congrArg (fun t => d.hom t) hr).trans (hm r))⟩

/-- The finiteness condition for a geometric fibre reduces to its smooth
normalized components, with all their special points fixed individually. -/
theorem finite_fixedAut_of_numbering [LocallyOfFinitePresentation f]
    [IsReduced X] [IsSeparated f] (m : Fin n → (Spec (.of K) ⟶ X))
    (N : FibreNumbering f (fun i => m i default) selected)
    (hf : ∀ v, Finite (PointStabilizer (pieceMap N v ≫ f) (special N v))) :
    Finite (FixedAut f m) := by
  apply finite_fixedAut_of_component_lifts f m (pieceMap N) (pieceMap_cover N)
    (special N) (finite_special N) hf
  intro d
  exact component_lifts N d.val d.property.1 (fun i =>
    congrArg (fun s : Spec (.of K) ⟶ X => s default) (d.property.2 i))

end Numbered

section Transport

variable {D E : Type*} [Category* D] [Category* E] {ι : Type*}

theorem finite_fixedAut_of_faithful (L : D ⥤ E) [L.Faithful] {X S : D}
    (p : X ⟶ S) (m : ι → (S ⟶ X))
    (hf : Finite (FixedAut (L.map p) (fun i => L.map (m i)))) :
    Finite (FixedAut p m) := by
  let map (a : FixedAut p m) : FixedAut (L.map p) (fun i => L.map (m i)) :=
    ⟨L.mapIso a.val, by
      change L.map a.val.hom ≫ L.map p = L.map p
      rw [← L.map_comp, a.property.1], by
      intro i
      change L.map (m i) ≫ L.map a.val.hom = L.map (m i)
      rw [← L.map_comp, a.property.2 i]⟩
  letI := hf
  apply Finite.of_injective map
  intro a b h
  apply Subtype.ext
  apply Iso.ext
  exact L.map_injective (congrArg
    (fun d : FixedAut (L.map p) (fun i => L.map (m i)) => d.val.hom) h)

theorem finite_fixedAut_map (L : D ⥤ E) [L.Full] [L.Faithful] {X S : D}
    (p : X ⟶ S) (m : ι → (S ⟶ X)) (hf : Finite (FixedAut p m)) :
    Finite (FixedAut (L.map p) (fun i => L.map (m i))) := by
  let pre (a : FixedAut (L.map p) (fun i => L.map (m i))) : FixedAut p m :=
    ⟨L.preimageIso a.val, by
      apply L.map_injective
      change L.map (L.preimage a.val.hom ≫ p) = L.map p
      rw [L.map_comp, L.map_preimage, a.property.1], by
      intro i
      apply L.map_injective
      change L.map (m i ≫ L.preimage a.val.hom) = L.map (m i)
      rw [L.map_comp, L.map_preimage, a.property.2 i]⟩
  letI := hf
  apply Finite.of_injective pre
  intro a b h
  have eq : L.preimage a.val.hom = L.preimage b.val.hom :=
    congrArg (fun d : FixedAut p m => d.val.hom) h
  apply Subtype.ext
  apply Iso.ext
  simpa using congrArg L.map eq

theorem finite_fixedAut_of_iso {X Y S T : D} (p : X ⟶ S) (m : ι → (S ⟶ X))
    (e : X ≅ Y) (b : S ≅ T)
    (hf : Finite (FixedAut (e.inv ≫ p ≫ b.hom) (fun i => b.inv ≫ m i ≫ e.hom))) :
    Finite (FixedAut p m) := by
  let map (a : FixedAut p m) :
      FixedAut (e.inv ≫ p ≫ b.hom) (fun i => b.inv ≫ m i ≫ e.hom) :=
    ⟨e.symm ≪≫ a.val ≪≫ e, by
      change (e.inv ≫ a.val.hom ≫ e.hom) ≫ e.inv ≫ p ≫ b.hom = _
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc a.val.hom, a.property.1], by
      intro i
      change (b.inv ≫ m i ≫ e.hom) ≫ e.inv ≫ a.val.hom ≫ e.hom = _
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc (m i), a.property.2 i]⟩
  letI := hf
  apply Finite.of_injective map
  intro a c h
  have eq : e.inv ≫ a.val.hom ≫ e.hom = e.inv ≫ c.val.hom ≫ e.hom :=
    congrArg (fun d : FixedAut (e.inv ≫ p ≫ b.hom) (fun i => b.inv ≫ m i ≫ e.hom) =>
      d.val.hom) h
  exact Subtype.ext (Iso.ext ((cancel_mono e.hom).mp ((cancel_epi e.inv).mp eq)))

end Transport

section PointedFamily

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase} {n g : ℕ}

theorem finite_vertical_of_fixedAut (Y : Pointed.Family B hZ n)
    (hf : Finite (FixedAut Y.curve.toBase Y.mark)) : Finite Y.VerticalAut := by
  let L := schemeSpaceFunctor B integerBase hZ
  have hid : schemeSpaceMap (𝟙 Y.curve.base) = 𝟙 _ := L.map_id _
  let map (a : Y.VerticalAut) : FixedAut Y.curve.toBase Y.mark := by
    let e : Y.curve.total ≅ Y.curve.total :=
      { hom := a.val.hom.val.totalMap
        inv := a.val.inv.val.totalMap
        hom_inv_id := congrArg (fun q : Y ⟶ Y => q.val.totalMap) a.val.hom_inv_id
        inv_hom_id := congrArg (fun q : Y ⟶ Y => q.val.totalMap) a.val.inv_hom_id }
    refine ⟨e, ?_, ?_⟩
    · change a.val.hom.val.totalMap ≫ Y.curve.toBase = Y.curve.toBase
      rw [a.val.hom.val.cartesian.w, a.property, hid, Category.comp_id]
    · intro i
      have h := a.val.hom.property i
      change Y.mark i ≫ a.val.hom.val.totalMap =
        schemeSpaceMap a.val.hom.val.baseMap ≫ Y.mark i at h
      rw [a.property, hid, Category.id_comp] at h
      exact h
  letI := hf
  apply Finite.of_injective map
  intro a b h
  apply Subtype.ext
  apply Iso.ext
  apply Subtype.ext
  apply CurveFamily.Hom.ext
  · exact a.property.trans b.property.symm
  · exact congrArg (fun d : FixedAut Y.curve.toBase Y.mark => d.val.hom) h

/-- Pass from a represented geometric fibre back to vertical automorphisms
in the category of pointed families. -/
theorem finite_vertical_of_scheme {K : Type} [Field K] (Y : Pointed.Family B hZ n)
    (b : Y.curve.base.left.1 ≅ Spec (.of K)) {V : BigFppfOver B integerBase hZ}
    (e : Y.curve.total ≅ schemeSpace V) (p : V ⟶ Y.curve.base)
    (m : Fin n → (Y.curve.base ⟶ V))
    (hp : schemeSpaceMap p = e.inv ≫ Y.curve.toBase)
    (hm : ∀ i, schemeSpaceMap (m i) = Y.mark i ≫ e.hom)
    (hf : Finite (FixedAut (p.left.hom ≫ b.hom) (fun i => b.inv ≫ (m i).left.hom))) :
    Finite Y.VerticalAut := by
  apply finite_vertical_of_fixedAut
  apply finite_fixedAut_of_iso _ _ e (Iso.refl _)
  simp only [Iso.refl_hom, Category.comp_id, Iso.refl_inv, Category.id_comp, ← hp, ← hm]
  apply finite_fixedAut_map (schemeSpaceFunctor B integerBase hZ) p m
  apply finite_fixedAut_of_faithful (BigFppfOver.toScheme B integerBase hZ)
  apply finite_fixedAut_of_iso _ _ (Iso.refl _) b
  simp only [Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp]
  exact hf

/-- Scheme data on a geometric fibre, including the finiteness test only
on the individual smooth components of the normalization. -/
structure NormalizedFibre {K : Type} [Field K] (Y : Pointed.Family B hZ n)
    (b : Y.curve.base.left.1 ≅ Spec (.of K)) where
  V : BigFppfOver B integerBase hZ
  e : Y.curve.total ≅ schemeSpace V
  p : V ⟶ Y.curve.base
  m : Fin n → (Y.curve.base ⟶ V)
  «over» : schemeSpaceMap p = e.inv ≫ Y.curve.toBase
  marks : ∀ i, schemeSpaceMap (m i) = Y.mark i ≫ e.hom
  lfp : LocallyOfFinitePresentation (p.left.hom ≫ b.hom)
  reduced : IsReduced V.left.1
  separated : IsSeparated (p.left.hom ≫ b.hom)
  numbering : FibreNumbering (p.left.hom ≫ b.hom)
    (fun i => (b.inv ≫ (m i).left.hom) default) (Fin.elim0 : Fin 0 → V.left.1)
  finiteComponents : ∀ v, Finite (PointStabilizer
    (pieceMap numbering v ≫ (p.left.hom ≫ b.hom)) (special numbering v))

theorem NormalizedFibre.finite_vertical {K : Type} [Field K] {Y : Pointed.Family B hZ n}
    {b : Y.curve.base.left.1 ≅ Spec (.of K)} (F : NormalizedFibre Y b) :
    Finite Y.VerticalAut := by
  letI := F.lfp
  letI := F.reduced
  letI := F.separated
  apply finite_vertical_of_scheme Y b F.e F.p F.m F.over F.marks
  exact finite_fixedAut_of_numbering _ F.numbering F.finiteComponents

/-- For positive marking number this is the stability predicate used by
the pointed moduli category. The smooth case uses just the stable range. -/
theorem stable_of_normalized_fibres (Y : Pointed.Family B hZ (n+1))
    (hm : Y.Admissible) (hr : Pointed.StableRange g (n+1))
    (hp : IsPrestableCurveFamily B hZ Y.curve)
    (hg : CurveFamily.HasFieldPointFibreGenus B hZ Y.curve g)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (Z : Pointed.Family B hZ (n+1))
      (b : Z.curve.base.left.1 ≅ Spec (.of K)), (Z ⟶ Y) →
      ¬ IsSmoothFamily B hZ Z.curve → Nonempty (NormalizedFibre Z b)) :
    Pointed.IsStable g Y := by
  refine ⟨hm, hp, hg, ?_⟩
  intro K _ _ Z b a
  exact ⟨fun _ => hr, fun hns => (h K Z b a hns).some.finite_vertical⟩

end PointedFamily

end Moduli.Curves.Clutching
end
