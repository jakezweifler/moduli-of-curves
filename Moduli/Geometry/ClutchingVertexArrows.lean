module

public import Moduli.Geometry.ClutchingRecoveryData
public import Moduli.Geometry.ClutchingEtaleBaseChange

/-!
# Pinching commutes with vertex arrows

Both maps out of the product of the smooth arrow schemes are étale.
After restricting to an affine neighbourhood they are separated as well.
The universal comparisons on the individual vertex charts give one common
normalization with all marked points. Pinch the same pairs of flags in this
normalization and then take the desired fibre.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.Clutching

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 60000

namespace Moduli.Curves.PointedBoundary.VertexModels

section Products

private theorem etale_retract {X Y Z : Scheme.{0}} (p : X ⟶ Z) (u : X ⟶ Y)
    (v : Y ⟶ X) (huv : u ≫ v = 𝟙 X) (hv : Etale (v ≫ p)) : Etale p := by
  obtain ⟨_,hu,hfp⟩ := Etale.iff_flat_and_formallyUnramified.mp hv
  have ft {S T : Scheme.{0}} (f : S ⟶ T) [LocallyOfFinitePresentation f] :
      LocallyOfFiniteType f := inferInstance
  have : LocallyOfFiniteType v := @locallyOfFiniteType_of_comp _ _ _ v p (ft (v ≫ p))
  have : FormallyUnramified v := FormallyUnramified.of_comp v p
  have : Etale (u ≫ v) := by rw [huv]; infer_instance
  have : Etale u := Etale.of_comp u v
  have : Etale (u ≫ v ≫ p) := inferInstance
  rwa [← Category.assoc, huv, Category.id_comp] at this

/-- Build the product map by replacing one factor at a time. The wide
pullback is a retract over the target of the iterated étale pullback. -/
private theorem etale_product {I : Type} [Finite I] {B : Scheme.{0}}
    {R U : I → Scheme.{0}} (f : ∀ i, U i ⟶ B) (g : ∀ i, R i ⟶ B)
    (a : ∀ i, R i ⟶ U i) (ha : ∀ i, Etale (a i)) (w : ∀ i, a i ≫ f i = g i)
    (p : widePullback B R g ⟶ widePullback B U f)
    (hp : p ≫ WidePullback.base f = WidePullback.base g)
    (hc : ∀ i, p ≫ WidePullback.π f i = WidePullback.π g i ≫ a i) : Etale p := by
  classical
  let _ := Fintype.ofFinite I
  let X := widePullback B U f
  let T := widePullback B R g
  have partialProduct (s : Finset I) :
      ∃ (Y : Scheme.{0}) (q : Y ⟶ X) (u : T ⟶ Y), Etale q ∧ u ≫ q = p ∧
        ∀ i ∈ s, ∃ r : Y ⟶ R i, r ≫ a i = q ≫ WidePullback.π f i ∧
          u ≫ r = WidePullback.π g i := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨X, 𝟙 X, p, inferInstance, Category.comp_id _, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | insert i s _ ih =>
      obtain ⟨Y,q,u,hq,uq,rest⟩ := ih
      let _ : Etale q := hq
      let _ : Etale (a i) := ha i
      let β := q ≫ WidePullback.π f i
      let d := pullback.fst (a i) β
      let e := pullback.snd (a i) β
      have eq : WidePullback.π g i ≫ a i = u ≫ β := by
        rw [← hc, ← uq, Category.assoc]
      let z := pullback.lift _ _ eq
      have zd : z ≫ d = WidePullback.π g i := pullback.lift_fst ..
      have ze : z ≫ e = u := pullback.lift_snd ..
      have he : Etale e := inferInstanceAs (Etale (pullback.snd (a i) β))
      refine ⟨_, e ≫ q, z, inferInstance, by rw [← Category.assoc, ze, uq], ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with eij | hj
      · subst j
        exact ⟨d, (show d ≫ a i = e ≫ β from pullback.condition).trans
          (Category.assoc e q (WidePullback.π f i)).symm, zd⟩
      · obtain ⟨r,hr,ur⟩ := rest j hj
        exact ⟨e ≫ r, by rw [Category.assoc, hr, Category.assoc],
          by rw [← Category.assoc, ze, ur]⟩
  obtain ⟨Y,q,u,hq,uq,rest⟩ := partialProduct Finset.univ
  choose r hr ur using fun i => rest i (Finset.mem_univ i)
  have rb (i) : r i ≫ g i = q ≫ WidePullback.base f := by
    rw [← w, ← Category.assoc, hr, Category.assoc, WidePullback.π_arrow]
  let v := WidePullback.lift (arrows := g) (q ≫ WidePullback.base f) r rb
  have vr (i) : v ≫ WidePullback.π g i = r i := WidePullback.lift_π ..
  have vb : v ≫ WidePullback.base g = q ≫ WidePullback.base f := WidePullback.lift_base ..
  have vp : v ≫ p = q := by
    apply WidePullback.hom_ext
    · intro i
      rw [Category.assoc, hc, ← Category.assoc, vr, hr]
    · rw [Category.assoc, hp, vb]
  have uv : u ≫ v = 𝟙 T := by
    apply WidePullback.hom_ext
    · intro i
      rw [Category.assoc, vr, ur, Category.id_comp]
    · rw [Category.assoc, vb, ← Category.assoc, uq, hp, Category.id_comp]
  exact etale_retract p u v uv (by rw [vp]; exact hq)

end Products

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {G : DeltaGN.StableGraph g n} (P : VertexModels B hZ hC G)

private abbrev vertexOpen (i : G.graph.Vertex) : (P.atlas i).groupoid.arrows.left.Opens :=
  ((P.atlas i).groupoid.source.left ⁻¹ᵁ P.locus i) ⊓
    ((P.atlas i).groupoid.target.left ⁻¹ᵁ P.locus i)

private theorem etale_source (i : G.graph.Vertex) : Etale (P.arrows.src i) := by
  let _ : Etale (P.atlas i).groupoid.source.left := (P.atlas i).etaleSource
  change Etale ((P.atlas i).groupoid.source.left.resLE (P.locus i) (P.vertexOpen i) inf_le_left)
  infer_instance

private theorem etale_target (i : G.graph.Vertex) : Etale (P.arrows.dst i) := by
  let _ : Etale (P.atlas i).groupoid.target.left := (P.atlas i).etaleTarget
  change Etale ((P.atlas i).groupoid.target.left.resLE (P.locus i) (P.vertexOpen i) inf_le_right)
  infer_instance

theorem arrows_source_etale : Etale P.arrows.source :=
  etale_product P.baseMap P.arrows.base P.arrows.src P.etale_source
    (fun _ => rfl) P.arrows.source (WidePullback.lift_base ..) P.arrows.source_π

theorem arrows_target_etale : Etale P.arrows.target :=
  etale_product P.baseMap P.arrows.base P.arrows.dst P.etale_target
    P.arrows.over P.arrows.target (WidePullback.lift_base ..) P.arrows.target_π

/-- A simultaneous arrow gives an arrow on the unrestricted chart at each vertex. -/
private theorem project_arrow {W : Scheme.{0}} (z : W ⟶ P.arrows.space)
    (i : G.graph.Vertex) :
    ∃ r : W ⟶ (P.atlas i).groupoid.arrows.left,
      r ≫ (P.atlas i).groupoid.source.left = (z ≫ P.arrows.source) ≫ P.restriction i ∧
      r ≫ (P.atlas i).groupoid.target.left = (z ≫ P.arrows.target) ≫ P.restriction i := by
  let u := (P.vertexOpen i).ι
  have hs : P.arrows.src i ≫ (P.locus i).ι = u ≫ (P.atlas i).groupoid.source.left :=
    Scheme.Hom.resLE_comp_ι (U := P.locus i) (V := P.vertexOpen i)
      (P.atlas i).groupoid.source.left inf_le_left
  have ht : P.arrows.dst i ≫ (P.locus i).ι = u ≫ (P.atlas i).groupoid.target.left :=
    Scheme.Hom.resLE_comp_ι (U := P.locus i) (V := P.vertexOpen i)
      (P.atlas i).groupoid.target.left inf_le_right
  refine ⟨z ≫ WidePullback.π P.arrows.base i ≫ u, ?_, ?_⟩
  · simp only [restriction, Category.assoc, P.arrows.source_π_assoc]
    exact congrArg (z ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hs.symm))
  · simp only [restriction, Category.assoc, P.arrows.target_π_assoc]
    exact congrArg (z ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ht.symm))

section Pullbacks

/-- A cartesian comparison with a family over U factors through its
restriction to S, preserving the chosen sections. -/
private theorem restrict_comparison {W S X U Y : Scheme.{0}} {k : ℕ}
    (p : X ⟶ U) (q : S ⟶ U) (b : W ⟶ S)
    (m : Fin k → (U ⟶ X)) (l : Fin k → (S ⟶ pullback q p))
    (hl : ∀ i, l i ≫ pullback.fst q p = 𝟙 S)
    (hm : ∀ i, l i ≫ pullback.snd q p = q ≫ m i)
    (r : Y ⟶ W) (f : Y ⟶ X) (sq : IsPullback f r p (b ≫ q))
    (j : Fin k → (W ⟶ Y)) (jr : ∀ i, j i ≫ r = 𝟙 _)
    (jf : ∀ i, j i ≫ f = (b ≫ q) ≫ m i) :
    ∃ a : Y ⟶ pullback q p, IsPullback a r (pullback.fst q p) b ∧
      ∀ i, j i ≫ a = b ≫ l i := by
  let cart := (IsPullback.of_hasPullback q p).flip
  let a := cart.lift f (r ≫ b) (by rw [sq.w, Category.assoc])
  have ax : a ≫ pullback.snd q p = f := cart.lift_fst ..
  have as' : a ≫ pullback.fst q p = r ≫ b := cart.lift_snd ..
  refine ⟨a, sq.of_right' cart, fun i => ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, as', ← Category.assoc, jr, Category.id_comp,
      Category.assoc, hl, Category.comp_id]
  · rw [Category.assoc, ax, jf]
    simp only [Category.assoc, hm]

/-- One normalized curve over the overlap, with comparisons to both of the
original curves at this vertex. -/
private theorem compare_vertex {W : Scheme.{0}} (z : W ⟶ P.arrows.space)
    (i : G.graph.Vertex) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ W) (a b : Y ⟶ P.components.X i),
      IsPullback a p (P.components.π i) (z ≫ P.arrows.source) ∧
      IsPullback b p (P.components.π i) (z ≫ P.arrows.target) ∧
      ∀ k, ∃ l : W ⟶ Y, l ≫ p = 𝟙 _ ∧
        l ≫ a = (z ≫ P.arrows.source) ≫ P.components.mark i k ∧
        l ≫ b = (z ≫ P.arrows.target) ≫ P.components.mark i k := by
  obtain ⟨r,hs,ht⟩ := P.project_arrow z i
  obtain ⟨Z,ρ,s,t,m,cs,ct,sec,ms,mt⟩ := (P.model i).recoveryOverlapCurve
  let a := pullback.fst ρ r
  let p := pullback.snd ρ r
  let l := fun k => pullback.lift (r ≫ m k) (𝟙 W)
    (show (r ≫ m k) ≫ ρ = 𝟙 W ≫ r by rw [Category.assoc, sec, Category.comp_id, Category.id_comp])
  have lp (k) : l k ≫ p = 𝟙 _ := pullback.lift_snd ..
  have la (k) : l k ≫ a = r ≫ m k := pullback.lift_fst ..
  have side (u : Z ⟶ (P.model i).total.left.1)
      (v : (P.atlas i).groupoid.arrows.left ⟶ (P.atlas i).groupoid.objects.left)
      (b : W ⟶ P.product) (cv : IsPullback u ρ (P.model i).π v)
      (mv : ∀ k, m k ≫ u = v ≫ (P.model i).mark k)
      (rv : r ≫ v = b ≫ P.restriction i) :
      ∃ d : pullback ρ r ⟶ P.components.X i, IsPullback d p (P.components.π i) b ∧
        ∀ k, l k ≫ d = b ≫ P.components.mark i k := by
    have sq := (IsPullback.of_hasPullback ρ r).paste_horiz cv
    rw [rv] at sq
    apply restrict_comparison (P.model i).π (P.restriction i) b
      (P.model i).mark (P.components.mark i) (P.components.over i)
      (fun k => pullback.lift_snd ..) p (a ≫ u) sq l lp
    intro k
    rw [← Category.assoc, la, Category.assoc, mv, ← Category.assoc, rv]
  obtain ⟨f,hf,lf⟩ := side s _ _ cs ms hs
  obtain ⟨g,hg,lg⟩ := side t _ _ ct mt ht
  exact ⟨_, p, f, g, hf, hg, fun k => ⟨l k, lp k, lf k, lg k⟩⟩

end Pullbacks

section Descend

private theorem compatibleAffine {W : Scheme.{0}} [IsAffine W]
    (a : P.components.AffinePairs) (z : W ⟶ P.arrows.space) [Etale z] :
    P.CompatibleAt a z := by
  let _ : Etale P.arrows.source := P.arrows_source_etale
  let _ : Etale P.arrows.target := P.arrows_target_etale
  let s := z ≫ P.arrows.source
  let t := z ≫ P.arrows.target
  let _ : Etale s := inferInstanceAs (Etale (z ≫ P.arrows.source))
  let _ : Etale t := inferInstanceAs (Etale (z ≫ P.arrows.target))
  let D := P.components
  choose Y ρ f g hf hg marks using P.compare_vertex z
  let F := Sigma.desc (fun i => f i ≫ D.part i)
  let H := Sigma.desc (fun i => g i ≫ D.part i)
  let r := Sigma.desc ρ
  have cf : IsPullback F r D.projection s := coproduct_cartesian D.π s f ρ hf
  have cg : IsPullback H r D.projection t := coproduct_cartesian D.π t g ρ hg
  have slot (i : G.Slot) :
      ∃ l : W ⟶ ∐ Y, l ≫ r = 𝟙 _ ∧ l ≫ F = s ≫ D.slot i ∧ l ≫ H = t ≫ D.slot i := by
    obtain ⟨l,lr,lf,lg⟩ := marks i.1 i.2
    refine ⟨l ≫ Sigma.ι Y i.1, ?_, ?_, ?_⟩
    · simp only [r, Category.assoc, Sigma.ι_comp_desc, lr]
    · dsimp only [F]
      rw [Category.assoc, Sigma.ι_comp_desc, ← Category.assoc, lf]
      exact Category.assoc _ _ _
    · dsimp only [H]
      rw [Category.assoc, Sigma.ι_comp_desc, ← Category.assoc, lg]
      exact Category.assoc _ _ _
  have sep {X : Scheme.{0}} (p : W ⟶ X) : IsSeparated p := by
    apply +allowSynthFailures @IsSeparated.of_comp (g := terminal.from X)
    rw [terminal.comp_from]
    exact Scheme.IsSeparated.isSeparated_terminal_from
  have : IsSeparated s := sep s
  have : IsSeparated t := sep t
  exact (D.pinch a).simultaneous_pullback D.leg s t r F H cf cg
    (fun i => slot (G.flagSlot i.1 i.2)) (fun i => slot (G.legSlot i))

/-- Once the pinching has been compared over the affine neighbourhood,
arbitrary test maps into that neighbourhood preserve the comparison. -/
theorem compatibleAt_comp {W T : Scheme.{0}} (a : P.components.AffinePairs)
    (z : W ⟶ P.arrows.space) (hz : P.CompatibleAt a z) (j : T ⟶ W) :
    P.CompatibleAt a (j ≫ z) := by
  obtain ⟨Y,r,f,g,hf,hg,legs,nodes⟩ := hz
  let i := pullback.fst r j
  let p := pullback.snd r j
  have cf := (IsPullback.of_hasPullback r j).paste_horiz hf
  have cg := (IsPullback.of_hasPullback r j).paste_horiz hg
  rw [← Category.assoc j z P.arrows.source] at cf
  rw [← Category.assoc j z P.arrows.target] at cg
  have transfer (m : P.product ⟶ P.components.curve a)
      (h : ∃ l : W ⟶ Y, l ≫ r = 𝟙 _ ∧
        l ≫ f = (z ≫ P.arrows.source) ≫ m ∧ l ≫ g = (z ≫ P.arrows.target) ≫ m) :
      ∃ l : T ⟶ pullback r j, l ≫ p = 𝟙 _ ∧
        l ≫ i ≫ f = ((j ≫ z) ≫ P.arrows.source) ≫ m ∧
        l ≫ i ≫ g = ((j ≫ z) ≫ P.arrows.target) ≫ m := by
    obtain ⟨l,hr,lf,lg⟩ := h
    have eq : (j ≫ l) ≫ r = 𝟙 T ≫ j := by
      rw [Category.assoc, hr, Category.comp_id, Category.id_comp]
    let k := pullback.lift _ _ eq
    have ki : k ≫ i = j ≫ l := pullback.lift_fst ..
    refine ⟨k, pullback.lift_snd .., ?_, ?_⟩
    · rw [← Category.assoc, ki, Category.assoc, lf]
      simp only [Category.assoc]
    · rw [← Category.assoc, ki, Category.assoc, lg]
      simp only [Category.assoc]
  exact ⟨_, p, i ≫ f, i ≫ g, cf, cg,
    fun k => transfer _ (legs k), fun e => transfer _ (nodes e)⟩

/-- Both vertex products preserve the pinched family and the specified
sections after restriction to any field-valued point of the arrow space. -/
theorem compatibleAt_field {K : Type} [Field K] (a : P.components.AffinePairs)
    (z : Spec (.of K) ⟶ P.arrows.space) : P.CompatibleAt a z := by
  let R := P.arrows.space
  let i := R.affineCover.idx (z default)
  let u := R.affineCover.f i
  have range : Set.range z ⊆ Set.range u := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x default]
    exact R.affineCover.covers (z default)
  let j := IsOpenImmersion.lift u z range
  have e : j ≫ u = z := IsOpenImmersion.lift_fac u z range
  have hz := P.compatibleAt_comp a u (P.compatibleAffine a u) j
  rw [e] at hz
  exact hz

theorem compatibleAt_complex (a : P.components.AffinePairs)
    (z : Spec (.of ℂ) ⟶ P.arrows.space) : P.CompatibleAt a z :=
  P.compatibleAt_field a z

end Descend
end Moduli.Curves.PointedBoundary.VertexModels
end
