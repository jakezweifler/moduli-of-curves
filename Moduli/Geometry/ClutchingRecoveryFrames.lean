module

public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Comparing two families over a test scheme

Keep the markings and node sections as morphisms to the ambient curves.
A common model is a pair of cartesian squares with common domain and base,
identifying the two lists of sections. This comparison is transitive and
can be pulled back along an arbitrary change of test scheme.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Moduli.Curves.PointedBoundary

structure TestCurve (W : Scheme.{0}) (n k : ℕ) where
  X : Scheme.{0}
  S : Scheme.{0}
  π : X ⟶ S
  atBase : W ⟶ S
  leg : Fin n → (W ⟶ X)
  node : Fin k → (W ⟶ X)

namespace TestCurve

variable {T W : Scheme.{0}} {n k : ℕ} (D E : TestCurve W n k)

def along (u : T ⟶ W) : TestCurve T n k where
  X := D.X
  S := D.S
  π := D.π
  atBase := u ≫ D.atBase
  leg i := u ≫ D.leg i
  node i := u ≫ D.node i

/-- A common cartesian model with the same markings and ordered nodes. -/
def Related : Prop :=
  ∃ (Y : Scheme.{0}) (r : Y ⟶ W) (a : Y ⟶ D.X) (b : Y ⟶ E.X),
    IsPullback a r D.π D.atBase ∧ IsPullback b r E.π E.atBase ∧
    (∀ i, ∃ l : W ⟶ Y, l ≫ r = 𝟙 _ ∧ l ≫ a = D.leg i ∧ l ≫ b = E.leg i) ∧
    ∀ i, ∃ l : W ⟶ Y, l ≫ r = 𝟙 _ ∧ l ≫ a = D.node i ∧ l ≫ b = E.node i

namespace Related

variable {D E} {F : TestCurve W n k}

theorem symm (h : D.Related E) : E.Related D := by
  obtain ⟨Y,r,a,b,ha,hb,hm,hn⟩ := h
  refine ⟨Y,r,b,a,hb,ha,?_,?_⟩
  · intro i
    obtain ⟨l,ho,hl,hr⟩ := hm i
    exact ⟨l,ho,hr,hl⟩
  · intro i
    obtain ⟨l,ho,hl,hr⟩ := hn i
    exact ⟨l,ho,hr,hl⟩

theorem trans (h₁ : D.Related E) (h₂ : E.Related F) : D.Related F := by
  obtain ⟨Y,r,a,b,ha,hb,hm,hn⟩ := h₁
  obtain ⟨Z,s,c,d,hc,hd,hm',hn'⟩ := h₂
  let e := hb.isoIsPullback _ _ hc
  have ec : e.hom ≫ c = b := hb.isoIsPullback_hom_fst _ _ hc
  have es : e.hom ≫ s = r := hb.isoIsPullback_hom_snd _ _ hc
  have right : IsPullback (e.hom ≫ d) r F.π F.atBase := by
    apply hd.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · rw [Iso.refl_hom, Category.comp_id]
    · rw [Iso.refl_hom, Category.comp_id, es]
    · simp
    · simp
  have join {x : W ⟶ D.X} {y : W ⟶ E.X} {z : W ⟶ F.X}
      (u : ∃ l : W ⟶ Y, l ≫ r = 𝟙 _ ∧ l ≫ a = x ∧ l ≫ b = y)
      (v : ∃ l : W ⟶ Z, l ≫ s = 𝟙 _ ∧ l ≫ c = y ∧ l ≫ d = z) :
      ∃ l : W ⟶ Y, l ≫ r = 𝟙 _ ∧ l ≫ a = x ∧ l ≫ e.hom ≫ d = z := by
    obtain ⟨l,ho,hl,hr⟩ := u
    obtain ⟨m,po,pl,pr⟩ := v
    have eq : l ≫ e.hom = m := by
      apply hc.hom_ext
      · rw [Category.assoc, ec, hr, pl]
      · rw [Category.assoc, es, ho, po]
    exact ⟨l,ho,hl,by rw [← Category.assoc, eq, pr]⟩
  exact ⟨Y,r,a,e.hom ≫ d,ha,right,fun i => join (hm i) (hm' i),
    fun i => join (hn i) (hn' i)⟩

theorem along (h : D.Related E) (u : T ⟶ W) :
    (D.along u).Related (E.along u) := by
  obtain ⟨Y,r,a,b,ha,hb,hm,hn⟩ := h
  let q := pullback.fst r u
  let p := pullback.snd r u
  have sq := IsPullback.of_hasPullback r u
  have lift {x : W ⟶ D.X} {y : W ⟶ E.X}
      (v : ∃ l : W ⟶ Y, l ≫ r = 𝟙 _ ∧ l ≫ a = x ∧ l ≫ b = y) :
      ∃ l : T ⟶ pullback r u, l ≫ p = 𝟙 _ ∧
        l ≫ q ≫ a = u ≫ x ∧ l ≫ q ≫ b = u ≫ y := by
    obtain ⟨l,ho,hl,hr⟩ := v
    let m := sq.lift (u ≫ l) (𝟙 T)
      (by rw [Category.assoc, ho, Category.comp_id, Category.id_comp])
    have mq : m ≫ q = u ≫ l := sq.lift_fst ..
    exact ⟨m,sq.lift_snd ..,by rw [← Category.assoc, mq, Category.assoc, hl],
      by rw [← Category.assoc, mq, Category.assoc, hr]⟩
  exact ⟨_,p,q ≫ a,q ≫ b,sq.paste_horiz ha,sq.paste_horiz hb,
    fun i => lift (hm i),fun i => lift (hn i)⟩

end Related
end TestCurve

end Moduli.Curves.PointedBoundary
end
