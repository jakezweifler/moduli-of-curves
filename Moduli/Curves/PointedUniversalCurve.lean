module

public import Moduli.Curves.PointedFamilyBoundary
public import Mathlib.Data.Fin.Tuple.Basic

/-! # The universal curve of stable pointed families

The first n sections form a stable family. The last section is arbitrary.
Every étale scheme model of the original family represents the extra section
on every test scheme over that model, including sections through nodes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Moduli.Curves.StablePair Moduli.Curves.PointedFamilyBoundary

namespace Moduli.Curves.PointedUniversalCurve

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase} {g n : ℕ}

/-- Keep the curve and its first n sections. No components are contracted. -/
def forgetLast (Y : Pointed.Family B hZ (n + 1)) : Pointed.Family B hZ n :=
  ⟨Y.curve, fun i => Y.mark i.castSucc, fun i => Y.section_comp i.castSucc⟩

def forgetLastMap {Y Z : Pointed.Family B hZ (n + 1)} (f : Y ⟶ Z) :
    forgetLast Y ⟶ forgetLast Z :=
  ⟨f.val, fun i => f.property i.castSucc⟩

/-- The universal curve as stable n-pointed families with an arbitrary section. -/
def universalCurve (B : BigFppfSite.{0}) (hZ : B.Contains integerBase) (g n : ℕ) :=
  Pointed.subcategory (B := B) (hZ := hZ) (n := n + 1)
    (fun Y => Pointed.IsStable g (forgetLast Y))
    (fun f h => Pointed.stable_of_hom (forgetLastMap f) h)

def projection : (universalCurve B hZ g n).val.obj ⥤
    (Pointed.moduliStableCurves B hZ g n).val.obj where
  obj Y := ⟨forgetLast Y.obj, Y.property⟩
  map f := ObjectProperty.homMk (forgetLastMap f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Append even a section which meets another section or the singular locus. -/
def appendSection (Y : Pointed.Family B hZ n)
    (s : schemeSpace Y.curve.base ⟶ Y.curve.total)
    (hs : s ≫ Y.curve.toBase = 𝟙 _) : Pointed.Family B hZ (n + 1) where
  curve := Y.curve
  mark := Fin.snoc (α := fun _ => schemeSpace Y.curve.base ⟶ Y.curve.total) Y.mark s
  section_comp i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hs
    · simpa only [Fin.snoc_castSucc] using Y.section_comp j

@[simp] theorem forgetLast_appendSection (Y : Pointed.Family B hZ n)
    (s : schemeSpace Y.curve.base ⟶ Y.curve.total) (hs : s ≫ Y.curve.toBase = 𝟙 _) :
    forgetLast (appendSection Y s hs) = Y := by
  cases Y
  simp [forgetLast, appendSection]

def point (X : StableObject B hZ g n)
    (s : schemeSpace (family X).curve.base ⟶ (family X).curve.total)
    (hs : s ≫ (family X).curve.toBase = 𝟙 _) :
    (universalCurve B hZ g n).val.obj := by
  refine ⟨appendSection (family X) s hs, ?_⟩
  change Pointed.IsStable g (forgetLast (appendSection (family X) s hs))
  rw [forgetLast_appendSection]
  exact X.property

/-- Forgetting the last label embeds the new vertical automorphism group
into the old one. -/
private theorem finite_new_aut (Y : Pointed.Family B hZ (n + 1))
    (h : Finite (forgetLast Y).VerticalAut) : Finite Y.VerticalAut := by
  letI := h
  let F : Pointed.Family B hZ (n + 1) ⥤ Pointed.Family B hZ n :=
    { obj := forgetLast
      map := forgetLastMap
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let d : Y.VerticalAut → (forgetLast Y).VerticalAut :=
    fun a => ⟨F.mapIso a.val, a.property⟩
  apply Finite.of_injective d
  intro a b hab
  apply Subtype.ext
  apply Iso.ext
  apply Subtype.ext
  exact congrArg (fun e : (forgetLast Y).VerticalAut => e.val.hom.val) hab

/-- When the first m ≥ 1 marks already stabilize the curve, the extra
mark preserves stability exactly when the resulting sections are admissible. -/
theorem stable_iff_admissible {Y : Pointed.Family B hZ ((n + 1) + 1)}
    (h : Pointed.IsStable g (forgetLast Y)) :
    Pointed.IsStable g Y ↔ Y.Admissible := by
  refine ⟨fun hY => hY.1, fun ha => ⟨ha, h.2.1, h.2.2.1, ?_⟩⟩
  intro K _ _ Z e f
  obtain ⟨hs, hf⟩ := h.2.2.2 K (forgetLast Z) e (forgetLastMap f)
  exact ⟨fun hy => Nat.lt_succ_of_lt (hs hy), fun hy => finite_new_aut Z (hf hy)⟩

/-- A test point of the old curve above V comes from a unique V-point
of its scheme model over the specified map of bases. -/
theorem unique_model_point {X : StableObject B hZ g n} (Q : Model X)
    {V : BigFppfOver B integerBase hZ} (b : V ⟶ Q.base)
    (s : schemeSpace V ⟶ (family X).curve.total)
    (hs : s ≫ (family X).curve.toBase = schemeSpaceMap b ≫ schemeSpaceMap Q.toBase) :
    ∃! t : V ⟶ Q.curve, schemeSpaceMap t ≫ Q.toCurve = s ∧ t ≫ Q.projection = b := by
  let F := schemeSpaceFunctor B integerBase hZ
  let l := Q.square.lift s (F.map b) hs
  refine ⟨F.preimage l, ⟨?_, ?_⟩, ?_⟩
  · change F.map (F.preimage l) ≫ Q.toCurve = s
    rw [F.map_preimage]
    exact Q.square.lift_fst s (F.map b) hs
  · apply F.map_injective
    rw [F.map_comp, F.map_preimage]
    exact Q.square.lift_snd s (F.map b) hs
  · rintro t ⟨ht, hb⟩
    apply F.map_injective
    rw [F.map_preimage]
    apply Q.square.hom_ext
    · exact ht.trans (Q.square.lift_fst s (F.map b) hs).symm
    · change F.map t ≫ F.map Q.projection = l ≫ F.map Q.projection
      rw [← F.map_comp, hb]
      exact (Q.square.lift_snd s (F.map b) hs).symm

/-- Every base point of every stable pointed family has such a scheme model. -/
theorem exists_model_representing_points (X : StableObject B hZ g n)
    (x : (family X).curve.base.left.1) :
    ∃ Q : Model X, x ∈ Set.range Q.toBase.left.hom ∧
      ∀ (V : BigFppfOver B integerBase hZ) (b : V ⟶ Q.base)
        (s : schemeSpace V ⟶ (family X).curve.total),
        s ≫ (family X).curve.toBase = schemeSpaceMap b ≫ schemeSpaceMap Q.toBase →
        ∃! t : V ⟶ Q.curve, schemeSpaceMap t ≫ Q.toCurve = s ∧ t ≫ Q.projection = b := by
  obtain ⟨Q, hx⟩ := exists_model X x
  exact ⟨Q, hx, fun _ b s hs => unique_model_point Q b s hs⟩

end Moduli.Curves.PointedUniversalCurve

end
