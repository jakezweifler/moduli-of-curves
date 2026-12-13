module

public import Moduli.Geometry.BoundaryGraphCompatibility
public import Moduli.Geometry.LocalContractions

/-!
# From the pointed boundary complex to Δ_{g,n}

Descend the marked dual graph through connected components and the étale overlap.
The resulting map is determined by its values on ordered tuples.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open scoped BigOperators

namespace Moduli.Curves.PointedBoundary

namespace Atlas.CurveModel

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)

/-- Passing to the graph quotient turns local contractions into local constancy. -/
def chartValue (I : Labelsᵒᵖ) :
    LocallyConstant (A.Tuple I) ((DeltaGN g n h).obj I) :=
  ⟨fun x => Quot.mk _ (C.markedGraph h I x), by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    obtain ⟨V, hv, hx, hy⟩ := C.local_contractions h I x
    exact ⟨V, hv, hx, fun y hmem => (Quot.sound (hy y hmem)).symm⟩⟩

def chartMap : BoundaryComplex.ofNormalization A.branchMap ⟶ DeltaGN g n h where
  app I := ↾(DeltaG.onComponents (C.chartValue h I))
  naturality {I J} u := by
    ext z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    exact (Quot.sound (C.restrict_contraction h u x)).symm

@[simp] theorem chartMap_mk (I : Labelsᵒᵖ) (x : A.Tuple I) :
    (C.chartMap h).app I (ConnectedComponents.mk x) = Quot.mk _ (C.markedGraph h I x) := rfl

private theorem agree_on_components_of_lifts
    {R X Y M : Type*} [TopologicalSpace R] {rel : M → M → Prop}
    (s t : ConnectedComponents R → Y) (f : Y → Quot rel)
    (point : X → Y) (graph : X → M)
    (eval : ∀ x, f (point x) = Quot.mk rel (graph x))
    (lift : ∀ r : R, ∃ x y, s (ConnectedComponents.mk r) = point x ∧
      t (ConnectedComponents.mk r) = point y ∧ rel (graph x) (graph y)) :
    ∀ z, f (s z) = f (t z) := by
  intro z
  obtain ⟨r, rfl⟩ := ConnectedComponents.surjective_coe z
  obtain ⟨x, y, hx, hy, hxy⟩ := lift r
  rw [hx, hy, eval, eval]
  exact Quot.sound hxy

private theorem comp_eq_of_app_eq
    {J : Type*} [Category J] {F G H : J ⥤ Type _}
    (s t : F ⟶ G) (f : G ⟶ H)
    (w : ∀ (I : J) (x : F.obj I),
      f.app I (s.app I x) = f.app I (t.app I x)) :
    s ≫ f = t ≫ f := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  exact w I

theorem chartMap_agrees : A.sourceMap ≫ C.chartMap h = A.targetMap ≫ C.chartMap h :=
  comp_eq_of_app_eq A.sourceMap A.targetMap (C.chartMap h) (fun I =>
    agree_on_components_of_lifts
      (R := (BoundaryComplex.branchSpaces A.overlapMap).obj I)
      (X := A.Tuple I)
      (Y := ConnectedComponents (A.Tuple I))
      (rel := @DeltaGN.Contracts g n I.unop.card)
      (fun z => A.sourceMap.app I z)
      (fun z => A.targetMap.app I z)
      (fun z => (C.chartMap h).app I z)
      ConnectedComponents.mk
      (C.markedGraph h I)
      (C.chartMap_mk h I)
      (C.overlap_contraction h I))


/-- The forward comparison from the boundary complex on this atlas. -/
def toDeltaGN : A.boundary ⟶ DeltaGN g n h :=
  coequalizer.desc (C.chartMap h) (C.chartMap_agrees h)

end Atlas.CurveModel

namespace Atlas

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {S : BigFppfOver B integerBase hZ} {g n : ℕ} (A : Atlas B hZ S g n)

def tupleClass (I : Labelsᵒᵖ) (x : A.Tuple I) : A.boundary.obj I :=
  (coequalizer.π A.sourceMap A.targetMap).app I (ConnectedComponents.mk x)

end Atlas

namespace Atlas

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  (A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n)

/-- Evaluation of the comparison on the boundary class of an ordered tuple. -/
@[simp] theorem toDeltaGN_on_tuple (C : A.CurveModel) (h : DeltaGN.StableRange g n)
    (I : Labelsᵒᵖ) (x : A.Tuple I) :
    (C.toDeltaGN h).app I (A.tupleClass I x) = Quot.mk _ (C.markedGraph h I x) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (coequalizer.π_desc (C.chartMap h) (C.chartMap_agrees h)) I)
    (ConnectedComponents.mk x)

theorem toDeltaGN_unique (C : A.CurveModel) (h : DeltaGN.StableRange g n)
    (q : A.boundary ⟶ DeltaGN g n h)
    (hq : ∀ I (x : A.Tuple I), q.app I (A.tupleClass I x) = Quot.mk _ (C.markedGraph h I x)) :
    q = C.toDeltaGN h := by
  apply coequalizer.hom_ext (f := A.sourceMap) (g := A.targetMap)
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
  exact (hq I x).trans (A.toDeltaGN_on_tuple C h I x).symm

end Atlas

/-- Specialize the chartwise comparison to the constructed zero-mark complex atlas.
For arbitrary `n`, `Atlas.CurveModel.toDeltaGN` is the comparison on a given atlas. -/
def boundaryToDeltaGNZero (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) (g : ℕ) (h : DeltaGN.StableRange g 0) :
    (complexChartZero B hZ hC g h).1.boundary ⟶ DeltaGN g 0 h :=
  (complexChartZero B hZ hC g h).2.toDeltaGN h

end Moduli.Curves.PointedBoundary

end
