module

public import Moduli.Geometry.ClutchingModuli
public import Moduli.Geometry.ClutchingDescent
public import Moduli.Geometry.ClutchingFull
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Open lifts of the family obtained by pinching

The fppf cover can have a large index type. Choosing one member through
each point of the product gives a small space of lifts. Every coordinate
of its ordered tuple is the image of the corresponding edge section of
the scheme pushout.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.CGP.DeltaGN.SmoothStrata Moduli.Curves.StablePair

namespace Moduli.Curves.PointedBoundary

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  {I : Labelsᵒᵖ} {M : DeltaGN.Marked g n I.unop.card}

/-- The geometric input for the family on one product chart. In particular,
there is no tuple, map of complexes or stratum condition among these data. -/
structure StablePinching (B : BigFppfSite.{0}) (hZ : B.Contains integerBase)
    (hC : B.Contains (Spec (CommRingCat.of ℂ))) {k : ℕ} (M : DeltaGN.Marked g n k) where
  P : VertexModels B hZ hC M.graph
  Q : P.PinchingData
  stable : Pointed.IsStable g Q.pointed

namespace StablePinching

variable (F : StablePinching B hZ hC M) (C : A.CurveModel) (h : DeltaGN.StableRange g n)

abbrev input := F.Q.input F.stable
abbrev nodes := F.Q.orderedNodes F.stable F.Q.singular M.label

/-- The test scheme, atlas lift, and both cartesian comparisons to the
family over the chart and to the pinched family over the product. -/
structure Neighbourhood (F : StablePinching B hZ hC M)
    (C : A.CurveModel) (h : DeltaGN.StableRange g n) (t : F.P.product) where
  U : BigFppfOver B (Spec (.of ℂ)) hC
  π : U ⟶ F.Q.base
  op : IsOpenMap π.left.hom
  lfp : LocallyOfFinitePresentation π.left.hom
  hit : ∃ u, π.left.hom u = t
  lift : A.presentation.Lift (F.Q.object F.stable) π
  localTuple : F.input.LocalTuple C h I F.nodes lift

theorem exists_neighbourhood (t : F.P.product) :
    Nonempty (F.Neighbourhood C h t) := by
  obtain ⟨E,hE,op,cover,lifts⟩ := F.input.exists_tuple_cover C h I F.nodes
  obtain ⟨i,hi⟩ := cover t
  obtain ⟨l,⟨L⟩⟩ := lifts i
  have hE' : B.IsCovering ⟨F.Q.base.left, E.map (Over.forget (B.obj hC))⟩ := hE
  exact ⟨⟨E.X i,E.f i,op i,(B.fppfCovering hE').lfp i,hi,l,L⟩⟩

def neighbourhood (t : F.P.product) : F.Neighbourhood C h t :=
  Classical.choice (F.exists_neighbourhood C h t)

def lifts : OpenLifts F.P.product (A.Tuple I) where
  U t := (F.neighbourhood C h t).U.left.1
  π t := (F.neighbourhood C h t).π.left.hom
  openMap t := (F.neighbourhood C h t).op
  hit t := (F.neighbourhood C h t).hit
  tuple t := (F.neighbourhood C h t).localTuple.tuple

/-- For a full labelling the constructed image lies in the exact node
locus, with no additional nodes after extension of the residue field. -/
theorem full (all : M.FullyLabelled) (w : (F.lifts C h).space) :
    (C.markedGraph h I ((F.lifts C h).value w)).FullyLabelled := by
  obtain ⟨t,u⟩ := w
  exact (F.neighbourhood C h t).localTuple.full
    (fun _ hx => (F.Q.exhaust F.stable F.Q.singular M.label all hx).exists) u

/-- Only nonemptiness of smooth moduli is needed to produce a lift. -/
theorem exists_lift (nonempty : ∀ i, Nonempty (F.P.factor i)) :
    Nonempty (F.lifts C h).space := by
  let a : Choices (fun i => (F.P.atlas i).smoothChart) :=
    fun i => Classical.choice (nonempty i)
  obtain ⟨t,_⟩ := ProductChart.onto F.P.factor F.P.baseMap
    (fun i => (F.P.atlas i).smoothChart.arrow) a
  obtain ⟨w,_⟩ := (F.lifts C h).onto t
  exact ⟨w⟩

end StablePinching
end Moduli.Curves.PointedBoundary
end
