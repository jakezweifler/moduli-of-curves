module

public import Moduli.Geometry.ClutchingPointedRecovery
public import Moduli.Geometry.ClutchingProductPoint
public import Moduli.Geometry.ClutchingRecovery
public import Moduli.Geometry.ClutchingPieceGeometry
public import Moduli.Geometry.ClutchingSmoothFibre
import all Moduli.Geometry.BoundaryGraph
import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.GlobalSections

/-!
# A splitting of the marked graphs gives a comparison of the geometric fibres

Choose all the vertex lifts over the algebraic closure of the *same*
tuple residue field. In particular no compatibility between arbitrarily
chosen field embeddings is needed. The construction works for arbitrary
tuples and an arbitrary splitting of the full graphs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Moduli.Curves.LocalBranches Moduli.Curves.Clutching
open Moduli.Curves.PointedBoundary.VertexModels.PinchingData

namespace Moduli.Curves.PointedBoundary

namespace FibreNumbering

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} {g n k : ℕ}
  {B : BigFppfSite.{0}} {hZ : B.Contains integerBase} {hC : B.Contains (Spec (.of ℂ))}
  {M : DeltaGN.Marked g n k}
  {f : X ⟶ Spec (.of K)} {m : Fin n → X} {l : Fin k → X}
  (D : FibreNumbering f m l) (hs : D.StableOfGenus g)

theorem lift_to_product (s : DeltaGN.Marked.Splitting (D.marked hs) M)
    (P : VertexModels B hZ hC M.graph) (hK : B.Contains (Spec (.of K)))
    (b : Spec (.of K) ⟶ Spec (.of ℂ))
    (facts : Atlas.CurveModel.NumberingFibreFacts f g) [ConnectedSpace X]
    (inj : Function.Injective m) (good : ∀ i, (f.stalkMap (m i)).hom.FormallySmooth)
    (closed : ∀ i, IsClosed ({m i} : Set X)) :
    ∃ R : PieceInput D P, R.p ≫ WidePullback.base P.baseMap = b ∧
      ∀ i, R.edge (D.label i) = M.label i := by
  apply pieceInput_of_lifts D hs s P b
  intro v
  let w := s.vertex.symm v
  let r := D.pieceProjection w
  have geom := D.piece_geometry facts w
  let _ : IsProper r := geom.1
  let _ : SmoothOfRelativeDimension 1 r := geom.2.1
  let _ : GeometricallyConnected r := geom.2.2
  have genus_eq : genus r = M.graph.graph.weight v := by
    have eq := s.weights (s.vertex.symm v)
    rw [Equiv.apply_symm_apply] at eq
    exact eq
  obtain ⟨z,sec,dis,hit⟩ := D.exists_vertex_sections hs s facts inj good closed v
  obtain ⟨p,a,overB,sq,mark⟩ := (P.model v).realize_smooth_fibre
    (M.graph.stable_vertex v) hK b r genus_eq z sec dis
  exact ⟨p,a,z,overB,sq,sec,mark,hit⟩

end FibreNumbering

namespace Atlas.CurveModel

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)
  {I : Labelsᵒᵖ} {M : DeltaGN.Marked g n I.unop.card}

theorem recoveryAt_of_splitting (F : StablePinching B hZ hC M) (x : A.Tuple I)
    (s : DeltaGN.Marked.Splitting (C.markedGraph h I x) M) :
    C.RecoveryAt h F x := by
  let D := C.recoveryNumbering h x
  let hs : D.StableOfGenus g := Classical.choose_spec (C.exists_stableNumbering h I x)
  let r := C.fibreMap x
  have facts := C.tupleFibreFacts x
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : IsProper r := facts.proper
  let _ : IsIso ((Scheme.ΓSpecIso (.of (TupleField x))).inv ≫ r.appTop) := facts.constants
  let _ : ConnectedSpace (C.fibre x) :=
    connectedSpace_of_isIso_globalSections (TupleField x) r
  have hk : B.Contains (Spec (.of (TupleField x))) :=
    tupleField_in_site B A.objects_in_site A.divisor I.unop.card x.val
  have inj : Function.Injective (fun i => C.fibreMark x i default) := by
    intro i j eq
    apply C.chartMark_injective (basePoint x default)
    change C.mark i (basePoint x default) = C.mark j (basePoint x default)
    have he := congrArg (fun z : C.fibre x => pullback.snd (basePoint x) C.π z) eq
    simpa only [← Scheme.Hom.comp_apply, fibreMark, pullback.lift_snd] using he
  have good (i) : (r.stalkMap (C.fibreMark x i default)).hom.FormallySmooth := by
    let _ : LocallyOfFinitePresentation r := locallyOfFinitePresentation facts.relNodal.1.1
    exact Scheme.Hom.mem_smoothLocus.mp (C.tupleMark_smooth x i)
  have closed (i) : IsClosed ({C.fibreMark x i default} : Set (C.fibre x)) := by
    let _ := isClosedImmersion_of_comp_eq_id r (C.fibreMark x i) (C.fibreMark_over x i)
    have eq : Set.range (C.fibreMark x i) = {C.fibreMark x i default} := by
      ext t
      constructor
      · rintro ⟨u,rfl⟩
        exact congrArg (C.fibreMark x i) (Subsingleton.elim u default)
      · rintro rfl
        exact ⟨default,rfl⟩
    rw [← eq]
    exact (C.fibreMark x i).isClosedEmbedding.isClosed_range
  obtain ⟨R,b,lab⟩ := D.lift_to_product hs s F.P hk
    (basePoint x ≫ A.groupoid.objects.hom) facts inj good closed
  exact C.recoveryAt_of_pieces h F x R b lab

/-- The product and glued curve depend on the graph of the reference
tuple only. All other representatives may use that same pinching. -/
theorem closedRecovery_of_stable (I : Labelsᵒᵖ)
    (provide : ∀ y : A.Tuple I, IsClosed ({y} : Set (A.Tuple I)) →
      (C.markedGraph h I y).FullyLabelled →
      ∃ F : StablePinching B hZ hC (C.markedGraph h I y),
        ∀ v, LocallyOfFiniteType (F.P.atlas v).groupoid.objects.hom) :
    C.ClosedRecovery h I := by
  apply C.closedRecovery_of_models h I
  intro y hy full
  obtain ⟨F,ft⟩ := provide y hy full
  exact ⟨F,ft,fun x _ _ s => C.recoveryAt_of_splitting h F x s⟩

end Atlas.CurveModel
end Moduli.Curves.PointedBoundary
end
