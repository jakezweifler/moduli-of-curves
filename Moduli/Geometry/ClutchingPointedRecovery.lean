module

public import Moduli.Geometry.ClutchingNormalizedPieces

/-!
# Recovering the ordered sections on a tuple fibre

The comparison of paired normalizations controls points. Separatedness
makes the section through each of those points unique over the field.
This recovers morphisms with the required equalities on the nose.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open BoundaryComplex Moduli.Curves.LocalBranches Moduli.Curves.Clutching.FibreDescent
open Moduli.Curves.PointedBoundary.VertexModels.PinchingData

namespace Moduli.Curves.PointedBoundary.Atlas.CurveModel

private theorem section_on_pullback {K : Type} [Field K]
    {X V S : Scheme.{0}} {π : V ⟶ S} [IsSeparated π]
    {a : X ⟶ V} {r : X ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ S}
    (sq : IsPullback a r π p) (l : Spec (.of K) ⟶ X) (hl : l ≫ r = 𝟙 _)
    (s : S ⟶ V) (hs : s ≫ π = 𝟙 _) (eq : a (l default) = s (p default)) :
    l ≫ a = p ≫ s := by
  let u := sq.lift (p ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have h : u default = l default := by
    apply point_on_section sq s hs u (sq.lift_snd ..) (sq.lift_fst ..)
    have w : π (s (p default)) = p default :=
      congrArg (fun t : S ⟶ S => t (p default)) hs
    rw [eq, w]
  rw [← section_ext r u l (sq.lift_snd ..) hl h]
  exact sq.lift_fst ..

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (.of ℂ))} {g n : ℕ}
  {A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n}
  (C : A.CurveModel) (h : DeltaGN.StableRange g n)
  {I : Labelsᵒᵖ} {M : DeltaGN.Marked g n I.unop.card}

abbrev recoveryNumbering (x : A.Tuple I) :=
  Classical.choose (C.exists_stableNumbering h I x)

theorem recoveryAt_of_normalized (F : StablePinching B hZ hC M) (x : A.Tuple I)
    (R : NormalizedInput (C.recoveryNumbering h x) F.P)
    (baseEq : R.p ≫ WidePullback.base F.P.baseMap = basePoint x ≫ A.groupoid.objects.hom)
    (labels : ∀ i, R.edge ((C.recoveryNumbering h x).label i) = M.label i) :
    C.RecoveryAt h F x := by
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : IsProper (F.P.family F.Q.affine) := F.Q.proper
  have hk : B.Contains (Spec (.of (TupleField x))) :=
    tupleField_in_site B A.objects_in_site A.divisor I.unop.card x.val
  let D := C.recoveryNumbering h x
  obtain ⟨b, sq, legs, nodes⟩ := F.Q.reassemble D (C.tupleFibreFacts x) R
  have hit : tuplePoint x default = x.val := by
    simp only [tuplePoint, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply
      (X := Power A.branchMap I.unop.card) x.val _
  refine ⟨_, hk, default, tuplePoint x, R.p, hit, baseEq.symm, C.fibre x,
    C.fibreMap x, pullback.snd (basePoint x) C.π, b,
    (IsPullback.of_hasPullback (basePoint x) C.π).flip, sq, ?_, ?_⟩
  · intro i
    refine ⟨C.fibreMark x i, C.fibreMark_over x i, pullback.lift_snd .., ?_⟩
    exact section_on_pullback sq _ (C.fibreMark_over x i) _
      (F.P.components.mark_over F.Q.affine i) (legs i)
  · intro i
    let N := C.nodeNormalization h
    refine ⟨C.fibreNode N x i, C.fibreNode_over N x i, ?_, ?_⟩
    · simp only [fibreNode, pullback.lift_snd, Category.assoc]
      rfl
    · apply section_on_pullback sq _ (C.fibreNode_over N x i) _
        (F.P.components.node_over F.Q.affine (M.label i))
      have hn := nodes (D.label i)
      rw [D.selected_eq i, labels i] at hn
      exact hn

theorem recoveryAt_of_pieces (F : StablePinching B hZ hC M) (x : A.Tuple I)
    (R : PieceInput (C.recoveryNumbering h x) F.P)
    (baseEq : R.p ≫ WidePullback.base F.P.baseMap = basePoint x ≫ A.groupoid.objects.hom)
    (labels : ∀ i, R.edge ((C.recoveryNumbering h x).label i) = M.label i) :
    C.RecoveryAt h F x :=
  C.recoveryAt_of_normalized h F x R.toNormalized baseEq labels

end Moduli.Curves.PointedBoundary.Atlas.CurveModel
end
