module

public import Moduli.Geometry.BoundaryDeltaGNBijection
public import Moduli.Geometry.DeltaGNAugmentation
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Decomposition
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.EtaleNormalization
import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
import StacksFrontier.Topology.Noetherian.LocallyConnected

/-!
# Connectedness of smooth moduli and the augmentation

The single external connectedness statement is about the smooth open of a
presentation, with its ordinary groupoid arrows. It quantifies over no dual
graphs, boundary cells, clutching maps or degenerations. The passage to the
compactification uses the effective Cartier divisor on the atlas.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Moduli.CGP
open Stacks.Divisors

namespace Moduli.CGP.BoundaryComplex

private theorem augmentation_map {D U E V : Scheme.{0}} {δ : D ⟶ U} {ν : E ⟶ V}
    {a : U ⟶ V} {b : D ⟶ E} (sq : IsPullback δ b a ν)
    (z : (ofNormalization δ).level 0) :
    augmentationEquiv ν ((mapOfPullback sq).app (op ⟨0⟩) z) =
      a.continuous.connectedComponentsMap (augmentationEquiv δ z) := by
  obtain ⟨r,rfl⟩ := ConnectedComponents.surjective_coe z
  let u := powerMap sq (Function.Embedding.refl (Fin 0))
  have eq : u ≫ base ν 0 = base δ 0 ≫ a := WidePullback.lift_base ..
  change ConnectedComponents.mk ((base ν 0) (u r.val)) =
    ConnectedComponents.mk (a ((base δ 0) r.val))
  rw [← Scheme.Hom.comp_apply, eq, Scheme.Hom.comp_apply]

/-- Naturality of the augmentation including transport of the pulled-back
ideal, needed for the target projection of an invariant divisor. -/
theorem augmentation_etale {U V : Scheme.{0}} [IsLocallyNoetherian U]
    [IsLocallyNoetherian V] (a : U ⟶ V) [Etale a] (D : V.IdealSheafData)
    (E : U.IdealSheafData) (e : E = D.comap a) (r : U) :
    (eqToHom (congrArg (fun J : U.IdealSheafData =>
      ofNormalization (normalizationToAmbient J)) e) ≫ etaleChartMap a D).app (op ⟨0⟩)
      ((augmentationEquiv (normalizationToAmbient E)).symm (ConnectedComponents.mk r)) =
    (augmentationEquiv (normalizationToAmbient D)).symm (ConnectedComponents.mk (a r)) := by
  subst E
  rw [eqToHom_refl, Category.id_comp]
  let sq := (isPullback_comapNormalizationMap a D).flip.paste_horiz
    (isPullback_comapSubschemeMap a D)
  let δ := normalizationToAmbient (D.comap a)
  let ν := normalizationToAmbient D
  let z := (augmentationEquiv δ).symm (ConnectedComponents.mk r)
  apply (augmentationEquiv ν).injective
  change augmentationEquiv ν ((mapOfPullback sq).app (op ⟨0⟩) z) =
    augmentationEquiv ν ((augmentationEquiv ν).symm (ConnectedComponents.mk (a r)))
  have ez : augmentationEquiv δ z = ConnectedComponents.mk r :=
    (augmentationEquiv δ).apply_symm_apply _
  exact (augmentation_map sq z).trans
    ((congrArg a.continuous.connectedComponentsMap ez).trans
      ((augmentationEquiv ν).apply_symm_apply _).symm)

end Moduli.CGP.BoundaryComplex

namespace Moduli.Curves.PointedBoundary.Atlas

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
  {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
  (A : Atlas B hZ (DeltaG.complexBaseObject B hZ hC) g n)

/-- The restriction of the presenting groupoid to the smooth open.
The smooth-complement property identifies this with smooth pointed moduli. -/
def smoothChart : DeltaGN.ParameterChart :=
  DeltaGN.openChart (A.divisor.supportSet : Set A.groupoid.objects.left)ᶜ
    (fun r => A.groupoid.source.left r) (fun r => A.groupoid.target.left r)

/-- Connectedness of M_{g,n} over the complex numbers, in the stable range.
The chart may be disconnected. A locally constant function on its smooth
open that agrees along all arrows is constant, and the open is nonempty. -/
theorem smoothModuli_connected (h : DeltaGN.StableRange g n) :
    A.smoothChart.Connected := by
  sorry

/-- The smooth locus of an atlas is dense, since the boundary is Cartier. -/
theorem dense_smoothChart :
    Dense (A.divisor.supportSet : Set A.groupoid.objects.left)ᶜ :=
  DeltaGN.dense_off_boundary A.divisor.isClosed_supportSet
    (isNowhereDense_supportSet_of_isEffectiveCartierDivisor A.divisor A.normalCrossings.1)

namespace CurveModel

variable {A} (C : A.CurveModel) (h : DeltaGN.StableRange g n)

private theorem augmentation_source {U V : Scheme.{0}} [IsLocallyNoetherian U]
    [IsLocallyNoetherian V] (a : U ⟶ V) [Etale a] (D : V.IdealSheafData) (r : U) :
    (BoundaryComplex.etaleChartMap a D).app (op ⟨0⟩)
      ((BoundaryComplex.augmentationEquiv (BoundaryComplex.normalizationToAmbient
        (D.comap a))).symm (ConnectedComponents.mk r)) =
    (BoundaryComplex.augmentationEquiv (BoundaryComplex.normalizationToAmbient D)).symm
      (ConnectedComponents.mk (a r)) := by
  have eq := BoundaryComplex.augmentation_etale a D (D.comap a) rfl r
  rw [eqToHom_refl, Category.id_comp] at eq
  exact eq

private theorem coeq_agree {R X : SymmetricDeltaComplex.{0}} (s t : R ⟶ X)
    (I : Labelsᵒᵖ) (x : R.obj I) :
    (coequalizer.π s t).app I (s.app I x) = (coequalizer.π s t).app I (t.app I x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (coequalizer.condition s t) I) x

open BoundaryComplex in
private theorem augmentation_agree {U V : Scheme.{0}} [IsLocallyNoetherian U]
    [IsLocallyNoetherian V] (s t : U ⟶ V) [Etale s] [Etale t] (D : V.IdealSheafData)
    (e : D.comap s = D.comap t) {Y : Type}
    (π : (ofNormalization (normalizationToAmbient D)).level 0 → Y)
    (agree : ∀ z, π ((etaleChartMap s D).app (op ⟨0⟩) z) =
      π ((eqToHom (congrArg (fun J : U.IdealSheafData =>
        ofNormalization (normalizationToAmbient J)) e) ≫ etaleChartMap t D).app (op ⟨0⟩) z))
    (r : U) :
    π ((augmentationEquiv (normalizationToAmbient D)).symm (ConnectedComponents.mk (s r))) =
    π ((augmentationEquiv (normalizationToAmbient D)).symm (ConnectedComponents.mk (t r))) :=
  (congrArg π (augmentation_source s D r).symm).trans
    ((agree _).trans (congrArg π (augmentation_etale t D (D.comap s) e r)))

open BoundaryComplex in
/-- Work with the two étale maps before specializing to a stack atlas. This keeps
the coequalizer computation independent of the presentation of the stack. -/
private theorem bijective_augmentation_of_dense {U V : Scheme.{0}} [IsLocallyNoetherian U]
    [IsLocallyNoetherian V] [LocallyConnectedSpace V]
    (s t : U ⟶ V) [Etale s] [Etale t] (D : V.IdealSheafData)
    (e : D.comap s = D.comap t) (O : Set V) (hd : Dense O)
    (hc : (DeltaGN.openChart O (fun r => s r) (fun r => t r)).Connected)
    {Z : Type} (q : (coequalizer (etaleChartMap s D)
      (eqToHom (congrArg (fun J : U.IdealSheafData =>
        ofNormalization (normalizationToAmbient J)) e) ≫ etaleChartMap t D)).level 0 → Z)
    (single : ∀ a b : Z, a = b) : Function.Bijective q := by
  let F := etaleChartMap s D
  let G := eqToHom (congrArg (fun J : U.IdealSheafData =>
    ofNormalization (normalizationToAmbient J)) e) ≫ etaleChartMap t D
  let π := (coequalizer.π F G).app (op ⟨0⟩)
  let E := augmentationEquiv (normalizationToAmbient D)
  have onto : Function.Surjective π := by
    let T := (evaluation Labelsᵒᵖ (Type 0)).obj (op ⟨0⟩)
    change Function.Surjective (T.map (coequalizer.π F G))
    exact (epi_iff_surjective _).mp (by infer_instance)
  exact DeltaGN.bijective_of_dense_openChart O (fun r => s r) (fun r => t r) hd hc
    (fun c => π (E.symm c)) (onto.comp E.symm.surjective)
    (augmentation_agree s t D e (fun c => π c) (coeq_agree F G (op ⟨0⟩))) q single

/-- The comparison is bijective at the empty label set. No input about
clutching or about smoothing selected nodes occurs in this theorem. -/
theorem toDeltaGN_bijective_augmentation :
    Function.Bijective ((C.toDeltaGN h).app (op ⟨0⟩)) := by
  let I : Labelsᵒᵖ := op ⟨0⟩
  let s := A.groupoid.source.left
  let t := A.groupoid.target.left
  let _ : IsLocallyNoetherian A.groupoid.objects.left := A.locallyNoetherian
  let _ : Etale s := A.etaleSource
  let _ : Etale t := A.etaleTarget
  let _ : IsLocallyNoetherian A.groupoid.arrows.left := LocallyOfFiniteType.isLocallyNoetherian s
  let _ : LocallyConnectedSpace A.groupoid.objects.left :=
    TopologicalSpace.IsLocallyNoetherianSpace.locallyConnectedSpace _
      (isLocallyNoetherianSpace_of_isLocallyNoetherian _)
  exact bijective_augmentation_of_dense s t A.divisor A.invariant.symm _
    A.dense_smoothChart (A.smoothModuli_connected h) ((C.toDeltaGN h).app I)
    (fun a b => (DeltaGN.augmentation_eq h a).trans (DeltaGN.augmentation_eq h b).symm)

end CurveModel
end Moduli.Curves.PointedBoundary.Atlas
end
