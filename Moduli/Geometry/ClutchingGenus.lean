module

public import Moduli.Geometry.ClutchingModuli
public import Moduli.Geometry.NodalGraphGenus
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyStructureSheafCohomology
import StacksFrontier.AlgebraicGeometry.Quot.CurvesStableOpenOfDualizing
import StacksFrontier.AlgebraicGeometry.Quot.CurvesSmoothingGenericFibre
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

/-!
# Genus of the pinched family from its normalized components

The edge sections give all nodes after pullback to a field. The normalization
sequence gives the arithmetic genus over an algebraic closure from just the
genera of the components. Field extension then gives the same arithmetic genus
over each residue field of the parameter scheme.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP
open Moduli.Curves.LocalBranches Moduli.CGP.DeltaG

namespace Moduli.Curves.PointedBoundary.VertexModels.PinchingData

section Nodes

variable {X Y S : Scheme.{0}} {K : Type} [Field K]
  {π : X ⟶ S} {p : Y ⟶ Spec (.of K)} {b : Y ⟶ X} {a : Spec (.of K) ⟶ S}

/-- A section of a separated morphism is closed. If a geometric point
projects onto this section it lies on the corresponding pulled-back section. -/
theorem point_on_section [IsSeparated π] (sq : IsPullback b p π a)
    (s : S ⟶ X) (hs : s ≫ π = 𝟙 _)
    (t : Spec (.of K) ⟶ Y) (ht : t ≫ p = 𝟙 _) (hb : t ≫ b = a ≫ s)
    (y : Y) (hy : s (π (b y)) = b y) : t default = y := by
  have : IsClosedImmersion (s ≫ π) := by rw [hs]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s π
  let m := Y.fromSpecResidueField y
  have mem : Set.range (m ≫ b) ⊆ Set.range s := by
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Hom.comp_apply]
    simpa only [m, Scheme.fromSpecResidueField_apply] using
      (show b y ∈ Set.range s from ⟨_,hy⟩)
  let r := IsClosedImmersion.liftOfReduced s (m ≫ b) mem
  have hr : r ≫ s = m ≫ b := IsClosedImmersion.liftOfReduced_fac _ _ mem
  have eq : r = m ≫ p ≫ a := by
    calc
      r = (r ≫ s) ≫ π := by rw [Category.assoc, hs, Category.comp_id]
      _ = m ≫ p ≫ a := by rw [hr, Category.assoc, sq.w]
  have fac : (m ≫ p) ≫ t = m := by
    apply sq.hom_ext
    · rw [Category.assoc, hb, ← Category.assoc (m ≫ p), Category.assoc m p a, ← eq, hr]
    · rw [Category.assoc, ht, Category.comp_id]
  have h := congrArg (fun z : Spec (Y.residueField y) ⟶ Y => z default) fac
  simpa only [m, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply,
    Subsingleton.elim (p y) default] using h

/-- The labels of disjoint sections exhausting the relative singular locus
are in bijection with the nodes on every field fibre. -/
theorem node_bijection [IsSeparated π] [LocallyOfFinitePresentation π]
    [LocallyOfFinitePresentation p] [Flat π] (sq : IsPullback b p π a)
    {E : Type} (s : E → (S ⟶ X)) («over» : ∀ e, s e ≫ π = 𝟙 _)
    (singular : ∀ e (z : S), s e z ∉ π.smoothLocus)
    (exhaust : ∀ x, x ∉ π.smoothLocus → ∃! e, s e (π x) = x) :
    Nonempty (E ≃ FibreNodes p) := by
  let t (e : E) := sq.lift (a ≫ s e) (𝟙 _) (by
    rw [Category.assoc, «over», Category.comp_id, Category.id_comp])
  have hb (e) : t e ≫ b = a ≫ s e := sq.lift_fst ..
  have ht (e) : t e ≫ p = 𝟙 _ := sq.lift_snd ..
  have val (e) : b (t e default) = s e (a default) :=
    congrArg (fun z : Spec (.of K) ⟶ X => z default) (hb e)
  have bad (y : Y) : ¬ (p.stalkMap y).hom.FormallySmooth ↔ b y ∉ π.smoothLocus := by
    rw [← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq
      (Or.inl (inferInstanceAs (Flat π)))]
    rfl
  let w (e : E) : FibreNodes p :=
    ⟨t e default, (bad _).mpr (by rw [val]; exact singular _ _)⟩
  have hits (e : E) : s e (π (b (w e).val)) = b (w e).val := by
    change s e (π (b (t e default))) = b (t e default)
    have fixed : π (s e (a default)) = a default :=
      congrArg (fun z : S ⟶ S => z (a default)) («over» e)
    rw [val, fixed]
  refine ⟨Equiv.ofBijective w ⟨?_, ?_⟩⟩
  · intro i j hij
    apply (exhaust _ ((bad _).mp (w j).property)).unique
    · rw [← hij]
      exact hits i
    · exact hits j
  · intro y
    obtain ⟨i, hi, _⟩ := exhaust _ ((bad _).mp y.property)
    exact ⟨i, Subtype.ext (point_on_section sq (s i) («over» i) (t i) (ht i) (hb i) y.val hi)⟩

end Nodes

section Components

variable {g n : ℕ} {G : DeltaGN.StableGraph g n} {K : Type} [Field K]
  {X : Scheme.{0}} {f : X ⟶ Spec (.of K)}

/-- For the genus computation only the normalized components and their
weights matter. There is no genus assumption on the original curve. -/
def GraphIdentification (G : DeltaGN.StableGraph g n) (f : X ⟶ Spec (.of K)) : Prop :=
  ∃ (L : IsLocallyNoetherian X)
    (v : G.graph.Vertex ≃ ↥(irreducibleComponents
      (X.normalizationScheme (@finite_irreducibleComponents_of_isCompact X L)))),
    ∀ i, SplitFibre.componentGenus f L (v i) = G.graph.weight i

theorem GraphIdentification.of_numbering {m k : ℕ} {marks : Fin m → X} {selected : Fin k → X}
    (F : FibreNumbering f marks selected) (v : G.graph.Vertex ≃ Fin F.vertexCount)
    (hw : ∀ i, F.weight (v i) = G.graph.weight i) : GraphIdentification G f :=
  ⟨F.locallyNoetherian, v.trans F.vertices, hw⟩

/-- Number the vertices and edges by the supplied graph and choose the
two flags at each actual node. The endpoints need no chosen orientation. -/
theorem GraphIdentification.genus_eq [IsAlgClosed K] [IsProper f] [IsIso f.appTop]
    (H : GraphIdentification G f) (hn : IsAtWorstNodalOfRelativeDimensionOne f)
    (e : G.graph.Edge ≃ FibreNodes f) : genus f = g := by
  classical
  obtain ⟨L,v,hw⟩ := H
  letI := L
  letI : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) := inferInstance
  have facts := topologicalKrullDim_eq_one_and_hasAtWorstNodalSingularities_of_isAtWorstNodal
    K f hn ((ConcreteCategory.isIso_iff_bijective _).mp (inferInstanceAs (IsIso f.appTop)))
  letI : X.Over (Spec (.of K)) := ⟨f⟩
  letI : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType f)
  let hX := finite_irreducibleComponents_of_isCompact X
  let ν := X.normalization hX
  have two (q : FibreNodes f) : Set.encard {z | ν z = q.val} = (2 : ℕ) := by
    have node := (facts.2 q.val (closed_node f hn q)).resolve_left
      (fun hs => q.property (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f q.val hs))
    exact encard_normalizationFiber_eq_two_of_isNode facts.1 hX q.val node
  let flags (i : G.graph.Edge) : Fin 2 ≃ {z : X.normalizationScheme hX // ν z = (e i).val} := by
    let Z : Set (X.normalizationScheme hX) := {z | ν z = (e i).val}
    have hZ : Z.encard = (2 : ℕ) := two (e i)
    letI := (Set.finite_of_encard_eq_coe hZ).fintype
    exact (Fintype.equivFinOfCardEq (ENat.natCast_inj.mp
      ((Set.coe_fintypeCard Z).trans hZ))).symm
  let F : SplitFibre f :=
    { locallyNoetherian := L
      vertexCount := G.graph.vertexCount
      edgeCount := G.graph.edgeCount
      vertices := v
      nodes := e
      flags := flags }
  have calcGenus := F.graph_hasGenus_of_nodal facts.1 hn facts.2
  change genus f + G.graph.vertexCount =
    (∑ i, SplitFibre.componentGenus f L (v i)) + G.graph.edgeCount + 1 at calcGenus
  have total : (∑ i, SplitFibre.componentGenus f L (v i)) = ∑ i, G.graph.weight i :=
    Finset.sum_congr rfl fun i _ => hw i
  rw [total] at calcGenus
  have given := G.genus_eq
  unfold WeightedGraph.HasGenus at given
  exact Nat.add_right_cancel (calcGenus.trans given.symm)

end Components

section ResidueFields

variable {X S : Scheme.{0}} {g n : ℕ} {G : DeltaGN.StableGraph g n}

/-- The chosen algebraically closed point over a scheme point. -/
def geometricPoint (s : S) : Spec (.of (AlgebraicClosure (S.residueField s))) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
    (AlgebraicClosure (S.residueField s)))) ≫ S.fromSpecResidueField s

/-- Scalar extension of the residue-field fibre is the geometric fibre.
Use invariance of the genus under field extension in the reverse direction. -/
theorem genus_residue_eq_geometric (π : X ⟶ S) [IsProper π] (s : S) :
    genus (π.fiberToSpecResidueField s) = genus (pullback.snd π (geometricPoint s)) := by
  let K := S.residueField s
  let L := AlgebraicClosure K
  let a := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let q := pullback.fst π (geometricPoint s)
  let p := pullback.snd π (geometricPoint s)
  have sq : IsPullback q p π (a ≫ S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback π (geometricPoint s)
  have base : IsPullback (π.fiberι s) (π.fiberToSpecResidueField s) π
      (S.fromSpecResidueField s) := IsPullback.of_hasPullback π _
  let l : pullback π (geometricPoint s) ⟶ π.fiber s :=
    pullback.lift q (p ≫ a) (by rw [sq.w, Category.assoc])
  have left : IsPullback l p (π.fiberToSpecResidueField s) a := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) base
    convert sq using 1
    exact pullback.lift_fst _ _ _
  letI : IsProper (π.fiberToSpecResidueField s) :=
    MorphismProperty.of_isPullback base (inferInstanceAs (IsProper π))
  exact (genus_baseChange K L l p (π.fiberToSpecResidueField s) left).symm

end ResidueFields

variable {B : BigFppfSite.{0}} {hZ : B.Contains integerBase}
    {hC : B.Contains (Spec (CommRingCat.of ℂ))} {g n : ℕ}
    {G : DeltaGN.StableGraph g n} {P : VertexModels B hZ hC G}
    (Q : PinchingData P)

/-- Nothing about the node count is assumed. The only matching required
is between the normalized components of each geometric fibre and the
weighted vertices of the input graph. -/
def GeometricGraph : Prop :=
  ∀ s : P.product, GraphIdentification G (pullback.snd (P.family Q.affine) (geometricPoint s))

theorem geometricGraph_of_field_points
    (matchComponents : ∀ (K : Type) [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ P.product),
      GraphIdentification G (pullback.snd (P.family Q.affine) a)) : Q.GeometricGraph :=
  fun s => matchComponents _ (geometricPoint s)

/-- The node bijection is valid even at non-geometric field points. -/
theorem nodes_over_field {K : Type} [Field K] (a : Spec (.of K) ⟶ P.product) :
    Nonempty (G.graph.Edge ≃ FibreNodes (pullback.snd (P.family Q.affine) a)) := by
  let π := P.family Q.affine
  letI : IsProper π := Q.proper
  letI : Flat π := flat Q.nodal.1.1
  letI : LocallyOfFinitePresentation π := locallyOfFinitePresentation Q.nodal.1.1
  exact node_bijection (IsPullback.of_hasPullback π a)
    (P.components.node Q.affine) (P.components.node_over Q.affine) Q.singular
    (fun _ hx => P.components.singular_is_node Q.affine P.smooth hx)

/-- Compute the genus on an arbitrary algebraically closed fibre whose
components have been identified. Properness and connectedness of the
pinching give the global-functions hypothesis of the normalization sequence. -/
theorem geometric_genus {K : Type} [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ P.product)
    (H : GraphIdentification G (pullback.snd (P.family Q.affine) a)) :
    genus (pullback.snd (P.family Q.affine) a) = g := by
  let π := P.family Q.affine
  let p := pullback.snd π a
  letI : IsProper π := Q.proper
  letI : GeometricallyConnected π := P.family_connected Q.affine
  letI : IsIso p.c :=
    (Stacks.AlgebraicGeometry.NodalFamilyCohomology.isIso_c_and_isIso_c_of_isPullback_of_isAtWorstNodal
      π Q.nodal).2 (IsPullback.of_hasPullback π a)
  letI : IsIso p.appTop := PowerSeriesFamily.isIso_appTop_of_isIso_c p
  have hn : IsAtWorstNodalOfRelativeDimensionOne p :=
    IsAtWorstNodalOfRelativeDimensionOne.of_isPullback (IsPullback.of_hasPullback π a) Q.nodal
  obtain ⟨e⟩ := Q.nodes_over_field a
  exact GraphIdentification.genus_eq (f := p) H hn e

/-- The residue-field genus hypothesis of the pointed comparison follows
from matching the normalized components alone. -/
theorem genus_of_geometricGraph (H : Q.GeometricGraph) (s : P.product) :
    genus ((P.family Q.affine).fiberToSpecResidueField s) = g := by
  letI : IsProper (P.family Q.affine) := Q.proper
  exact (genus_residue_eq_geometric (P.family Q.affine) s).trans
    (Q.geometric_genus (geometricPoint s) (H s))

theorem fibreGenus_of_geometricGraph (H : Q.GeometricGraph) :
    CurveFamily.HasFieldPointFibreGenus B hZ Q.pointed.curve g :=
  Q.fibreGenus (Q.genus_of_geometricGraph H)

end Moduli.Curves.PointedBoundary.VertexModels.PinchingData
end
