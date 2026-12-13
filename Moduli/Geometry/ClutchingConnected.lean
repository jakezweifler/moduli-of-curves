module

public import Moduli.Geometry.ClutchingFamily
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Connectedness after clutching

For any change of base, the images of the vertex families still cover the
pinched family. The two images incident to any edge meet along its node
section. Consequently, if every base-changed vertex family is connected,
the pinched family is connected. Applying this to every field-valued point
proves geometric connectedness of the fibres.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Moduli.CGP

namespace Moduli.Curves.Clutching.Components

variable {g n : ℕ} {G : DeltaGN.StableGraph g n} {S T : Scheme.{0}}
  {D : Components G S} (h : D.AffinePairs) (b : T ⟶ S)

/-- The map from a base-changed vertex family to the base-changed gluing. -/
def componentOver (v : G.graph.Vertex) :
    pullback (D.π v) b ⟶ pullback (D.toBase h) b :=
  pullback.lift (pullback.fst _ _ ≫ D.component h v) (pullback.snd _ _)
    (by rw [Category.assoc, D.component_over, pullback.condition])

/-- The base change of the section indexed by an edge. -/
def nodeOver (e : G.graph.Edge) : T ⟶ pullback (D.toBase h) b :=
  pullback.lift (b ≫ D.node h e) (𝟙 T)
    (by rw [Category.assoc, D.node_over, Category.comp_id, Category.id_comp])

/-- A marked point on a vertex family after base change. -/
def slotOver (D : Components G S) (b : T ⟶ S) (i : G.Slot) :
    T ⟶ pullback (D.π i.1) b :=
  pullback.lift (b ≫ D.mark i.1 i.2) (𝟙 T)
    (by rw [Category.assoc, D.over, Category.comp_id, Category.id_comp])

@[reassoc] theorem flag_componentOver (e : G.graph.Edge) (k : Fin 2) :
    D.slotOver b (G.flagSlot e k) ≫ D.componentOver h b (G.flagSlot e k).1 =
      D.nodeOver h b e := by
  apply pullback.hom_ext
  · rw [Category.assoc, componentOver, pullback.lift_fst, slotOver, pullback.lift_fst_assoc,
      nodeOver, pullback.lift_fst, Category.assoc]
    refine congrArg (fun f => b ≫ f) ?_
    rw [component, ← Category.assoc]
    exact D.flag_node h e k
  · rw [Category.assoc, componentOver, pullback.lift_snd, slotOver, pullback.lift_snd,
      nodeOver, pullback.lift_snd]

/-- The vertex maps jointly cover the pinching. -/
theorem exists_component (x : D.curve h) :
    ∃ (v : G.graph.Vertex) (y : D.X v), D.component h v y = x := by
  obtain ⟨p, rfl⟩ := (D.pinch h).glue_surjective.surj x
  obtain ⟨⟨v, y⟩, rfl⟩ := (sigmaMk D.X).surjective p
  rw [sigmaMk_mk]
  exact ⟨v, y, rfl⟩

/-- Joint surjectivity persists after any base change. We lift a point in the
pullback over the glued curve first, retaining the residue-field data. -/
theorem exists_componentOver (x : ↥(pullback (D.toBase h) b)) :
    ∃ (v : G.graph.Vertex) (y : ↥(pullback (D.π v) b)), D.componentOver h b v y = x := by
  let p := pullback.fst (D.toBase h) b
  let q := pullback.snd (D.toBase h) b
  obtain ⟨v, y, hy⟩ := D.exists_component h (p x)
  let a := pullback.fst (D.component h v) p
  let c := pullback.snd (D.component h v) p
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := D.component h v) (g := p) y x hy
  have hc : a ≫ D.component h v = c ≫ p := pullback.condition
  have hp : p ≫ D.toBase h = q ≫ b := pullback.condition
  let u : pullback (D.component h v) p ⟶ pullback (D.π v) b :=
    pullback.lift a (c ≫ q) (by
      rw [← D.component_over h v, ← Category.assoc, hc, Category.assoc, hp, Category.assoc])
  have hu : u ≫ D.componentOver h b v = c := by
    dsimp only [u]
    apply pullback.hom_ext
    · rw [Category.assoc, componentOver, pullback.lift_fst, pullback.lift_fst_assoc]
      exact hc
    · rw [Category.assoc, componentOver, pullback.lift_snd, pullback.lift_snd]
  refine ⟨v, u z, ?_⟩
  rw [← Scheme.Hom.comp_apply, hu]
  exact hz

/-- Connected vertex families glue to a connected family, also after any
change of base for which the vertex families are connected. -/
theorem connected_baseChange
    (hconn : ∀ v, ConnectedSpace ↥(pullback (D.π v) b)) :
    ConnectedSpace ↥(pullback (D.toBase h) b) := by
  let v₀ : G.graph.Vertex := ⟨0, G.nonempty_vertices⟩
  let x (v : G.graph.Vertex) : ↥(pullback (D.π v) b) := Classical.choice inferInstance
  let t := pullback.snd (D.π v₀) b (x v₀)
  let C (v : G.graph.Vertex) := connectedComponent (D.componentOver h b v (x v))
  have same (v : G.graph.Vertex) (y : ↥(pullback (D.π v) b)) :
      C v = connectedComponent (D.componentOver h b v y) := by
    apply connectedComponent_eq
    exact (isPreconnected_range (D.componentOver h b v).continuous).subset_connectedComponent
      ⟨x v, rfl⟩ ⟨y, rfl⟩
  have branch (e : G.graph.Edge) (k : Fin 2) :
      C (G.flagSlot e k).1 = connectedComponent (D.nodeOver h b e t) := by
    rw [same _ (D.slotOver b (G.flagSlot e k) t), ← Scheme.Hom.comp_apply,
      D.flag_componentOver]
  have path (v w : G.graph.Vertex) : C v = C w := by
    refine Relation.EqvGen.rec (motive := fun i j _ => C i = C j)
      ?_ (fun _ => rfl) (fun _ _ _ a => a.symm)
      (fun _ _ _ _ _ a b => a.trans b) (G.connected v w)
    rintro _ _ ⟨e, _, rfl, rfl⟩
    exact (branch e 0).trans (branch e 1).symm
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨D.componentOver h b v₀ (x v₀), Set.eq_univ_of_forall fun z => ?_⟩
  obtain ⟨v, y, rfl⟩ := D.exists_componentOver h b z
  change D.componentOver h b v y ∈ C v₀
  rw [path v₀ v, same v y]
  exact mem_connectedComponent

/-- In particular, gluing connected curves over a field produces a connected curve. -/
theorem connected (hconn : ∀ v, ConnectedSpace (D.X v)) : ConnectedSpace (D.curve h) := by
  apply (Scheme.Hom.homeomorph (pullback.fst (D.toBase h) (𝟙 S))).connectedSpace_iff.mp
  apply D.connected_baseChange h
  intro v
  exact (Scheme.Hom.homeomorph (pullback.fst (D.π v) (𝟙 S))).connectedSpace_iff.mpr (hconn v)

/-- Clutching families with geometrically connected fibres preserves that property. -/
theorem geometricallyConnected_toBase
    (hconn : ∀ v, GeometricallyConnected (D.π v)) :
    GeometricallyConnected (D.toBase h) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ b => ?_⟩
  exact D.connected_baseChange h b (fun v =>
    GeometricallyConnected.geometrically_connectedSpace (f := D.π v)
      b _ _ (.of_hasPullback _ _))

end Moduli.Curves.Clutching.Components
end
