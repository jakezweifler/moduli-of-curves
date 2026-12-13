module

public import Moduli.Geometry.ClutchingCover
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.ResidueField
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed

/-!
# Products of the smooth charts at vertices

Over a separably closed field, a tuple of points of schemes has a nonempty
irreducible space of simultaneous lifts to the scheme product. Fixing the
points in every factor but one also gives an open projection to that factor.
Neither statement requires closed points or a choice of a common field of
definition. Both use products of the residue spectra.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Moduli.CGP.DeltaGN.SmoothStrata.ProductChart

variable {K : Type} [Field K] {I : Type} (X : I → Scheme.{0})
  (f : ∀ i, X i ⟶ Spec (.of K)) (R : ∀ i, X i → X i → Prop)

/-- Only the coordinate space of the presentation enters the product argument. -/
abbrev charts (i : I) : ParameterChart where
  Point := X i
  arrow := R i

/-- A finite set of fixed coordinates, represented on an irreducible
scheme. For the image calculation, lifts of residue-field points suffice. -/
private structure Fixed (a : ∀ i, X i) (s : Finset I) where
  Z : Scheme.{0}
  irr : IrreducibleSpace Z
  base : Z ⟶ Spec (.of K)
  leg : ∀ i, i ∈ s → (Z ⟶ X i)
  «over» : ∀ i h, leg i h ≫ f i = base
  value : ∀ i h (z : Z), leg i h z = a i
  lift : ∀ {Y : Scheme.{0}} (y : Y) (b : Y ⟶ Spec (.of K))
      (u : ∀ i, Y ⟶ X i), (∀ i, u i ≫ f i = b) → (∀ i ∈ s, u i y = a i) →
    ∃ w : Spec (Y.residueField y) ⟶ Z,
      w ≫ base = Y.fromSpecResidueField y ≫ b ∧
      ∀ i h, w ≫ leg i h = Y.fromSpecResidueField y ≫ u i

private theorem map_residue {Y V : Scheme.{0}} (y : Y) (u : Y ⟶ V) (x : V)
    (e : u y = x) :
    ∃ w : Spec (Y.residueField y) ⟶ Spec (V.residueField x),
      w ≫ V.fromSpecResidueField x = Y.fromSpecResidueField y ≫ u := by
  subst x
  exact ⟨_, u.SpecMap_residueFieldMap_fromSpecResidueField y⟩

private theorem insert_fixed [IsSepClosed K] [DecidableEq I] (a : ∀ i, X i)
    (s : Finset I) (i : I) (D : Fixed X f a s) :
    Nonempty (Fixed X f a (insert i s)) := by
  let r := (X i).fromSpecResidueField (a i)
  let g := r ≫ f i
  let _ : IrreducibleSpace D.Z := D.irr
  let _ : GeometricallyIrreducible g :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed K _ g
  let Z := pullback g D.base
  let p := pullback.fst g D.base
  let q := pullback.snd g D.base
  let L (j : I) (h : j ∈ insert i s) : Z ⟶ X j :=
    if e : j = i then p ≫ r ≫ eqToHom (congrArg X e.symm)
    else q ≫ D.leg j ((Finset.mem_insert.mp h).resolve_left e)
  have L₀ (h : i ∈ insert i s) : L i h = p ≫ r := by simp [L]
  have L₁ (j) (h : j ∈ insert i s) (e : j ≠ i) :
      L j h = q ≫ D.leg j ((Finset.mem_insert.mp h).resolve_left e) := by
    simp [L,e]
  refine ⟨⟨Z, inferInstanceAs (IrreducibleSpace ↥(pullback g D.base)), q ≫ D.base,
    L, ?_, ?_, ?_⟩⟩
  · intro j h
    by_cases e : j = i
    · subst j
      rw [L₀ h, Category.assoc]
      exact pullback.condition
    · rw [L₁ j h e, Category.assoc, D.over]
  · intro j h z
    by_cases e : j = i
    · subst j
      rw [L₀ h, Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply ..
    · rw [L₁ j h e, Scheme.Hom.comp_apply]
      exact D.value ..
  · intro Y y b u ub fixed
    obtain ⟨w,wb,wl⟩ := D.lift y b u ub (fun j hj => fixed j (Finset.mem_insert_of_mem hj))
    obtain ⟨v,hv⟩ := map_residue y (u i) (a i) (fixed i (Finset.mem_insert_self ..))
    have c : v ≫ g = w ≫ D.base := by
      change v ≫ (X i).fromSpecResidueField (a i) ≫ f i = _
      rw [← Category.assoc, hv, Category.assoc, ub, wb]
    let t := pullback.lift v w c
    have tp : t ≫ p = v := pullback.lift_fst ..
    have tq : t ≫ q = w := pullback.lift_snd ..
    refine ⟨t, by rw [← Category.assoc, tq, wb], fun j hj => ?_⟩
    by_cases e : j = i
    · subst j
      rw [L₀ hj, ← Category.assoc, tp]
      exact hv
    · rw [L₁ j hj e, ← Category.assoc, tq, wl]

private theorem fixed_exists [IsSepClosed K] (a : ∀ i, X i) (s : Finset I) :
    Nonempty (Fixed X f a s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨Spec (.of K), inferInstanceAs (IrreducibleSpace ↥(Spec (.of K))), 𝟙 _,
      fun i h => (Finset.notMem_empty i h).elim,
      fun i h => (Finset.notMem_empty i h).elim,
      fun i h => (Finset.notMem_empty i h).elim, ?_⟩⟩
    intro Y y b u _ _
    exact ⟨Y.fromSpecResidueField y ≫ b, Category.comp_id _,
      fun i h => (Finset.notMem_empty i h).elim⟩
  | insert i s _ ih =>
    obtain ⟨D⟩ := ih
    exact insert_fixed X f a s i D

variable [Finite I]

/-- Scheme product over the common ground field. -/
abbrev T := widePullback (Spec (.of K)) X f

def coord (z : T X f) : Choices (charts X R) := fun i => WidePullback.π f i z

private theorem lift_point {Z : Scheme.{0}} (b : Z ⟶ Spec (.of K))
    (v : ∀ i, Z ⟶ X i) («over» : ∀ i, v i ≫ f i = b) (x : T X f)
    (w : Spec ((T X f).residueField x) ⟶ Z)
    (wb : w ≫ b = (T X f).fromSpecResidueField x ≫ WidePullback.base f)
    (wv : ∀ i, w ≫ v i = (T X f).fromSpecResidueField x ≫ WidePullback.π f i) :
    WidePullback.lift (arrows := f) b v «over» (w default) = x := by
  have eq : w ≫ WidePullback.lift (arrows := f) b v «over» = (T X f).fromSpecResidueField x := by
    apply WidePullback.hom_ext
    · intro i
      rw [Category.assoc, WidePullback.lift_π, wv]
    · rw [Category.assoc, WidePullback.lift_base, wb]
  rw [← Scheme.Hom.comp_apply, eq, Scheme.fromSpecResidueField_apply]

variable [IsSepClosed K]

/-- The entire fibre, including all possible relations among the residue
fields at the different vertices, is irreducible. -/
theorem irreducible (a : Choices (charts X R)) :
    IsIrreducible {z | coord X f R z = a} := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨D⟩ := fixed_exists X f a Finset.univ
  let _ : IrreducibleSpace D.Z := D.irr
  let v := fun i => D.leg i (Finset.mem_univ i)
  let F : D.Z ⟶ T X f := WidePullback.lift D.base v (fun i => D.over i _)
  have proj (i : I) : F ≫ WidePullback.π f i = v i := WidePullback.lift_π ..
  have range : {z | coord X f R z = a} = F '' (Set.univ : Set D.Z) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w,wb,wv⟩ := D.lift z (WidePullback.base f) (WidePullback.π f)
        (WidePullback.π_arrow f) (fun i _ => congrFun hz i)
      exact ⟨w default, trivial, lift_point X f D.base v (fun i => D.over i _) z w wb
        (fun i => wv i _)⟩
    · rintro ⟨y,_,rfl⟩
      show coord X f R (F y) = a
      funext i
      change WidePullback.π f i (F y) = a i
      rw [← Scheme.Hom.comp_apply, proj]
      exact D.value i _ y
  rw [range]
  exact (IrreducibleSpace.isIrreducible_univ D.Z).image F F.continuous.continuousOn

theorem onto : Function.Surjective (coord X f R) := fun a => (irreducible X f R a).nonempty

theorem fibres (a : Choices (charts X R)) :
    _root_.IsPreconnected {z | coord X f R z = a} :=
  (irreducible X f R a).isConnected.2

/-- Hold all but one coordinate fixed. The locus with these fixed
coordinates is the image of a base change of a scheme over a field.
The remaining projection from that base change is open. -/
theorem slices : SliceOpen (coord X f R) := by
  classical
  let _ := Fintype.ofFinite I
  intro U hU i a
  let s := Finset.univ.erase i
  obtain ⟨D⟩ := fixed_exists X f a s
  let Z := pullback (f i) D.base
  let p := pullback.fst (f i) D.base
  let q := pullback.snd (f i) D.base
  have hs (j) (e : j ≠ i) : j ∈ s := Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩
  let L (j : I) : Z ⟶ X j :=
    if e : j = i then p ≫ eqToHom (congrArg X e.symm) else q ≫ D.leg j (hs j e)
  have L₀ : L i = p := by simp [L]
  have L₁ (j) (e : j ≠ i) : L j = q ≫ D.leg j (hs j e) := by simp [L,e]
  have «over» (j) : L j ≫ f j = q ≫ D.base := by
    by_cases e : j = i
    · subst j
      rw [L₀]
      exact pullback.condition
    · rw [L₁ j e, Category.assoc, D.over]
  let F : Z ⟶ T X f := WidePullback.lift (q ≫ D.base) L «over»
  have proj (j) : F ≫ WidePullback.π f j = L j := WidePullback.lift_π ..
  have coords (z : Z) : coord X f R (F z) = Function.update a i (p z) := by
    funext j
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      change WidePullback.π f i (F z) = _
      rw [← Scheme.Hom.comp_apply, proj, L₀]
    · rw [Function.update_of_ne e]
      change WidePullback.π f j (F z) = _
      rw [← Scheme.Hom.comp_apply, proj, L₁ j e, Scheme.Hom.comp_apply]
      exact D.value ..
  have range : {x : (charts X R i).Point | Function.update a i x ∈ coord X f R '' U} =
      p '' (F ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨y,hy,eq⟩
      have fixed (j) (hj : j ∈ s) : WidePullback.π f j y = a j :=
        (congrFun eq j).trans (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)
      obtain ⟨w,wb,wl⟩ := D.lift y (WidePullback.base f) (WidePullback.π f)
        (WidePullback.π_arrow f) fixed
      let r := (T X f).fromSpecResidueField y
      have c : (r ≫ WidePullback.π f i) ≫ f i = w ≫ D.base := by
        rw [Category.assoc, WidePullback.π_arrow, wb]
      let t := pullback.lift _ _ c
      have tp : t ≫ p = r ≫ WidePullback.π f i := pullback.lift_fst ..
      have tq : t ≫ q = w := pullback.lift_snd ..
      have tb : t ≫ q ≫ D.base = r ≫ WidePullback.base f := by
        rw [← Category.assoc, tq]
        exact wb
      have tl (j) : t ≫ L j = r ≫ WidePullback.π f j := by
        by_cases e : j = i
        · subst j
          rw [L₀, tp]
        · rw [L₁ j e, ← Category.assoc, tq]
          exact wl j _
      have hit : F (t default) = y := lift_point X f _ L «over» y t tb tl
      refine ⟨t default, show F (t default) ∈ U from hit.symm ▸ hy, ?_⟩
      have ex := congrFun ((coords (t default)).symm.trans ((congrArg (coord X f R) hit).trans eq)) i
      simpa only [Function.update_self] using ex
    · rintro ⟨z,hz,rfl⟩
      exact ⟨F z,hz,coords z⟩
  rw [range]
  exact p.isOpenMap _ (hU.preimage F.continuous)

/-- Overlap charts for the vertex families. Identities are given as
sections of both source and target, over the common base. -/
structure Arrows where
  A : I → Scheme.{0}
  src : ∀ i, A i ⟶ X i
  dst : ∀ i, A i ⟶ X i
  «over» : ∀ i, dst i ≫ f i = src i ≫ f i
  id : ∀ i, X i ⟶ A i
  id_src : ∀ i, id i ≫ src i = 𝟙 (X i)
  id_dst : ∀ i, id i ≫ dst i = 𝟙 (X i)
  lift : ∀ i (x y : X i), R i x y → ∃ z : A i, src i z = x ∧ dst i z = y

namespace Arrows

variable {X f R} (D : Arrows X f R)

abbrev base (i : I) := D.src i ≫ f i

/-- One simultaneous change of markings and identifications on components. -/
abbrev space := T D.A D.base

def source : D.space ⟶ T X f :=
  WidePullback.lift (WidePullback.base D.base)
    (fun i => WidePullback.π D.base i ≫ D.src i)
    (fun i => by rw [Category.assoc]; exact WidePullback.π_arrow D.base i)

def target : D.space ⟶ T X f :=
  WidePullback.lift (WidePullback.base D.base)
    (fun i => WidePullback.π D.base i ≫ D.dst i)
    (fun i => by rw [Category.assoc, D.over]; exact WidePullback.π_arrow D.base i)

omit [IsSepClosed K] in
@[reassoc (attr := simp)]
theorem source_π (i : I) :
    D.source ≫ WidePullback.π f i = WidePullback.π D.base i ≫ D.src i :=
  WidePullback.lift_π ..

omit [IsSepClosed K] in
@[reassoc (attr := simp)]
theorem target_π (i : I) :
    D.target ≫ WidePullback.π f i = WidePullback.π D.base i ≫ D.dst i :=
  WidePullback.lift_π ..

/-- Identities lift the entire product chart, preserving the particular
residue-field relations at each point of the source. -/
def identity : T X f ⟶ D.space :=
  WidePullback.lift (WidePullback.base f)
    (fun i => WidePullback.π f i ≫ D.id i)
    (fun i => by
      rw [Category.assoc, base, ← Category.assoc (D.id i), D.id_src, Category.id_comp]
      exact WidePullback.π_arrow f i)

omit [IsSepClosed K] in
@[reassoc (attr := simp)]
theorem identity_π (i : I) :
    D.identity ≫ WidePullback.π D.base i = WidePullback.π f i ≫ D.id i :=
  WidePullback.lift_π ..

omit [IsSepClosed K] in
@[reassoc (attr := simp)]
theorem identity_source : D.identity ≫ D.source = 𝟙 (T X f) := by
  apply WidePullback.hom_ext
  · intro i
    rw [Category.assoc, D.source_π, ← Category.assoc, D.identity_π,
      Category.assoc, D.id_src, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, source, WidePullback.lift_base, identity,
      WidePullback.lift_base, Category.id_comp]

omit [IsSepClosed K] in
@[reassoc (attr := simp)]
theorem identity_target : D.identity ≫ D.target = 𝟙 (T X f) := by
  apply WidePullback.hom_ext
  · intro i
    rw [Category.assoc, D.target_π, ← Category.assoc, D.identity_π,
      Category.assoc, D.id_dst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, target, WidePullback.lift_base, identity,
      WidePullback.lift_base, Category.id_comp]

/-- A tuple of pointwise arrows lifts to a point of the product of
overlap charts. No common extension field needs to be specified. -/
theorem simultaneous (a b : Choices (charts X R))
    (h : ∀ j, ∃ z : D.A j, D.src j z = a j ∧ D.dst j z = b j) :
    ∃ z : D.space, coord X f R (D.source z) = a ∧ coord X f R (D.target z) = b := by
  choose u hu hv using h
  obtain ⟨z, hz⟩ := onto D.A D.base (fun _ _ _ => True) u
  have ez (i : I) : WidePullback.π D.base i z = u i := congrFun hz i
  refine ⟨z, ?_, ?_⟩
  · funext j
    change WidePullback.π f j (D.source z) = a j
    rw [← Scheme.Hom.comp_apply, D.source_π, Scheme.Hom.comp_apply, ez, hu]
  · funext j
    change WidePullback.π f j (D.target z) = b j
    rw [← Scheme.Hom.comp_apply, D.target_π, Scheme.Hom.comp_apply, ez, hv]

/-- Fill in identity arrows away from the changed vertex. -/
theorem change (i : I) (a b : Choices (charts X R)) (v : Vary i a b)
    (h : R i (a i) (b i)) :
    ∃ z : D.space, coord X f R (D.source z) = a ∧ coord X f R (D.target z) = b := by
  apply D.simultaneous
  intro j
  by_cases e : j = i
  · subst j
    exact D.lift i _ _ h
  · rw [← v j e]
    refine ⟨D.id j (a j), ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, D.id_src]
      rfl
    · rw [← Scheme.Hom.comp_apply, D.id_dst]
      rfl

end Arrows

end Moduli.CGP.DeltaGN.SmoothStrata.ProductChart
end
