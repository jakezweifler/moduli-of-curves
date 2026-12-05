module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.Coequalizers
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Topology.Connected.TotallyDisconnected
public import StacksFrontier.AlgebraicGeometry.Etale.NormalCrossings.Defs
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.EtaleBaseChange
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian

/-!
# The symmetric boundary complex

Following Chan–Galatius–Payne, *Tropical curves, graph complexes, and top weight
cohomology of* ℳ_g, sections 3.2 and 5.2, use all injections of finite label sets.
A set of `n` labels indexes simplices of dimension `n - 1`, with the empty
set indexing the augmentation.

On a scheme chart, form the fibre powers of the normalization of the divisor
over the ambient scheme, remove the diagonals, and take connected components.
For a stack presented by an étale atlas of schemes, form the coequalizer of
the two maps from the overlap, as in CGP Lemma 5.4.

The geometric entry points are `Moduli.CGP.BoundaryComplex.ofDivisor` on schemes
and `Moduli.CGP.BoundaryComplex.ofEtaleGroupoid` on presented stacks. The
latter constructs the maps on the normalization by étale base change.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

@[expose] public noncomputable section

namespace Moduli.CGP

/-- The skeleton of finite sets and injections, including the empty set. -/
structure Labels where
  card : ℕ


/-- This is a typeclass, meaning we create (name not entered, but lean records it) of type SmallCategory Labels
    Where we then give the morphisms. Hom I J is defined as a type. id _ gets defined as being an elem of
    Hom I I etc...
-/
instance : SmallCategory Labels where
  Hom I J := Fin I.card ↪ Fin J.card
  id _ := Function.Embedding.refl _
  comp i j := i.trans j
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl


-- This is where Sym Delta Complexes are defined!!! Note that Type u is somehow the category of sets in u
/-- A symmetric Δ-complex in the augmented convention of CGP. -/
abbrev SymmetricDeltaComplex := Labelsᵒᵖ ⥤ Type u

namespace SymmetricDeltaComplex

/-- Families with `n` ordered labels. The level at zero is the augmentation. -/
abbrev level (K : SymmetricDeltaComplex.{u}) (n : ℕ) := K.obj (op ⟨n⟩)

/-- The type of ordinary `p`-simplices. -/
abbrev simplex (K : SymmetricDeltaComplex.{u}) (p : ℕ) := K.level (p + 1)

/-- Restrict a labeling along an arbitrary injection, including a permutation. -/
def restrict (K : SymmetricDeltaComplex.{u}) {m n : ℕ} (ι : Fin m ↪ Fin n) :
    K.level n → K.level m :=
  K.map (show (⟨m⟩ : Labels) ⟶ ⟨n⟩ from ι).op

@[simp] theorem restrict_id (K : SymmetricDeltaComplex.{u}) {n : ℕ} (x : K.level n) :
    K.restrict (Function.Embedding.refl _) x = x :=
  ConcreteCategory.congr_hom (K.map_id (op ⟨n⟩)) x

theorem restrict_trans (K : SymmetricDeltaComplex.{u}) {l m n : ℕ}
    (ι : Fin l ↪ Fin m) (κ : Fin m ↪ Fin n) (x : K.level n) :
    K.restrict (ι.trans κ) x = K.restrict ι (K.restrict κ x) :=
  ConcreteCategory.congr_hom (K.map_comp (show (⟨m⟩ : Labels) ⟶ ⟨n⟩ from κ).op
    (show (⟨l⟩ : Labels) ⟶ ⟨m⟩ from ι).op) x

/-- Forget the label `i`. On a vertex this lands in the augmentation. -/
def face (K : SymmetricDeltaComplex.{u}) {p : ℕ} (i : Fin (p + 1)) :
    K.simplex p → K.level p := K.restrict i.succAboveEmb

/-- Relabel by precomposing the list of branches with a permutation. -/
def relabel (K : SymmetricDeltaComplex.{u}) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    K.level n → K.level n := K.restrict σ.toEmbedding

end SymmetricDeltaComplex

namespace BoundaryComplex

variable {B X B' X' : Scheme.{u}}

/-- The scheme of `n` ordered lifts to `B` over a common base in `X`. -/
abbrev Power (ν : B ⟶ X) (n : ℕ) :=
  widePullback X (fun _ : Fin n => B) (fun _ => ν)

/-- The branch with label `i`. -/
abbrev coord (ν : B ⟶ X) {n : ℕ} (i : Fin n) : Power ν n ⟶ B :=
  WidePullback.π (fun _ : Fin n => ν) i

/-- The common base point of the ordered tuple. -/
abbrev base (ν : B ⟶ X) (n : ℕ) : Power ν n ⟶ X :=
  WidePullback.base (fun _ : Fin n => ν)

/-- A point of the fibre power is off the fat diagonal if its coordinate
morphisms on its residue field are pairwise distinct. Comparing just the
underlying points of `B` would lose residue-field information. -/
def OrderedBranches (ν : B ⟶ X) (n : ℕ) :=
  {x : Power ν n // Function.Injective
    (fun i : Fin n => (Power ν n).fromSpecResidueField x ≫ coord ν i)}

instance (ν : B ⟶ X) (n : ℕ) : TopologicalSpace (OrderedBranches ν n) :=
  instTopologicalSpaceSubtype

/-- Read two coordinates as a point of the relative fibre square. -/
def coordPair (ν : B ⟶ X) {n : ℕ} (i j : Fin n) : Power ν n ⟶ pullback ν ν :=
  pullback.lift (coord ν i) (coord ν j) (by simp [coord])

/-- A residue-field point whose image lies on a closed subscheme factors through it. -/
private theorem factors_through_closed {T Y Z : Scheme.{u}} (f : T ⟶ Y)
    (i : Z ⟶ Y) [IsClosedImmersion i] (x : T) (hx : f x ∈ Set.range i) :
    ∃ k : Spec (T.residueField x) ⟶ Z, k ≫ i = T.fromSpecResidueField x ≫ f := by
  let s := T.fromSpecResidueField x ≫ f
  let p := pullback.fst s i
  have : Surjective p := ⟨fun z => by
    change z ∈ Set.range (pullback.fst s i)
    rw [Scheme.Pullback.range_fst]
    simpa [s] using hx⟩
  have : IsIso p := isIso_of_isClosedImmersion_of_surjective p
  exact ⟨inv p ≫ pullback.snd s i, by
    rw [Category.assoc, ← pullback.condition]
    exact IsIso.inv_hom_id_assoc p s⟩

/-- The residue-field test is exactly the scheme-theoretic diagonal test. -/
theorem coords_eq_iff_on_diagonal (ν : B ⟶ X) [IsSeparated ν] {n : ℕ}
    (x : Power ν n) (i j : Fin n) :
    (Power ν n).fromSpecResidueField x ≫ coord ν i =
      (Power ν n).fromSpecResidueField x ≫ coord ν j ↔
    coordPair ν i j x ∈ Set.range (pullback.diagonal ν) := by
  let s := (Power ν n).fromSpecResidueField x
  constructor
  · intro h
    have e : (s ≫ coord ν i) ≫ pullback.diagonal ν = s ≫ coordPair ν i j := by
      apply pullback.hom_ext <;> simp [coordPair, s, h]
    refine ⟨(s ≫ coord ν i) default, ?_⟩
    simpa [s] using congrArg (fun k : Spec ((Power ν n).residueField x) ⟶ pullback ν ν =>
      k default) e
  · intro hx
    obtain ⟨k, hk⟩ := factors_through_closed (coordPair ν i j) (pullback.diagonal ν) x hx
    have e₁ := congrArg (fun t => t ≫ pullback.fst ν ν) hk
    have e₂ := congrArg (fun t => t ≫ pullback.snd ν ν) hk
    simp [coordPair] at e₁ e₂
    exact e₁.symm.trans e₂

/-- For a separated branch morphism the ordered-branch locus is open. -/
theorem isOpen_orderedBranches (ν : B ⟶ X) [IsSeparated ν] (n : ℕ) :
    IsOpen {x : Power ν n | Function.Injective (fun i : Fin n =>
      (Power ν n).fromSpecResidueField x ≫ coord ν i)} := by
  let pairs := {p : Fin n × Fin n // p.1 ≠ p.2}
  have e : {x : Power ν n | Function.Injective (fun i : Fin n =>
      (Power ν n).fromSpecResidueField x ≫ coord ν i)} =
      ⋂ p : pairs, (coordPair ν p.val.1 p.val.2) ⁻¹' (Set.range (pullback.diagonal ν))ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
    exact ⟨fun h p he => p.property (h ((coords_eq_iff_on_diagonal ν x _ _).mpr he)),
      fun h i j eij => by
        by_contra hij
        exact h ⟨(i, j), hij⟩ ((coords_eq_iff_on_diagonal ν x i j).mp eij)⟩
  rw [e]
  exact isOpen_iInter_of_finite fun p : pairs =>
    (pullback.diagonal ν).isClosedEmbedding.isClosed_range.isOpen_compl.preimage
      (coordPair ν p.val.1 p.val.2).continuous

/-- Select coordinates along an injection and send them to the target branch chart. -/
def powerMap {ν : B ⟶ X} {μ : B' ⟶ X'} {a : X ⟶ X'} {b : B ⟶ B'}
    (h : IsPullback ν b a μ) {m n : ℕ} (ι : Fin m ↪ Fin n) : Power ν n ⟶ Power μ m :=
  WidePullback.lift (base ν n ≫ a) (fun i => coord ν (ι i) ≫ b)
    (fun i => by simp only [Category.assoc, ← h.w, WidePullback.π_arrow_assoc])

@[reassoc (attr := simp)] private theorem powerMap_coord
    {ν : B ⟶ X} {μ : B' ⟶ X'} {a : X ⟶ X'} {b : B ⟶ B'}
    (h : IsPullback ν b a μ) {m n : ℕ} (ι : Fin m ↪ Fin n) (i : Fin m) :
    powerMap h ι ≫ coord μ i = coord ν (ι i) ≫ b :=
  WidePullback.lift_π ..

@[reassoc (attr := simp)] private theorem powerMap_base
    {ν : B ⟶ X} {μ : B' ⟶ X'} {a : X ⟶ X'} {b : B ⟶ B'}
    (h : IsPullback ν b a μ) {m n : ℕ} (ι : Fin m ↪ Fin n) :
    powerMap h ι ≫ base μ m = base ν n ≫ a :=
  WidePullback.lift_base ..

/-- The identity change of branch chart. -/
abbrev idSquare (ν : B ⟶ X) : IsPullback ν (𝟙 B) (𝟙 X) ν :=
  IsPullback.of_id_snd

/-- A cartesian change of branch chart preserves distinctness of the selected labels. -/
theorem map_distinct {ν : B ⟶ X} {μ : B' ⟶ X'} {a : X ⟶ X'} {b : B ⟶ B'}
    (h : IsPullback ν b a μ) {m n : ℕ} (ι : Fin m ↪ Fin n) (x : OrderedBranches ν n) :
    Function.Injective (fun i : Fin m =>
      (Power μ m).fromSpecResidueField (powerMap h ι x.val) ≫ coord μ i) := by
  intro i j e
  apply ι.injective
  apply x.property
  apply h.hom_ext
  · simp only [Category.assoc, WidePullback.π_arrow]
  · have he := congrArg (fun f => Spec.map ((powerMap h ι).residueFieldMap x.val) ≫ f) e
    simpa only [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
      Category.assoc, powerMap_coord] using he

/-- Transport distinct branches across a cartesian square and select the given labels. -/
def tupleMap {ν : B ⟶ X} {μ : B' ⟶ X'} {a : X ⟶ X'} {b : B ⟶ B'}
    (h : IsPullback ν b a μ) {m n : ℕ} (ι : Fin m ↪ Fin n) :
    C(OrderedBranches ν n, OrderedBranches μ m) :=
  ⟨fun x => ⟨powerMap h ι x.val, map_distinct h ι x⟩,
    ((powerMap h ι).continuous.comp continuous_subtypeVal).subtype_mk _⟩

/-- The set of connected components, functorial for continuous maps. -/
def components : TopCat.{u} ⥤ Type u where
  obj T := ConnectedComponents T
  map f := ↾(f.hom.continuous.connectedComponentsMap)
  map_id _ := by
    ext z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    rfl
  map_comp _ _ := by
    ext z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    rfl

/-- The ordered-branch loci and their continuous restriction maps. -/
def branchSpaces (ν : B ⟶ X) : Labelsᵒᵖ ⥤ TopCat.{u} where
  obj I := TopCat.of (OrderedBranches ν I.unop.card)
  map f := TopCat.ofHom (tupleMap (idSquare ν) f.unop)
  map_id I := by
    have e : powerMap (idSquare ν) (Function.Embedding.refl (Fin I.unop.card)) = 𝟙 _ := by
      apply WidePullback.hom_ext <;> intros <;> simp
    ext x
    apply Subtype.ext
    exact congrArg (fun f : Power ν _ ⟶ Power ν _ => f x.val) e
  map_comp f g := by
    have e : powerMap (idSquare ν) (g.unop.trans f.unop) =
        powerMap (idSquare ν) f.unop ≫ powerMap (idSquare ν) g.unop := by
      apply WidePullback.hom_ext <;> intros <;> simp
    ext x
    apply Subtype.ext
    exact congrArg (fun k : Power ν _ ⟶ Power ν _ => k x.val) e

/-- The boundary complex of a branch morphism, normally `D^ν ⟶ X`. -/
def ofNormalization (ν : B ⟶ X) : SymmetricDeltaComplex.{u} :=
  branchSpaces ν ⋙ components

/-- With at most one label, the distinctness condition holds everywhere. -/
def lowPowerIso (ν : B ⟶ X) (n : ℕ) [Subsingleton (Fin n)] :
    (branchSpaces ν).obj (op ⟨n⟩) ≅ Scheme.forgetToTop.obj (Power ν n) where
  hom := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  inv := TopCat.ofHom ⟨fun x => ⟨x, fun _ _ _ => Subsingleton.elim ..⟩,
    continuous_id.subtype_mk _⟩

/-- The augmentation remembers the components of the whole ambient scheme. -/
def augmentationEquiv (ν : B ⟶ X) : (ofNormalization ν).level 0 ≃ ConnectedComponents X :=
  let e : Power ν 0 ≅ X := {
    hom := base ν 0
    inv := WidePullback.lift (𝟙 X) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    hom_inv_id := by
      apply WidePullback.hom_ext
      · exact fun i => i.elim0
      · simp
    inv_hom_id := WidePullback.lift_base .. }
  (components.mapIso (lowPowerIso ν 0 ≪≫ Scheme.forgetToTop.mapIso e)).toEquiv

/-- The vertices are the components of the normalized divisor. -/
def verticesEquiv (ν : B ⟶ X) : (ofNormalization ν).simplex 0 ≃ ConnectedComponents B :=
  let e : Power ν 1 ≅ B := {
    hom := coord ν 0
    inv := WidePullback.lift ν (fun _ : Fin 1 => 𝟙 B) (by simp)
    hom_inv_id := by
      apply WidePullback.hom_ext
      · intro i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp
      · simp [coord]
    inv_hom_id := WidePullback.lift_π .. }
  (components.mapIso (lowPowerIso ν 1 ≪≫ Scheme.forgetToTop.mapIso e)).toEquiv

/-- The normalization of a divisor followed by the inclusion into the ambient scheme. -/
def normalizationToAmbient {X : Scheme.{u}} [IsLocallyNoetherian X] (D : X.IdealSheafData) :=
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  D.subscheme.normalization (finite_irreducibleComponents_of_isCompact D.subscheme) ≫ D.subschemeι

/-- CGP Definition 5.2 for a normal-crossings divisor on a scheme. -/
def ofDivisor {X : Scheme.{u}} [IsLocallyNoetherian X] (D : X.IdealSheafData)
    (_hD : Stacks.Divisors.IsNormalCrossingsDivisor D) : SymmetricDeltaComplex.{u} :=
  ofNormalization (normalizationToAmbient D)

/-- Base change of branch charts gives a map of their symmetric Δ-complexes. -/
def mapOfPullback {ν : B ⟶ X} {μ : B' ⟶ X'} {a : X ⟶ X'} {b : B ⟶ B'}
    (h : IsPullback ν b a μ) : ofNormalization ν ⟶ ofNormalization μ :=
  Functor.whiskerRight (show branchSpaces ν ⟶ branchSpaces μ from {
    app I := TopCat.ofHom (tupleMap h (Function.Embedding.refl (Fin I.unop.card)))
    naturality := by
      intro I J f
      have e : powerMap (idSquare ν) f.unop ≫ powerMap h (Function.Embedding.refl _) =
          powerMap h (Function.Embedding.refl _) ≫ powerMap (idSquare μ) f.unop := by
        apply WidePullback.hom_ext <;> intros <;> simp
      ext x
      apply Subtype.ext
      exact congrArg (fun k : Power ν _ ⟶ Power μ _ => k x.val) e }) components

/-- The coequalizer for two chart maps from the normalized overlap. -/
def ofPresentation {ν : B ⟶ X} {μ : B' ⟶ X'} {s t : X ⟶ X'} {s' t' : B ⟶ B'}
    (hs : IsPullback ν s' s μ) (ht : IsPullback ν t' t μ) : SymmetricDeltaComplex.{u} :=
  coequalizer (mapOfPullback hs) (mapOfPullback ht)

/-- At each label set, identify the two images of every component of the overlap. -/
def presentationLevelEquiv {ν : B ⟶ X} {μ : B' ⟶ X'} {s t : X ⟶ X'} {s' t' : B ⟶ B'}
    (hs : IsPullback ν s' s μ) (ht : IsPullback ν t' t μ) (n : ℕ) :
    (ofPresentation hs ht).level n ≃ Function.Coequalizer
      ((mapOfPullback hs).app (op ⟨n⟩)) ((mapOfPullback ht).app (op ⟨n⟩)) :=
  ((PreservesCoequalizer.iso ((evaluation Labelsᵒᵖ (Type u)).obj (op ⟨n⟩))
    (mapOfPullback hs) (mapOfPullback ht)).symm ≪≫ Types.coequalizerIso _ _).toEquiv

/-- The map on complexes from the pullback divisor of an étale scheme chart. -/
def etaleChartMap {U X : Scheme.{u}} [IsLocallyNoetherian U] [IsLocallyNoetherian X]
    (f : U ⟶ X) [Etale f] (D : X.IdealSheafData) :
    ofNormalization (normalizationToAmbient (D.comap f)) ⟶
      ofNormalization (normalizationToAmbient D) := by
  let φ := Scheme.IdealSheafData.subschemeMap (D.comap f) D f (D.le_map_comap f)
  have e : (D.comapIso f).hom ≫ pullback.snd f D.subschemeι = φ := D.comapIso_hom_snd f
  have : Etale φ := by rw [← e]; infer_instance
  have : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  have hD : IsPullback (D.comap f).subschemeι φ f D.subschemeι :=
    IsPullback.of_iso_pullback ⟨(Scheme.IdealSheafData.subschemeMap_subschemeι _ _ f _).symm⟩
      (D.comapIso f) (D.comapIso_hom_fst f) e
  exact mapOfPullback ((isPullback_normalizationSchemeMap_of_etale φ
    (finite_irreducibleComponents_of_isCompact D.subscheme)).flip.paste_horiz hD)

/-- The boundary complex of an étale groupoid of schemes with an invariant
normal-crossings divisor on its object scheme. Invariance identifies the two
pulled-back ideals on the arrow scheme. -/
def ofEtaleGroupoid {S : Scheme.{u}} (G : Stacks.Groupoids.GroupoidScheme S)
    [IsLocallyNoetherian G.objects.left] [Etale G.source.left] [Etale G.target.left]
    (D : G.objects.left.IdealSheafData) (_hD : Stacks.Divisors.IsNormalCrossingsDivisor D)
    (hInv : Stacks.Groupoids.IsInvariantClosedSubscheme G D) : SymmetricDeltaComplex.{u} :=
  letI : IsLocallyNoetherian G.arrows.left := LocallyOfFiniteType.isLocallyNoetherian G.source.left
  let e := congrArg (fun I : G.arrows.left.IdealSheafData =>
    ofNormalization (normalizationToAmbient I)) hInv.symm
  coequalizer (etaleChartMap G.source.left D) (eqToHom e ≫ etaleChartMap G.target.left D)

end BoundaryComplex
end Moduli.CGP

end
