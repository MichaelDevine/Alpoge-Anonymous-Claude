import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.PicardGroup
import Proofs.Galois.GaloisIntermediateFieldNumberField21

section

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry MonObj

structure AuxNs4790 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] AuxNs4790.grp AuxNs4790.proper AuxNs4790.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : AuxNs4790 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev AuxNs4790.AuxNs395 (A : AuxNs4790 F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def aux_sym_9908 {A : AuxNs4790 F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.AuxNs395 i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def _root_.aux_sym_4781.AuxNs92.aux_decl_105 {k M : intermediateFieldDef_80} (h : k ≤ M) :
    auxDef_8156 M →* auxDef_8156 k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end aux_sym_4781.AuxNs6036

end

namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry MonObj Limits MonoidalCategory CartesianMonoidalCategory

theorem of_scheme_lem_204 {F : Type} [Field F] {X Y : Scheme}
    (u : X ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsSchemeTheoreticallyDominant u] [QuasiCompact u] [GeometricallyIntegral (u ≫ s)] :
    GeometricallyIntegral s := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : Flat a := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsIntegral (pullback u a) := GeometricallyIntegral.geometrically_isIntegral y _ _
    ((IsPullback.of_hasPullback u a).paste_vert h)
  have := IsSchemeTheoreticallyDominant.isReduced (pullback.snd u a)
  have h1 := ((IrreducibleSpace.isIrreducible_univ _).image _
    (pullback.snd u a).continuous.continuousOn).closure
  rw [Set.image_univ, (pullback.snd u a).denseRange.closure_eq] at h1
  have : IrreducibleSpace Z := { isPreirreducible_univ := h1.2, toNonempty := ⟨h1.1.some⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end aux_sym_4781.AuxNs6036

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def _root_.aux_sym_4781.AuxNs92.auxDef_824 (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def AuxNs4790.auxDef_2373 (A : AuxNs4790 F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) :
    Prop :=
  ∀ ψ ∈ ringHomSubgroupDef_2 (Set.range i), AuxNs92.auxDef_824 e 1 ψ → ∀ P : A.AuxNs395 i, P ^ N = 1 →
    aux_sym_9908 ψ P P

end

def numberFieldRingHomAlgHomDef_25 : Prop :=
  ∀ (M : intermediateFieldDef_80) [NumberField M] (A : AuxNs4790 M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : auxDef_6726 →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p →
      A.auxDef_2373 (algebraMap M auxDef_6726) e N

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : AuxNs4790 F} {i : F →+* Ω}

noncomputable def schemeRingHomDef_4 (ψ : ringHomSubgroupDef_2 (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def auxDef_4226 (A : AuxNs4790 F) (ψ : ringHomSubgroupDef_2 (Set.range i)) :
    A.AuxNs395 i →* A.AuxNs395 i where
  toFun P := schemeRingHomDef_4 ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem aux_iff_lem_96 (ψ : ringHomSubgroupDef_2 (Set.range i)) {P Q : A.AuxNs395 i} :
    aux_sym_9908 ψ.1 P Q ↔ auxDef_4226 A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

end aux_sym_4781.AuxNs6036

end

end

section

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev schemeRingHomDef_28 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev schemeRingHomDef_17 (i : F →+* R) : Over (Spec (.of F)) := Over.mk (schemeRingHomDef_28 i)

noncomputable def schemeRingHomDef_32 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    schemeRingHomDef_17 i' ⟶ schemeRingHomDef_17 i :=
  Over.homMk (schemeRingHomDef_28 ψ) (by
    simp only [Over.mk_hom, schemeRingHomDef_28, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def AuxNs5425 (A : AuxNs4790 F) (i : F →+* R) : Type := Additive (schemeRingHomDef_17 i ⟶ A.X)

open MonObj in
noncomputable instance (A : AuxNs4790 F) (i : F →+* R) : AddCommGroup (AuxNs5425 A i) :=
  inferInstanceAs (AddCommGroup (Additive (schemeRingHomDef_17 i ⟶ A.X)))

def AuxNs5425.aux_sym_4280 {A : AuxNs4790 F} {i : F →+* R} (P : AuxNs5425 A i) :
    schemeRingHomDef_17 i ⟶ A.X := Additive.toMul P

noncomputable def AuxNs5425.schemeRingHomDef {A : AuxNs4790 F} {i : F →+* R} (P : AuxNs5425 A i) :
    Spec (.of R) ⟶ A.X.left :=
  P.aux_sym_4280.left

theorem AuxNs5425.ext {A : AuxNs4790 F} {i : F →+* R} {P Q : AuxNs5425 A i}
    (h : P.schemeRingHomDef = Q.schemeRingHomDef) : P = Q :=
  Over.OverMorphism.ext (f := P.aux_sym_4280) (g := Q.aux_sym_4280) h

noncomputable def AuxNs5425.ringHomDef_94 (A : AuxNs4790 F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : AuxNs5425 A i →+ AuxNs5425 A i' where
  toFun P := Additive.ofMul (schemeRingHomDef_32 ψ h ≫ P.aux_sym_4280)
  map_zero' := MonObj.comp_one (schemeRingHomDef_32 ψ h)
  map_add' P Q := MonObj.comp_mul (schemeRingHomDef_32 ψ h) P.aux_sym_4280 Q.aux_sym_4280

noncomputable def auxDef_14242 (A : AuxNs4790 F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : intermediateFieldDef_80}

abbrev auxDef_4766 (A : AuxNs4790 K) : Type := AuxNs5425 A (algebraMap K auxDef_6726)

theorem ring_hom_alg_hom_eq_lem_32 (g : auxDef_8156 K) :
    (g.1 : auxDef_6726 →+* auxDef_6726).comp (algebraMap K auxDef_6726) = algebraMap K auxDef_6726 :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : AuxNs4790 K) : DistribMulAction (auxDef_8156 K) (auxDef_4766 A) where
  smul g P := AuxNs5425.ringHomDef_94 A (g.1 : auxDef_6726 →+* auxDef_6726) (ring_hom_alg_hom_eq_lem_32 g) P
  one_smul P := by
    apply AuxNs5425.ext
    show schemeRingHomDef_28 (RingHom.id auxDef_6726) ≫ P.schemeRingHomDef = _
    simp [schemeRingHomDef_28]
  mul_smul g h P := by
    apply AuxNs5425.ext
    show schemeRingHomDef_28 ((g.1 : auxDef_6726 →+* auxDef_6726).comp (h.1 : auxDef_6726 →+* auxDef_6726)) ≫
      P.schemeRingHomDef =
      schemeRingHomDef_28 (g.1 : auxDef_6726 →+* auxDef_6726) ≫ schemeRingHomDef_28
        (h.1 : auxDef_6726 →+* auxDef_6726) ≫ P.schemeRingHomDef
    simp [schemeRingHomDef_28]
  smul_zero g := map_zero (AuxNs5425.ringHomDef_94 A _ (ring_hom_alg_hom_eq_lem_32 g))
  smul_add g := map_add (AuxNs5425.ringHomDef_94 A _ (ring_hom_alg_hom_eq_lem_32 g))

abbrev aux_sym_9762 (K : intermediateFieldDef_80) := HeightOneSpectrum (𝓞 K)

structure AuxNs6421 (w : aux_sym_9762 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : auxDef_6726 →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : auxDef_6726)‖ < 1

attribute [instance] AuxNs6421.prime

def auxDef_12889 (w : aux_sym_9762 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

noncomputable def cardDef_50 (w : aux_sym_9762 K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def auxDef_13038 (w : aux_sym_9762 K) (g : auxDef_8156 K) : Prop :=
  ∃ E : AuxNs6421 w, ringHomPrimeNormDef_2 E.e 1 g.1

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open scoped Polynomial
variable {K F : intermediateFieldDef_80}
section AuxNs4886

open Classical in
noncomputable def aux_sym_3936 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure complex_deriv_aux {X : AuxNs4790 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ AuxNs5425 X σ) : Prop where
  surj : Function.Surjective u
  aux_sym_5811 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).schemeRingHomDef ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => aux_sym_3936 (u z).schemeRingHomDef V s)
      {z | ⊤ ≤ (u z).schemeRingHomDef ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).schemeRingHomDef ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => aux_sym_3936 (u z).schemeRingHomDef U (t i)) (ContinuousLinearMap.id ℂ
    (I → ℂ)) 0

end AuxNs4886

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry Limits MonObj

theorem eq_of_ring_hom_lem_136 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : schemeRingHomDef_28 g ≫ schemeRingHomDef_28 f = schemeRingHomDef_28 (g.comp f) := by
  simp only [schemeRingHomDef_28, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem eq_of_ring_hom_lem_15 {A : AuxNs4790 K} {i : K →+* R} (P : AuxNs5425 A i) :
    P.schemeRingHomDef ≫ A.X.hom = schemeRingHomDef_28 i :=
  Over.w P.aux_sym_4280

end

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : intermediateFieldDef_80}

structure RingHomComplexExpStruct (X : AuxNs4790 K) where
  U : X.X.left.Opens
  t : Fin (auxDef_14242 X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (auxDef_14242 X) → ℂ) →+ AuxNs5425 X σ, complex_deriv_aux t u

def auxDef_9572 : Prop := ∀ (K : intermediateFieldDef_80) (X : AuxNs4790 K), Nonempty (RingHomComplexExpStruct X)

def submoduleRingHomComplexDef_5 : Prop :=
  ∀ (K : intermediateFieldDef_80) (X : AuxNs4790 K) (U : X.X.left.Opens) (t : Fin (auxDef_14242 X) →
    Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (auxDef_14242 X) → ℂ) →+ AuxNs5425 X σ), complex_deriv_aux t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (auxDef_14242 X) → ℂ)) = ⊤

def ringHomCardDef : Prop :=
  ∀ (K : intermediateFieldDef_80) (X : AuxNs4790 K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ),
    n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := AuxNs5425 X i) n).ker = n ^ (2 * auxDef_14242 X)

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open NumberField IsDedekindDomain

def cardDef_104 : Prop :=
  ∀ (K : intermediateFieldDef_80) (A : AuxNs4790 K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := auxDef_4766 A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := auxDef_4766 A) n).ker = n ^ (2 * auxDef_14242 A)

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : intermediateFieldDef_80}

theorem finset_eq_lem_153 {A : AuxNs4790 K} (P : auxDef_4766 A) :
    ∃ S : Finset auxDef_6726, ∀ g : auxDef_8156 K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of auxDef_6726)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (P.schemeRingHomDef x))
  have hr : Set.range P.schemeRingHomDef ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.schemeRingHomDef hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.schemeRingHomDef := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K auxDef_6726) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact eq_of_ring_hom_lem_15 P
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  refine ⟨T.image a, fun g hg => AuxNs5425.ext ?_⟩
  show schemeRingHomDef_28 (g.1 : auxDef_6726 →+* auxDef_6726) ≫ P.schemeRingHomDef = _
  rw [← e, ← Category.assoc, schemeRingHomDef_28, ← Spec.map_comp]
  congr 2
  ext z
  have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
  show g.1 (a z) = a z
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact hg _ (Finset.mem_image_of_mem _ hy)
  | algebraMap y =>
    have : a (algebraMap K R y) = y :=
      congrArg (fun f : CommRingCat.of K ⟶ .of auxDef_6726 => f y) hab
    rw [this]
    exact g.2 _ y.2
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

end aux_sym_4781.AuxNs6036

end

namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry Matrix
variable {f f' : ℂ → ℂ → ℂ}
section

theorem le_of_scheme_ring_hom_lem {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (schemeRingHomDef_28 σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, aux_sym_3936 (schemeRingHomDef_28 σ ≫ x) U s = σ (aux_sym_3936 x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : schemeRingHomDef_28 σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (schemeRingHomDef_28 σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [aux_sym_3936, aux_sym_3936, dite_eq_left h', dite_eq_left h,
    ← Scheme.Hom.appLE_comp_appLE (schemeRingHomDef_28 σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end

end aux_sym_4781.AuxNs6036

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open NumberField
variable {K : intermediateFieldDef_80}

theorem aux_lem_23560 (h : cardDef_104) (X : AuxNs4790 K) {n : ℕ}
    (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := auxDef_4766 X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem finset_eq_lem_53 {X : AuxNs4790 K} {s : Set (auxDef_4766 X)} (hs : s.Finite) :
    ∃ S : Finset auxDef_6726, ∀ g : auxDef_8156 K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : auxDef_4766 X => finset_eq_lem_153 P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open NumberField
variable {K : intermediateFieldDef_80}

abbrev AuxNs6421.auxDef_13992 {w : aux_sym_9762 K} (E : AuxNs6421 w) (g : auxDef_8156 K) : Prop :=
  ringHomPrimeNormDef_2 E.e 1 g.1

end aux_sym_4781.AuxNs6036

end

end
