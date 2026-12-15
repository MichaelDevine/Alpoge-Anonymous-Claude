import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.PicardGroup
import Proofs.ArtinGalois.PolynomialRingsNs24JacobianArtinGalois994

section

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry MonObj

structure SchemesCurvesPointsNs (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] SchemesCurvesPointsNs.grp SchemesCurvesPointsNs.proper SchemesCurvesPointsNs.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : SchemesCurvesPointsNs F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev SchemesCurvesPointsNs.PointBounds (A : SchemesCurvesPointsNs F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def CoreArithmeticNs3616 {A : SchemesCurvesPointsNs F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.PointBounds i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def _root_.ExplicitBounds.PolynomialRingsNs24.core_arithmetic_prop_of_inj_lem {k M : artinGaloisDef_1604} (h : k ≤ M) :
    primeDef_158 M →* primeDef_158 k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end ExplicitBounds.AbelianVariety

end

namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry MonObj Limits MonoidalCategory CartesianMonoidalCategory

theorem schemes_curves_prop_of_scheme_lem_354 {F : Type} [Field F] {X Y : Scheme}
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

end ExplicitBounds.AbelianVariety

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def _root_.ExplicitBounds.PolynomialRingsNs24.IsNormLePred4 (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def SchemesCurvesPointsNs.IsSchemesCurvesPropPred20 (A : SchemesCurvesPointsNs F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) :
    Prop :=
  ∀ ψ ∈ artinGaloisDef_994 (Set.range i), PolynomialRingsNs24.IsNormLePred4 e 1 ψ → ∀ P : A.PointBounds i, P ^ N = 1 →
    CoreArithmeticNs3616 ψ P P

end

def IsPrimeCoprimeExistsPred16 : Prop :=
  ∀ (M : artinGaloisDef_1604) [NumberField M] (A : SchemesCurvesPointsNs M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : artinGaloisDef_782 →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p →
      A.IsSchemesCurvesPropPred20 (algebraMap M artinGaloisDef_782) e N

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : SchemesCurvesPointsNs F} {i : F →+* Ω}

noncomputable def schemesCurvesDef_82 (ψ : artinGaloisDef_994 (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def schemesCurvesDef_260 (A : SchemesCurvesPointsNs F) (ψ : artinGaloisDef_994 (Set.range i)) :
    A.PointBounds i →* A.PointBounds i where
  toFun P := schemesCurvesDef_82 ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem schemes_curves_iff_lem_8 (ψ : artinGaloisDef_994 (Set.range i)) {P Q : A.PointBounds i} :
    CoreArithmeticNs3616 ψ.1 P Q ↔ schemesCurvesDef_260 A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

end ExplicitBounds.AbelianVariety

end

end

section

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev schemesCurvesDef_794 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev schemesCurvesDef_462 (i : F →+* R) : Over (Spec (.of F)) := Over.mk (schemesCurvesDef_794 i)

noncomputable def schemesCurvesDef_860 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    schemesCurvesDef_462 i' ⟶ schemesCurvesDef_462 i :=
  Over.homMk (schemesCurvesDef_794 ψ) (by
    simp only [Over.mk_hom, schemesCurvesDef_794, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def SchemesCurvesPointsNs2 (A : SchemesCurvesPointsNs F) (i : F →+* R) : Type := Additive (schemesCurvesDef_462 i ⟶ A.X)

open MonObj in
noncomputable instance (A : SchemesCurvesPointsNs F) (i : F →+* R) : AddCommGroup (SchemesCurvesPointsNs2 A i) :=
  inferInstanceAs (AddCommGroup (Additive (schemesCurvesDef_462 i ⟶ A.X)))

def SchemesCurvesPointsNs2.schemesCurvesDef_356 {A : SchemesCurvesPointsNs F} {i : F →+* R} (P : SchemesCurvesPointsNs2 A i) :
    schemesCurvesDef_462 i ⟶ A.X := Additive.toMul P

noncomputable def SchemesCurvesPointsNs2.schemesCurvesDef {A : SchemesCurvesPointsNs F} {i : F →+* R} (P : SchemesCurvesPointsNs2 A i) :
    Spec (.of R) ⟶ A.X.left :=
  P.schemesCurvesDef_356.left

theorem SchemesCurvesPointsNs2.ext {A : SchemesCurvesPointsNs F} {i : F →+* R} {P Q : SchemesCurvesPointsNs2 A i}
    (h : P.schemesCurvesDef = Q.schemesCurvesDef) : P = Q :=
  Over.OverMorphism.ext (f := P.schemesCurvesDef_356) (g := Q.schemesCurvesDef_356) h

noncomputable def SchemesCurvesPointsNs2.schemesCurvesDef_528 (A : SchemesCurvesPointsNs F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : SchemesCurvesPointsNs2 A i →+ SchemesCurvesPointsNs2 A i' where
  toFun P := Additive.ofMul (schemesCurvesDef_860 ψ h ≫ P.schemesCurvesDef_356)
  map_zero' := MonObj.comp_one (schemesCurvesDef_860 ψ h)
  map_add' P Q := MonObj.comp_mul (schemesCurvesDef_860 ψ h) P.schemesCurvesDef_356 Q.schemesCurvesDef_356

noncomputable def schemesCurvesDef_874 (A : SchemesCurvesPointsNs F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : artinGaloisDef_1604}

abbrev SchemesCurvesStruct92 (A : SchemesCurvesPointsNs K) : Type := SchemesCurvesPointsNs2 A (algebraMap K artinGaloisDef_782)

theorem schemes_curves_eq_lem_2488 (g : primeDef_158 K) :
    (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782).comp (algebraMap K artinGaloisDef_782) = algebraMap K artinGaloisDef_782 :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : SchemesCurvesPointsNs K) : DistribMulAction (primeDef_158 K) (SchemesCurvesStruct92 A) where
  smul g P := SchemesCurvesPointsNs2.schemesCurvesDef_528 A (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782) (schemes_curves_eq_lem_2488 g) P
  one_smul P := by
    apply SchemesCurvesPointsNs2.ext
    show schemesCurvesDef_794 (RingHom.id artinGaloisDef_782) ≫ P.schemesCurvesDef = _
    simp [schemesCurvesDef_794]
  mul_smul g h P := by
    apply SchemesCurvesPointsNs2.ext
    show schemesCurvesDef_794 ((g.1 : artinGaloisDef_782 →+* artinGaloisDef_782).comp (h.1 : artinGaloisDef_782 →+* artinGaloisDef_782)) ≫
      P.schemesCurvesDef =
      schemesCurvesDef_794 (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782) ≫ schemesCurvesDef_794
        (h.1 : artinGaloisDef_782 →+* artinGaloisDef_782) ≫ P.schemesCurvesDef
    simp [schemesCurvesDef_794]
  smul_zero g := map_zero (SchemesCurvesPointsNs2.schemesCurvesDef_528 A _ (schemes_curves_eq_lem_2488 g))
  smul_add g := map_add (SchemesCurvesPointsNs2.schemesCurvesDef_528 A _ (schemes_curves_eq_lem_2488 g))

abbrev Place (K : artinGaloisDef_1604) := HeightOneSpectrum (𝓞 K)

structure SchemesCurvesPointsNs4 (w : Place K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : artinGaloisDef_782 →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : artinGaloisDef_782)‖ < 1

attribute [instance] SchemesCurvesPointsNs4.prime

def IsSubmodulePrimeLePred2 (w : Place K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

noncomputable def idealCardDef (w : Place K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def IsValPrimeSpectrumLtPred (w : Place K) (g : primeDef_158 K) : Prop :=
  ∃ E : SchemesCurvesPointsNs4 w, IsPrimePropPred8 E.e 1 g.1

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open scoped Polynomial
variable {K F : artinGaloisDef_1604}
section Neron

open Classical in
noncomputable def sectionValue {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure SchemesCurvesStruct122 {X : SchemesCurvesPointsNs F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ SchemesCurvesPointsNs2 X σ) : Prop where
  surj : Function.Surjective u
  artin_galois_prop_lem_1672 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).schemesCurvesDef ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => sectionValue (u z).schemesCurvesDef V s)
      {z | ⊤ ≤ (u z).schemesCurvesDef ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).schemesCurvesDef ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => sectionValue (u z).schemesCurvesDef U (t i)) (ContinuousLinearMap.id ℂ
    (I → ℂ)) 0

end Neron

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj

theorem schemes_curves_eq_lem_1108 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : schemesCurvesDef_794 g ≫ schemesCurvesDef_794 f = schemesCurvesDef_794 (g.comp f) := by
  simp only [schemesCurvesDef_794, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem schemes_curves_eq_lem_78 {A : SchemesCurvesPointsNs K} {i : K →+* R} (P : SchemesCurvesPointsNs2 A i) :
    P.schemesCurvesDef ≫ A.X.hom = schemesCurvesDef_794 i :=
  Over.w P.schemesCurvesDef_356

end

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : artinGaloisDef_1604}

structure SchemesCurvesStruct228 (X : SchemesCurvesPointsNs K) where
  U : X.X.left.Opens
  t : Fin (schemesCurvesDef_874 X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (schemesCurvesDef_874 X) → ℂ) →+ SchemesCurvesPointsNs2 X σ, SchemesCurvesStruct122 t u

def IsSchemesCurvesEqPred288 : Prop := ∀ (K : artinGaloisDef_1604) (X : SchemesCurvesPointsNs K), Nonempty (SchemesCurvesStruct228 X)

def IsSubmoduleEqPred30 : Prop :=
  ∀ (K : artinGaloisDef_1604) (X : SchemesCurvesPointsNs K) (U : X.X.left.Opens) (t : Fin (schemesCurvesDef_874 X) →
    Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (schemesCurvesDef_874 X) → ℂ) →+ SchemesCurvesPointsNs2 X σ), SchemesCurvesStruct122 t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (schemesCurvesDef_874 X) → ℂ)) = ⊤

def IsCardNeZeroPred : Prop :=
  ∀ (K : artinGaloisDef_1604) (X : SchemesCurvesPointsNs K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ),
    n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := SchemesCurvesPointsNs2 X i) n).ker = n ^ (2 * schemesCurvesDef_874 X)

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open NumberField IsDedekindDomain

def IsSurjNeZeroPred2 : Prop :=
  ∀ (K : artinGaloisDef_1604) (A : SchemesCurvesPointsNs K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := SchemesCurvesStruct92 A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := SchemesCurvesStruct92 A) n).ker = n ^ (2 * schemesCurvesDef_874 A)

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : artinGaloisDef_1604}

theorem schemes_curves_mem_lem_392 {A : SchemesCurvesPointsNs K} (P : SchemesCurvesStruct92 A) :
    ∃ S : Finset artinGaloisDef_782, ∀ g : primeDef_158 K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of artinGaloisDef_782)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (P.schemesCurvesDef x))
  have hr : Set.range P.schemesCurvesDef ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.schemesCurvesDef hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.schemesCurvesDef := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K artinGaloisDef_782) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact schemes_curves_eq_lem_78 P
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  refine ⟨T.image a, fun g hg => SchemesCurvesPointsNs2.ext ?_⟩
  show schemesCurvesDef_794 (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782) ≫ P.schemesCurvesDef = _
  rw [← e, ← Category.assoc, schemesCurvesDef_794, ← Spec.map_comp]
  congr 2
  ext z
  have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
  show g.1 (a z) = a z
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact hg _ (Finset.mem_image_of_mem _ hy)
  | algebraMap y =>
    have : a (algebraMap K R y) = y :=
      congrArg (fun f : CommRingCat.of K ⟶ .of artinGaloisDef_782 => f y) hab
    rw [this]
    exact g.2 _ y.2
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

end ExplicitBounds.AbelianVariety

end

namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry Matrix
variable {f f' : ℂ → ℂ → ℂ}
section

theorem schemes_curves_le_of_scheme_lem_32 {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (schemesCurvesDef_794 σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, sectionValue (schemesCurvesDef_794 σ ≫ x) U s = σ (sectionValue x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : schemesCurvesDef_794 σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (schemesCurvesDef_794 σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [sectionValue, sectionValue, dite_eq_left h', dite_eq_left h,
    ← Scheme.Hom.appLE_comp_appLE (schemesCurvesDef_794 σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end

end ExplicitBounds.AbelianVariety

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open NumberField
variable {K : artinGaloisDef_1604}

theorem schemes_curves_finite_lem_40 (h : IsSurjNeZeroPred2) (X : SchemesCurvesPointsNs K) {n : ℕ}
    (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := SchemesCurvesStruct92 X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem schemes_curves_mem_lem_170 {X : SchemesCurvesPointsNs K} {s : Set (SchemesCurvesStruct92 X)} (hs : s.Finite) :
    ∃ S : Finset artinGaloisDef_782, ∀ g : primeDef_158 K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : SchemesCurvesStruct92 X => schemes_curves_mem_lem_392 P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open NumberField
variable {K : artinGaloisDef_1604}

abbrev SchemesCurvesPointsNs4.IsSchemesCurvesEqPred386 {w : Place K} (E : SchemesCurvesPointsNs4 w) (g : primeDef_158 K) : Prop :=
  IsPrimePropPred8 E.e 1 g.1

end ExplicitBounds.AbelianVariety

end

end
