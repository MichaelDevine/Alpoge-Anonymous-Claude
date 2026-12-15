import Proofs.WittSubspace.MilnorWoodSubmoduleCoeffWitt
import Proofs.WittSubspace.WittSubspaceWeightsNs4CoreArithmeticEchelon
import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field
open Genus Genus.PolynomialRingsNs50
open WittSubspaceWeightsNs4 (CoreArithmeticEchelonNs)
open MatrixLinearNs110 (FinPlaceInjStruct4)

def IsArtinGaloisExistsPred56 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) : Prop :=
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P

def ArtinGaloisStruct466 (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], ℕ → (K →ₐ[k] k⸨X⸩) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩), IsFinrankEventuallyPred k K g →
    (∃ t, (j t).order = 1) → P g j

def ArtinGaloisNs8 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin k {φ}) K) ∧
    (∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f)) ∧
    (∀ m f, f ∈ IsSubmoduleCoeffWittLtPred k φ m ↔ IsIntegral (Algebra.adjoin k {φ}) f ∧ IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {φ}) f → ∀ᶠ m in atTop, f ∈ IsSubmoduleCoeffWittLtPred k φ m

def WittSubspaceNs188 : Prop := ArtinGaloisStruct466 fun {k K} _ _ _ _ j => (∀ y, y ∈ regularOff j ↔ ∃ f, IsArtinGaloisExistsPred56 j f ∧ j f = y) ∧
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P

def IsArtinGaloisExistsPred142 : Prop := ArtinGaloisStruct466 fun _ j => ∃ y, IsArtinGaloisExistsPred56 j y ∧ (j y).order < 0

def IsArtinGaloisExistsPred10 : Prop := ArtinGaloisStruct466 fun g j => CoreArithmeticEchelonNs g (regularOff j) ∧ IsIntegrallyClosed (regularOff j) ∧
  ∀ f, ∃ c ≠ 0, IsArtinGaloisExistsPred56 j c ∧ IsArtinGaloisExistsPred56 j (c * f)

def CoreArithmeticNs184 : Prop := ∀ (k : Type) [Field k] [PerfectField k] (g : ℕ) (C : CoreArithmeticNs2430 k g), C.CoreArithmeticModelNs →
  IsIntegrallyClosed C.ring → C.CoreArithmeticNs946 fun _ : Unit => 1

structure MatrixLinearNs112 (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) : Type 1 where
  w : FinitePlace F
  O : Subring F
  V : ValuationSubring K
  κ : Type
  L : Type
  [small : Field κ]
  [abs_le_lem_2164 : Field L]
  [algebra : Algebra κ L]
  ρ : V →+* L
  φ : V
  mem : ∀ a, (a ∈ O ↔ w a ≤ 1) ∧ (algebraMap F K a ∈ V ↔ w a ≤ 1)
  combinatorics_graph_eq_lem_462 : Function.Surjective ρ
  constants : ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range
  genus : IsFinrankEventuallyPred F K g ∧ IsFinrankEventuallyPred κ L g
  regular : ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank F⟮φ.1⟯ K

attribute [instance] MatrixLinearNs112.small MatrixLinearNs112.abs_le_lem_2164 MatrixLinearNs112.algebra

def IsArtinGaloisPropPred40 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}, MatrixLinearNs112 F K g → Prop) :
    Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (D : MatrixLinearNs112 F K g), P D

def Regular2 : Prop := IsArtinGaloisPropPred40 fun {F K} _ _ _ _ _ D => Finite D.κ ∧ (∀ f, D.ρ f = 0 ↔ D.V.valuation f.1 < 1) ∧
  (∀ f : K, ∃ a, D.V.valuation f = D.V.valuation (algebraMap F K a)) ∧ ∀ ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K),
    Module.Finite (Algebra.adjoin D.O {ψ}) (integralClosure (Algebra.adjoin D.O {ψ}) K) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin D.O {ψ}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {ψ}) f

def PolynomialRingsNs18 : Prop := IsArtinGaloisPropPred40 fun {F K} _ _ _ _ _ D => ∀ W : Submodule F K, FiniteDimensional F W →
  ∃ W' : Submodule D.κ D.L, (W' : Set D.L) = D.ρ '' {f | f.1 ∈ W} ∧ finrank D.κ W' = finrank F W

def CoreArithmeticEvalNs : Prop := IsArtinGaloisPropPred40 fun D => ∀ y : D.L, IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) y ↔
  ∃ f : D.V, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1 ∧ D.ρ f = y

def MatrixLinearNs112.IsArtinGaloisPropPred {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : MatrixLinearNs112 F K g)
    (j : K →ₐ[F] F⸨X⸩) : Prop := (∃ t, (j t).order = 1) ∧ 0 ≤ (j D.φ.1).order ∧ (j D.φ.1).coeff 0 ∈ D.O

def PolynomialRingsNs42 : Prop := IsArtinGaloisPropPred40 fun {_ K} _ _ _ _ _ D => ∀ j, D.IsArtinGaloisPropPred j → ∃ s u : K,
  IsIntegral (Algebra.adjoin D.O {D.φ.1}) s ∧ IsIntegral (Algebra.adjoin D.O {D.φ.1}) u ∧ (j s).order = 1 ∧
    D.V.valuation s = 1 ∧ D.w ((j u).coeff 0) = 1 ∧ ∀ f : K, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f →
      0 ≤ (j f).order ∧ (j f).coeff 0 ∈ D.O ∧ ((j f).coeff 0 = 0 → IsIntegral (Algebra.adjoin D.O {D.φ.1}) (u * f / s))

def MatrixLinearNs46 : Prop := IsArtinGaloisPropPred40 fun {F _} _ _ _ _ _ D => ∀ j, D.IsArtinGaloisPropPred j → ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩)
  (τ : D.O →+* D.κ) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩), IsCoeffEqZeroPred6 μ Φ ∧ Function.Surjective τ ∧ (∃ t, (j' t).order = 1) ∧
    ∀ f : D.V, IsArtinGaloisExistsPred56 j f.1 → IsArtinGaloisExistsPred56 j' (D.ρ f) ∧ ∃ y : D.O⸨X⸩, y.map D.O.subtype = Φ (j f.1) ∧ y.map τ = j' (D.ρ f)

def ArtinGaloisNs80 : Prop := IsArtinGaloisPropPred40 fun {F _} _ _ _ _ {g} D => ∀ j, 0 < g → D.IsArtinGaloisPropPred j → ∃ (C : CoreArithmeticNs2430 D.O g) (μ : Fˣ)
  (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.CoreArithmeticModelNs ∧ (C.CoreArithmeticNs946 fun _ : Unit => 1) ∧ IsCoeffEqZeroPred6 μ Φ ∧
    (regularOff j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map D.O.subtype).ring

def IsArtinGaloisExistsPred90 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  IsFinrankEventuallyPred F K g → (∃ t, (j t).order = 1) → CoreArithmeticEchelonNs g (regularOff j) ∧
    (∃ C : CoreArithmeticNs2430 F g, C.CoreArithmeticModelNs ∧ (C.CoreArithmeticNs946 fun _ : Unit => 1) ∧ C.ring = regularOff j) ∧
    ∀ w : FinitePlace F, IsFinrankSurjAbsIffPred K g w.1 → ∃ (O : Subring F) (C : CoreArithmeticNs2430 O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩),
      (∀ a, a ∈ O ↔ w a ≤ 1) ∧ C.CoreArithmeticModelNs ∧ (C.CoreArithmeticNs946 fun _ : Unit => 1) ∧ IsCoeffEqZeroPred6 μ Φ ∧
        (regularOff j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map O.subtype).ring

def SchemeSetting : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  IsFinrankEventuallyPred F K g → (∃ t, (j t).order = 1) → IsPointedCurve g (regularOff j) ∧
    ∀ w : FinitePlace F, w (small g) = 1 → IsFinrankSurjAbsIffPred K g w.1 → GoodReduction g (regularOff j) w.1

def ArtinGaloisStruct290 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ),
  FormsLe m A h → IsInfPlaceFinPlaceLogHeightExistsPred6 m A h

def IsArtinGaloisLePred114 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → FinPlaceDiscrFinrankStruct4 g r ε B →
  FinPlaceDiscrFinrankStruct10 g r ε (B + 2 * r * small g)

def IsArtinGaloisEqPred70 : Prop := SchemeSetting → IsArtinGaloisLePred114

def IsArtinGaloisEqPred1658 : Prop := ArtinGaloisNs8 → WittSubspaceNs188

def IsArtinGaloisEqPred1126 : Prop := ArtinGaloisNs8 → WittSubspaceNs188 → IsArtinGaloisExistsPred142

def IsArtinGaloisEqPred26 : Prop := ConvexMeasureNs20 → ArtinGaloisNs8 → WittSubspaceNs188 → IsArtinGaloisExistsPred142 → IsArtinGaloisExistsPred10

def IsArtinGaloisEqPred1942 : Prop := ConvexMeasureNs20 → CoreArithmeticNs184

def IsArtinGaloisEqPred1688 : Prop := ArtinGaloisNs8 → Regular2 → PolynomialRingsNs18

def IsArtinGaloisEqPred1516 : Prop := ArtinGaloisNs8 → Regular2 → PolynomialRingsNs18 → CoreArithmeticEvalNs

def ArtinGaloisNs1238 : Prop := ArtinGaloisNs8 → Regular2 → CoreArithmeticEvalNs → PolynomialRingsNs42

def IsArtinGaloisEqPred450 : Prop := ConvexMeasureNs20 → ArtinGaloisNs8 → WittSubspaceNs188 → Regular2 → CoreArithmeticEvalNs → PolynomialRingsNs42 → MatrixLinearNs46

def IsArtinGaloisEqPred904 : Prop := ConvexMeasureNs20 → WittSubspaceNs188 → IsArtinGaloisExistsPred10 → CoreArithmeticNs184 → Regular2 → PolynomialRingsNs18 → MatrixLinearNs46 → ArtinGaloisNs80

def IsArtinGaloisEqPred726 : Prop := ConvexMeasureNs20 → IsArtinGaloisExistsPred10 → CoreArithmeticNs184 → ArtinGaloisNs80 → IsArtinGaloisExistsPred90

def IsArtinGaloisEqPred1614 : Prop := FinPlaceInjStruct4 → ArtinGaloisStruct290 → IsArtinGaloisEqPred70

structure WittSubspaceNs1034 : Prop where
  closure : ArtinGaloisNs8
  regular : Regular2
  val_fld_490 : ArtinGaloisStruct290
  prime_abs_eq_lem : IsArtinGaloisEqPred1658
  val_fld_2594 : IsArtinGaloisEqPred1126
  card_le_of_prime_lem_16 : IsArtinGaloisEqPred26
  schemes_curves_eq_lem_1644 : IsArtinGaloisEqPred1942
  dimension : IsArtinGaloisEqPred1688
  combinatorics_graph_eq_lem_462 : IsArtinGaloisEqPred1516
  parameter : ArtinGaloisNs1238
  expansion : IsArtinGaloisEqPred450
  model : IsArtinGaloisEqPred904
  artin_galois_prop_lem_2850 : IsArtinGaloisEqPred726
  val_fld_1998 : IsArtinGaloisEqPred1614

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (c : ConvexMeasureNs20) (p : FinPlaceInjStruct4) :
    IsArtinGaloisExistsPred90 ∧ IsArtinGaloisEqPred70 := by
  have prime_abs_eq_lem := s.prime_abs_eq_lem s.closure
  have val_fld_2594 := s.val_fld_2594 s.closure prime_abs_eq_lem
  have card_le_of_prime_lem_16 := s.card_le_of_prime_lem_16 c s.closure prime_abs_eq_lem val_fld_2594
  have schemes_curves_eq_lem_1644 := s.schemes_curves_eq_lem_1644 c
  have dimension := s.dimension s.closure s.regular
  have combinatorics_graph_eq_lem_462 := s.combinatorics_graph_eq_lem_462 s.closure s.regular dimension
  have parameter := s.parameter s.closure s.regular combinatorics_graph_eq_lem_462
  have expansion := s.expansion c s.closure prime_abs_eq_lem s.regular combinatorics_graph_eq_lem_462 parameter
  have model := s.model c prime_abs_eq_lem card_le_of_prime_lem_16 schemes_curves_eq_lem_1644 s.regular dimension expansion
  have artin_galois_prop_lem_2850 := s.artin_galois_prop_lem_2850 c card_le_of_prime_lem_16 schemes_curves_eq_lem_1644 model
  have val_fld_1998 := s.val_fld_1998 p s.val_fld_490
  exact ⟨artin_galois_prop_lem_2850, val_fld_1998⟩

end Arithmetic2.MilnorWood.Field
