import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsMvpolyPolyEqZeroPred20 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S → ∀ F F' : WittSubspaceNs134 g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def IsComplexAnalyticEqPred72 : Prop := CardZmodStruct → IsMvpolyPolyEqZeroPred20
def PolynomialRingsNs1186 : Prop := ∀ (m d : Type) [Fintype m] [Fintype d] (Z : Set (m → ℂ)) (i : d → m) (Q : ComplexAnalyticNs60 d m),
  ComplexAnalyticNs160 Z (fun z => z ∘ i) → (∀ z ∈ Z, ∀ j, zmodDef_250 (Q.P j) (z ∘ i) (z j) = 0) →
    ∀ w, MvPolynomial.eval w Q.h ≠ 0 →
      ∃ z ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ Z), z ∘ i = w
def MatrixLinearNs1124 : Prop := ∀ (m : Type) [Fintype m] (n : ℕ) (P : Ideal (MvPolynomial m ℂ)) (i : Fin n → m), P.IsPrime →
  ComplexAnalyticNs160 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, ComplexAnalyticNs22 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) →
    (∀ f, f ∉ P → ∃ R : MvPolynomial (Fin n) ℂ, R ≠ 0 ∧ ∀ z ∈ MvPolynomial.zeroLocus ℂ P,
      MvPolynomial.eval z f = 0 → MvPolynomial.eval (z ∘ i) R = 0) ∧
    ∀ q : Fin (n + 1) → MvPolynomial m ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ MvPolynomial.aeval q R ∈ P
def PolynomialRingsNs2176 : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : MatrixLinearNs1134 g m) (Q : ComplexAnalyticNs60 d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, zmodDef_250 (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (polynomial_rings_lt_lem_158 : d → ℂ) (σ : (d → ℂ) → TensorLiouvilleUltraNs g Empty), AnalyticAt ℂ σ polynomial_rings_lt_lem_158 ∧
      ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, CoreArithmeticOneNs U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def IsComplexAnalyticEqPred80 : Prop := MvpolyPolyAbsStruct10 → IsMvpolyPolyAnalyticExistsPred → PolynomialRingsNs2176
def MatrixLinearNs1284 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (WittSubspaceNs134 g (Fin n) Empty)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), P.IsPrime →
    ComplexAnalyticNs160 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, ComplexAnalyticNs22 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → AnalyticMvpolyPolyStruct h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def IsComplexAnalyticEqPred172 : Prop := MvpolyPolyIdealStruct116 → MatrixLinearNs1124 → MatrixLinearNs1284
def IsMvpolyPolyIdealExistsPred42 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 g m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ)
    (S : Set (WittSubspaceNs134 g (Fin n) Empty)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), Γ ≤ U.Γ ∧ AnalyticMvpolyPolyStruct h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def IsPolynomialRingsEqPred938 : Prop := ComplexAnalyticStruct24 → MvpolyPolyStruct14 → SchemesCurvesNs34 → MatrixStruct112 → CardZmodStruct → PolynomialRingsNs1186 → PolynomialRingsNs2176 → MatrixLinearNs1284 → IsMvpolyPolyIdealExistsPred42
def PolynomialRingsNs692 : Prop := ∀ (g M : ℕ) (c₀ : MatrixLinearNs1568 g M) (T : Finset (MatrixLinearNs1568 g M)), T.card = 4 ^ g →
  (∀ f : MvPolynomial (Option (MatrixLinearNs1568 g M)) ℂ, ∃ F ∈ artinGaloisDef_872 M, ∀ v ∈ ArtinGaloisNs2080 g,
    (F (sym v) ≠ 0 ↔ v ∈ towerBound M c₀ T ∧ MvPolynomial.eval (complexAnalyticDef_102 M c₀ T v) f ≠ 0)) ∧
  ∀ F ∈ artinGaloisDef_872 M, ∃ f : MvPolynomial (Option (MatrixLinearNs1568 g M)) ℂ, ∀ v ∈ towerBound M c₀ T,
    (F (sym v) = 0 ↔ MvPolynomial.eval (complexAnalyticDef_102 M c₀ T v) f = 0)
def PolynomialRingsNs1472 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ W : Set (ArtinGaloisNs1088 g), Subvariety (artinGaloisDef_872 M) W →
  (∃ v ∈ towerBound M c₀ T, sym v ∈ W) → ∃ P : Ideal (MvPolynomial (Option (MatrixLinearNs1568 g M)) ℂ), P.IsPrime ∧
    MvPolynomial.zeroLocus ℂ P ⊆ complexAnalyticDef_102 M c₀ T '' towerBound M c₀ T ∧
    ∀ v ∈ towerBound M c₀ T, (complexAnalyticDef_102 M c₀ T v ∈ MvPolynomial.zeroLocus ℂ P ↔ sym v ∈ W)
def IsPolynomialRingsEqPred926 : Prop := CoreArithmeticNs820 → PolynomialRingsNs692 → PolynomialRingsNs1472
def IsMatrixLinearEqPred1120 : Prop := IsMatrixLinearExistsPred50 → CoreArithmeticNs820 → IsComplexAnalyticEqPred162 → IsComplexAnalyticEqPred322 → CoreArithmeticNs180 → PolynomialRingsNs692 → PolynomialRingsNs1472 → IsMvpolyPolyIdealExistsPred42 → IsMvpolyPolyEqZeroPred20 → IsMatrixLinearNeZeroPred52 → IsMvpolyPolyLePred62 → MatrixLinearNs2372.WittSubspaceNs26

theorem polynomial_rings_prop_lem_2032 (polynomial_rings_prop_lem_952 : IsMatrixLinearExistsPred50) (fill : MvpolyPolyIdealStruct116) (core_arithmetic_eq_lem_9840 : CoreArithmeticNs820) (complex_analytic_mem_lem_50 : IsComplexAnalyticEqPred162) (val_fld_3542 : IsComplexAnalyticEqPred322) (log_sum_prod_exists_lem : CoreArithmeticNs180) (mon : IsMatrixLinearNeZeroPred52) (matrix_linear_eq_zero_lem_1696 : IsMvpolyPolyLePred62)
    (val_fld_4862 : ComplexAnalyticStruct24) (val_fld_6506 : MvpolyPolyStruct14) (c1 : SchemesCurvesNs34) (val_fld_1340 : IsMvpolyPolyAnalyticExistsPred) (val_fld_4472 : MvpolyPolyAbsStruct10) (val_fld_4870 : MatrixStruct112) (val_fld_3594 : CardZmodStruct) (val_fld_1970 : IsComplexAnalyticEqPred72) (f1 : PolynomialRingsNs1186)
    (f2 : MatrixLinearNs1124) (linear_recurrence_eq_lem_228 : IsComplexAnalyticEqPred80) (linear_recurrence_eq_lem_836 : IsComplexAnalyticEqPred172) (h_step_hyp_60644 : IsPolynomialRingsEqPred938) (linear_recurrence_eq_lem_360 : PolynomialRingsNs692) (linear_recurrence_iff_lem_14 : IsPolynomialRingsEqPred926) (sum_le_lem_864 : IsMatrixLinearEqPred1120) : MatrixLinearNs2372.WittSubspaceNs26 :=
  sum_le_lem_864 polynomial_rings_prop_lem_952 core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 val_fld_3542 log_sum_prod_exists_lem linear_recurrence_eq_lem_360 (linear_recurrence_iff_lem_14 core_arithmetic_eq_lem_9840 linear_recurrence_eq_lem_360) (h_step_hyp_60644 val_fld_4862 val_fld_6506 c1 val_fld_4870 val_fld_3594 f1 (linear_recurrence_eq_lem_228 val_fld_4472 val_fld_1340) (linear_recurrence_eq_lem_836 fill f2)) (val_fld_1970 val_fld_3594) mon matrix_linear_eq_zero_lem_1696
end MatrixLinearNs2372.MatrixLinearNs1428
