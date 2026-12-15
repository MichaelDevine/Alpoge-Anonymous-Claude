module
public import Proofs.AbelianHeights.WittSubspaceNs746Mass2

@[expose] public section

noncomputable section
namespace Corollaries.WittSubspaceNs746
open Finset Fintype

def IsContMatrixAbsExistsPred2 : Prop := ∀ (K ι : Type) [Fintype ι] (A : Finset K) (Z : Finset (ι → K)) (L : ℝ),
  ((∀ z ∈ Z, ∀ i, z i ∈ A) → (∀ b, ConvexMeasureNs12 A b → mvpolyPolyIdealDef b Z ≤ L) → CoreArithmeticNs2390 A Z L) ∧
  (CoreArithmeticNs2390 A Z L → 0 ≤ L → ∀ b, ConvexMeasureNs12 A b → ∀ (I : Finset ι) (Y : Finset K), Y ⊆ A →
    (∀ z ∈ Z, ∀ i ∈ I, z i ∈ Y) → mvpolyPolyIdealDef b Z ≤ L * √(matrix_linear_eq_lem_60 b Y) ^ #I)

def CoreArithmeticStruct490 : Prop := ∀ (K : Type) [AddCommGroup K] (A : Finset K),
  ConvexMeasureNs48 2 A 1 ∧ ∀ n, ∃ M, ConvexMeasureNs48 n A M ∧ ∀ M', ConvexMeasureNs48 n A M' → M ≤ M'

def MatrixLinearLinearNs : Prop := ∀ (K κ : Type) [AddCommGroup K] [Fintype κ] (A : Finset K) (M : ℝ), (∀ u ∈ A, -u ∈ A) →
  ConvexMeasureNs48 (2 * card κ) A M → ∀ b : κ → K → ℝ, (∀ i u, 0 ≤ b i u) → ∀ T : Finset K,
    ∑ s ∈ T, core_arithmetic_eq_lem_212 A b s ^ 2 ≤ M * ∏ i, mass_2 (b i) A

def SumStruct34 : Prop := ∀ (K ι : Type) [AddCommGroup K] [Fintype ι] (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  (∀ u ∈ A, -u ∈ A) → card ι = 2 * l → ConvexMeasureNs48 (2 * l) A M → ConvexMeasureNs48 (2 * l - 2) A M₀ →
  ∀ (τ : Finset ι) (i : ι) (Z : Finset (ι → K)), #τ = l → i ∈ τ → IsSumEqZeroPred18 A Z →
    ((∀ (σ : K) (U : Finset K), (∀ u ∈ U, ∃ z ∈ Z, ∑ j ∈ τ, z j = σ ∧ z i = u) → #U ≤ B) →
      CoreArithmeticNs2390 A Z √(B * M₀ * M)) ∧ ((∀ z ∈ Z, ∑ j ∈ τ, z j = 0) → CoreArithmeticNs2390 A Z √(M₀ * M))

open Classical in
def SumStruct116 : Prop := ∀ (α ι C : Type) [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ : (ι → α) → ℝ) (M θ : ℝ) (m : (ι → α) → ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → ∑ c, ω c = 1 → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < θ → (∀ z ∈ Z, ∀ i, z i ∈ A) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) →
  ∑ z ∈ Z, φ z * max 0 ((1 - ∑ c with ∃ i, χ c (z i) ≠ χ c (z i₀), ω c) ^ m z -
    θ⁻¹ * ∑ u ∈ A, μ u * (1 - sumDef_158 ω χ u (z i₀)) ^ m z) ≤ M * θ * ∑ u ∈ A, μ u

def SumStruct : Prop := ∀ (α ι C : Type) [Fintype ι] [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ D : (ι → α) → ℝ) (M : ℝ) (n : ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < n → ∑ u ∈ A, μ u ≤ n →
  (∀ z ∈ Z, (∀ i, z i ∈ A) ∧ 0 < D z ∧ ∑ i, sumDef_158 ω χ (z i) (z i₀) ≤ D z ∧
    ∑ u ∈ A with sumDef_158 ω χ u (z i₀) ≤ 512 * n ^ 2 * D z, μ u ≤ 1 / (128 * n)) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) → ∑ z ∈ Z, φ z ≤ M / 4

def CombinatoricsGraphNs30 : Prop := ∀ (α : Type) (d : α → α → ℝ) (μ : α → ℝ) (θ : ℝ) (A : Finset α),
  (∀ x ∈ A, ∀ y ∈ A, d x y = d y x ∧ ∀ u ∈ A, d x y ≤ d x u + d u y) → (∀ u, 0 ≤ μ u) → 0 < θ →
    ∃ O ⊆ A, θ * #O ≤ ∑ u ∈ A, μ u ∧ ∀ x ∈ A, ∀ r : ℝ, θ ≤ ∑ u ∈ A with d u x ≤ r, μ u → ∃ o ∈ O, d x o ≤ 2 * r

def IsLinearRecurrenceExistsPred16 : Prop := ∀ (K : Type) [Field K] (X : AbelianHeightsNs12 K) (A : Finset K), (∀ u ∈ A, u ≠ 0) →
  ∃ (C : Type) (_ : Fintype C) (ω : C → ℝ) (χ : C → K → Bool), (∀ c, 0 ≤ ω c) ∧
    ∀ u ∈ A, ∀ u' ∈ A, sumDef_158 ω χ u u' = X.size (u / u')

def ArtinGaloisNs512 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AbelianHeightsNs12 K) (z : ι → K), (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  ∀ p a, (∃ b ≠ a, nat_deg_exists_lem (X.val p) (z b) ≤ nat_deg_exists_lem (X.val p) (z a)) ∧ ∃ b ≠ a, nat_deg_exists_lem (X.val p) (z a) ≤ nat_deg_exists_lem (X.val p) (z b)

def HasLargeHeight : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AbelianHeightsNs12 K) (z : ι → K), 2 ≤ card ι → (∀ i, z i ∈ X.Γ) →
  ∑ i, z i = 0 → ∃ I : Finset ι, #I = 2 ∧ ∀ i ∈ I, X.computable_eq_lem_26 z ≤ (card ι : ℝ) ^ 2 * X.size (z i)

def AbsSumStruct4 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AbelianHeightsNs12 K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) → ∀ p a b,
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, |nat_deg_exists_lem (X.val p) (z a) - nat_deg_exists_lem (X.val p) (z b)| ≤
      2 * convex_measure_eq_lem_1400 (X.val p) (z i / ∑ j ∈ τ, z j) (z i * X.IsPolynomialRingsExistsPred102 (∑ j ∈ τ, z j))

def AbsSumStruct6 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AbelianHeightsNs12 K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) →
  ∀ S p a b, #{i | nat_deg_exists_lem (X.val p) (z i) ≠ 0} ≤ 2 → |nat_deg_exists_lem (X.val p) (z a) - nat_deg_exists_lem (X.val p) (z b)| ≤
    ∑ τ ∈ powersetCard l univ, ∑ i ∈ τ, X.wittSubspaceDef_534 S (∑ j ∈ τ, z j) (z i) p

def TensorLiouvilleLocalNs : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AbelianHeightsNs12 K) (l ρ r : ℕ) (z : ι → K) (i₀ : ι) (V : ℝ)
  (S : Finset X.P), 2 ≤ l → card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  4 * ρ * (2 * l) ^ 5 * 2 ^ (2 * l) ≤ r → 0 < V → V ≤ ρ * X.MatrixLinearNs2798 (z i₀) z →
    (∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.coreArithmeticDef_2618 S I z) ∨
      ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.core_arithmetic_eq_lem_23790 S (∑ j ∈ τ, z j) (z i)

def AbsStruct14 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AbelianHeightsNs12 K) (A : Finset K) (r t : ℕ) (M V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), ConvexMeasureNs48 (card ι) A M → ConvexMeasureNs12 A b → IsSumEqZeroPred18 A Z → 0 < V →
  0 < t → (∀ p ∉ S, matrix_linear_eq_lem_60 b {u ∈ A | X.size u < 2 * V ∧ nat_deg_exists_lem (X.val p) u ≠ 0} ≤ 1 / t ^ 2) →
  (∀ z ∈ Z, X.computable_eq_lem_26 z < 2 * V ∧ ∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.coreArithmeticDef_2618 S I z) →
    mvpolyPolyIdealDef b Z ≤ 2 * (card ι : ℝ) ^ 3 * r / t * M * matrix_linear_eq_lem_60 b (X.zmod_eq_of_measurable_lem_2 A r V)

def SumStruct40 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AbelianHeightsNs12 K) (A : Finset K) (l r q B : ℕ) (M M₀ V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.MatrixLinearNs708 A l q B M M₀ → card ι = 2 * l → ConvexMeasureNs12 A b →
  IsSumEqZeroPred18 A Z → 1 ≤ V → (2 * l) ^ 2 ≤ r → r ≤ q → ∑ p ∈ S, X.w p ≤ q * V →
  (∀ z ∈ Z, IsSumNeZeroPred18 l z ∧ V ≤ X.computable_eq_lem_26 z ∧ X.computable_eq_lem_26 z < 2 * V ∧
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.core_arithmetic_eq_lem_23790 S (∑ j ∈ τ, z j) (z i)) →
    mvpolyPolyIdealDef b Z ≤ (2 * l : ℕ) ^ 3 * 2 ^ (2 * l) * √(B * M₀ * M) * matrix_linear_eq_lem_60 b (X.zmod_eq_of_measurable_lem_2 A r V)

def CoreArithmeticStruct152 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AbelianHeightsNs12 K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ V : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.MatrixLinearNs708 A l q B M M₀ → card ι = 2 * l →
  IsCoreArithmeticLePred478 (2 * l) ρ r t q → ConvexMeasureNs12 A b → IsSumEqZeroPred18 A Z → 1 ≤ V →
  (∀ z ∈ Z, IsSumNeZeroPred18 l z ∧ V ≤ X.computable_eq_lem_26 z ∧ X.computable_eq_lem_26 z < 2 * V ∧ V ≤ ρ * X.MatrixLinearNs2798 (z i₀) z) →
    mvpolyPolyIdealDef b Z ≤ polynomialRingsDef_1244 (2 * l) r t B M M₀ * matrix_linear_eq_lem_60 b (X.zmod_eq_of_measurable_lem_2 A r V)

def IsCardLePred12 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AbelianHeightsNs12 K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.MatrixLinearNs708 A l q B M M₀ → card ι = 2 * l →
  IsCoreArithmeticLePred478 (2 * l) ρ r t q → ConvexMeasureNs12 A b → IsSumEqZeroPred18 A Z →
  (∀ z ∈ Z, IsSumNeZeroPred18 l z ∧ 2 * X.computable_eq_lem_26 z ≤ ρ * (1 + X.MatrixLinearNs2798 (z i₀) z)) →
    mvpolyPolyIdealDef b Z ≤ √(B * M₀ * M) + polynomialRingsDef_1244 (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def IsMvpolyPolyPropPred82 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AbelianHeightsNs12 K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.MatrixLinearNs708 A l q B M M₀ → card ι = 2 * l →
  IsCoreArithmeticLePred478 (2 * l) ρ r t q → ConvexMeasureNs12 A b → IsSumEqZeroPred18 A Z → ∀ o ∈ X.Γ,
  (∀ z ∈ Z, IsSumNeZeroPred18 l z ∧ 2 * X.MatrixLinearNs2798 o z ≤ ρ * (1 + X.MatrixLinearNs2798 (z i₀) z)) →
    mvpolyPolyIdealDef b Z ≤ √(B * M₀ * M) + polynomialRingsDef_1244 (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def CoreArithmeticNs2644 : Prop := ∀ n : ℕ, 4 ≤ n → IsCoreArithmeticLePred478 n (2050 * n ^ 3) (2 ^ (10 * n)) (2 ^ (26 * n)) (2 ^ (60 * n)) ∧
  1024 * n ^ 6 * 2 ^ (10 * n) * (2 ^ (10 * n) + 2) ≤ 2 ^ (26 * n) ∧
  2 ^ n + 128 * n ^ 2 * (1 + n ^ 4 * 2 ^ n * (2 ^ (10 * n) + 2)) ≤ 2 ^ (26 * n)

def IsFinPlaceExistsPred8 : Prop := ∀ (K : Type) [Field K] (X : AbelianHeightsNs12 K) (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  X.MatrixLinearNs708 A l (2 ^ (120 * l)) B M M₀ → 1 ≤ B → ConvexMeasureNs48 (2 * l) A (M / 2 + 2 ^ (52 * l) * √(B * M₀ * M))

def CoreArithmeticNs3040 : Prop := ∀ (K : Type) [Field K] (X : AbelianHeightsNs12 K) (A : Finset K) (l B : ℕ), (∀ u ∈ A, u ∈ X.Γ) →
  (∀ u ∈ A, -u ∈ A) → 1 ≤ l → 1 ≤ B → X.FewOptimal (2 ^ (120 * l)) B → ConvexMeasureNs48 (2 * l) A ((2 ^ (120 * l) * B) ^ l : ℕ)

def IsCoreArithmeticEqPred2980 : Prop := MatrixLinearLinearNs → SumStruct34
def IsCoreArithmeticEqPred2270 : Prop := SumStruct116 → SumStruct
def IsCoreArithmeticEqPred1390 : Prop := ArtinGaloisNs512 → HasLargeHeight
def IsCoreArithmeticEqPred1350 : Prop := ArtinGaloisNs512 → AbsSumStruct6
def WittSubspaceNs1152 : Prop := AbsSumStruct4 → AbsSumStruct6 → TensorLiouvilleLocalNs
def IsCoreArithmeticEqPred1956 : Prop := IsContMatrixAbsExistsPred2 → AbsStruct14
def IsCoreArithmeticEqPred2456 : Prop := IsContMatrixAbsExistsPred2 → SumStruct34 → HasLargeHeight → SumStruct40
def IsCoreArithmeticEqPred1278 : Prop := TensorLiouvilleLocalNs → AbsStruct14 → SumStruct40 → CoreArithmeticStruct152
def IsCoreArithmeticEqPred176 : Prop := IsContMatrixAbsExistsPred2 → SumStruct34 → CoreArithmeticStruct152 → IsCardLePred12
def IsCoreArithmeticEqPred2768 : Prop := IsCardLePred12 → IsMvpolyPolyPropPred82
def IsArtinGaloisEqPred714 : Prop := IsContMatrixAbsExistsPred2 → SumStruct34 → SumStruct → CombinatoricsGraphNs30 → IsLinearRecurrenceExistsPred16 → CoreArithmeticNs2644 → IsMvpolyPolyPropPred82 → IsFinPlaceExistsPred8
def IsArtinGaloisEqPred370 : Prop := CoreArithmeticStruct490 → IsFinPlaceExistsPred8 → CoreArithmeticNs3040

end Corollaries.WittSubspaceNs746
