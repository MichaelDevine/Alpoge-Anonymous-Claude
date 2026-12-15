import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped Classical

set_option linter.unusedVariables false

def MatrixLinearStruct368 : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V],
  (∀ E E' : A →ₗ[k] V, IsMatrixLinearEqPred2022 E → IsMatrixLinearEqPred2022 E' → IsMatrixLinearEqPred2022 (E + E') ∧ IsMatrixLinearEqPred2022 (E - E')) ∧
  (∀ (W : Type) [AddCommGroup W] [Module k W] (E : A →ₗ[k] V) (E' : V →ₗ[k] W),
    IsMatrixLinearEqPred2022 E ∨ IsMatrixLinearEqPred2022 E' → IsMatrixLinearEqPred2022 (E' ∘ₗ E)) ∧
  (∀ (E E' : End k A) (a : k), IsMatrixLinearEqPred2022 E → IsMatrixLinearEqPred2022 E' →
    matrixLinearDef_904 (E + E') = matrixLinearDef_904 E + matrixLinearDef_904 E' ∧ matrixLinearDef_904 (E - E') = matrixLinearDef_904 E - matrixLinearDef_904 E' ∧ matrixLinearDef_904 (a • E) = a * matrixLinearDef_904 E) ∧
  (∀ (u : A →ₗ[k] V) (v : V →ₗ[k] A), IsMatrixLinearEqPred2022 u → matrixLinearDef_904 (u ∘ₗ v) = matrixLinearDef_904 (v ∘ₗ u)) ∧
  (∀ (r : ℕ) (q : Fin r → A) (m : Matrix (Fin r) (Fin r) k) (E : End k A), LinearIndependent k q →
    (∀ f, E f ∈ Submodule.span k (Set.range q)) → (∀ i, E (q i) = ∑ j, m i j • q j) → IsMatrixLinearEqPred2022 E ∧ matrixLinearDef_904 E = m.trace) ∧
  ∀ (I : Type) (s : Finset I) (E : End k (I →₀ k)), (∀ v, (E v).support ⊆ s) →
    IsMatrixLinearEqPred2022 E ∧ matrixLinearDef_904 E = ∑ x ∈ s, E (Finsupp.single x 1) x

def MatrixLinearStruct104 : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]
  (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T T' : End k A) (U U' : End k V), IsMatrixLinearEqPred994 p s →
    IsMatrixLinearEqPred2022 (p ∘ₗ T - U ∘ₗ p) → IsMatrixLinearEqPred2022 (p ∘ₗ T' - U' ∘ₗ p) →
    matrixLinearDef_1120 p s (T * T' - T' * T) (U * U' - U' * U) = 0 ∧ IsMatrixLinearEqPred2022 (p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p) ∧
    matrixLinearDef_1120 p s (T + T') (U + U') = matrixLinearDef_1120 p s T U + matrixLinearDef_1120 p s T' U' ∧
    ∀ h_step_hyp_4496, IsMatrixLinearEqPred2022 (U - h_step_hyp_4496) → matrixLinearDef_1120 p s T h_step_hyp_4496 = matrixLinearDef_1120 p s T U + matrixLinearDef_904 (U - h_step_hyp_4496)

def SumStruct26 : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : WittSubspaceNs1120 k A B),
  (∀ β f, ∃ i, Y.G β i f) ∧ (∀ T T', Y.core_arithmetic_eq_lem_17920 (T + T') = Y.core_arithmetic_eq_lem_17920 T + Y.core_arithmetic_eq_lem_17920 T') ∧
  ∀ (T : End k A) D N, Y.CoreArithmeticNs2290 T D N →
    (∀ D' N', D ⊆ D' → N ≤ N' → Y.CoreArithmeticNs2290 T D' N') ∧
    (∀ T', Y.CoreArithmeticNs2290 T' D N → Y.CoreArithmeticNs2290 (T * T' - T' * T) D (2 * N)) ∧
    (∀ β j lo hi f, Y.G β lo f → j + N < hi → Y.c β j (T f) = ∑ l ∈ Finset.Ico lo hi, Y.m T β j l * Y.c β l f) ∧
    ∀ f β (i : ℕ), (∀ f', Y.G β 0 f' → Y.c β (matrix_linear_eq_lem_8260 i) (T f') = 0) → Y.matrix_linear_eq_of_mvpoly_poly_lem_274 (T f) (β, i) = Y.core_arithmetic_eq_lem_17920 T (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 f) (β, i)

def IsTensorLiouvilleEventuallyPred : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : WittSubspaceNs1120 k A B) s
  (T T' : End k A) D N, IsMatrixLinearEqPred994 Y.matrix_linear_eq_of_mvpoly_poly_lem_274 s → Y.CoreArithmeticNs2290 T D N → Y.CoreArithmeticNs2290 T' D N →
    Y.tau_2 s (T + T') = Y.tau_2 s T + Y.tau_2 s T' ∧
    Y.tau_2 s (T * T' - T' * T) = ∑ β ∈ D, ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (Y.m T' β (matrix_linear_eq_lem_8260 j) l * Y.m T β l (matrix_linear_eq_lem_8260 j) - Y.m T β (matrix_linear_eq_lem_8260 j) l * Y.m T' β l (matrix_linear_eq_lem_8260 j))

def WittSubspaceNs46 : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : WittSubspaceNs1120 k A B) s (n : ℤ)
  (T T' : End k A) α α', IsMatrixLinearEqPred994 Y.matrix_linear_eq_of_mvpoly_poly_lem_274 s → Y.LinearRecurrenceSymbolsNs n T α → Y.LinearRecurrenceSymbolsNs n T' α' →
    6 * Y.tau_2 s (T * T' - T' * T) = (matrixLinearDef_210 n : k) * IsAbsPropPred42 α α'

def CoreArithmeticNs214 : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : WittSubspaceNs1120 k A B) (n : ℤ) CombinatoricsGraphNs1088 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A), Y.ArtinGaloisNs760 n CombinatoricsGraphNs1088 Γ π D e q → ∃ s : (B × ℕ →₀ k) →ₗ[k] A,
    (∀ f, f - s (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 f) ∈ Submodule.span k (Set.range q)) ∧
    (∀ v, ∀ y ∈ (v - Y.matrix_linear_eq_of_mvpoly_poly_lem_274 (s v)).support, y.1 ∈ CombinatoricsGraphNs1088 ∧ (y.2 : ℤ) < n) ∧
    (∀ x ∈ D, ∀ j, s (Finsupp.single (π x, j) 1) = e x j) ∧
    ∀ β ∈ CombinatoricsGraphNs1088, ∀ j : ℕ, (j : ℤ) + 1 < n → s (Finsupp.single (β, j) 1) = 0

def WittSubspaceNs40 : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : WittSubspaceNs1120 k A B) (n : ℤ) CombinatoricsGraphNs1088 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T : End k A) (α : B → ℤ → k) (N : ℕ) (τ : k),
  Y.ArtinGaloisNs760 n CombinatoricsGraphNs1088 Γ π D e q → Y.LinearRecurrenceSymbolsNs n T α →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ CombinatoricsGraphNs1088 then 1 else 0) → α β i = 0) →
  IsMatrixLinearPropPred88 (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    ∃ s, IsMatrixLinearEqPred994 Y.matrix_linear_eq_of_mvpoly_poly_lem_274 s ∧ 2 * Y.tau_2 s T = 2 * τ - ((n * (n - 1) : ℤ) : k) * ∑ β ∈ CombinatoricsGraphNs1088, α β 1

def IsMatrixLinearEqZeroPred40 : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : WittSubspaceNs1120 k A B) (n : ℤ) CombinatoricsGraphNs1088 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T T₀ T₁ T₂ : End k A) (α α₀ α₁ α₂ : B → ℤ → k) (N : ℕ) (τ : k),
  Y.ArtinGaloisNs760 n CombinatoricsGraphNs1088 Γ π D e q → Y.LinearRecurrenceSymbolsNs n T α → Y.LinearRecurrenceSymbolsNs n T₀ α₀ → Y.LinearRecurrenceSymbolsNs n T₁ α₁ → Y.LinearRecurrenceSymbolsNs n T₂ α₂ →
  T + T = (T₀ * T₂ - T₂ * T₀) + (T * T₁ - T₁ * T) →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ CombinatoricsGraphNs1088 then 1 else 0) → α β i = 0) →
  IsMatrixLinearPropPred88 (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    12 * τ = (matrixLinearDef_210 n : k) * (IsAbsPropPred42 α₀ α₂ + IsAbsPropPred42 α α₁) + ((6 * n * (n - 1) : ℤ) : k) * ∑ β ∈ CombinatoricsGraphNs1088, α β 1

def IsMatrixDetAbsExistsPred10 : Prop := ∀ (k : Type) [Field k] (d : Derivation ℤ k k) (r : ℕ) (g : Matrix (Fin r) (Fin r) k),
  g.det ≠ 0 → (g.map d * g⁻¹).trace = d g.det / g.det

def IsMatrixLinearEqPred1724 : Prop := MatrixLinearStruct368
def IsMatrixLinearEqPred444 : Prop := MatrixLinearStruct368 → MatrixLinearStruct104
def IsMatrixLinearEqPred230 : Prop := SumStruct26
def IsSchemesCurvesEqPred292 : Prop := MatrixLinearStruct368 → MatrixLinearStruct104 → SumStruct26 → IsTensorLiouvilleEventuallyPred
def IsMatrixLinearEqPred1258 : Prop := SumStruct26 → IsTensorLiouvilleEventuallyPred → WittSubspaceNs46
def IsArtinGaloisEqPred1904 : Prop := CoreArithmeticNs214
def IsMatrixLinearEqPred378 : Prop := MatrixLinearStruct368 → SumStruct26 → CoreArithmeticNs214 → WittSubspaceNs40
def CombinatoricsGraphValNs : Prop := SumStruct26 → IsTensorLiouvilleEventuallyPred → WittSubspaceNs46 → WittSubspaceNs40 → IsMatrixLinearEqZeroPred40
def IsMatrixLinearEqPred1394 : Prop := IsMatrixDetAbsExistsPred10

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
