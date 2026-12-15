module
public import Proofs.MatrixLinear.MatrixLinearNs12PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264
open Module AbcStatement Filter Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58 Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12

section
variable {K : Type} [Field K] [CharZero K]
def abs_sum_exists_of_deg_lem {m : ℕ} (u : Fin m → Derivation ℚ K K) : Module.End ℚ K := (List.ofFn fun j => (u j : K →ₗ[ℚ] K)).prod
def IsSubmoduleAbsExistsPred6 {r : ℕ} (v : Fin r → Derivation ℚ K K) (m : ℕ) : Submodule K (K →ₗ[ℚ] K) :=
  Submodule.span K {φ | ∃ j < m, ∃ a : Fin j → Fin r, φ = abs_sum_exists_of_deg_lem (v ∘ a)}
def power_2 {n k : ℕ} (t : Fin n → K) (a : Fin n → Fin k) : K := ∏ j, t j ^ (a j : ℕ)
def IsSumEqZeroPred26 {r : ℕ} {τ : Type} [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K) : Prop :=
  ∀ c : τ → K, (∀ l a, v a (c l) = 0) → ∑ l, c l * x l = 0 → c = 0
end

def IsSubmoduleExistsPred32 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.IsSubmoduleMemPred18 v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.MatrixLinearNs220 v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ ∀ a b, ⁅v' a, v' b⁆ = 0

def IsSubmoduleEqPred12 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v v' : Fin r → Derivation ℚ X.K X.K) (μ : ℝ), X.MatrixLinearNs220 v →
  Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.IsMatrixDetExistsPred60 Φ v μ → X.IsMatrixDetExistsPred60 Φ v' μ

def SumProdStruct22 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r m : ℕ) (v : Fin r → Derivation ℚ K K)
  (c : Fin m → Fin r → K) (g : K), (abs_sum_exists_of_deg_lem fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g -
    g • ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (abs_sum_exists_of_deg_lem (v ∘ a) : K →ₗ[ℚ] K) ∈ IsSubmoduleAbsExistsPred6 v m

def MatrixLinearNs58 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), IsSumEqZeroPred26 v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (Matrix.of fun b l => abs_sum_exists_of_deg_lem (v ∘ a b) (x l)).det ≠ 0

def IsMatrixLinearExistsPred128 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.MatrixLinearNs220 v → ¬ X.IsMatrixLinearExistsPred284 v →
    ∃ t : Fin (r + 1) → X.K, (∀ j, t j ≠ 0) ∧ ∀ k, IsSumEqZeroPred26 v (power_2 (k := k) t)

def IsMvpolyPolyTotDegExistsPred50 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (r n : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (t : Fin n → X.K),
  X.MatrixLinearNs220 v → ∃ (N C : ℕ) (G : Fin N → X.K), ∀ (k m : ℕ) (a : Fin m → Fin r) (b : Fin n → Fin k),
    ∃ P : MvPolynomial (Fin N) X.κ, P.totalDegree ≤ C * (k + m) ∧ MvPolynomial.aeval G P = abs_sum_exists_of_deg_lem (v ∘ a) (power_2 t b)

def IsSumExistsPred72 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (t : Fin (r + 1) → X.K) (A : ℕ), X.MatrixLinearNs220 v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ (k : ℕ) (y : (Fin (r + 1) → Fin k) → 𝒮.𝔸.L), y ≠ 0 ∧
      (∀ᶠ i in 𝒮.U, ∀ w b, padicNormAbsPrimeDef w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) ∧
      ∀ m < A * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.ι (abs_sum_exists_of_deg_lem (v ∘ a) (power_2 t b)) = 0

def MatrixLinearNs836 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.CombinatoricsGraphNs372 Φ → X.MatrixLinearNs220 v → (∀ Φ', X.CombinatoricsGraphNs372 Φ' → Φ ⊆ Φ' → X.IsMatrixDetExistsPred60 Φ' v μ) → ∀ η > (0 : ℝ),
    ∃ Φ₁, X.CombinatoricsGraphNs372 Φ₁ ∧ Φ ⊆ Φ₁ ∧ ∀ Φ', X.CombinatoricsGraphNs372 Φ' → Φ₁ ⊆ Φ' → X.convex_measure_eq_lem_7024 Φ' (X.primeDef_174 v) ≤ X.convex_measure_eq_lem_7024 Φ₁ (X.primeDef_174 v) + η

def IsMatrixPrimeExistsPred4 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ S : Finset X.K) (r m : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CombinatoricsGraphNs372 Φ → X.MatrixLinearNs220 v → ∃ (Φ' : Finset X.K) (c : (Fin r → X.K) → Matrix (Fin r) (Fin r) X.K),
    X.CombinatoricsGraphNs372 Φ' ∧ Φ ⊆ Φ' ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 i w (f k)) ∧
      c f * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧ ∀ x ∈ S, padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι x)) ≤ 1 →
        ∀ a : Fin m → Fin r, padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι (abs_sum_exists_of_deg_lem (fun j => ∑ b, c f (a j) b • v b) x))) *
          combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w) ^ 2 ^ m ≤ combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ' (matrixLinearDef_634 X v) i w) ^ 2 ^ m

def IsSumEventuallyPred2 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (n : ℕ) (t : Fin n → X.K), (∀ j, t j ≠ 0) → ∃ H : ℝ,
  ∀ (Φ : Finset X.K) (r k m : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ) (y : (Fin n → Fin k) → 𝒮.𝔸.L),
    X.CombinatoricsGraphNs372 Φ → X.MatrixLinearNs220 v → (∀ Φ', X.CombinatoricsGraphNs372 Φ' → Φ ⊆ Φ' → X.IsMatrixDetExistsPred60 Φ' v (-lam)) →
    (∀ᶠ i in 𝒮.U, ∀ w b, padicNormAbsPrimeDef w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) →
    (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (abs_sum_exists_of_deg_lem (v ∘ a) (power_2 t b)) = 0) →
    (∃ a : Fin m → Fin r, ∑ b, y b * X.ι (abs_sum_exists_of_deg_lem (v ∘ a) (power_2 t b)) ≠ 0) → m * lam ≤ k * H

def IsMatrixLinearEqPred348 : Prop := SumStruct56 → IsSubmoduleExistsPred32
def IsMatrixLinearEqPred916 : Prop := SumStruct56 → IsMatrixLinearExistsPred128
def IsMatrixLinearEqPred638 : Prop := SchemesCurvesNs258 → IsLogLePred30 → IsMvpolyPolyTotDegExistsPred50 → IsSumExistsPred72
def IsMatrixLinearEqPred1826 : Prop := SchemesCurvesNs258 → WittSubspaceNs188 → IsSubmoduleTendstoLogEventuallyPred → CoreArithmeticNs2636 → MatrixLinearNs836
def IsMatrixLinearEqPred1778 : Prop := SchemesCurvesNs258 → WittSubspaceNs188 → IsSubmoduleTendstoLogEventuallyPred → IsMatrixPrimeExistsPred4
def IsMatrixLinearEqPred792 : Prop := SchemesCurvesNs258 → WittSubspaceNs188 → IsSubmoduleTendstoLogEventuallyPred → CoreArithmeticNs2636 → SumProdStruct22 → MatrixLinearNs836 → IsMatrixPrimeExistsPred4 →
  IsSumEventuallyPred2
def IsMatrixLinearEqPred1478 : Prop := IsSubmoduleExistsPred32 → IsSubmoduleEqPred12 → MatrixLinearNs58 → IsMatrixLinearExistsPred128 →
  IsSumExistsPred72 → IsSumEventuallyPred2 → IsMatrixLinearLtPred18

theorem matrix_linear_prop_of_deg_lem_4 (values : SchemesCurvesNs258) (matrixDef_584 : IsLogLePred30) (expansion : SumStruct56)
    (card_le_lem_860 : WittSubspaceNs188) (val_fld_2906 : IsSubmoduleTendstoLogEventuallyPred) (sum : CoreArithmeticNs2636) (span : IsSubmoduleEqPred12) (leading : SumProdStruct22)
    (wronskian : MatrixLinearNs58) (degree : IsMvpolyPolyTotDegExistsPred50) (commuting : IsMatrixLinearEqPred348)
    (independent : IsMatrixLinearEqPred916) (small : IsMatrixLinearEqPred638) (stationary : IsMatrixLinearEqPred1826)
    (combinatoricsGraphDef_72 : IsMatrixLinearEqPred1778) (order : IsMatrixLinearEqPred792) (core_arithmetic_prop_lem_3652 : IsMatrixLinearEqPred1478) : IsMatrixLinearLtPred18 :=
  core_arithmetic_prop_lem_3652 (commuting expansion) span wronskian (independent expansion) (small values matrixDef_584 degree)
    (order values card_le_lem_860 val_fld_2906 sum leading (stationary values card_le_lem_860 val_fld_2906 sum) (combinatoricsGraphDef_72 values card_le_lem_860 val_fld_2906))

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264
