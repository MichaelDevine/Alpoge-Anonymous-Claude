import Proofs.Finset.ExpFinsetCardEq2
import Proofs.Galois.GaloisIntermediateFieldMatrix
set_option autoImplicit false
noncomputable section
namespace aux_sym_2859
open Matrix Complex

def logDef_74 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (d : ℕ) (η s : ℝ), 0 ≤ η → 0 < s → ∃ M : ℕ, 0 < M ∧
  2 * 2 ^ n * d * (Real.log (2 * M ^ n + 1) + η) + Real.log 3 < M ^ 2 / (90 * s) ∧
  (2 * M ^ n : ℝ) ≤ (d + η + s + 2) ^ c
def intermediateFieldMatrixFinrankDef_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' : ℕ) (ω : ι → ℤ) (W : Submodule ℝ (ι → ℝ)), aux_sym_4578 E J θ → AuxNs188 k θ η →
  0 < N' → (∀ a : ι → ℤ, N' • a ∈ L) → (∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) → ω ∈ L → ω ≠ 0 →
  AuxNs181 E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L) → IsLeast (aux_sym_5497 J (aux_sym_529 ω)) W →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + aux_sym_1914 E J (aux_sym_529 ω) + 2) ^ c ∧
    ∀ w ∈ W, ∀ w' ∈ W, Dual E L w → Dual E L w' → ∃ z : ℤ, δ * aux_sym_165 E w w' = z

end aux_sym_2859
