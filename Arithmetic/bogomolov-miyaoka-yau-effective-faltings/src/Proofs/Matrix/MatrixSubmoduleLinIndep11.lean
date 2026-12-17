import Proofs.NumberField.NumberFieldPlaceMvpoly88

namespace aux_sym_5167.aux_sym_10058

def matrixSubmoduleLinIndepDef_2 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ),
  ∃ (n : ℕ) (b : Fin n → Fin N → ℤ),
  LinearIndependent ℝ (fun i j => (b i j : ℝ)) ∧ (∀ i, M.mulVec (b i) = 0) ∧
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ Submodule.span ℤ (Set.range b)) ∧
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
    x ∈ Submodule.span ℝ (Set.range fun i j => (b i j : ℝ))

def matrixSumDef_3 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (y : Fin N → ℝ),
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m) →
  ∃ ξ : Fin N → ℤ, ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∑ j, y j * k j = ∑ j, ((ξ j * k j : ℤ) : ℝ)

def matrixSumDef_9 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (z : Fin N → ℝ),
  (∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∑ j, z j * x j = 0) →
  ∃ y : Fin d → ℝ, ∀ j, z j = ∑ i, y i * M i j

def auxDef_3257 : Prop := matrixSubmoduleLinIndepDef_2 → matrixSumDef_3 → matrixSumDef_9 →
  matrixSumDef_5

end aux_sym_5167.aux_sym_10058
