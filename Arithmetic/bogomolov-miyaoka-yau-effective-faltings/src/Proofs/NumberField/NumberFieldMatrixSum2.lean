import Proofs.NumberField.NumberFieldMatrixSumMem2

open aux_sym_4781.AuxNs326
namespace AuxNs4304.AuxNs2639

def numberFieldMatrixSumDef_3 : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (K : intermediateFieldDef_13) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (auxDef_281 β δ) →
      ∀ x ∈ finsetDef_173 T e C δ b, ∃ A : SchemeStruct7 K, aux_decl_507 b (auxDef_281 β δ) A ∧
        AuxNs5676 (x.aux_decl_158 β) A

theorem aux_lem_13895 : numberFieldMatrixSumDef_3 :=
  fun _ _ _ _ _ _ _ table _ b δ₀ int => (mem_of_number_field_matrix_lem table δ₀ int _ b).1

end AuxNs4304.AuxNs2639
