import Proofs.NumberField.NumberFieldMatrixDetEq7
import Proofs.NumberField.NumberFieldPolyMatrix12
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix15
import Proofs.NumberField.NumberFieldMatrixSum3

open aux_sym_4781.AuxNs326
namespace AuxNs4304.AuxNs2639

open AuxNs237

theorem mem_of_number_field_matrix_lem {n : ℕ} {K : intermediateFieldDef_13} [NumberField K]
    {β : Module.Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k,
      T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (auxDef_281 β δ)) (E b : ℕ) :
    (∀ x ∈ finsetDef_317 T E δ b, ∃ A : SchemeStruct7 K, aux_decl_507 b (auxDef_281 β δ) A ∧
      AuxNs5676 (x.aux_decl_158 β) A) ∧
      (aux_sym_388 (b + n) (detSumDef_2 T δ b) (auxDef_5756 (b + n) (detSumDef_2 T δ b) E) →
        ∀ A : SchemeStruct7 K, aux_decl_507 b (auxDef_281 β δ) A → ∃ x ∈ finsetDef_317 T E δ b,
          AuxNs5676 (x.aux_decl_158 β) A) := by
  unfold finsetDef_317
  generalize auxDef_5756 (b + n) (detSumDef_2 T δ b) E = S
  exact (le_of_ring_hom_prime_lem_4 table δ₀ int (Nat.factorial_ne_zero _) (aux_lem_29918 _ S)
    (aux_mem_lem_477 table)
    (fun p _ ι l => (norm_eq_of_ring_hom_prime_lem_2 table δ₀ int p ι l).2) b (of_number_field_matrix_lem table _)).imp
      (aux_mem_lem_2606 int (aux_lem_29918 _ S)) fun q bound =>
        aux_mem_lem_2308 table δ₀ int bound rfl rfl q

theorem aux_lem_7377 : numberFieldMatrixSumDef_2 := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (mem_of_number_field_matrix_lem table δ₀ int _ b).imp_right fun q => q (aux_lem_4666 e C h _ _ _ le_rfl)

end AuxNs4304.AuxNs2639
