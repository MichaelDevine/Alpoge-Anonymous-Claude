import Proofs.IntermediateField.IntermediateFieldNumberFieldSubmodule2
import Proofs.General.AuxModule12
import Proofs.Matrix.MatrixFinsetSum7
import Proofs.NumberField.NumberFieldMvpolyMatrix84

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304.AuxNs2639

open Finset AuxNs237

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def numberFieldMatrixSumDef_4 : Prop :=
  ∀ e C, AuxNs2565.AuxNs2475 e C → ∀ (K : intermediateFieldDef_13) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (auxDef_281 β δ) →
      (∀ x ∈ finsetDef_97 T δ e C b, ∃ A : SchemeStruct7 K, aux_decl_507 b (auxDef_281 β δ) A ∧
        AuxNs5676 (x.aux_decl_158 β) A) ∧
        (∀ A : SchemeStruct7 K, aux_decl_507 b (auxDef_281 β δ) A → ∃ x ∈ finsetDef_97 T δ e C b,
          AuxNs5676 (x.aux_decl_158 β) A) ∧
          ∀ x ∈ finsetDef_97 T δ e C b, ∀ y ∈ finsetDef_97 T δ e C b, ∀ A B : SchemeStruct7 K,
            AuxNs5676 (x.aux_decl_158 β) A → AuxNs5676 (y.aux_decl_158 β) B → AuxNs6453 A B → x = y

end AuxNs4304.AuxNs2639
