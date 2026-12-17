import Proofs.IntermediateField.IntermediateFieldNumberFieldSubmodule2
import Proofs.General.AuxModule12
import Proofs.Matrix.MatrixFinsetSum7

open aux_sym_4781.AuxNs326
namespace AuxNs4304.AuxNs2639

open AuxNs237

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def numberFieldMatrixSumDef_2 : Prop :=
  ∀ e C, AuxNs2565.AuxNs2475 e C → ∀ (K : intermediateFieldDef_13) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (auxDef_281 β δ) →
      (∀ x ∈ finsetDef_173 T e C δ b, ∃ A : SchemeStruct7 K, aux_decl_507 b (auxDef_281 β δ) A ∧
        AuxNs5676 (x.aux_decl_158 β) A) ∧
        ∀ A : SchemeStruct7 K, aux_decl_507 b (auxDef_281 β δ) A → ∃ x ∈ finsetDef_173 T e C δ b,
          AuxNs5676 (x.aux_decl_158 β) A

end AuxNs4304.AuxNs2639
