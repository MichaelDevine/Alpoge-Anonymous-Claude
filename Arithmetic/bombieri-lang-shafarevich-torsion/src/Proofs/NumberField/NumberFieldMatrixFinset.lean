import Proofs.NumberField.NumberFieldMatrixDet17
import Proofs.Matrix.MatrixSum

namespace AuxNs4304.AuxNs2639

open SchemeGaloisNs AuxNs237

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def finsetDef_317 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (AuxNs2861 n) :=
  let S := auxDef_5756 (b + n) (detSumDef_2 T δ b) E
  let k := (auxDef_9525 (b + n) S).factorial
  let H := auxDef_13821 (b + n) (detSumDef_2 T δ b) S + 2 * aux_sym_608 b k ^ 2
  aux_sym_7596 T δ b k H (auxDef_13322 T H)

def finsetDef_173 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (AuxNs2861 n) :=
  finsetDef_317 T (auxDef_1357 e C (b + n)) δ b

def numberFieldMatrixSumDef_2 : Prop := ∀ e C, AuxNs2565.AuxNs2475 e C → ∀ (K : AuxStruct297) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (auxDef_281 β δ) →
      (∀ x ∈ finsetDef_173 T e C δ b, ∃ A : AuxNs4256 K, aux_decl_507 b (auxDef_281 β δ) A ∧ AuxNs5676 (x.aux_decl_158 β) A) ∧
        ∀ A : AuxNs4256 K, aux_decl_507 b (auxDef_281 β δ) A → ∃ x ∈ finsetDef_173 T e C δ b, AuxNs5676 (x.aux_decl_158 β) A

end AuxNs4304.AuxNs2639
