import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix
import Proofs.Matrix.MatrixDetTrace14

namespace AuxNs4304.AuxNs2639

open SchemeGaloisNs AuxNs2741

structure AuxNs1843 {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (aux_sym_5890 f)) (φ : aux_sym_5890 f →+* aux_sym_4014) : Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut aux_sym_4014, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (aux_sym_114 r x)
  extend : ∀ r ∈ Z, aux_sym_114 r (aux_sym_196 f) = r ∧ ∃ γ : RingAut aux_sym_4014, ∀ x, γ (φ x) = φ (aux_sym_114 r x)

def AuxNs6547 (H : ℕ) (z : aux_sym_4014) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧ Polynomial.aeval z P = 0

end AuxNs4304.AuxNs2639
