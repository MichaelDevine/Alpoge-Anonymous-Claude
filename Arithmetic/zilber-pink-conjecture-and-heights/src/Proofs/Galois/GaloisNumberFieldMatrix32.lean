import Proofs.Galois.GaloisNumberFieldMvpoly14
import Proofs.IntermediateField.IntermediateFieldDetComplex
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E
open Matrix Complex NumberField Filter Topology
def galoisNumberFieldFinrankDef_5 : Prop := aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.AuxStruct232.top) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (σ : L ≃ₐ[K] L) (r : ℕ), 0 < r → ∃ (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime ∧ ¬ p ∣ r ∧ Q.IsMaximal ∧
    Ideal.absNorm (Q.under (𝓞 K)) = p ∧ IsArithFrobAt (𝓞 K) σ Q ∧
    (p : ℝ) ≤ (Module.finrank ℚ L + Real.log |(discr L : ℝ)| + Real.log r + 2) ^ c
end aux_sym_6671.E
