import Proofs.MvPolynomial.MvpolyPolyMatrix254
import Proofs.IntermediateField.IntermediateFieldDetComplex
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix Polynomial
open aux_sym_7836 (AuxNs5604 aux_sym_3395 Eqv aux_sym_3308)
open AuxNs2424 (aux_sym_7783)
open Top (aux_sym_6424)
def polyDetPrimeDef : Prop := ∀ n, aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 n) (aux_sym_4729.Y.aux_sym_326 3) aux_sym_4729.Y.aux_sym_10453 fun c => 0 < c ∧ ∀ (δ : aux_sym_5046 n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : aux_sym_5046 n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ polyComplexAevalDef_2 (aux_sym_638 δ) P
def auxDef_5021 : Prop := auxDef_13856 → auxDef_3881 → auxDef_8201 → polyDetPrimeDef
def primeDef_11 : Prop := ∀ (n r : ℕ) [Fact r.Prime], aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 r)) (aux_sym_4729.Y.aux_sym_326 2) aux_sym_4729.Y.aux_sym_10453 fun c => 0 < c ∧ ∀ (ζ : aux_sym_5046 n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
end aux_sym_6671.AuxNs5964
