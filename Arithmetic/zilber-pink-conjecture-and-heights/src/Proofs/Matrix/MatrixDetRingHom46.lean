import Proofs.NumberField.NumberFieldMatrixPrime3
import Proofs.Padic.PadicPolyMatrixEq10
import Proofs.IntermediateField.IntermediateFieldPolyMatrixMem5
import Proofs.Polynomial.PolyIdealLocalRingDefs
import Proofs.Galois.GaloisIntermediateFieldNumberField53

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_4729.AuxNs4961
open aux_sym_6671.aux_sym_4504.B (U)
def complexDef_53 : Prop := ∀ R (a : ℂ), aux_sym_6058 R → aux_sym_1701 R a → ∃ c ≤ A 9 R, aux_sym_2926 (aux_sym_6390.AuxNs4163.ring_hom_complex_lt_lem_5 (a := a)) c
def auxDef_6351 : Prop := ∀ R (a : ℂ), aux_sym_6058 R → aux_sym_1701 R a → ∃ c ≤ A 9 R, aux_sym_2926 (B.ring_hom_prime_lt_lem (a := a)) c
def auxDef_11241 : Prop := ∀ R (a b : ℂ), aux_sym_6058 R → aux_sym_1701 R a → aux_sym_1701 R b → ∃ z : ℂ, aux_sym_1701 (A 9 R) z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ a = a ∧ σ b = b
def ringHomComplexDef_56 : Prop := ∀ R (a : ℂ), aux_sym_1701 R a → ∀ σ : ℂ ≃+* ℂ, AuxNs5964.aux_sym_34 (.adjoin ℚ {a}) (σ ^ R.factorial)
def detComplexDef_9 : Prop := ∀ R n (P : aux_sym_5046 n ℂ), aux_sym_6058 R → n ≤ R → (∀ i j, aux_sym_1701 R (P i j)) → aux_sym_1701 (A 9 R) P.det⁻¹ ∧ ∀ i j, aux_sym_1701 (A 9 R) (P⁻¹ i j)

end aux_sym_4729.AuxNs5718
