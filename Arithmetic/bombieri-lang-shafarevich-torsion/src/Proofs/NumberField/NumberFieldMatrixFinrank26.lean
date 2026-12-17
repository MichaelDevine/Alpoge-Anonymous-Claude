import Proofs.Finset.ExpFinsetCardEq2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def auxDef_11241 : Prop := ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 0 R₀ ∧
  ∀ Y aux_sym_2733 : ℕ, 2 ≤ Y → 0 < aux_sym_2733 → aux_sym_2733 ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ aux_sym_2733
def numberFieldFinrankLogDef_103 : Prop := ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 0 R₀ ∧
  ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p

end aux_sym_9078.aux_sym_6091
