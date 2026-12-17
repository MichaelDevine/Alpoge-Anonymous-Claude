import Proofs.NumberField.NumberFieldMvpolyMatrixDefs2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

def optionDef_91 {K : Type} [Field K] {de : ℕ} (f : AuxNs2124 K de) (x : Option K) : Prop :=
  ∃ m n : ℕ, m < n ∧ ∃ c : K, c ≠ 0 ∧
    f.aux_sym_47^[n] (aux_sym_8458 x) = c • f.aux_sym_47^[m] (aux_sym_8458 x)

def numberFieldFinrankFinsetDef_26 (de : ℕ) : Prop :=
  2 ≤ de → aux_sym_6058 de →
    ∃ c : ℕ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (T : Finset (Option K)),
        (∀ x ∈ T, optionDef_91 f x) →
        (T.card : ℝ) ≤ (c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ)

end AuxNs604
