import Proofs.NumberField.NumberFieldFinrankFinset

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

def weierstrassNumberFieldFinrankDef_16 : Prop :=
  aux_sym_6058 4 → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ c * Module.finrank ℚ K ^ 1080

def numberFieldFinrankOptionDef_2 (de : ℕ) : Prop :=
  2 ≤ de → aux_sym_6058 de → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (x : Option K),
    ¬ optionDef_91 f x → size f / (de : ℝ) ^ (c * Module.finrank ℚ K ^ 1080) ≤ filterDef_7 f x

end AuxNs604
