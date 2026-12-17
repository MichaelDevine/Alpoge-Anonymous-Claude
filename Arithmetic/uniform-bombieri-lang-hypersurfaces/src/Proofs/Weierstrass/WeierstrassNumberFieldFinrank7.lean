import Proofs.NumberField.NumberFieldFinrankFinset

set_option autoImplicit false

namespace AuxNs4446
open AuxNs604

def const (de : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ 2 ^ (16 * de) ^ 300

def numberFieldFinrankDef_13 : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (T : Finset (Option K)),
    (∀ x ∈ T, filterDef_7 f x ≤ size f / ((const de * Module.finrank ℚ K ^ 1080 : ℕ) : ℝ)) →
      T.card ≤ const de * Module.finrank ℚ K ^ 1080

def numberFieldFinrankFinsetDef_28 : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (T : Finset (Option K)),
    (∀ x ∈ T, optionDef_91 f x) → T.card ≤ const de * Module.finrank ℚ K ^ 1080

def weierstrassNumberFieldFinrankDef_60 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ const 4 * Module.finrank ℚ K ^ 1080

def numberFieldFinrankOptionDef : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (x : Option K),
    ¬ optionDef_91 f x → size f / (de : ℝ) ^ (const de * Module.finrank ℚ K ^ 1080) ≤ filterDef_7 f x

end AuxNs4446
