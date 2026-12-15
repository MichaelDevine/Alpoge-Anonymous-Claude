import Proofs.CoreArithmetic.MatrixLinearNs184CoreArithmeticExists

set_option autoImplicit false

namespace AbelianHeightsNs372
open MatrixLinearNs184

def const (de : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ 2 ^ (16 * de) ^ 300

def IsMvpolyPolyFinrankExistsPred18 : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (T : Finset (Option K)),
    (∀ x ∈ T, logHeightDef_4 f x ≤ size f / ((const de * Module.finrank ℚ K ^ 1080 : ℕ) : ℝ)) →
      T.card ≤ const de * Module.finrank ℚ K ^ 1080

def IsFinrankCardLePred2 : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (T : Finset (Option K)),
    (∀ x ∈ T, IsCoreArithmeticExistsPred306 f x) → T.card ≤ const de * Module.finrank ℚ K ^ 1080

def FinrankCardStruct10 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ const 4 * Module.finrank ℚ K ^ 1080

def IsFinrankLePred82 : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (x : Option K),
    ¬ IsCoreArithmeticExistsPred306 f x → size f / (de : ℝ) ^ (const de * Module.finrank ℚ K ^ 1080) ≤ logHeightDef_4 f x

end AbelianHeightsNs372
