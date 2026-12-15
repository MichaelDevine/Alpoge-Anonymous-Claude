import Proofs.CoreArithmetic.MatrixLinearNs184CoreArithmeticExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

def IsFinrankCardExistsPred8 : Prop :=
  ContainsSpecialLinear 4 → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ c * Module.finrank ℚ K ^ 1080

def IsFinrankExistsPred184 (de : ℕ) : Prop :=
  2 ≤ de → ContainsSpecialLinear de → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (x : Option K),
    ¬ IsCoreArithmeticExistsPred306 f x → size f / (de : ℝ) ^ (c * Module.finrank ℚ K ^ 1080) ≤ logHeightDef_4 f x

end MatrixLinearNs184
