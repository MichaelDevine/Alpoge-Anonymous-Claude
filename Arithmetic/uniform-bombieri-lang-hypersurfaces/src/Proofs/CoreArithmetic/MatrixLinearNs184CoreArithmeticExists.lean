import Proofs.AbelianHeights.MatrixLinearNs184NumberFieldAbelianHeightsNs180

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

def IsCoreArithmeticExistsPred306 {K : Type} [Field K] {de : ℕ} (f : AbelianHeightsNs180 K de) (x : Option K) : Prop :=
  ∃ m n : ℕ, m < n ∧ ∃ c : K, c ≠ 0 ∧
    f.arithmeticAction^[n] (mvpolyPolyMatrixDef_112 x) = c • f.arithmeticAction^[m] (mvpolyPolyMatrixDef_112 x)

def IsFinrankCardExistsPred20 (de : ℕ) : Prop :=
  2 ≤ de → ContainsSpecialLinear de →
    ∃ c : ℕ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (T : Finset (Option K)),
        (∀ x ∈ T, IsCoreArithmeticExistsPred306 f x) →
        (T.card : ℝ) ≤ (c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ)

end MatrixLinearNs184
