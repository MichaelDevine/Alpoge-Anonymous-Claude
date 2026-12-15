module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic1364

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open Filter Topology

def IsTendstoAbsExistsPred (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∃ L : ℝ, Tendsto (sumDef_616 A) atTop (𝓝 L) ∧
    ∀ j N : ℕ, sumDef_286 c a j ≤ N → |sumDef_616 A N - L| ≤ 1 / ((j : ℝ) + 1)

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
