import Proofs.CoreArithmetic.WittSubspaceNs38CoreArithmeticEq

section

namespace ExplicitBounds.CountingFieldsBounds
open CountingFields ExplicitBounds.CountingFieldsBounds.WittSubspaceNs38

def AllCountsWith (C : ℕ → ℕ) : Prop :=
    UnramifiedOutsideWith C ∧ DiscriminantMultiplicityWith C ∧ NearlyLinearWith C ∧
  MalleUpperWith C ∧ ClassGroupTorsionWith C

theorem combinatorics_graph_le_lem_98 {a b : ℕ} (h : a ≤ b) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : a * x ^ t ≤ b * x ^ t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.rpow_nonneg hx t)

end ExplicitBounds.CountingFieldsBounds

end
