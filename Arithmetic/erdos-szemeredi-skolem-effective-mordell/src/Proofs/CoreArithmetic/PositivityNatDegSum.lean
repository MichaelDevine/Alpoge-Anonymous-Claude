import Proofs.CoreArithmetic.PositivityInjNeZero
import Proofs.CoreArithmetic.Subspace2CoreArithmetic2172

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

theorem nat_deg_sum_eq_lem_4 : IsInjNeZeroPred4 := by
  intro s β Q hβ h_ne_zero_hyp_1696 hQ
  exact core_arithmetic_eq_lem_16672 ℂ (∑ i, ((Q i).natDegree + 1)) s β Q hβ h_ne_zero_hyp_1696 le_rfl
    fun k _ => hQ k

end Arithmetic2.Roth.Positivity
