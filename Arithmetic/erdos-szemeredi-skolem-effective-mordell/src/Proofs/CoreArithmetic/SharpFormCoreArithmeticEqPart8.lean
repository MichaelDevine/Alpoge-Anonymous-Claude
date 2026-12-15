import Proofs.CoreArithmetic.PolynomialRingsNs1440AbsLe304

namespace Arithmetic2.V.SharpForm
open PolynomialRingsNs1440

theorem core_arithmetic_eq_lem_12062 : PolynomialRingsNs1440 := by
  intro hPL h_step_hyp_40508 h_step_hyp_21180 hLP h_step_hyp_1986 hSR hCe h_step_hyp_28634 hBC h_step_hyp_24600 h_le_hyp_3870 h_le_hyp_14450 e err hDF
  exact polynomial_rings_eq_lem_4060 hPL h_step_hyp_40508 h_step_hyp_21180 hLP h_step_hyp_1986 hSR hCe h_step_hyp_28634 hBC h_step_hyp_24600 h_le_hyp_3870 (h_le_hyp_14450 e err hDF) artinGaloisDef_780 _ _ fun g j =>
    core_arithmetic_exists_lem_1372 ((Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))

end Arithmetic2.V.SharpForm
