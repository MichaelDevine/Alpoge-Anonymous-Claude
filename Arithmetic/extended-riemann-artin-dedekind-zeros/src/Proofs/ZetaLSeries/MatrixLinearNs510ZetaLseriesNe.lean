module

public import Proofs.ZetaLSeries.MatrixLinearNs510LogPrimeDiff
public import Proofs.CoreArithmetic.MatrixLinearNs510CoreArithmeticNe
public import Proofs.ZetaLSeries.MatrixLinearNs510DerivLogEq
public import Proofs.ZetaLSeries.MatrixLinearNs510CoeffNormLe
public import Proofs.ComplexAnalytic.AnalyticZeroFreeDiffOnDiff

@[expose] public section

namespace AnalyticZeroFree.MatrixLinearNs510

theorem zeta_lseries_ne_zero_lem_8 (hB : GaloisStruct8) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    χ.LFunction s ≠ 0 := by
  obtain ⟨G, h_eq_hyp_7670, h_deriv_eq_hyp_16⟩ := log_prime_prop_of_diff_on_diff_lem_4 hB hχ
  obtain ⟨h, h_nat_deg_le_hyp_12, h_step_hyp_43266⟩ := prime_sum_lt_of_diff_on_diff_lem χ
  have hP : ∀ w : ℂ, 1 < w.re →
      HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, χ (p : ℕ) * (p : ℂ) ^ (-z))
        (-(G w + ((0 : ℕ) : ℂ) / (w - 1))) w := by
    intro w hw
    have hd := has_deriv_log_eq_of_norm_lem (a := fun n : ℕ => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ _) hw
    rw [h_deriv_eq_hyp_16 w hw]
    simpa using hd
  obtain ⟨Z, h_diff_on_diff_hyp_30, h_step_hyp_1654, hZne⟩ := core_arithmetic_ne_zero_of_diff_on_diff_lem 0 h_nat_deg_le_hyp_12 h_eq_hyp_7670 hP h_step_hyp_43266
  have hL : DifferentiableOn ℂ χ.LFunction {w : ℂ | 1 / 2 < w.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have h_zmod_eq_hyp_14 := abs_lt_of_diff_on_diff_lem (by norm_num) h_diff_on_diff_hyp_30 hL
    (fun w hw => by simpa using h_step_hyp_1654 w hw)
  rw [← h_zmod_eq_hyp_14 hs]
  exact hZne s hs

end AnalyticZeroFree.MatrixLinearNs510
