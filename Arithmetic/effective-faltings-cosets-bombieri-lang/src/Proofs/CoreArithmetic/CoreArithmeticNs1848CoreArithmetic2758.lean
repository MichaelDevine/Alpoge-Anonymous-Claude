import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmetic884
import Proofs.WittSubspace.PolynomialRingsNs106WeightedHomogEq

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 TensorLiouvilleTellNs

private theorem core_arithmetic_prop_lem_2758 {A G : ℕ → ℕ} (base : IsCoreArithmeticEqPred1716 A) (k : ℕ)
    (hG : ∀ b, jump^[k] A b ≤ G b) : CoreArithmeticStruct370 G :=
  base.2.1 G fun b => by
    have h := base.1.core_arithmetic_le_lem_2706 0 k b
    rw [Nat.zero_add] at h
    exact h.trans (hG b)

private theorem core_arithmetic_prop_lem_3868 {K G : ℕ → ℕ} (hK : CoreArithmeticNs3170 K) (hG : ∀ b, jump K b ≤ G b) :
    Lift K^[99] G := by
  refine ⟨hK.iterate (by norm_num), fun b => ?_⟩
  have e : 99 * 99 = 99 ^ 2 := by norm_num
  rw [← Function.iterate_mul, e]
  exact (hK.core_arithmetic_le_lem_926 (by norm_num) b).trans (hG b)

theorem core_arithmetic_eq_lem_25248 : IsCoreArithmeticEqPred1920 → Arithmetic2.V.MatrixLinearNs768.IsCoreArithmeticEqPred2984 → IsCoreArithmeticEqPred2130 := by
  intro all matrix_linear_dvd_of_ideal_prime_lem A base G' hG'
  have hK : CoreArithmeticNs3170 (jump^[9] A) := base.1.abs_le_lem_2052 9
  have core_arithmetic_prop_lem_2186 : IsCoreArithmeticEqPred762 (jump^[9] A) := all A base _ fun _ => le_rfl
  have h_step_hyp_32592 : CoreArithmeticStruct370 (jump^[9] A) := core_arithmetic_prop_lem_2758 base 9 fun _ => le_rfl
  have h_step_hyp_5692 : CoreArithmeticStruct370 (jump^[9] A)^[99] :=
    core_arithmetic_prop_lem_2758 base 9 fun b => by
      have h := hK.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (b := b) (b' := b) (by norm_num) le_rfl
      rw [Function.iterate_one] at h
      exact h
  have h_step_hyp_5376 : IsMvpolyPolyFinrankLePred (jump^[9] A)^[99] :=
    CoreArithmeticNs1714.core_arithmetic_prop_lem_962.quot _ _ ⟨hK, fun _ => le_rfl⟩ h_step_hyp_32592.core_arithmetic_eq_lem_13418.2.2.1 core_arithmetic_prop_lem_2186.1
  have lift : Lift (jump^[9] A)^[99] G' := core_arithmetic_prop_lem_3868 hK fun b => by
    have h := hG' b
    rw [Function.iterate_succ_apply'] at h
    exact h
  exact matrix_linear_dvd_of_ideal_prime_lem Arithmetic2.V.PolynomialRingsNs106.witt_subspace_eq_lem_1648 _ _ lift h_step_hyp_5376 h_step_hyp_5692.card_le_lem_860 h_step_hyp_5692.mvpolyPolySuppDef_58

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
