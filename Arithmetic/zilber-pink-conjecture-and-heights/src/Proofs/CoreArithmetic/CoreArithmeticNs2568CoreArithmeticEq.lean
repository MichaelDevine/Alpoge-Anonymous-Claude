import Proofs.LinearRecurrence.CoreArithmeticNs2568AbsLe2350
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
section h_step_hyp_57140
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : MatrixMatrixSumStruct n)
variable [CharZero K]
end h_step_hyp_57140
section h_step_hyp_1946
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K]
variable {L K}
end h_step_hyp_1946
section h_step_hyp_4542
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K]
end h_step_hyp_4542
theorem core_arithmetic_eq_lem_5012 [PureShimuraBounds.T.Sc] : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred356 := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, hf⟩ := linear_recurrence_le_lem_80 v L ok
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact linear_recurrence_mem_lem_106 hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have matrix_det_le_of_cont_lem : ad L K (k.1 *ᵥ y) = linearRecurrenceDef_64 k (ad L K y) := hk.matrix_linear_eq_lem_11628 k.mul_inv y
    refine ⟨by rw [matrix_det_le_of_cont_lem]; exact hn.map (linearRecurrenceDef_64 k), ?_⟩
    rw [matrix_det_le_of_cont_lem, ← IsNilpotent.map_exp hn (linearRecurrenceDef_64 k), ← hg]
    rfl
  · intro y hy
    refine ⟨linearRecurrenceDef_106 hy, ⟨hy, rfl⟩, ⟨by rw [PureShimura.L.matrix_linear_eq_lem_11984]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [PureShimura.L.matrix_linear_eq_lem_11984]
    intro r abelianHeightsDef_526 IsCoreArithmeticEqPred2272 hr
    have hA := matrix_le_lem_82 v L abelianHeightsDef_526 hr
    show MatrixLinearNs2280 v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (linear_recurrence_eq_zero_lem_46 hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (MatrixLinearNs2280 v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg matrix_linear_eq_lem_4104 c) abelianHeightsDef_526) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine linear_recurrence_le_lem_28 (linear_recurrence_prop_lem_60 hq matrix_linear_eq_lem_4104 (abs_le_lem_1276 abelianHeightsDef_526 hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ abelianHeightsDef_526 IsCoreArithmeticEqPred2272 i) matrix_linear_eq_lem_4104) abelianHeightsDef_526
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 hi') abelianHeightsDef_526
end PureShimura.CoreArithmeticNs2568
