import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem matrix_linear_eq_lem_850 : IsMatrixLinearEqPred1104 := by
  intro hC L K _ _ _ _ X E hE h_mem_hyp_370 P hP
  have hI := hC.val_fld_2362
  have hM := hC.val_eq_lem_308
  set D : SchemesCurvesNs8 L K := (2 : ℤ) • X.K + (E + Finsupp.single P 1) with hD
  have hs1 : SchemesCurvesNs8.deg_ne_lem (Finsupp.single P (1 : ℤ) : SchemesCurvesNs8 L K) = 1 := by
    simp [SchemesCurvesNs8.deg_ne_lem]
  have h_step_hyp_35106 : (2 : ℤ) * genus L K ≤ D.deg_ne_lem := by
    rw [hD, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, hC.val_fld_2456 L K X, hs1]
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, hC.val_fld_2456 L K X] at h_mem_hyp_370
    linarith
  have hnb := hC.val_fld_6142 L K D P h_step_hyp_35106
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : matrixDef_200 L (D - Finsupp.single P 1) < matrixDef_200 L D := by
    refine lt_of_le_of_ne (artin_galois_le_lem_3462 hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra coeff_ne_zero_of_val_lem
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm coeff_ne_zero_of_val_lem), sub_zero]
  rw [hQP] at hQ
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := fun h => hQ (Or.inl h)
  have h_eq_hyp_4868 : P.nat_deg_exists_lem q < -((D - Finsupp.single P 1 : SchemesCurvesNs8 L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have IsSumExistsPred28 := (P.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_1442).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h_eq_hyp_4868
  have h_eq_hyp_7458 : D P = 2 * X.K P + 2 := by
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, hP]
    ring
  have hz := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  obtain ⟨hDz, hK⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hz
  have hw0 : (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero h_step_hyp_21172 hDz)
  have h_step_hyp_13400 : P.nat_deg_exists_lem (q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2) = 0 := by
    rw [hM L K P _ _ polynomial_rings_eq_lem_1442 hw0, P.artin_galois_eq_lem_18 hM (div_ne_zero h_step_hyp_21172 hDz), P.sum_prod_ne_zero_lem_10 hM h_step_hyp_21172 hDz, hz]
    push_cast
    omega
  have core_arithmetic_eq_lem_15176 : P.val (q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2) ≠ 0 :=
    (P.core_arithmetic_iff_lem_16 hC (mul_ne_zero polynomial_rings_eq_lem_1442 hw0) (Or.inr h_step_hyp_13400.ge)).2 h_step_hyp_13400
  refine ⟨(P.val (q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2))⁻¹ • q, Submodule.smul_mem _ _ hqm, ?_⟩
  rw [smul_mul_assoc, P.val_eq_of_prime_spectrum_ideal_lem hC _ (Or.inr h_step_hyp_13400.ge), inv_mul_cancel₀ core_arithmetic_eq_lem_15176]

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
