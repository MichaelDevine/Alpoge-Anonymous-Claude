import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

namespace CoreArithmeticNs3428

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem core_arithmetic_prop_lem_82 (hC : LinearRecurrenceNs64) (X : Frame k F) (P : Place k F) {q : F} (hq : q ∈ X.R 2 0) :
    P.suppSumProdDef (0 - 2 * X.K P) q := by
  have h := (hC.val_fld_2362 k F _ q).1 hq P
  simpa [Finsupp.add_apply, Finsupp.smul_apply] using h

end CoreArithmeticNs3428

open CoreArithmeticNs3428 in
theorem core_arithmetic_eq_lem_8862 : IsMatrixLinearEqPred884 := by
  intro hC h_step_hyp_30316 h_step_hyp_39332 k F _ _ _ _ X d a D z N hl hp q hq
  have hM := hC.val_eq_lem_308
  unfold sumDef_80
  rw [finsum_eq_sum_of_support_subset _ (s := D) ?_]
  · refine Finset.sum_congr rfl fun P hP => ?_
    have hz := (hp.1 P hP).1
    obtain ⟨matrix_linear_le_lem_250, -, -, -, IsSumExistsPred28, -, -, -, hK, hres⟩ := h_step_hyp_30316 k F X P (z P) hz
    have coreArithmeticDef_1500 := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
    have hdiff := ((h_step_hyp_39332 k F X d a hl).2 P (z P) hz).2.2.1 P.polynomial_rings_exists_lem_18 coreArithmeticDef_1500
    have norm_le_lem_540 := core_arithmetic_prop_lem_82 hC X P hq
    have mvpoly_poly_tot_deg_le_lem_206 : P.suppSumProdDef (0 - 1 * X.K P) (q * (a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18 - a (z P) / X.D (z P))) := by
      have := P.matrix_linear_le_lem_176 hM norm_le_lem_540 hdiff
      convert this using 1; ring
    have hreg := (hK 1 0 _).1 mvpoly_poly_tot_deg_le_lem_206
    have witt_subspace_eq_zero_lem_174 := (IsSumExistsPred28 0 _).1 (by simpa using hreg) (-1) (by norm_num)
    rw [hres]
    have key : q * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18 / X.D (z P) = q / X.D (z P) ^ 2 * a (z P) +
        q * (a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18 - a (z P) / X.D (z P)) / X.D (z P) := by
      ring
    rw [key, matrix_linear_le_lem_250, witt_subspace_eq_zero_lem_174, add_zero]
  · intro P hP
    by_contra h_step_hyp_56208
    apply hP
    have coreArithmeticDef_1500 := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
    obtain ⟨-, -, -, -, -, -, -, -, hK, -⟩ := h_step_hyp_30316 k F X P P.polynomial_rings_exists_lem_18 coreArithmeticDef_1500
    have norm_le_lem_540 := (hK 2 0 q).1 (core_arithmetic_prop_lem_82 hC X P hq)
    have h1 : P.suppSumProdDef 0 (q / X.D P.polynomial_rings_exists_lem_18 ^ (2 : ℤ) * a P.polynomial_rings_exists_lem_18) := by
      simpa using P.matrix_linear_le_lem_176 hM norm_le_lem_540 (hp.2 P h_step_hyp_56208)
    have h2 : P.suppSumProdDef (0 - 1 * X.K P) (q * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) := by
      refine (hK 1 0 _).2 ?_
      convert h1 using 1; simp only [zpow_one, zpow_two]; ring
    exact hC.val_fld_6264 k F X P _ (by simpa using h2)

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
