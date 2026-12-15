import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem mvpolyPolyDef_474 : IsMatrixLinearEqPred1144 := by
  intro cl hK k F _ _ _ _ X E T M u t hu IsPolyCoeffNatDegLePred6
  have hM := cl.val_eq_lem_308
  have hA := cl.artinGaloisDef_482
  have hP1 : ∀ P : Place k F, P.nat_deg_exists_lem P.polynomial_rings_exists_lem_18 = 1 := fun P => P.matrix_linear_exists_lem_1188 cl.val_fld_3306
  have hP0 : ∀ P : Place k F, P.polynomial_rings_exists_lem_18 ≠ 0 := fun P => P.matrix_linear_ne_zero_lem_230 cl.val_fld_3306
  set MatrixLinearNs1644 : SchemesCurvesNs8 k F := ∑ Q ∈ T, Finsupp.single Q (M Q : ℤ) with h_log_hyp_324
  have h_step_hyp_25134 : ∀ Q, MatrixLinearNs1644 Q = if Q ∈ T then (M Q : ℤ) else 0 := by
    intro Q
    rw [h_log_hyp_324, Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply]
  have h_nat_deg_hyp_66 : MatrixLinearNs1644.deg_ne_lem = ∑ Q ∈ T, (M Q : ℤ) := by
    show matrixLinearDef_742 (k := k) (F := F) MatrixLinearNs1644 = _
    rw [h_log_hyp_324, map_sum]
    exact Finset.sum_congr rfl fun Q _ => polynomial_rings_eq_lem_1690 Q _
  have h_exp_le_hyp_114 : 2 * (genus k F : ℤ) - 2 < (E - MatrixLinearNs1644).deg_ne_lem := by
    rw [tot_deg_le_of_mvpoly_poly_lem_258, h_nat_deg_hyp_66]
    exact_mod_cast IsPolyCoeffNatDegLePred6
  have matrix_linear_eq_lem_7804 := ((hK k F X).2 (E - MatrixLinearNs1644)).2.2.2.2.2.2 h_exp_le_hyp_114
  let c : Place k F → ℤ → k := fun P i => t P i.toNat
  let poly : Place k F → F := fun P =>
    ∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.polynomial_rings_exists_lem_18 ^ i
  choose IsCombinatoricsGraphLePred42 h_step_hyp_57864 h_step_hyp_47024 using fun P => matrix_linear_eq_lem_7804 P (poly P / u P)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ P : Place k F, P.suppSumProdDef 1 (poly P) := by
    intro P
    show P.suppSumProdDef 1 (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.polynomial_rings_exists_lem_18 ^ i)
    refine P.sum_mem_lem_1008 hA _ _ _ fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
    have hz : P.suppSumProdDef i (P.polynomial_rings_exists_lem_18 ^ i) := Or.inr (by rw [P.artin_galois_eq_zero_lem_668 hM (hP0 P), hP1 P, mul_one])
    have h2 := P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 cl.val_fld_270 (c P i)) hz
    rw [zero_add] at h2
    exact P.sum_mem_lem_1812 hi1 h2
  have h_mem_hyp_170 : ∀ P ∈ T, IsCombinatoricsGraphLePred42 P ∈ matrixDef_200 k E := by
    intro P hP
    rw [cl.val_fld_2362]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have hh : Q.suppSumProdDef (-E Q) (poly Q / u Q) := by
        rw [div_eq_mul_inv]
        have hinv : Q.suppSumProdDef (-(E Q + 1)) (u Q)⁻¹ := Or.inr (by rw [Q.artin_galois_eq_lem_9850 hM (hu Q hP).1, (hu Q hP).2])
        have := Q.matrix_linear_le_lem_176 hM (matrix_linear_eq_of_mvpoly_poly_lem_444 Q) hinv
        exact Q.sum_mem_lem_1812 (by omega) this
      have h1 : Q.suppSumProdDef (-E Q) (IsCombinatoricsGraphLePred42 Q - poly Q / u Q) :=
        Q.sum_mem_lem_1812 (by rw [Finsupp.sub_apply, h_step_hyp_25134]; split_ifs <;> omega) (h_step_hyp_57864 Q)
      have := hA k F Q (-E Q) _ _ h1 hh
      simpa using this
    · exact Q.sum_mem_lem_1812 (by rw [Finsupp.sub_apply, h_step_hyp_25134]; split_ifs <;> omega) (h_step_hyp_47024 P Q hQ)
  refine ⟨∑ P ∈ T, IsCombinatoricsGraphLePred42 P, Submodule.sum_mem _ h_mem_hyp_170, fun P hP N hN => ?_⟩
  obtain ⟨hu0, huo⟩ := hu P hP
  have h_le_hyp_6798 : (E - MatrixLinearNs1644) P = E P - M P := by rw [Finsupp.sub_apply, h_step_hyp_25134, if_pos hP]
  have hu' : P.suppSumProdDef (E P + 1) (u P) := Or.inr huo.ge
  have h_prod_mem_hyp_4 : P.suppSumProdDef (M P + 1) ((∑ Q ∈ T, IsCombinatoricsGraphLePred42 Q) * u P - poly P) := by
    have hsplit : (∑ Q ∈ T, IsCombinatoricsGraphLePred42 Q) * u P - poly P =
        (IsCombinatoricsGraphLePred42 P - poly P / u P) * u P + (∑ Q ∈ T.erase P, IsCombinatoricsGraphLePred42 Q) * u P := by
      rw [← Finset.add_sum_erase T IsCombinatoricsGraphLePred42 hP, sub_mul, div_mul_cancel₀ _ hu0]
      ring
    rw [hsplit]
    refine hA k F P _ _ _ ?_ ?_
    · have := P.matrix_linear_le_lem_176 hM (h_step_hyp_57864 P) hu'
      rw [h_le_hyp_6798] at this
      exact P.sum_mem_lem_1812 (by omega) this
    · have hs : P.suppSumProdDef (-(E - MatrixLinearNs1644) P) (∑ Q ∈ T.erase P, IsCombinatoricsGraphLePred42 Q) :=
        P.sum_mem_lem_1008 hA _ _ _ fun Q hQ => h_step_hyp_47024 Q P (Finset.ne_of_mem_erase hQ).symm
      have := P.matrix_linear_le_lem_176 hM hs hu'
      rw [h_le_hyp_6798] at this
      exact P.sum_mem_lem_1812 (by omega) this
  have hg : P.suppSumProdDef 0 (((∑ Q ∈ T, IsCombinatoricsGraphLePred42 Q) * u P - poly P) * P.polynomial_rings_exists_lem_18 ^ (-((M P : ℤ) + 1))) := by
    have hz : P.suppSumProdDef (-((M P : ℤ) + 1)) (P.polynomial_rings_exists_lem_18 ^ (-((M P : ℤ) + 1))) :=
      Or.inr (by rw [P.artin_galois_eq_zero_lem_668 hM (hP0 P), hP1 P, mul_one])
    have := P.matrix_linear_le_lem_176 hM h_prod_mem_hyp_4 hz
    simpa using this
  have heq : (∑ Q ∈ T, IsCombinatoricsGraphLePred42 Q) * u P =
      (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.polynomial_rings_exists_lem_18 ^ i) +
      P.polynomial_rings_exists_lem_18 ^ ((M P : ℤ) + 1) * (((∑ Q ∈ T, IsCombinatoricsGraphLePred42 Q) * u P - poly P) * P.polynomial_rings_exists_lem_18 ^ (-((M P : ℤ) + 1))) := by
    rw [mul_left_comm, ← zpow_add₀ (hP0 P), add_neg_cancel, zpow_zero, mul_one]
    show _ = poly P + _
    ring
  obtain ⟨-, hc⟩ := cl.val_fld_2580 k F P P.polynomial_rings_exists_lem_18 _ _ 1 ((M P : ℤ) + 1) (c P) (hP1 P) hg (by omega) heq
  have hN' := Finset.mem_Icc.1 hN
  rw [hc N (Finset.mem_Ico.2 ⟨by exact_mod_cast hN'.1, by omega⟩)]
  simp [c]

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
