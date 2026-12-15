import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_20008 : IsMatrixLinearEqPred1226 := by
  intro cl hK prop_fld_2140 hL k F _ _ _ _ X i s hs
  have hM := cl.val_eq_lem_308
  have hloc := (hK k F X).1
  have first : ∀ (P : Place k F) (e e' : ℤ), s ∈ box (core_arithmetic_eq_lem_236 P e) (core_arithmetic_eq_lem_236 P e') →
      P.suppSumProdDef (e + e' - i * X.K P) (artinGaloisDef_1108 X.D i s) := by
    intro P e e' prod_prop_lem
    obtain ⟨z, hz⟩ := cl.val_fld_3306 k F P
    have h_step_hyp_21172 : z ≠ 0 := fun h => by
      rw [h, Place.artin_galois_eq_zero_lem_4] at hz
      exact zero_ne_one hz
    obtain ⟨hDz, hKP⟩ := X.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 P hz
    obtain ⟨core_arithmetic_eq_lem_15176, heq⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs
    have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℤ, P.suppSumProdDef (-n) (z ^ (-n)) := fun n => Or.inr (by rw [P.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, hz]; simp)
    have h_mem_hyp_1012 : ((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s ∈ box (core_arithmetic_eq_lem_236 P 0) (core_arithmetic_eq_lem_236 P 0) := by
      refine matrix_linear_mem_lem_1666 (fun f hf => ?_) (fun f hf => ?_) prod_prop_lem
      · rw [hloc] at hf ⊢
        simpa using P.matrix_linear_le_lem_176 hM (deriv_coeff_nat_deg_le_lem_6 e) hf
      · rw [hloc] at hf ⊢
        simpa using P.matrix_linear_le_lem_176 hM (deriv_coeff_nat_deg_le_lem_6 e') hf
    have hreg : P.suppSumProdDef 0 (artinGaloisDef_1108 ((X.D z)⁻¹ • X.D) i (((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s)) := by
      refine matrix_linear_prop_of_submodule_lem_96 (p := fun t => P.suppSumProdDef 0 (artinGaloisDef_1108 ((X.D z)⁻¹ • X.D) i t)) (fun f hf g hg => ?_)
        (fun a b ha hb => ?_) h_mem_hyp_1012
      · rw [matrix_linear_eq_lem_5928]
        rw [hloc] at hf hg
        simpa using P.matrix_linear_le_lem_176 hM hf (((prop_fld_2140 k F X P z hz).2 g hg).1 i)
      · rw [map_add]
        exact cl.artinGaloisDef_482 k F P 0 _ _ ha hb
    rw [heq] at hreg
    by_cases hg0 : artinGaloisDef_1108 X.D i s = 0
    · rw [hg0]
      exact P.matrix_linear_le_lem_2294 _
    · refine Or.inr ?_
      have hw0 : (X.D z)⁻¹ ≠ 0 := inv_ne_zero hDz
      have h2 : z ^ (-e) * z ^ (-e') ≠ 0 := mul_ne_zero (zpow_ne_zero _ h_step_hyp_21172) (zpow_ne_zero _ h_step_hyp_21172)
      have h3 : z ^ (-e) * z ^ (-e') * (X.D z)⁻¹ ^ i ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ hw0)
      have mvpoly_poly_tot_deg_le_lem_206 := (P.matrix_linear_iff_lem_570 (mul_ne_zero h3 hg0)).1 hreg
      rw [hM k F P _ _ h3 hg0, hM k F P _ _ h2 (pow_ne_zero _ hw0),
        hM k F P _ _ (zpow_ne_zero _ h_step_hyp_21172) (zpow_ne_zero _ h_step_hyp_21172), P.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, P.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172,
        P.artin_galois_eq_lem_18 hM hw0, P.artin_galois_eq_lem_9850 hM hDz, hz] at mvpoly_poly_tot_deg_le_lem_206
      rw [hKP]
      linarith
  refine ⟨first, fun E E' prod_prop_lem => ?_⟩
  rw [cl.val_fld_2362]
  intro P
  have hLE := ((hK k F X).2 E).1
  have h_eq_hyp_7068 := ((hK k F X).2 E').1
  have hb : s ∈ box (core_arithmetic_eq_lem_236 P (-E P)) (core_arithmetic_eq_lem_236 P (-E' P)) :=
    matrix_linear_subset_lem_60 (by rw [hLE]; exact iInf_le _ P) (by rw [h_eq_hyp_7068]; exact iInf_le _ P) prod_prop_lem
  refine P.sum_mem_lem_1812 (le_of_eq ?_) (first P _ _ hb)
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
