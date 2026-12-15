import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_5598 : IsMatrixLinearEqPred1060 := by
  intro G h_mem_hyp_248 h_eq_hyp_8192 h_step_hyp_9172 hU L Ω F _ _ _ _ _ _ t hB X b S M hM β a ha
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hR := G.val_fld_1726.mean L Ω t hB
  have hV := hM.toCoreArithmeticNs1792
  have g1 := fun i => ((h_mem_hyp_248 L Ω F t hB X b).2 S M.toCoreArithmeticNs3360 hV i).2.1
  have h_eq_hyp_4736 := (h_eq_hyp_8192 L Ω F t hB X b S M hM β).2.2.1
  obtain ⟨log_height_finrank_ne_zero_lem_6, log_height_finrank_exists_lem_10, h_step_hyp_6572⟩ := h_step_hyp_9172 L Ω F t hB X b S M hM β
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := h_step_hyp_6572 a ha
  have p0 : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ξ hξ => zpow_ne_zero _ fun h => by simpa [h] using (log_height_finrank_ne_zero_lem_6 ξ (m1 ξ hξ)).1
  generalize hp : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at log_sum_prod_exists_lem p0
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at h_eq_hyp_4736
  have linear_recurrence_eq_lem_96 := div_ne_zero ha p0
  have f1 : ∀ x, M.Over x β → x.nat_deg_exists_lem (a / p) = 0 := fun x hx => by rw [x.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 ha p0, (log_sum_prod_exists_lem x hx).2, sub_self]
  obtain ⟨c, c0, hc⟩ := hV.core_arithmetic_lt_of_matrix_lem (g1 β.1) linear_recurrence_eq_lem_96
  have linear_recurrence_eq_lem_476 : β ∉ S.convexMeasureDef_14 → β.2.nat_deg_exists_lem (M.red β.1 (c • (a / p))) = 0 := fun hβ => by
    have := hM.sum_le_lem_1498 hC hR g1 β linear_recurrence_eq_lem_96
    rw [if_neg hβ, add_zero, hV.core_arithmetic_eq_lem_3826 hC hR _ hc] at this
    exact this.symm.trans (core_arithmetic_ne_zero_lem_580 f1)
  generalize hk : β.2.nat_deg_exists_lem (M.red β.1 (c • (a / p))) = k at linear_recurrence_eq_lem_476
  have artinGaloisDef_1474 : M.v β.1 (M.par β ^ k) = 1 := by rw [map_zpow₀, h_eq_hyp_4736, one_zpow]
  have u1 : M.v β.1 (c • (a / p) / M.par β ^ k) = 1 := by rw [map_div₀, hc, artinGaloisDef_1474, div_one]
  have wittMvpolyPolyDef_84 : β.2.nat_deg_exists_lem (M.red β.1 (c • (a / p) / M.par β ^ k)) = 0 := by
    rw [hV.core_arithmetic_eq_lem_23342 hc.le artinGaloisDef_1474, β.2.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 ((hV.core_arithmetic_iff_lem_1046 hc.le).mp hc) ((hV.core_arithmetic_iff_lem_1046 artinGaloisDef_1474.le).mp artinGaloisDef_1474),
      hV.abs_eq_lem_188 h_eq_hyp_4736, β.2.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 ((hV.core_arithmetic_iff_lem_1046 h_eq_hyp_4736.le).mp h_eq_hyp_4736), (hM.par β).2.1, hk, mul_one, sub_self]
  have convexMeasureDef_642 := (β.2.core_arithmetic_iff_lem_16 hC ((hV.core_arithmetic_iff_lem_1046 u1.le).mp u1) (.inr wittMvpolyPolyDef_84.ge)).mpr wittMvpolyPolyDef_84
  have l1 := β.2.core_arithmetic_eq_lem_11278 hC (a := M.red β.1 (c • (a / p) / M.par β ^ k)) (.inr wittMvpolyPolyDef_84.ge)
  generalize β.2.val (M.red β.1 (c • (a / p) / M.par β ^ k)) = l at convexMeasureDef_642 l1
  have lb := b.core_arithmetic_le_lem_50 (inv_ne_zero convexMeasureDef_642)
  have mvpolyPolyDef_976 : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero convexMeasureDef_642)
  refine ⟨(algebraMap L Ω l⁻¹ * c)⁻¹, k, m, _, inv_ne_zero (mul_ne_zero mvpolyPolyDef_976 c0), linear_recurrence_eq_lem_476, m1,
    hU L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (c • (a / p) / M.par β ^ k)) (fun x hx => ?_)
      (by rw [hV.core_arithmetic_le_lem_834, lb, u1, one_mul]) ?_, ?_, fun x hx => (log_sum_prod_exists_lem x hx).1⟩
  · rw [Algebra.smul_def, x.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 mvpolyPolyDef_976,
      x.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 (smul_ne_zero c0 linear_recurrence_eq_lem_96) (zpow_ne_zero _ x0), Algebra.smul_def,
      x.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 c0, f1 x hx, x.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 x0]
    by_cases hβ : β ∈ S.convexMeasureDef_14
    · simp [log_height_finrank_exists_lem_10 hβ x hx]
    · simp [linear_recurrence_eq_lem_476 hβ]
  · have := β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 (β.2.artin_galois_eq_lem_1500 hC.val_fld_270 l⁻¹) l1
    rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ convexMeasureDef_642, map_one, ← hV.core_arithmetic_eq_lem_22518 lb.le u1.le] at this
  · have := zpow_ne_zero k x0
    rw [hp, smul_div_assoc, smul_smul, mul_smul_comm, inv_smul_smul₀ (mul_ne_zero mvpolyPolyDef_976 c0)]
    field_simp

end Arithmetic2.CoreArithmeticNs3662.Local2
