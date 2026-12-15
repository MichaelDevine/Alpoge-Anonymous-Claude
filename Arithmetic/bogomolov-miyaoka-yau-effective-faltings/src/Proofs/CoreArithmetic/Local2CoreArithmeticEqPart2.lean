import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_22198 : IsMatrixLinearEqPred1922 := by
  intro G hS h_eq_hyp_8192 h_step_hyp_9172 hR hVx
  have cl := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  suffices h : IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.nat_deg_exists_lem (M.gen X β) = X.K x) ∧
      M.val_le_lem_110 X (-1) β.1 (M.gen X β) = 1 ∧ β.2.nat_deg_exists_lem (M.norm_le_lem_972 X (-1) (M.gen X β) β.1 / S.gen β) = 0 ∧
      (β ∈ S.convexMeasureDef_14 → M.gen X (S.matrix_linear_eq_lem_3368 β) = -M.gen X β ∧ β.2.suppSumProdDef 1 (M.norm_le_lem_972 X (-1) (M.gen X β) β.1 / S.gen β - 1)) by
    refine ⟨fun L Ω F _ _ _ _ _ _ t hB X b S M hM β => ?_, fun L Ω F _ _ _ _ _ _ t hB X b S M hM β =>
      (h L Ω F t hB X b S M hM β).2.2.2⟩
    obtain ⟨h1, h2, h3, h4⟩ := h L Ω F t hB X b S M hM β
    refine ⟨h1, h2, ?_, h3⟩
    by_cases hβ : β ∈ S.convexMeasureDef_14
    · have := (h L Ω F t hB X b S M hM (S.matrix_linear_eq_lem_3368 β)).2.1
      rwa [(h4 hβ).1, ComplexAnalyticNs64.val_le_lem_110, neg_div, Valuation.map_neg] at this
    · rwa [S.core_arithmetic_iff_lem_156.1 hβ]
  intro L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hV := hM.toCoreArithmeticNs1792
  have basic : ∀ γ : S.CoreArithmeticNs3758, M.v γ.1 (X.D (M.par γ) / X.D (M.z γ.1)) = 1 := fun γ => by
    obtain ⟨h1, -, h2⟩ := hVx L Ω F t hB X b S M hM γ.1
    rw [map_div₀, (h1 _ (hM.par γ).1.2.1 fun c hc => ?_).2, div_self (by simpa using h2)]
    exact ((S.X γ.1).matrix_linear_ne_zero_lem_434 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 γ.2 (hM.par γ).2.1) (by simp [hc])
  have hD : ∀ γ : S.CoreArithmeticNs3758, X.D (M.par γ) ≠ 0 := fun γ h => by simpa [h] using basic γ
  obtain ⟨co, -, v1, -⟩ := h_eq_hyp_8192 L Ω F t hB X b S M hM β
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at v1
  have hn : M.v β.1 (if β ∈ S.convexMeasureDef_14 then M.par β else 1) = 1 := by split_ifs <;> simp [v1]
  have e : M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ) =
      (if β ∈ S.convexMeasureDef_14 then M.par β else 1) / (X.D (M.par β) / X.D (M.z β.1)) := by
    rw [ComplexAnalyticNs64.gen, zpow_neg_one, div_inv_eq_mul, div_div_eq_mul_div, div_mul_eq_mul_div]
  have ho := (hM.par β).2.1
  have hu := β.2.matrix_linear_exists_lem_1188 cl.val_fld_3306
  have hu0 := β.2.matrix_linear_ne_zero_lem_230 cl.val_fld_3306
  have hr0 : M.red β.1 (M.par β) ≠ 0 := (hV.core_arithmetic_iff_lem_1046 v1.le).1 v1
  obtain ⟨d1, linear_recurrence_eq_lem_486⟩ := (S.X β.1).matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 β.2 ho
  have hrf : M.norm_le_lem_972 X (-1) (M.gen X β) β.1 =
      (if β ∈ S.convexMeasureDef_14 then M.red β.1 (M.par β) else 1) / (S.X β.1).D (M.red β.1 (M.par β)) := by
    rw [ComplexAnalyticNs64.norm_le_lem_972, e, hV.core_arithmetic_eq_lem_23342 hn.le (basic β), ← hR L Ω F t hB X b S M hM β.1 _ v1.le, ComplexAnalyticNs64.norm_le_lem_972, zpow_one]
    split_ifs <;> simp [hV.ideal_iff_lem_106]
  obtain ⟨-, hcusp, hgen, -⟩ := hS L S
  have coeff_ne_zero_of_val_lem : M.norm_le_lem_972 X (-1) (M.gen X β) β.1 ≠ 0 := by
    rw [hrf]
    split_ifs <;> simp [hr0, d1]
  have h_step_hyp_30152 : β.2.nat_deg_exists_lem (M.norm_le_lem_972 X (-1) (M.gen X β) β.1 / S.gen β) = 0 := by
    rw [β.2.sum_prod_ne_zero_lem_10 cl.val_eq_lem_308 coeff_ne_zero_of_val_lem (hgen β).1, (hgen β).2, hcusp, hrf, linear_recurrence_eq_lem_486]
    split_ifs
    · rw [β.2.sum_prod_ne_zero_lem_10 cl.val_eq_lem_308 hr0 d1, ho]
      ring
    · rw [one_div, β.2.artin_galois_eq_lem_9850 cl.val_eq_lem_308 d1]
      ring
  refine ⟨fun x hx => ?_, by rw [ComplexAnalyticNs64.val_le_lem_110, e, map_div₀, hn, basic, div_one], h_step_hyp_30152, fun hβ => ⟨?_, ?_⟩⟩
  · have := cl.val_fld_2682 Ω F X x _ (co x hx).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [this, ComplexAnalyticNs64.gen]
    split_ifs with hβ
    · rw [x.sum_prod_ne_zero_lem_10 cl.val_eq_lem_308 hx0 (hD β), (h_step_hyp_9172 L Ω F t hB X b S M hM β).2.1 hβ x hx, zero_sub]
    · rw [one_div, x.artin_galois_eq_lem_9850 cl.val_eq_lem_308 (hD β)]
  · obtain ⟨c, -, -, hc⟩ := (hM.par β).2.2 hβ
    have := congrArg X.D hc
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul] at this
    rw [ComplexAnalyticNs64.gen, ComplexAnalyticNs64.gen, if_pos hβ, if_pos (S.artin_galois_ne_zero_lem_92.2 hβ), ← neg_div, div_eq_div_iff (hD _) (hD _)]
    linear_combination this
  · have h1 := cl.val_fld_2478 L _ (S.X β.1) β.2 _ hr0
    rw [cl.val_fld_2530 L _ (S.X β.1) β.2 _ _ hu (Or.inr (by rw [β.2.sum_prod_ne_zero_lem_10 cl.val_eq_lem_308 d1 hr0, ho, linear_recurrence_eq_lem_486]; omega)), ho] at h1
    have h2 : (M.norm_le_lem_972 X (-1) (M.gen X β) β.1 / S.gen β)⁻¹ = (S.X β.1).D (M.red β.1 (M.par β)) / M.red β.1 (M.par β) *
        β.2.polynomial_rings_exists_lem_18 / (S.X β.1).D β.2.polynomial_rings_exists_lem_18 := by
      rw [hrf, MatrixLinearNs2202.gen, if_pos hβ, if_pos hβ, inv_div, div_eq_mul_inv, inv_div]
      ring
    have h3 := β.2.core_arithmetic_eq_lem_11278 cl (β.2.core_arithmetic_ne_zero_lem_790 cl (div_ne_zero coeff_ne_zero_of_val_lem (hgen β).1) h_step_hyp_30152)
    rw [congrArg β.2.val h2, h1, Int.cast_one, map_one] at h3
    simpa only [inv_inv] using β.2.combinatorics_graph_eq_lem_5392 cl h3

end Arithmetic2.CoreArithmeticNs3662.Local2
