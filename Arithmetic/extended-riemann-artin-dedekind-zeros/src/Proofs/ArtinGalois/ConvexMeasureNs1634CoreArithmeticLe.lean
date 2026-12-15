module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesLogPrimeSumPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1634LogEventually16
public import Proofs.ConvexMeasure.ConvexMeasureNs1634LogExpLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1634ConvexMeasureLog

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace ArtinDedekindLSeries.ConvexMeasureNs1634

open SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_le_lem_1162 (E : SchemesCurvesNs564 L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : SchemesCurvesNs564.ArtinGaloisNs950 L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (h_exists_hyp_250 : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (h_step_hyp_58940 : ∀ σ j, j < E.CoreArithmeticNs2718 →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ∨ Real.log (a₀ / E.expDef_24 j) < v) →
      ∀ μ ∈ E.artinGaloisDef_566 j, g σ (Real.log (a₀ / μ)) = c σ j)
    (Z U : ℝ) :
    a₀ * IsLogExpSumLePred2 E.P E.MatrixLinearNs718 Z U g -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁) / E.P *
          ((J + 1) * E.artinGaloisDef_610 + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.CoreArithmeticNs30 c := by
  classical
  have hgB : ∀ σ u, |g σ u| ≤ n := fun σ u => by rw [abs_of_nonneg (hg0 σ u)]; exact hgn σ u
  set R := (Finset.Icc 1 ⌊Z⌋₊).filter (fun k => (E.P : ℝ) ^ k ≤ Z) with hR
  set C : ℝ := (J + 1) * E.artinGaloisDef_610 + 1 / ((E.N₁ : ℝ) - 1) with hC
  set h_step_hyp_53848 : ℝ := E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁) with hμt
  set T : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ := fun k τ j =>
    if j + k * E.m₁ < E.CoreArithmeticNs2718 then E.artinGaloisDef_610 * E.expDef_24 j * (c (E.MatrixLinearNs718 ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) else 0
    with hT
  have hN1 : (1 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
    linarith
  have h_eq_hyp_4 : 0 ≤ E.artinGaloisDef_610 := mul_nonneg (by linarith) E.g.val_fld_6058.le
  have val_fld_5594 : 0 ≤ C := add_nonneg (mul_nonneg (by positivity) h_eq_hyp_4) (by positivity)
  have h_le_hyp_9078 : 0 ≤ h_step_hyp_53848 := (mul_pos E.g.val_fld_5168 (Real.exp_pos _)).le
  have val_fld_2864 : ∀ k τ j, 0 ≤ T k τ j := by
    intro k τ j
    simp only [hT]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg h_eq_hyp_4 (mul_pos E.g.val_fld_5168 (Real.exp_pos _)).le)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · exact le_rfl
  have h_step_hyp_29356 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have core_arithmetic_prop_lem_2390 : a₀ * IsLogExpSumLePred2 E.P E.MatrixLinearNs718 Z U g ≤ ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L,
      ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.MatrixLinearNs718 ^ k * τ) (Real.log (a₀ / μ)) := by
    unfold IsLogExpSumLePred2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    exact log_exp_le_of_integrable_lem (U := U) ha
      (h := fun u => g τ (u - k * Real.log E.P) * g (E.MatrixLinearNs718 ^ k * τ) u)
      (fun u => mul_nonneg (hg0 _ _) (hg0 _ _))
      (integrable_log_eq_of_exp_abs_lem (b := k * Real.log E.P) ha E.g.val_fld_5168 (h_exists_hyp_250 τ)
        (h_exists_hyp_250 (E.MatrixLinearNs718 ^ k * τ)) (hgB τ) (hgB _) (hsupp _))
  have core_arithmetic_prop_lem_2588 : ∀ k ∈ R, ∀ τ : L ≃ₐ[ℚ] L,
      ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.MatrixLinearNs718 ^ k * τ) (Real.log (a₀ / μ)) ≤
        ∑ j ∈ Finset.range E.CoreArithmeticNs2718, T k τ j + 4 * (n : ℝ) ^ 2 * h_step_hyp_53848 * C * ((E.P : ℝ)⁻¹) ^ k := by
    intro k hk τ
    have schemes_curves_mem_lem_272 : 1 ≤ k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
    have := convex_measure_prop_of_log_exp_lem_6 E ha (c := c) hg0 hgn hsupp hs h_exists_hyp_250 h_step_hyp_58940 schemes_curves_mem_lem_272 τ
    refine this.trans (le_of_eq ?_)
    rw [← Finset.sum_filter, div_eq_mul_inv, ← inv_pow]
    ring
  have step3 : ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, T k τ j ≤ E.CoreArithmeticNs30 c := by
    have hIdx : E.CoreArithmeticNs30 c = ∑ k ∈ Finset.Icc 1 E.CoreArithmeticNs2718, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, T k τ j := by
      unfold CoreArithmeticNs30
      simp only [Finset.sum_filter]
      calc _ = ∑ τ : L ≃ₐ[ℚ] L, ∑ k ∈ Finset.Icc 1 E.CoreArithmeticNs2718, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, T k τ j :=
            Finset.sum_congr rfl fun τ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hIdx]
    calc ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, T k τ j
        ≤ ∑ k ∈ R ∪ Finset.Icc 1 E.CoreArithmeticNs2718, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, T k τ j :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun k _ _ =>
            Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun j _ => val_fld_2864 k τ j
      _ = ∑ k ∈ Finset.Icc 1 E.CoreArithmeticNs2718, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, T k τ j := by
          refine (Finset.sum_subset Finset.subset_union_right fun k hk hk' => ?_).symm
          have schemes_curves_mem_lem_272 : 1 ≤ k := by
            rcases Finset.mem_union.1 hk with hk | hk
            · exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
            · exact (Finset.mem_Icc.1 hk).1
          have h_le_hyp_14978 : E.CoreArithmeticNs2718 < k := by
            by_contra hle
            exact hk' (Finset.mem_Icc.2 ⟨schemes_curves_mem_lem_272, not_lt.1 hle⟩)
          refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j _ => ?_
          simp only [hT]
          have : k ≤ k * E.m₁ := Nat.le_mul_of_pos_right k E.prop_fld_324
          rw [if_neg (by omega)]
  have step4 : ∑ k ∈ R, ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, 4 * (n : ℝ) ^ 2 * h_step_hyp_53848 * C * ((E.P : ℝ)⁻¹) ^ k ≤
      8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * h_step_hyp_53848 / E.P * C := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    set r : ℝ := (E.P : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.2 (by linarith)
    have h_eq_hyp_5682 : r ≤ 1 / 5 := by rw [hr, one_div]; exact inv_anti₀ (by norm_num) h_step_hyp_29356
    have h_eq_hyp_6910 : ∑ k ∈ R, r ^ k ≤ 2 * r := by
      calc ∑ k ∈ R, r ^ k ≤ ∑ k ∈ Finset.Ico 1 (⌊Z⌋₊ + 1), r ^ k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => pow_nonneg hr0 k
            intro k hk
            have := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
            exact Finset.mem_Ico.2 ⟨this.1, Nat.lt_succ_of_le this.2⟩
        _ ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 (by linarith)
        _ ≤ 2 * r := by
            rw [pow_one, div_le_iff₀ (by linarith)]
            nlinarith
    have hK0 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * h_step_hyp_53848 * C) := by positivity
    rw [← mul_assoc]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * h_step_hyp_53848 * C) * ∑ k ∈ R, r ^ k
        ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * h_step_hyp_53848 * C) * (2 * r) :=
          mul_le_mul_of_nonneg_left h_eq_hyp_6910 hK0
      _ = 8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * h_step_hyp_53848 / E.P * C := by
          rw [hr, div_eq_mul_inv]
          ring
  have total : a₀ * IsLogExpSumLePred2 E.P E.MatrixLinearNs718 Z U g ≤ E.CoreArithmeticNs30 c +
      8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * h_step_hyp_53848 / E.P * C := by
    refine core_arithmetic_prop_lem_2390.trans ?_
    calc ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0,
          g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.MatrixLinearNs718 ^ k * τ) (Real.log (a₀ / μ))
        ≤ ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L,
            (∑ j ∈ Finset.range E.CoreArithmeticNs2718, T k τ j + 4 * (n : ℝ) ^ 2 * h_step_hyp_53848 * C * ((E.P : ℝ)⁻¹) ^ k) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun τ _ => core_arithmetic_prop_lem_2588 k hk τ
      _ = ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, T k τ j +
            ∑ k ∈ R, ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, 4 * (n : ℝ) ^ 2 * h_step_hyp_53848 * C * ((E.P : ℝ)⁻¹) ^ k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib
      _ ≤ _ := add_le_add step3 step4
  linarith [total]

end ArtinDedekindLSeries.ConvexMeasureNs1634
