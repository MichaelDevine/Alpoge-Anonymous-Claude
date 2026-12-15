module
public import Proofs.AbelianHeights.SumProductLogEqZero
public import Proofs.CoreArithmetic.CoreArithmeticNs2908SumMem2186
public import Proofs.CoreArithmetic.CoreArithmeticNs2124SqrtSumLe
public import Proofs.CoreArithmetic.CoreArithmeticNs756CoreArithmeticNe

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real
open scoped Classical

private theorem log_sqrt_le_lem_50 (p κ S : ℝ) (hpk : p ≤ κ) (hκ : 0 < κ) (h_le_hyp_1802 : κ ≤ 1 / 4)
    (hS : 0 ≤ S) :
    (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) + Real.sqrt p * (S / 2) ≤
      κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * S := by
  have h_le_hyp_2576 : 0 < 1 - κ := by linarith
  have hd : Real.log κ ≤ Real.log (1 - κ) := Real.log_le_log hκ (by linarith)
  have h_log_eq_hyp_6 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hb : 1 - (1 - κ)⁻¹ ≤ Real.log (1 - κ) := Real.one_sub_inv_le_log_of_pos h_le_hyp_2576
  have he : (1 - κ) * (1 - (1 - κ)⁻¹) = -κ := by field_simp; ring
  have hb' : -κ ≤ (1 - κ) * Real.log (1 - κ) := he ▸ mul_le_mul_of_nonneg_left hb h_le_hyp_2576.le
  have hsq : Real.sqrt p * (S / 2) ≤ Real.sqrt κ * S := by
    have := Real.sqrt_le_sqrt hpk
    nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg κ]
  have h1 := mul_le_mul_of_nonneg_right hpk (sub_nonneg.mpr hd)
  have h2 := mul_le_mul_of_nonneg_right hpk h_log_eq_hyp_6
  nlinarith

theorem core_arithmetic_eq_lem_23506 : IsAbelianHeightsEqPred500 := by
  intro h_eq_hyp_9320 κ hκ h_le_hyp_1802 Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW h_step_hyp_19802
  have hμ : (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsSumLePred20 := CoreArithmeticNs2908.core_arithmetic_eq_lem_16108 h₁ h₂
  have hw₁ := h₁.1
  have hw₂ := h₂.1
  have hp₁ : ∀ E, 0 ≤ μ₁.normDef_24 E := fun E => Finset.sum_nonneg fun ω _ => hw₁ ω
  have hp₂ : ∀ E, 0 ≤ μ₂.normDef_24 E := fun E => Finset.sum_nonneg fun ω _ => hw₂ ω
  obtain ⟨m, hm⟩ := CoreArithmeticNs756.core_arithmetic_ne_lem_216 (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂) hμ (fun ω => x ω.1) W
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : G → Ω₁ → ℝ, ∀ a ω, R₁ a ω =
      μ₁.normDef_24 (fun ω' => x ω' = a ∧ al ω' = al ω) / μ₁.normDef_24 (fun ω' => al ω' = al ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : G → Ω₂ → ℝ, ∀ v ω, R₂ v ω =
      μ₂.normDef_24 (fun ω' => y ω' = v ∧ be ω' = be ω) / μ₂.normDef_24 (fun ω' => be ω' = be ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : G → Ω₁ × Ω₂ → ℝ, ∀ a ω, Q a ω =
      if a = m (W ω) then 1 - κ else κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : Ω₁ → ℝ, ∀ ω, i ω = Real.log (μ₁.normDef_24 fun ω' => al ω' = al ω) -
      Real.log (μ₁.normDef_24 fun ω' => x ω' = x ω ∧ al ω' = al ω) := ⟨_, fun _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Ω₂ → ℝ, ∀ ω, j ω = Real.log (μ₂.normDef_24 fun ω' => be ω' = be ω) -
      Real.log (μ₂.normDef_24 fun ω' => y ω' = y ω ∧ be ω' = be ω) := ⟨_, fun _ => rfl⟩
  have h_le_hyp_11864 : ∀ a ω, 0 ≤ R₁ a ω := fun a ω => by rw [hR₁]; exact div_nonneg (hp₁ _) (hp₁ _)
  have h_le_hyp_10750 : ∀ v ω, 0 ≤ R₂ v ω := fun v ω => by rw [hR₂]; exact div_nonneg (hp₂ _) (hp₂ _)
  have hpos₁ : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 < μ₁.normDef_24 (fun ω' => x ω' = x ω ∧ al ω' = al ω) ∧
      μ₁.normDef_24 (fun ω' => x ω' = x ω ∧ al ω' = al ω) ≤ μ₁.normDef_24 (fun ω' => al ω' = al ω) := fun ω hω hw =>
    ⟨CoreArithmeticNs2908.core_arithmetic_lt_lem_296 μ₁ hw₁ hω hw ⟨rfl, rfl⟩, CoreArithmeticNs2908.combinatorics_graph_le_lem_2374 μ₁ hw₁ fun _ h => h.2⟩
  have hpos₂ : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 < μ₂.normDef_24 (fun ω' => y ω' = y ω ∧ be ω' = be ω) ∧
      μ₂.normDef_24 (fun ω' => y ω' = y ω ∧ be ω' = be ω) ≤ μ₂.normDef_24 (fun ω' => be ω' = be ω) := fun ω hω hw =>
    ⟨CoreArithmeticNs2908.core_arithmetic_lt_lem_296 μ₂ hw₂ hω hw ⟨rfl, rfl⟩, CoreArithmeticNs2908.combinatorics_graph_le_lem_2374 μ₂ hw₂ fun _ h => h.2⟩
  have h_mem_hyp_3710 : ∀ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, 0 < (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hw
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hω
    have hw' : 0 < μ₁.w ω.1 * μ₂.w ω.2 := hw
    refine ⟨h1, h2, lt_of_le_of_ne (hw₁ _) fun h => ?_, lt_of_le_of_ne (hw₂ _) fun h => ?_⟩
    · rw [← h, zero_mul] at hw'; exact lt_irrefl _ hw'
    · rw [← h, mul_zero] at hw'; exact lt_irrefl _ hw'
  have matrix_linear_eq_zero_lem_1390 : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 ≤ i ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₁ ω hω hw
    rw [hi]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hj0 : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 ≤ j ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₂ ω hω hw
    rw [hj]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hG := CoreArithmeticNs2908.log_sum_le_lem_200 (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂) (fun ω => x ω.1) W Q hμ ?hQ ?hnn ?hsum ?hpos
  case hQ =>
    intro ω hω ω' h_step_hyp_25444 h_eq_hyp_1750 a
    have e := hW ω hω ω' h_step_hyp_25444 h_eq_hyp_1750
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := e
    rw [hQ, hQ, hR₁, hR₁, hR₂, hR₂, h_eq_hyp_1750, e1, e2, matrix_linear_eq_lem_9940]
  case hnn =>
    intro ω _ a
    rw [hQ]
    split_ifs
    · linarith
    · exact mul_nonneg hκ.le (div_nonneg (add_nonneg (h_le_hyp_11864 _ _) (h_le_hyp_10750 _ _)) two_pos.le)
  case hsum =>
    intro ω _
    set T := ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp.filter fun ω' => W ω' = W ω).image fun ω => x ω.1
    have hS₁ : ∑ a ∈ T, R₁ a ω.1 ≤ 1 := by
      simp only [hR₁, ← Finset.sum_div]
      exact div_le_one_of_le₀ (CoreArithmeticNs2908.sum_le_lem_256 μ₁ hw₁ x T _) (hp₁ _)
    have hS₂ : ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2 ≤ 1 := by
      simp only [hR₂, ← Finset.sum_div]
      refine div_le_one_of_le₀ (le_trans (le_of_eq ?_) (CoreArithmeticNs2908.sum_le_lem_256 μ₂ hw₂
        (fun ω' => x ω.1 + y ω.2 - y ω') T (fun ω' => be ω' = be ω.2))) (hp₂ _)
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold CoreArithmeticNs1810.normDef_24
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω'
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [h1]; abel, h2⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [← h1]; abel, h2⟩
    calc ∑ a ∈ T, Q a ω ≤ ∑ a ∈ T, ((if a = m (W ω) then 1 - κ else 0) +
          κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [hQ]
          split_ifs
          · have := mul_nonneg hκ.le (div_nonneg (add_nonneg (h_le_hyp_11864 a ω.1)
              (h_le_hyp_10750 (x ω.1 + y ω.2 - a) ω.2)) two_pos.le)
            linarith
          · simp
      _ = (∑ a ∈ T, if a = m (W ω) then 1 - κ else 0) +
          κ * ((∑ a ∈ T, R₁ a ω.1 + ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 - κ) + κ * ((1 + 1) / 2) := by
          gcongr
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · linarith
      _ = 1 := by ring
  case hpos =>
    intro ω hω hw
    obtain ⟨m1, log_sum_prod_exists_lem, abelianHeightsDef_260, complexAnalyticDef_38⟩ := h_mem_hyp_3710 ω hω hw
    rw [hQ]
    split_ifs
    · linarith
    · refine mul_pos hκ (div_pos (add_pos_of_pos_of_nonneg ?_ (h_le_hyp_10750 _ _)) two_pos)
      obtain ⟨h1, h2⟩ := hpos₁ ω.1 m1 abelianHeightsDef_260
      rw [hR₁]; exact div_pos h1 (h1.trans_le h2)
  have matrix_linear_exists_lem_288 : ∀ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω * -Real.log (Q (x ω.1) ω) ≤
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h0 | hw
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    obtain ⟨m1, log_sum_prod_exists_lem, abelianHeightsDef_260, complexAnalyticDef_38⟩ := h_mem_hyp_3710 ω hω hw
    rw [hQ]
    by_cases h_step_hyp_59770 : x ω.1 = m (W ω)
    · simp only [h_step_hyp_59770, ne_eq, not_true_eq_false, ↓reduceIte, le_refl]
    simp only [h_step_hyp_59770, ne_eq, not_false_eq_true, ↓reduceIte, add_sub_cancel_left]
    obtain ⟨a1, a2⟩ := hpos₁ ω.1 m1 abelianHeightsDef_260
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hpos₂ ω.2 log_sum_prod_exists_lem complexAnalyticDef_38
    have hr1 : 0 < R₁ (x ω.1) ω.1 := by rw [hR₁]; exact div_pos a1 (a1.trans_le a2)
    have norm_le_lem_480 : 0 < R₂ (y ω.2) ω.2 := by rw [hR₂]; exact div_pos mvpoly_poly_eq_lem_1986 (mvpoly_poly_eq_lem_1986.trans_le polynomial_rings_eq_lem_4406)
    have l1 : Real.log (R₁ (x ω.1) ω.1) = -i ω.1 := by
      rw [hR₁, Real.log_div a1.ne' (a1.trans_le a2).ne', hi]; ring
    have sqrtNormIntegralDef : Real.log (R₂ (y ω.2) ω.2) = -j ω.2 := by
      rw [hR₂, Real.log_div mvpoly_poly_eq_lem_1986.ne' (mvpoly_poly_eq_lem_1986.trans_le polynomial_rings_eq_lem_4406).ne', hj]; ring
    have hsum := add_pos hr1 norm_le_lem_480
    have diff_on_diff_exists_lem_8 : Real.log (κ * ((R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) / 2)) =
        Real.log κ + Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) - Real.log 2 := by
      rw [Real.log_mul hκ.ne' (div_pos hsum two_pos).ne', Real.log_div hsum.ne' two_ne_zero]; ring
    have linear_recurrence_eq_lem_486 := Real.log_le_log hr1 (le_add_of_nonneg_right norm_le_lem_480.le)
    have linear_recurrence_eq_lem_500 := Real.log_le_log norm_le_lem_480 (le_add_of_nonneg_left hr1.le)
    have : -Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) ≤ min (i ω.1) (j ω.2) :=
      le_min (by linarith) (by linarith)
    rw [diff_on_diff_exists_lem_8]; linarith
  set p := (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 fun ω => x ω.1 ≠ m (W ω) with h_step_hyp_13888
  have hsplit : ∑ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω *
      (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2) else -Real.log (1 - κ)) =
      (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        ∑ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
    have hp : p = ∑ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, if x ω.1 ≠ m (W ω) then (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω else 0 := by
      simp only [h_step_hyp_13888, CoreArithmeticNs1810.normDef_24, Finset.sum_filter]
    have e : ∀ ω, (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) = -Real.log (1 - κ) * (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω -
          -Real.log (1 - κ) * (if x ω.1 ≠ m (W ω) then (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω else 0) +
        (Real.log 2 - Real.log κ) * (if x ω.1 ≠ m (W ω) then (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω else 0) +
        (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
      intro ω; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hμ.2, ← hp]
    ring
  have hCS := CoreArithmeticNs2124.sqrt_sum_le_lem μ₁ μ₂ h₁ h₂ i j matrix_linear_eq_zero_lem_1390 hj0 fun ω => x ω.1 ≠ m (W ω)
  have coreArithmeticDef_1336 : μ₁.sumDef_6 i = μ₁.abelianHeightsDef_846 x al := by
    rw [CoreArithmeticNs2908.log_sum_mem_lem_2, CoreArithmeticNs1810.sumDef_6]; exact Finset.sum_congr rfl fun ω _ => by rw [hi]
  have h_step_hyp_62094 : μ₂.sumDef_6 j = μ₂.abelianHeightsDef_846 y be := by
    rw [CoreArithmeticNs2908.log_sum_mem_lem_2, CoreArithmeticNs1810.sumDef_6]; exact Finset.sum_congr rfl fun ω _ => by rw [hj]
  rw [coreArithmeticDef_1336, h_step_hyp_62094, ← h_step_hyp_13888] at hCS
  have hS : 0 ≤ μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be :=
    add_nonneg (h_eq_hyp_9320 μ₁ x al al h₁).1 (h_eq_hyp_9320 μ₂ y be be h₂).1
  calc (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => x ω.1) W
      ≤ ∑ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω * -Real.log (Q (x ω.1) ω) := hG
    _ ≤ _ := Finset.sum_le_sum matrix_linear_exists_lem_288
    _ = _ := hsplit
    _ ≤ (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        Real.sqrt p * ((μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be) / 2) := by
        gcongr
        convert hCS using 4
    _ ≤ _ := log_sqrt_le_lem_50 p κ _ (hm.trans h_step_hyp_19802) hκ h_le_hyp_1802 hS

end Corollaries.SumProduct
