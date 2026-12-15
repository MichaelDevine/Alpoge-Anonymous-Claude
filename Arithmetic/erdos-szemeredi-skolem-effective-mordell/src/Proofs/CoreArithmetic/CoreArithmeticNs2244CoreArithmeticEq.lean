module
public import Proofs.CoreArithmetic.CoreArithmeticNs1374Log64

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs2244
open Finset Real CoreArithmeticNs1374
open scoped Classical

variable {Ω β : Type}

theorem core_arithmetic_eq_lem_12860 (μ : CoreArithmeticNs1810 Ω) (E F : Ω → Prop) :
    μ.normDef_24 (fun ω => E ω ∧ F ω) + μ.normDef_24 (fun ω => ¬ E ω ∧ F ω) = μ.normDef_24 F := by
  unfold CoreArithmeticNs1810.normDef_24
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter F) E, Finset.filter_filter, Finset.filter_filter]
  congr 1 <;> congr 1 <;> ext ω <;> simp [and_comm]

theorem sum_mem_lem_1706 (μ : CoreArithmeticNs1810 Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.artinGaloisDef_934 (fun ω => (B ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (negMulLog (μ.normDef_24 fun ω => B ω ∧ Y ω = y) + negMulLog (μ.normDef_24 fun ω => ¬ B ω ∧ Y ω = y)) := by
  unfold CoreArithmeticNs1810.artinGaloisDef_934
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product, Fintype.sum_Prop, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2 <;> (unfold CoreArithmeticNs1810.normDef_24; congr 1; ext ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have : (μ.normDef_24 fun ω => (B ω, Y ω) = p) = 0 := by
      unfold CoreArithmeticNs1810.normDef_24
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hω.2]
      convert Finset.mem_image_of_mem (fun ω => (B ω, Y ω)) hω.1
    rw [this, negMulLog_zero]

theorem core_arithmetic_eq_lem_23266 (a m : ℝ) (ha : 0 ≤ a) (ham : a ≤ m) :
    negMulLog a + negMulLog (m - a) - negMulLog m = m * binEntropy (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    subst this; rw [← hm]; simp
  · have h1 : m * (a / m) = a := by field_simp
    have key : ∀ p : ℝ, negMulLog (m * p) + negMulLog (m - m * p) - negMulLog m =
        m * (negMulLog p + negMulLog (1 - p)) := by
      intro p
      rw [show m - m * p = m * (1 - p) by ring, negMulLog_mul, negMulLog_mul]
      ring
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← key, h1]

theorem sum_mem_lem_1926 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (B : Ω → Prop) (Y : Ω → β) :
    μ.abelianHeightsDef_846 B Y = ∑ y ∈ μ.supp.image Y, (μ.normDef_24 fun ω => Y ω = y) *
      binEntropy ((μ.normDef_24 fun ω => B ω ∧ Y ω = y) / μ.normDef_24 fun ω => Y ω = y) := by
  unfold CoreArithmeticNs1810.abelianHeightsDef_846
  rw [sum_mem_lem_1706]
  unfold CoreArithmeticNs1810.artinGaloisDef_934
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsplit := core_arithmetic_eq_lem_12860 μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.normDef_24 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.normDef_24 fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← core_arithmetic_eq_lem_23266 _ _ ha (by linarith)]
  have : (μ.normDef_24 fun ω => ¬ B ω ∧ Y ω = y) = (μ.normDef_24 fun ω => Y ω = y) - μ.normDef_24 fun ω => B ω ∧ Y ω = y := by
    linarith
  rw [this]

theorem sum_mem_lem_1624 (μ : CoreArithmeticNs1810 Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.normDef_24 (fun ω => E ω ∧ Y ω = y) = μ.normDef_24 E := by
  unfold CoreArithmeticNs1810.normDef_24
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Finset.filter_filter]

theorem core_arithmetic_le_lem_4758 (p : ℝ) : logDef_64 p = p + negMulLog p := by
  simp only [logDef_64, negMulLog]; ring

theorem core_arithmetic_le_lem_128 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ≤ logDef_64 p := by
  rw [core_arithmetic_le_lem_4758]; linarith [negMulLog_nonneg h0 h1]

theorem abs_le_lem_302 {p : ℝ} (h0 : 0 ≤ p) : logDef_64 p ≤ 1 := by
  rw [core_arithmetic_le_lem_4758]; linarith [negMulLog_le_one_sub_self h0]

theorem core_arithmetic_eq_lem_338 : ConcaveOn ℝ (Set.Ici 0) logDef_64 := by
  have : logDef_64 = fun p => id p + negMulLog p := funext core_arithmetic_le_lem_4758
  rw [this]
  exact (concaveOn_id (convex_Ici 0)).add concaveOn_negMulLog

theorem core_arithmetic_le_lem_3826 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    logDef_64 x ≤ logDef_64 y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · exact (abs_le_lem_302 hx).trans (by simp [logDef_64])
  · have hx1 : x < 1 := hxy.trans_lt hy1
    set t := (1 - y) / (1 - x) with ht
    have matrix_linear_exists_lem_1318 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have core_arithmetic_eq_lem_1284 : 0 ≤ 1 - t := by
      rw [ht, sub_nonneg, div_le_one (by linarith)]; linarith
    have coeff_ne_zero_of_val_lem : (1 : ℝ) - x ≠ 0 := (by linarith : (0 : ℝ) < 1 - x).ne'
    have h_step_hyp_57016 : t * x + (1 - t) * 1 = y := by
      rw [ht]; field_simp; ring
    have := core_arithmetic_eq_lem_338.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr zero_le_one) matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284
      (by ring)
    simp only [smul_eq_mul] at this
    rw [h_step_hyp_57016] at this
    have h1 : logDef_64 1 = 1 := by simp [logDef_64]
    rw [h1] at this
    have := abs_le_lem_302 hx
    nlinarith

theorem core_arithmetic_le_lem_904 {p : ℝ} (h1 : p ≤ 1) : binEntropy p ≤ logDef_64 p := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, core_arithmetic_le_lem_4758]
  linarith [negMulLog_le_one_sub_self (x := 1 - p) (by linarith)]

theorem core_arithmetic_le_lem_6454 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binEntropy p ≤ logDef_64 (2 * p * (1 - p)) := by
  have polynomial_rings_eq_lem_774 : 2 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  rcases le_total p (1 / 2) with hp | hp
  · exact (core_arithmetic_le_lem_904 h1).trans
      (core_arithmetic_le_lem_3826 h0 (by nlinarith) polynomial_rings_eq_lem_774)
  · rw [← binEntropy_one_sub]
    exact (core_arithmetic_le_lem_904 (by linarith)).trans
      (core_arithmetic_le_lem_3826 (by linarith) (by nlinarith) polynomial_rings_eq_lem_774)

theorem core_arithmetic_le_lem_2016 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    logDef_64 p / 2 ≤ binEntropy p := by
  rcases eq_or_lt_of_le h0 with rfl | hp
  · simp [logDef_64]
  have val_fld_1682 : Real.log (1 - p) ≤ -p := by linarith [Real.log_le_sub_one_of_pos (x := 1 - p) (by linarith)]
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log p ≤ 0 := Real.log_nonpos h0 (by linarith)
  have h3 : (1 - p) * Real.log (1 - p) ≤ (1 - p) * -p := mul_le_mul_of_nonneg_left val_fld_1682 (by linarith)
  have h4 : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 polynomial_rings_mem_of_mvpoly_poly_lem_170
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [logDef_64, negMulLog]
  nlinarith

theorem sum_le_lem_1464 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (B : Ω → Prop) (Y : Ω → β)
    (h_step_hyp_40276 : ∀ y, 2 * μ.normDef_24 (fun ω => B ω ∧ Y ω = y) ≤ μ.normDef_24 fun ω => Y ω = y) :
    (∑ y ∈ μ.supp.image Y, (μ.normDef_24 fun ω => Y ω = y) *
      logDef_64 ((μ.normDef_24 fun ω => B ω ∧ Y ω = y) / μ.normDef_24 fun ω => Y ω = y)) / 2 ≤ μ.abelianHeightsDef_846 B Y := by
  rw [sum_mem_lem_1926 μ hμ, Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  have hm : 0 ≤ μ.normDef_24 fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ha : 0 ≤ μ.normDef_24 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hq : (μ.normDef_24 fun ω => B ω ∧ Y ω = y) / (μ.normDef_24 fun ω => Y ω = y) ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hm with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_iff₀ h]; linarith [h_step_hyp_40276 y]
  have := core_arithmetic_le_lem_2016 (div_nonneg ha hm) hq
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left this hm

theorem core_arithmetic_le_lem_3920 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (B : Ω → Prop) (Y : Ω → β)
    (h_step_hyp_40276 : ∀ y, 2 * μ.normDef_24 (fun ω => B ω ∧ Y ω = y) ≤ μ.normDef_24 fun ω => Y ω = y) :
    μ.normDef_24 B ≤ 2 * μ.abelianHeightsDef_846 B Y := by
  have h := sum_le_lem_1464 μ hμ B Y h_step_hyp_40276
  rw [← sum_mem_lem_1624 μ B Y]
  have : ∑ y ∈ μ.supp.image Y, μ.normDef_24 (fun ω => B ω ∧ Y ω = y) ≤
      ∑ y ∈ μ.supp.image Y, (μ.normDef_24 fun ω => Y ω = y) *
        logDef_64 ((μ.normDef_24 fun ω => B ω ∧ Y ω = y) / μ.normDef_24 fun ω => Y ω = y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hm : 0 ≤ μ.normDef_24 fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have ha : 0 ≤ μ.normDef_24 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hb : 0 ≤ μ.normDef_24 fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hs := core_arithmetic_eq_lem_12860 μ B (fun ω => Y ω = y)
    rcases eq_or_lt_of_le hm with h0 | h0
    · have : (μ.normDef_24 fun ω => B ω ∧ Y ω = y) = 0 := by linarith
      rw [this, ← h0]; simp
    · have hq : (μ.normDef_24 fun ω => B ω ∧ Y ω = y) / (μ.normDef_24 fun ω => Y ω = y) ≤ 1 := by
        rw [div_le_one h0]; linarith
      have := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_128 (div_nonneg ha hm) hq) hm
      rwa [mul_div_cancel₀ _ h0.ne'] at this
  linarith

end Corollaries.SumProduct.CoreArithmeticNs2244
