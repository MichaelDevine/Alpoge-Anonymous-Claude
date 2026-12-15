module
public import Proofs.AbelianHeights.SumProductLogEqZero
public import Proofs.CoreArithmetic.CoreArithmeticNs3412CoreArithmetic1416

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real CoreArithmeticNs1810.CoreArithmeticNs3892 CoreArithmeticNs1810.CoreArithmeticNs3412
open scoped Classical

private theorem core_arithmetic_prop_lem_252 {Ω₁ Ω₂ : Type} {μ₁ : CoreArithmeticNs1810 Ω₁} {μ₂ : CoreArithmeticNs1810 Ω₂} (h₁ : μ₁.IsSumLePred20) (h₂ : μ₂.IsSumLePred20) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsSumLePred20 := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  simp only [CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem]
  rw [Finset.sum_product, ← h₁.2]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← Finset.mul_sum, h₂.2, mul_one]

private theorem sum_mem_lem_1630 {Ω₁ Ω₂ : Type} (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω * (f ω.1 * g ω.2) =
      (∑ a ∈ μ₁.supp, μ₁.w a * f a) * (∑ b ∈ μ₂.supp, μ₂.w b * g b) := by
  simp only [CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem]
  rw [Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem log_exp_le_lem_2 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : -Real.log (1 - t) ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at hl
  have hi : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

private theorem log_le_lem_1020 {t : ℝ} (h : t < 1) : t ≤ -Real.log (1 - t) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith)
  linarith

private theorem exp_le_lem_140 {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 1 / t := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le ht (by linarith [Real.add_one_le_exp t])

private def IsCoreArithmeticLePred278 {G : Type} [AddCommGroup G] (δ u v : ℝ) (m₁ m₂ : G) (c₁ c₂ : G → ℝ) (s g : G) : ℝ :=
  if ¬ u ≤ δ then c₂ (s - g)
  else if ¬ v ≤ δ then c₁ g
  else if s = m₁ + m₂ then (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
  else if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3

section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}

private theorem core_arithmetic_le_lem_2062 (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (core_arithmetic_eq_lem_15176 : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hc₂ : ∀ g, 0 ≤ c₂ g) (s g : G) : 0 ≤ IsCoreArithmeticLePred278 δ u v m₁ m₂ c₁ c₂ s g := by
  unfold IsCoreArithmeticLePred278
  split_ifs <;> first | exact hc₁ _ | exact hc₂ _ | exact div_nonneg (hc₁ _) (by norm_num) | linarith | exact mul_nonneg (by linarith) (hc₁ _)

private theorem sum_le_lem_634 (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (core_arithmetic_eq_lem_15176 : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hs₁ : ∀ T : Finset G, ∑ g ∈ T, c₁ g ≤ 1) (hs₂ : ∀ T : Finset G, ∑ g ∈ T, c₂ g ≤ 1)
    (s : G) (T : Finset G) : ∑ g ∈ T, IsCoreArithmeticLePred278 δ u v m₁ m₂ c₁ c₂ s g ≤ 1 := by
  unfold IsCoreArithmeticLePred278
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true]
    rw [← Finset.sum_image (f := c₂) (s := T) (g := fun g => s - g) (fun a _ b _ h => sub_right_injective h)]
    exact hs₂ _
  simp only [hu', not_true_eq_false, ite_false]
  by_cases hv' : v ≤ δ
  swap
  · simp only [hv', not_false_eq_true, ite_true]
    exact hs₁ T
  simp only [hv', not_true_eq_false, ite_false]
  have h1 := hs₁ T
  have hsum : ∑ g ∈ T, c₁ g * (u + v) ≤ u + v := by
    rw [← Finset.sum_mul]; nlinarith
  split_ifs with hs
  · calc ∑ g ∈ T, (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
        ≤ ∑ g ∈ T, ((if g = m₁ then 1 - (u + v) else 0) + c₁ g * (u + v)) := by
          refine Finset.sum_le_sum fun g _ => ?_
          split_ifs
          · nlinarith [hc₁ g]
          · linarith [mul_comm (u + v) (c₁ g)]
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          split_ifs <;> linarith
  · calc ∑ g ∈ T, (if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3)
        ≤ ∑ g ∈ T, ((if g = s - m₂ then 1 / 3 else 0) + (if g = m₁ then 1 / 3 else 0) + c₁ g / 3) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have := hc₁ g
          split_ifs <;> linarith
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
            ← Finset.sum_div]
          split_ifs <;> linarith

private theorem core_arithmetic_lt_lem_886 (hδ : δ ≤ 1 / 4) (core_arithmetic_eq_lem_15176 : 0 ≤ v) {g y : G} (hg : 0 < c₁ g) (hy : 0 < c₂ y)
    (hgu : g ≠ m₁ → c₁ g ≤ u) : 0 < IsCoreArithmeticLePred278 δ u v m₁ m₂ c₁ c₂ (g + y) g := by
  unfold IsCoreArithmeticLePred278
  split_ifs with h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  all_goals first
    | (rw [add_sub_cancel_left]; exact hy)
    | exact hg
    | linarith
    | exact mul_pos (by linarith [hgu ‹¬g = m₁›]) hg

end Kernel

section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}

private theorem log_ne_lem_4 (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (core_arithmetic_eq_lem_15176 : 0 ≤ v) {g y : G}
    (hg : 0 < c₁ g) (hg1 : c₁ g ≤ 1) (hy : 0 < c₂ y) (hy1 : c₂ y ≤ 1) (hgu : g ≠ m₁ → c₁ g ≤ u) :
    -Real.log (IsCoreArithmeticLePred278 δ u v m₁ m₂ c₁ c₂ (g + y) g) ≤
      (if u ≤ δ then 0 else 1) * -Real.log (c₂ y) + -Real.log (c₁ g) * (if v ≤ δ then 0 else 1) +
      ((if u ≤ δ then 2 * u else 0) + Real.log 3 * (if u ≤ δ ∧ g ≠ m₁ then 1 else 0)) * 1 +
      1 * ((if v ≤ δ then 2 * v else 0) + Real.log 3 * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0)) +
      2 * -Real.log (c₁ g) * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0) := by
  have l1 : 0 ≤ -Real.log (c₁ g) := by have := Real.log_nonpos hg.le hg1; linarith
  have sqrtNormIntegralDef : 0 ≤ -Real.log (c₂ y) := by have := Real.log_nonpos hy.le hy1; linarith
  have core_arithmetic_le_lem_1308 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h_log_hyp_512 : -Real.log (1 / 3) = Real.log 3 := by rw [one_div, Real.log_inv, neg_neg]
  unfold IsCoreArithmeticLePred278
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true, ite_false, add_sub_cancel_left, false_and]
    split_ifs <;> nlinarith
  by_cases hv' : v ≤ δ
  swap
  · simp only [hu', hv', not_true_eq_false, not_false_eq_true, ite_true, ite_false, false_and]
    split_ifs <;> nlinarith
  simp only [hu', hv', not_true_eq_false, ite_true, ite_false, true_and]
  by_cases hs : g + y = m₁ + m₂
  · simp only [hs, ite_true]
    by_cases hgm : g = m₁
    · have h_step_hyp_56996 : y = m₂ := by rw [hgm] at hs; exact add_left_cancel hs
      simp only [hgm, h_step_hyp_56996, ite_true, ne_eq, not_true_eq_false, ite_false]
      have := log_exp_le_lem_2              (add_nonneg hu core_arithmetic_eq_lem_15176) (by linarith)
      nlinarith
    · have h_step_hyp_56996 : y ≠ m₂ := fun h => hgm (add_right_cancel (h ▸ hs))
      simp only [hgm, h_step_hyp_56996, ite_false, ne_eq, not_false_eq_true, ite_true]
      have hcu := hgu hgm
      have hτ : 0 < u + v := by linarith
      rw [Real.log_mul hτ.ne' hg.ne']
      have := Real.log_le_log hg (show c₁ g ≤ u + v by linarith)
      nlinarith
  · simp only [hs, ite_false]
    by_cases h5 : g = g + y - m₂
    · have h_step_hyp_56996 : y = m₂ := by
        have h' : y - m₂ = 0 := by
          calc y - m₂ = (g + y - m₂) - g := by abel
            _ = 0 := by rw [← h5, sub_self]
        exact sub_eq_zero.mp h'
      have hgm : g ≠ m₁ := fun h => hs (by rw [h, h_step_hyp_56996])
      simp only [← h5, ite_true, hgm, ne_eq, not_false_eq_true]
      rw [h_log_hyp_512]
      split_ifs
      nlinarith
    · have h_step_hyp_56996 : y ≠ m₂ := fun h => h5 (by rw [h]; abel)
      simp only [h5, h_step_hyp_56996, ite_false, ne_eq, not_false_eq_true, ite_true]
      by_cases hgm : g = m₁
      · simp only [hgm, ite_true, not_true_eq_false, ite_false]
        rw [h_log_hyp_512]
        rw [hgm] at l1
        nlinarith
      · simp only [hgm, ite_false, not_false_eq_true, ite_true]
        rw [Real.log_div hg.ne' (by norm_num)]
        nlinarith

end Kernel

private theorem log_le_lem_634 {ε L δ H₁ H₂ p₁ p₂ q₁ q₂ : ℝ} (h_le_hyp_2984 : L * ε = 7) (hL : 1 ≤ L) (prop_fld_1244 : 0 < δ)
    (hδ1 : δ ≤ 1) (hδ2 : δ ^ 2 ≤ ε / 14) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hs : H₁ + H₂ < δ ^ 3)
    (hp₁ : L * p₁ ≤ H₁) (hp₂ : L * p₂ ≤ H₂) (hq₁ : δ * q₁ ≤ H₁) (hq₂ : δ * q₂ ≤ H₂) (h_coeff_hyp_42 : 0 ≤ p₁)
    (h_le_hyp_9814 : 0 ≤ p₂) :
    q₁ * H₂ + H₁ * q₂ + (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ + 2 * H₁ * p₂ ≤ ε * (H₁ + H₂) := by
  have core_arithmetic_le_lem_1308 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_log_le_hyp_242 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set S := H₁ + H₂ with hS
  have hS0 : 0 ≤ S := by linarith
  have h_abs_le_hyp_62 : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have e1 : δ * (q₁ * H₂ + H₁ * q₂) ≤ 2 * H₁ * H₂ := by nlinarith
  have e2 : 2 * H₁ * H₂ ≤ S * δ ^ 3 / 2 := by nlinarith [sq_nonneg (H₁ - H₂)]
  have matrix_linear_eq_lem_9940 : q₁ * H₂ + H₁ * q₂ ≤ S * δ ^ 2 / 2 := by
    refine le_of_mul_le_mul_left ?_ prop_fld_1244
    nlinarith
  have matrix_linear_eq_lem_662 : 7 * (p₁ + p₂) ≤ S * ε := by nlinarith
  have matrix_linear_eq_lem_8308 : p₂ ≤ H₂ := by nlinarith
  have core_arithmetic_eq_lem_18972 : 2 * H₁ * p₂ ≤ S * δ ^ 2 / 2 := by nlinarith
  have h_eq_hyp_5750 : (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ ≤ 4 * (p₁ + p₂) := by nlinarith
  nlinarith

private theorem sum_mem_lem_362 {Ω : Type} (μ : CoreArithmeticNs1810 Ω) (E : Ω → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if E ω then 1 else 0) = μ.normDef_24 E := by
  rw [CoreArithmeticNs1810.normDef_24, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp


private theorem sum_mem_lem_1852 {Ω₁ Ω₂ : Type} {μ₁ : CoreArithmeticNs1810 Ω₁} {μ₂ : CoreArithmeticNs1810 Ω₂} (h₁ : μ₁.IsSumLePred20) (h₂ : μ₂.IsSumLePred20)
    (F₁ h_step_hyp_39910 A₁ : Ω₁ → ℝ) (h_step_hyp_44876 F₂ A₂ E₂ : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω *
      (F₁ ω.1 * h_step_hyp_44876 ω.2 + h_step_hyp_39910 ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * h_step_hyp_39910 ω.1 * E₂ ω.2) =
    (∑ a ∈ μ₁.supp, μ₁.w a * F₁ a) * (∑ b ∈ μ₂.supp, μ₂.w b * h_step_hyp_44876 b) +
      (∑ a ∈ μ₁.supp, μ₁.w a * h_step_hyp_39910 a) * (∑ b ∈ μ₂.supp, μ₂.w b * F₂ b) + ∑ a ∈ μ₁.supp, μ₁.w a * A₁ a +
      ∑ b ∈ μ₂.supp, μ₂.w b * A₂ b + 2 * (∑ a ∈ μ₁.supp, μ₁.w a * h_step_hyp_39910 a) * (∑ b ∈ μ₂.supp, μ₂.w b * E₂ b) := by
  have e1 := sum_mem_lem_1630 μ₁ μ₂ F₁ h_step_hyp_44876
  have e2 := sum_mem_lem_1630 μ₁ μ₂ h_step_hyp_39910 F₂
  have matrix_linear_eq_lem_9940 := sum_mem_lem_1630 μ₁ μ₂ A₁ (fun _ => 1)
  have matrix_linear_eq_lem_662 := sum_mem_lem_1630 μ₁ μ₂ (fun _ => 1) A₂
  have matrix_linear_eq_lem_8308 := sum_mem_lem_1630 μ₁ μ₂ h_step_hyp_39910 E₂
  simp only [mul_one, one_mul, h₁.2, h₂.2] at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  rw [← e1, ← e2, ← matrix_linear_eq_lem_9940, ← matrix_linear_eq_lem_662, mul_assoc, ← matrix_linear_eq_lem_8308, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

section Side
variable {Ω α G : Type} [Nonempty G] (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (x : Ω → G) (al : Ω → α) {L δ : ℝ}
include hμ

private theorem sum_ne_of_exp_lem (hδ : δ = Real.exp (-L)) :
    L * ∑ a ∈ μ.supp, μ.w a * (if IsConvexMeasureIffPred18 μ x al (al a) ≤ δ ∧ x a ≠ coreArithmeticDef_2516 μ x al (al a) then 1 else 0) ≤
      μ.abelianHeightsDef_846 x al := by
  rw [log_sum_mem_lem μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := core_arithmetic_lt_lem_624 μ hμ x al ha h0
  have h_ne_zero_hyp_608 : 0 ≤ -Real.log (coreArithmeticDef_1416 μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (core_arithmetic_le_lem_3274 μ hμ x al _ _).2; linarith
  unfold coreArithmeticDef_1416 at hc h_ne_zero_hyp_608
  split_ifs with hE
  · have hcu := core_arithmetic_le_lem_4412 μ hμ x al hE.2
    unfold coreArithmeticDef_1416 at hcu
    have diff_on_diff_exists_lem_8 := Real.log_le_log hc (hcu.trans hE.1)
    rw [hδ, Real.log_exp] at diff_on_diff_exists_lem_8
    nlinarith
  · nlinarith

private theorem sum_le_lem_840 :
    δ * ∑ a ∈ μ.supp, μ.w a * (if IsConvexMeasureIffPred18 μ x al (al a) ≤ δ then 0 else 1) ≤ μ.abelianHeightsDef_846 x al := by
  rw [log_sum_mem_lem μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := core_arithmetic_lt_lem_624 μ hμ x al ha h0
  have h_ne_zero_hyp_608 : 0 ≤ -Real.log (coreArithmeticDef_1416 μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (core_arithmetic_le_lem_3274 μ hμ x al _ _).2; linarith
  have abs_eq_lem_1044 := core_arithmetic_le_lem_4948 μ x al ha
  unfold coreArithmeticDef_1416 at hc h_ne_zero_hyp_608 abs_eq_lem_1044
  split_ifs with hF
  · nlinarith
  · have hu1 : IsConvexMeasureIffPred18 μ x al (al a) < 1 := by linarith
    have h1 := log_le_lem_1020 hu1
    have h2 := Real.log_le_log hc abs_eq_lem_1044
    nlinarith

private theorem log_sum_ne_lem_2 :
    ∑ a ∈ μ.supp, μ.w a * ((if IsConvexMeasureIffPred18 μ x al (al a) ≤ δ then 2 * IsConvexMeasureIffPred18 μ x al (al a) else 0) +
      Real.log 3 * (if IsConvexMeasureIffPred18 μ x al (al a) ≤ δ ∧ x a ≠ coreArithmeticDef_2516 μ x al (al a) then 1 else 0)) =
    (2 + Real.log 3) *
      ∑ a ∈ μ.supp, μ.w a * (if IsConvexMeasureIffPred18 μ x al (al a) ≤ δ ∧ x a ≠ coreArithmeticDef_2516 μ x al (al a) then 1 else 0) := by
  have h := sum_ne_lem_22 μ hμ x al (fun a => IsConvexMeasureIffPred18 μ x al a ≤ δ)
  rw [← sum_mem_lem_362] at h
  have h2 : ∑ a ∈ μ.supp, μ.w a * (if IsConvexMeasureIffPred18 μ x al (al a) ≤ δ then 2 * IsConvexMeasureIffPred18 μ x al (al a) else 0) =
      2 * ∑ a ∈ μ.supp, μ.w a * (if IsConvexMeasureIffPred18 μ x al (al a) ≤ δ then IsConvexMeasureIffPred18 μ x al (al a) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h2, h]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

end Side

private theorem core_arithmetic_le_of_exp_lem_24 {Ω₁ Ω₂ G α β : Type} [AddCommGroup G] {ε : ℝ} (hε0 : 0 < ε) (prop_fld_734 : ε ≤ 1)
    (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β)
    (h₁ : μ₁.IsSumLePred20) (h₂ : μ₂.IsSumLePred20) (hH₁ : 0 ≤ μ₁.abelianHeightsDef_846 x al) (hH₂ : 0 ≤ μ₂.abelianHeightsDef_846 y be)
    (hs : μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be < Real.exp (-21 / ε)) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) ≤
      ε * (μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be) := by
  obtain ⟨L, h_log_abs_hyp_20⟩ : ∃ L : ℝ, L = 7 / ε := ⟨_, rfl⟩
  obtain ⟨δ, h_step_hyp_59250⟩ : ∃ δ : ℝ, δ = Real.exp (-L) := ⟨_, rfl⟩
  have val_fld_3896 : 7 ≤ L := by rw [h_log_abs_hyp_20, le_div_iff₀ hε0]; linarith
  have h_le_hyp_2984 : L * ε = 7 := by rw [h_log_abs_hyp_20]; field_simp
  have prop_fld_1244 : 0 < δ := h_step_hyp_59250 ▸ Real.exp_pos _
  have hδ1 : δ ≤ 1 / 4 := by
    have := exp_le_lem_140 (show (0 : ℝ) < L by linarith)
    have : 1 / L ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) val_fld_3896
    rw [h_step_hyp_59250]; linarith
  have h_abs_le_hyp_62 : Real.exp (-21 / ε) = δ ^ 3 := by
    rw [h_step_hyp_59250, ← Real.exp_nat_mul]; congr 1; rw [h_log_abs_hyp_20]; push_cast; ring
  have hδ2 : δ ^ 2 ≤ ε / 14 := by
    have h2 : δ ^ 2 = Real.exp (-(2 * L)) := by rw [h_step_hyp_59250, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2]
    have := exp_le_lem_140 (show (0 : ℝ) < 2 * L by linarith)
    have : 1 / (2 * L) = ε / 14 := by rw [h_log_abs_hyp_20]; field_simp; ring
    linarith
  have hc₁ := core_arithmetic_le_lem_3274 μ₁ h₁ x al
  have hc₂ := core_arithmetic_le_lem_3274 μ₂ h₂ y be
  have hu : ∀ a, 0 ≤ IsConvexMeasureIffPred18 μ₁ x al a := fun a => by have := (hc₁ (coreArithmeticDef_2516 μ₁ x al a) a).2; unfold IsConvexMeasureIffPred18; linarith
  have core_arithmetic_eq_lem_15176 : ∀ b, 0 ≤ IsConvexMeasureIffPred18 μ₂ y be b := fun b => by have := (hc₂ (coreArithmeticDef_2516 μ₂ y be b) b).2; unfold IsConvexMeasureIffPred18; linarith
  have hw : ∀ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, 0 < (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hpos
    simp only [CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem, Finset.mem_product] at hω hpos
    refine ⟨hω.1, hω.2, lt_of_le_of_ne (h₁.1 _) fun h => ?_, lt_of_le_of_ne (h₂.1 _) fun h => ?_⟩ <;>
      rw [← h] at hpos <;> simp at hpos
  have hG := log_sum_le_lem_192 (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂) (core_arithmetic_prop_lem_252 h₁ h₂) (fun ω => x ω.1)
    (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2))
    (fun g p => IsCoreArithmeticLePred278 δ (IsConvexMeasureIffPred18 μ₁ x al p.1) (IsConvexMeasureIffPred18 μ₂ y be p.2.1) (coreArithmeticDef_2516 μ₁ x al p.1) (coreArithmeticDef_2516 μ₂ y be p.2.1)
      (fun g => coreArithmeticDef_1416 μ₁ x al g p.1) (fun h => coreArithmeticDef_1416 μ₂ y be h p.2.1) p.2.2 g)
    (fun g p => core_arithmetic_le_lem_2062 hδ1 (hu _) (core_arithmetic_eq_lem_15176 _) (fun g => (hc₁ g _).1) (fun g => (hc₂ g _).1) _ _)
    (fun p => sum_le_lem_634 hδ1 (hu _) (core_arithmetic_eq_lem_15176 _) (fun g => (hc₁ g _).1)
      (fun T => sum_le_lem_406 μ₁ h₁ x al T _) (fun T => sum_le_lem_406 μ₂ h₂ y be T _) _ _)
    (fun ω hω hpos => by
      obtain ⟨h1, h2, hw1, core_arithmetic_exists_lem_718⟩ := hw ω hω hpos
      exact core_arithmetic_lt_lem_886 hδ1 (core_arithmetic_eq_lem_15176 _) (core_arithmetic_lt_lem_624 μ₁ h₁ x al h1 hw1) (core_arithmetic_lt_lem_624 μ₂ h₂ y be h2 core_arithmetic_exists_lem_718)
        (fun coeff_ne_zero_of_val_lem => core_arithmetic_le_lem_4412 μ₁ h₁ x al coeff_ne_zero_of_val_lem))
  obtain ⟨h_step_hyp_39910, hℓ₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => -Real.log (coreArithmeticDef_1416 μ₁ x al (x a) (al a)) := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_44876, hℓ₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => -Real.log (coreArithmeticDef_1416 μ₂ y be (y b) (be b)) := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => if IsConvexMeasureIffPred18 μ₁ x al (al a) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => if IsConvexMeasureIffPred18 μ₂ y be (be b) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨E₁, h_step_hyp_23638⟩ : ∃ f : Ω₁ → ℝ,
      f = fun a => if IsConvexMeasureIffPred18 μ₁ x al (al a) ≤ δ ∧ x a ≠ coreArithmeticDef_2516 μ₁ x al (al a) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨E₂, h_step_hyp_29610⟩ : ∃ f : Ω₂ → ℝ,
      f = fun b => if IsConvexMeasureIffPred18 μ₂ y be (be b) ≤ δ ∧ y b ≠ coreArithmeticDef_2516 μ₂ y be (be b) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a =>
      (if IsConvexMeasureIffPred18 μ₁ x al (al a) ≤ δ then 2 * IsConvexMeasureIffPred18 μ₁ x al (al a) else 0) + Real.log 3 * E₁ a := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b =>
      (if IsConvexMeasureIffPred18 μ₂ y be (be b) ≤ δ then 2 * IsConvexMeasureIffPred18 μ₂ y be (be b) else 0) + Real.log 3 * E₂ b := ⟨_, rfl⟩
  refine hG.trans ((Finset.sum_le_sum (g := fun ω : Ω₁ × Ω₂ => (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω *
      (F₁ ω.1 * h_step_hyp_44876 ω.2 + h_step_hyp_39910 ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * h_step_hyp_39910 ω.1 * E₂ ω.2)) fun ω hω => ?_).trans ?_)
  · rcases ((core_arithmetic_prop_lem_252 h₁ h₂).1 ω).eq_or_lt with h0 | h0
    · simp only [← h0, zero_mul, le_refl]
    obtain ⟨h1, h2, hw1, core_arithmetic_exists_lem_718⟩ := hw ω hω h0
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have := log_ne_lem_4 hδ1 (hu _) (core_arithmetic_eq_lem_15176 _) (core_arithmetic_lt_lem_624 μ₁ h₁ x al h1 hw1) (hc₁ _ _).2
      (core_arithmetic_lt_lem_624 μ₂ h₂ y be h2 core_arithmetic_exists_lem_718) (hc₂ _ _).2 (fun coeff_ne_zero_of_val_lem => core_arithmetic_le_lem_4412 μ₁ h₁ x al coeff_ne_zero_of_val_lem)
      (δ := δ) (m₁ := coreArithmeticDef_2516 μ₁ x al (al ω.1)) (m₂ := coreArithmeticDef_2516 μ₂ y be (be ω.2)) (u := IsConvexMeasureIffPred18 μ₁ x al (al ω.1))
      (v := IsConvexMeasureIffPred18 μ₂ y be (be ω.2)) (c₁ := fun g => coreArithmeticDef_1416 μ₁ x al g (al ω.1))
      (c₂ := fun h => coreArithmeticDef_1416 μ₂ y be h (be ω.2)) (g := x ω.1) (y := y ω.2)
    subst hℓ₁ hℓ₂ hF₁ hF₂ h_step_hyp_23638 h_step_hyp_29610 hA₁ hA₂
    simp only [mul_one, one_mul] at this
    exact this
  · rw [sum_mem_lem_1852 h₁ h₂]
    have hp₁ := sum_ne_of_exp_lem μ₁ h₁ x al h_step_hyp_59250
    have hp₂ := sum_ne_of_exp_lem μ₂ h₂ y be h_step_hyp_59250
    have hq₁ := sum_le_lem_840 (δ := δ) μ₁ h₁ x al
    have hq₂ := sum_le_lem_840 (δ := δ) μ₂ h₂ y be
    have h_eq_hyp_6734 := log_sum_ne_lem_2 (δ := δ) μ₁ h₁ x al
    have h_eq_hyp_7080 := log_sum_ne_lem_2 (δ := δ) μ₂ h₂ y be
    have h_eq_hyp_8030 := (log_sum_mem_lem μ₁ h₁.1 x al).symm
    have h_eq_hyp_3030 := (log_sum_mem_lem μ₂ h₂.1 y be).symm
    have h_coeff_hyp_42 : 0 ≤ ∑ a ∈ μ₁.supp, μ₁.w a * E₁ a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (h₁.1 a) (by rw [h_step_hyp_23638]; dsimp only; split_ifs <;> norm_num)
    have h_le_hyp_9814 : 0 ≤ ∑ b ∈ μ₂.supp, μ₂.w b * E₂ b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (h₂.1 b) (by rw [h_step_hyp_29610]; dsimp only; split_ifs <;> norm_num)
    subst hℓ₁ hℓ₂ hF₁ hF₂ h_step_hyp_23638 h_step_hyp_29610 hA₁ hA₂
    unfold coreArithmeticDef_1416 at *
    rw [h_eq_hyp_6734, h_eq_hyp_7080, h_eq_hyp_8030, h_eq_hyp_3030]
    have key := log_le_lem_634 h_le_hyp_2984 (by linarith) prop_fld_1244 (by linarith) hδ2 hH₁ hH₂ (h_abs_le_hyp_62 ▸ hs) hp₁ hp₂ hq₁ hq₂
      h_coeff_hyp_42 h_le_hyp_9814
    linarith

theorem core_arithmetic_eq_lem_5002 : IsAbelianHeightsEqPred554 := by
  intro IsIdealExistsPred70 ε hε0 prop_fld_734 Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hs
  have hmono := (IsIdealExistsPred70 (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂) (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) W
    (core_arithmetic_prop_lem_252 h₁ h₂)).2.2.2.1 hW
  exact hmono.trans
    (core_arithmetic_le_of_exp_lem_24 hε0 prop_fld_734 μ₁ μ₂ x al y be h₁ h₂ (IsIdealExistsPred70 μ₁ x al al h₁).1 (IsIdealExistsPred70 μ₂ y be be h₂).1 hs)

end Corollaries.SumProduct
