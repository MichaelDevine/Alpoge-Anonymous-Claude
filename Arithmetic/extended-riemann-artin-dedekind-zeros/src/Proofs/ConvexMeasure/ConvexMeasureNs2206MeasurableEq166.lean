module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBlockWittSubspaceLt

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArtinDedekindLSeries.ConvexMeasureNs2206

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]


private theorem measurable_eq_lem_166 {η' : ℝ} {f : ℝ → ℝ} (hf : IsConvexMeasureExistsPred66 η' f) : Measurable f := by
  have e : f = (fun k : ℤ => f (η' * k)) ∘ (fun u : ℝ => ⌊u / η'⌋) := funext hf
  rw [e]
  exact (measurable_of_countable _).comp ((Int.floor_mono.measurable).comp (measurable_id.div_const η'))

private theorem integrable_exp_eq_of_measurable_abs_lem_4 {a b : ℝ → ℝ} {B : ℝ} (U : ℝ) (ha : Measurable a)
    (hb : Measurable b) (hab : ∀ u, |a u| ≤ B) (h_ne_zero_hyp_1932 : ∀ u, |b u| ≤ B) :
    IntervalIntegrable (fun u => a u * b u * Real.exp (-u)) MeasureTheory.volume 0 U := by
  have he : IntervalIntegrable (fun u => Real.exp (-u)) MeasureTheory.volume 0 U :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegrable_iff] at he ⊢
  refine MeasureTheory.Integrable.bdd_mul (c := B * B) he (ha.mul hb).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hab 0)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hab u) (h_ne_zero_hyp_1932 u) (abs_nonneg _) hB

theorem convex_measure_eq_of_abs_lem_12 (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) {η' B : ℝ} (hη : 0 < η') (f f' g g' : G → ℝ → ℝ)
    (hf : ∀ τ, IsConvexMeasureExistsPred66 η' (f τ)) (hf' : ∀ τ, IsConvexMeasureExistsPred66 η' (f' τ)) (hg : ∀ τ, IsConvexMeasureExistsPred66 η' (g τ))
    (hg' : ∀ τ, IsConvexMeasureExistsPred66 η' (g' τ)) (hfb : ∀ τ u, |f τ u| ≤ B) (h_exists_hyp_360 : ∀ τ u, |f' τ u| ≤ B)
    (hgb : ∀ τ u, |g τ u| ≤ B) (h_le_hyp_13158 : ∀ τ u, |g' τ u| ≤ B) :
    IsLogExpPrimeLePred sh K₀ Z U (f + f') (g + g') =
      IsLogExpPrimeLePred sh K₀ Z U f g + IsLogExpPrimeLePred sh K₀ Z U f g' + IsLogExpPrimeLePred sh K₀ Z U f' g +
        IsLogExpPrimeLePred sh K₀ Z U f' g' := by
  have key : ∀ (p j : ℕ) (c τ : G),
      ∫ u in (0 : ℝ)..U, (f + f') τ (u - j * Real.log p) * (g + g') (c ^ j * τ) u * Real.exp (-u) =
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) := by
    intro p j c τ
    have supp_coeff_eq_lem_2 : Measurable (fun u => f τ (u - (j : ℝ) * Real.log p)) := (measurable_eq_lem_166 (hf τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have mf' : Measurable (fun u => f' τ (u - (j : ℝ) * Real.log p)) := (measurable_eq_lem_166 (hf' τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have coreArithmeticDef_2634 := measurable_eq_lem_166 (hg (c ^ j * τ))
    have prod_exists_lem_16 := measurable_eq_lem_166 (hg' (c ^ j * τ))
    have core_arithmetic_le_lem_4728 := integrable_exp_eq_of_measurable_abs_lem_4 U supp_coeff_eq_lem_2 coreArithmeticDef_2634 (fun u => hfb τ _) (hgb _)
    have core_arithmetic_le_lem_2850 := integrable_exp_eq_of_measurable_abs_lem_4 U supp_coeff_eq_lem_2 prod_exists_lem_16 (fun u => hfb τ _) (h_le_hyp_13158 _)
    have core_arithmetic_le_lem_3670 := integrable_exp_eq_of_measurable_abs_lem_4 U mf' coreArithmeticDef_2634 (fun u => h_exists_hyp_360 τ _) (hgb _)
    have core_arithmetic_le_lem_3792 := integrable_exp_eq_of_measurable_abs_lem_4 U mf' prod_exists_lem_16 (fun u => h_exists_hyp_360 τ _) (h_le_hyp_13158 _)
    rw [← intervalIntegral.integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, ← intervalIntegral.integral_add (core_arithmetic_le_lem_4728.add core_arithmetic_le_lem_2850) core_arithmetic_le_lem_3670,
      ← intervalIntegral.integral_add ((core_arithmetic_le_lem_4728.add core_arithmetic_le_lem_2850).add core_arithmetic_le_lem_3670) core_arithmetic_le_lem_3792]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  unfold IsLogExpPrimeLePred
  simp_rw [key]
  simp only [mul_add, Finset.sum_add_distrib]

end ArtinDedekindLSeries.ConvexMeasureNs2206
