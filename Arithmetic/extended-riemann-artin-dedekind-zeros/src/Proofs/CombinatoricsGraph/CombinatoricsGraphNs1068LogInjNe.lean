module

public import Proofs.ConvexMeasure.ConvexMeasureNs1378ConvexMeasure14
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumLe692

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CombinatoricsGraphNs1068

open AnalyticZeroFree ArtinDedekindLSeries.PolynomialRingsNs34

theorem log_inj_ne_of_abs_lem (ω : ConvexMeasureNs10) {k : ℕ} (ν : Fin k → ℤ) (h_inj_hyp_180 : Function.Injective ν) {H : ℝ} (h_le_hyp_1782 : 1 ≤ H)
    (h_step_hyp_12624 : ∀ u, (|ν u| : ℝ) ≤ H) (s : ℤ) (h_exp_le_hyp_142 : (|s| : ℝ) ≤ H) (h_sum_hyp_34 : ∀ u, s ≠ ν u) (v : ℤ)
    (core_arithmetic_eq_lem_15176 : v = 0 ∨ v = 1) (h_lt_hyp_592 : ∀ u, ν u ≠ v) (artin_galois_eq_lem_4258 : s ≠ v) :
    ω.ConvexMeasureNs2124 (((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / ω.Λ) fun P =>
      Function.Injective (fun u => ((ConvexMeasureNs1378.convexMeasureDef_14 ν v u : ℤ) : ZMod (P : ℕ))) ∧
      ∀ u, ((ConvexMeasureNs1378.convexMeasureDef_14 ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ)) := by
  classical
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := ω.val_fld_550
  have h_inj_hyp_132 : Function.Injective (ConvexMeasureNs1378.convexMeasureDef_14 ν v) := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [ConvexMeasureNs1378.prime_zmod_le_lem_2, ConvexMeasureNs1378.convex_measure_eq_lem_4172] at hab
        exact absurd hab.symm (h_lt_hyp_592 b)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [ConvexMeasureNs1378.prime_zmod_le_lem_2, ConvexMeasureNs1378.convex_measure_eq_lem_4172] at hab
        exact absurd hab (h_lt_hyp_592 a)
      | cast b =>
        simp only [ConvexMeasureNs1378.convex_measure_eq_lem_4172] at hab
        rw [h_inj_hyp_180 hab]
  have hs : ∀ u : Fin (k + 1), s ≠ ConvexMeasureNs1378.convexMeasureDef_14 ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [ConvexMeasureNs1378.prime_zmod_le_lem_2]; exact artin_galois_eq_lem_4258
    | cast u => rw [ConvexMeasureNs1378.convex_measure_eq_lem_4172]; exact h_sum_hyp_34 u
  have hsN : s ∉ Finset.univ.image (ConvexMeasureNs1378.convexMeasureDef_14 ν v) := by
    rw [Finset.mem_image]; rintro ⟨u, -, hu⟩; exact hs u hu.symm
  have h_abs_hyp_8 : ∀ x ∈ Finset.univ.image (ConvexMeasureNs1378.convexMeasureDef_14 ν v), |(x : ℝ)| ≤ H := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, -, rfl⟩ := hx
    induction u using Fin.lastCases with
    | last =>
      rw [ConvexMeasureNs1378.prime_zmod_le_lem_2]
      rcases core_arithmetic_eq_lem_15176 with h | h <;> rw [h] <;> norm_num <;> linarith
    | cast u => rw [ConvexMeasureNs1378.convex_measure_eq_lem_4172]; exact h_step_hyp_12624 u
  have hcard : (((Finset.univ.image (ConvexMeasureNs1378.convexMeasureDef_14 ν v)).card : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 := by
    have h1 : (Finset.univ.image (ConvexMeasureNs1378.convexMeasureDef_14 ν v)).card ≤ k + 1 :=
      Finset.card_image_le.trans (by simp)
    have h2 : ((Finset.univ.image (ConvexMeasureNs1378.convexMeasureDef_14 ν v)).card : ℝ) ≤ k + 1 := by exact_mod_cast h1
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (log_card_eq_of_abs_lem ω h_le_hyp_1782 h_abs_hyp_8 hsN h_exp_le_hyp_142)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard h_log_le_hyp_998) hΛ.le)
    fun P _ hP => ⟨fun a b hab => h_inj_hyp_132 ?_, fun u hu => hs u ?_⟩
  · exact hP (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))) hab
  · exact (hP (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))) hu.symm)

theorem polynomial_rings_le_lem_736 {T σ' lo linear_recurrence_exists_of_matrix_lem_4 S a P X : ℝ} (hT : 100 ≤ T) (h_le_hyp_11494 : 0 ≤ σ') (h_le_hyp_15048 : 0 ≤ lo) (hlo : lo ≤ σ' * T / 4)
    (hsn : linear_recurrence_exists_of_matrix_lem_4 ≤ T) (hS : S ≤ 4 * T ^ 2) (ha : a ≤ 6 * T ^ 2) (h_le_hyp_8760 : σ' * T * T ^ 4 ≤ X ^ 3)
    (h_sqrt_eq_hyp_4 : 0 ≤ linear_recurrence_exists_of_matrix_lem_4) (h_step_hyp_47216 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ P) :
    8 * linear_recurrence_exists_of_matrix_lem_4 * (σ' * S + lo * a) ≤ P := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have mvpoly_poly_eq_lem_1986 := mul_le_mul_of_nonneg_left hS h_le_hyp_11494
  have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_left ha h_le_hyp_15048
  have polynomial_rings_eq_lem_3516 := mul_le_mul_of_nonneg_right hlo (show (0 : ℝ) ≤ 6 * T ^ 2 by positivity)
  have hI : σ' * S + lo * a ≤ 2 * (σ' * T ^ 3) := by
    have h5 : 0 ≤ σ' * T ^ 2 := by positivity
    have matrix_linear_eq_lem_8308 : σ' * T ^ 3 = T * (σ' * T ^ 2) := by ring
    have core_arithmetic_eq_lem_18972 : σ' * T / 4 * (6 * T ^ 2) = 3 / 2 * (σ' * T ^ 3) := by ring
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right hT h5
    nlinarith only [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, h5, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972, core_arithmetic_eq_lem_23628]
  have hS0 : 0 ≤ 2 * (σ' * T ^ 3) := by positivity
  have c1 := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 8 * linear_recurrence_exists_of_matrix_lem_4)
  have c2 := mul_le_mul_of_nonneg_right (show 8 * linear_recurrence_exists_of_matrix_lem_4 ≤ 8 * T by linarith) hS0
  refine c1.trans (c2.trans (h_step_hyp_47216 _ (by positivity) ?_))
  have h5 : 0 ≤ σ' * T ^ 4 := by positivity
  have matrix_linear_eq_lem_662 : σ' * T * T ^ 4 = T * (σ' * T ^ 4) := by ring
  have core_arithmetic_eq_lem_18972 : 2 * (8 * T * (2 * (σ' * T ^ 3))) = 32 * (σ' * T ^ 4) := by ring
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right hT h5
  nlinarith only [matrix_linear_eq_lem_662, core_arithmetic_eq_lem_18972, h5, core_arithmetic_eq_lem_23628, h_le_hyp_8760]

end ArtinDedekindLSeries.PolynomialRingsNs34.CombinatoricsGraphNs1068
