module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs1720SqrtLe60
public import Proofs.ConvexMeasure.ConvexMeasureNs1620CardAbsLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_le_lem_3784 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : towerBound → Box N, MatrixLinearNs1134 Z →
        |norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ^ 2 - sumDef_196 sc.n st| ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨IsCoreArithmeticLtPred24, hb⟩ := convex_measure_le_lem_2392 hS (c₁ + 2)
  refine ⟨max IsCoreArithmeticLtPred24 (c₁ + 4), ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu Z IsConvexMeasureExistsPred82
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  have hee : sc.e * sc.T ^ 4 ≤ t := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ (c₁ + 4) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ (c₁ + 4))⁻¹ := inv_anti₀ (by positivity) h2
    have h5 : (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 = t := by rw [ht, pow_add]; field_simp
    calc sc.e * sc.T ^ 4 ≤ (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)
      _ = t := h5
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_finrank_hyp_70 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', h_step_hyp_11636⟩ := sum_eq_zero_of_submodule_card_lem (Box Q) IsConvexMeasureExistsPred82.1
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) := convex_measure_iff_lem_102.2 ⟨hB', IsConvexMeasureExistsPred82, h_step_hyp_11636⟩
  have hd := hb c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hP
  set h := (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) with hh
  set cc := (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z with hcc
  set F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' with hF
  have hV : MatrixLinearNs1134 (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 convex_measure_eq_lem_6780 (mvpoly_poly_eq_lem_28 B' Z) hP
  have h_eq_hyp_4374 := ConvexMeasureNs1620.card_abs_le_lem_90 e J u _ hV
  have hcF : tensorLiouvilleDef_126 cc F = 0 := (convex_measure_eq_zero_lem_106 h_step_hyp_11636.symm ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).fix Z IsConvexMeasureExistsPred82)).2
  have norm_le_lem_26 : norm_integral_eq_of_measurable_lem (cc ⊞₂ F) ^ 2 = norm_integral_eq_of_measurable_lem cc ^ 2 + norm_integral_eq_of_measurable_lem F ^ 2 := by rw [convex_measure_le_lem_3988, hcF]; ring
  have h_log_height_hyp : norm_integral_eq_of_measurable_lem (h ⊞₂ F) ^ 2 = norm_integral_eq_of_measurable_lem h ^ 2 + norm_integral_eq_of_measurable_lem F ^ 2 + 2 * tensorLiouvilleDef_126 h F := convex_measure_le_lem_3988 h F
  have h_le_hyp_14992 : tensorLiouvilleDef_126 F (cc ⊞₂ F) = norm_integral_eq_of_measurable_lem F ^ 2 := by
    have h1 := abs_le_lem_16 F (cc ⊞₂ F)
    have h2 : dist F (cc ⊞₂ F) = norm_integral_eq_of_measurable_lem cc := by rw [convex_measure_eq_lem_5090]; exact convex_measure_le_lem_3588 F cc
    rw [h2, norm_le_lem_26] at h1; linarith
  have h_step_hyp_34636 : tensorLiouvilleDef_126 F (h ⊞₂ F) = norm_integral_eq_of_measurable_lem F ^ 2 + tensorLiouvilleDef_126 h F := by
    have h1 := abs_le_lem_16 F (h ⊞₂ F)
    have h2 : dist F (h ⊞₂ F) = norm_integral_eq_of_measurable_lem h := by rw [convex_measure_eq_lem_5090]; exact convex_measure_le_lem_3588 F h
    rw [h2, h_log_height_hyp] at h1; linarith
  have val_fld_2760 : norm_integral_eq_of_measurable_lem F ^ 2 ≤ sc.T ^ 2 := by
    rw [hF, convex_measure_eq_lem_5852 hB'.1, MatrixLinearNs1134.H hB', Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_2 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := by gcongr
      _ ≤ sc.T ^ 2 := by nlinarith
  have core_arithmetic_eq_zero_lem_46 : 0 ≤ norm_integral_eq_of_measurable_lem F := convex_measure_eq_zero_lem_728 F
  have h_prime_spectrum_val_lt_hyp : norm_integral_eq_of_measurable_lem F ≤ sc.T := by nlinarith
  have h_step_hyp_9926 : ∀ α, sumIntegralDef sc.n (st α) (st α) ≤ 5 * sc.T := by
    intro α
    obtain ⟨E, hE, -⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (Q α)) IsConvexMeasureExistsPred82.1
    have h1 := (J α).abs_le_of_zmod_lem w hE
    have h2 := (J α).abs_le_lem_2132 w hE
    have h3 : norm_integral_eq_of_measurable_lem ((J α).Y E) ^ 2 ≤ 4 * sc.T := by
      have h5 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h2 2
      rw [mul_pow, Real.sq_sqrt val_fld_2864.le] at h5
      linarith
    have h4 : 100 * sc.e * sc.T ≤ sc.T := by
      have : sc.e * sc.T ^ 4 ≤ 1 := hee.trans (by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822))
      have val_fld_1524 : 100 ≤ sc.T ^ 4 := le_trans hT (le_self_pow₀ val_fld_5822 (by norm_num))
      have h_le_hyp_11280 : 100 * sc.e ≤ 1 := by nlinarith
      nlinarith
    have := (abs_le.1 h1).1
    linarith
  have hS : sumDef_196 sc.n st ≤ 5 * sc.T ^ 2 := by
    unfold sumDef_196
    calc ∑ α, sumIntegralDef sc.n (st α) (st α) ≤ ∑ _α : σ, 5 * sc.T := Finset.sum_le_sum fun α _ => h_step_hyp_9926 α
      _ = Fintype.card σ * (5 * sc.T) := by simp
      _ ≤ sc.T * (5 * sc.T) := by gcongr
      _ = 5 * sc.T ^ 2 := by ring
  have val_fld_2826 : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ t / 100 := by
    have h1 : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ sc.T * (100 * sc.e * sc.T) := by gcongr
    have h2 : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 ≤ 100 * t := by
      have : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
      rw [this]; linarith
    have h3 : 100 * 100 ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul hT hT (by norm_num) (by linarith)
    have h0 : 0 ≤ sc.T * (100 * sc.e * sc.T) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 h0
    linarith
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with ho
  have h_le_hyp_14604 : o * sc.T ^ 2 = t := by
    rw [ho, ht, pow_add]; field_simp
  have h_le_hyp_1724 : 0 ≤ o := by positivity
  have hip : |tensorLiouvilleDef_126 h F| ≤ norm_integral_eq_of_measurable_lem F * o := by
    have h1 := abs_le_lem_896 F (h ⊞₂ F) (cc ⊞₂ F)
    rw [h_step_hyp_34636, h_le_hyp_14992] at h1
    have h2 : norm_integral_eq_of_measurable_lem F * dist (h ⊞₂ F) (cc ⊞₂ F) ≤ norm_integral_eq_of_measurable_lem F * o := mul_le_mul_of_nonneg_left hd core_arithmetic_eq_zero_lem_46
    simp only [add_sub_cancel_left] at h1
    exact h1.trans h2
  have hab : |norm_integral_eq_of_measurable_lem (h ⊞₂ F) - norm_integral_eq_of_measurable_lem (cc ⊞₂ F)| ≤ o :=
    (abs_dist_sub_le (h ⊞₂ F) (cc ⊞₂ F) 0).trans hd
  have hy := abs_le.1 h_eq_hyp_4374
  have h_eq_hyp_4632 := abs_le.1 hip
  have polynomial_rings_eq_lem_496 : 0 ≤ norm_integral_eq_of_measurable_lem (h ⊞₂ F) := convex_measure_eq_zero_lem_728 _
  have ha0 : 0 ≤ norm_integral_eq_of_measurable_lem (cc ⊞₂ F) := convex_measure_eq_zero_lem_728 _
  have h_le_hyp_1830 : o ≤ 1 := by rw [ho]; exact inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have h_mem_hyp_4052 : norm_integral_eq_of_measurable_lem (h ⊞₂ F) ≤ 3 * sc.T := by
    have core_arithmetic_eq_lem_1284 : t ≤ 1 := by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
    have hpo : norm_integral_eq_of_measurable_lem F * o ≤ sc.T := by
      have := mul_le_mul h_prime_spectrum_val_lt_hyp h_le_hyp_1830 h_le_hyp_1724 (by linarith)
      linarith
    have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
    have : norm_integral_eq_of_measurable_lem (h ⊞₂ F) ^ 2 ≤ (3 * sc.T) ^ 2 := by
      rw [h_log_height_hyp]
      have : (3 * sc.T) ^ 2 = 9 * sc.T ^ 2 := by ring
      rw [this]
      linarith [hy.2, h_eq_hyp_4632.2]
    exact (sq_le_sq₀ polynomial_rings_eq_lem_496 (by positivity)).1 this
  have h_eq_hyp_3356 := abs_le.1 hab
  have hsq : |norm_integral_eq_of_measurable_lem (cc ⊞₂ F) ^ 2 - norm_integral_eq_of_measurable_lem (h ⊞₂ F) ^ 2| ≤ o * (7 * sc.T) := by
    rw [show norm_integral_eq_of_measurable_lem (cc ⊞₂ F) ^ 2 - norm_integral_eq_of_measurable_lem (h ⊞₂ F) ^ 2 =
      (norm_integral_eq_of_measurable_lem (cc ⊞₂ F) - norm_integral_eq_of_measurable_lem (h ⊞₂ F)) * (norm_integral_eq_of_measurable_lem (cc ⊞₂ F) + norm_integral_eq_of_measurable_lem (h ⊞₂ F)) by ring, abs_mul]
    have h1 : |norm_integral_eq_of_measurable_lem (cc ⊞₂ F) - norm_integral_eq_of_measurable_lem (h ⊞₂ F)| ≤ o := by rw [abs_sub_comm]; exact hab
    have h2 : |norm_integral_eq_of_measurable_lem (cc ⊞₂ F) + norm_integral_eq_of_measurable_lem (h ⊞₂ F)| ≤ 7 * sc.T := by
      rw [abs_of_nonneg (by positivity)]; linarith [h_eq_hyp_3356.2, h_mem_hyp_4052, h_le_hyp_1830]
    exact mul_le_mul h1 h2 (abs_nonneg _) h_le_hyp_1724
  have h_eq_hyp_6800 := abs_le.1 hsq
  have h_eq_hyp_322 : norm_integral_eq_of_measurable_lem cc ^ 2 - sumDef_196 sc.n st =
      (norm_integral_eq_of_measurable_lem (cc ⊞₂ F) ^ 2 - norm_integral_eq_of_measurable_lem (h ⊞₂ F) ^ 2) + 2 * tensorLiouvilleDef_126 h F + (norm_integral_eq_of_measurable_lem h ^ 2 - sumDef_196 sc.n st) := by
    rw [norm_le_lem_26, h_log_height_hyp]; ring
  have h_step_hyp_1904 : o * (9 * sc.T) ≤ t * 9 / 100 := by
    have h1 : o * sc.T * 100 ≤ o * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h2 : o * sc.T * sc.T = t := by rw [← h_le_hyp_14604]; ring
    have h3 : o * (9 * sc.T) = 9 * (o * sc.T) := by ring
    linarith
  have hpo : norm_integral_eq_of_measurable_lem F * o ≤ sc.T * o := mul_le_mul_of_nonneg_right h_prime_spectrum_val_lt_hyp h_le_hyp_1724
  rw [abs_le, h_eq_hyp_322]
  constructor <;> linarith [h_eq_hyp_6800.1, h_eq_hyp_6800.2, h_eq_hyp_4632.1, h_eq_hyp_4632.2, hy.1, hy.2]

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720
