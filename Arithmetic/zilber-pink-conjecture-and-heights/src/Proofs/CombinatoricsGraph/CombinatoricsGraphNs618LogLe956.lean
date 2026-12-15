module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618SumLeLog
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Smul
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem log_le_lem_956 {N T ε : ℝ} (hN : 1 ≤ N) (hT : 0 ≤ T) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) :
    0 ≤ N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε) ∧
      2 * (N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε)) ≤
      10 ^ 6 * N ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  have h_sum_hyp_338 : 0 ≤ √T := Real.sqrt_nonneg T
  have h_step_hyp_3462 : √T ^ 2 = T := Real.sq_sqrt hT
  set Λ : ℝ := Real.log (100 * N * (T + 1) / ε ^ 2) with hΛ
  set R : ℝ := 10 * (√T + 1) ^ 2 / ε with hR
  have val_fld_5822 : 1 ≤ T + 1 := by linarith
  have h_lt_hyp_1904 : 0 < ε ^ 2 := by positivity
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have h_step_hyp_44056 : 1 ≤ N * (T + 1) := one_le_mul_of_one_le_of_one_le hN val_fld_5822
  have h_le_hyp_1736 : 100 ≤ 100 * N * (T + 1) / ε ^ 2 := by
    rw [le_div_iff₀ h_lt_hyp_1904]
    nlinarith
  have h_le_hyp_7142 : 1 ≤ Λ := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 1 ≤ 100 * N * (T + 1) / ε ^ 2 := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Λ := Real.log_le_log (Real.exp_pos 1) this
  have h_step_hyp_8734 : (√T + 1) ^ 2 ≤ 2 * (T + 1) := by nlinarith [sq_nonneg (√T - 1)]
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ hε]
    nlinarith
  have h_step_hyp_35234 : R ≤ 20 * (T + 1) / ε := by
    rw [hR]
    apply div_le_div_of_nonneg_right _ hε.le
    linarith
  have h_val_le_hyp_16 : (2 : ℝ) ≤ 2 * (T + 1) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have h_le_hyp_1950 : (0 : ℝ) < N := by linarith
  have h_le_hyp_668 : R + 2 ≤ 22 * (T + 1) / ε := by
    have : 22 * (T + 1) / ε = 20 * (T + 1) / ε + 2 * (T + 1) / ε := by ring
    linarith
  have h_le_hyp_13786 : N * (R + 2) ≤ 22 * N * (T + 1) / ε := by
    calc N * (R + 2) ≤ N * (22 * (T + 1) / ε) := mul_le_mul_of_nonneg_left h_le_hyp_668 h_le_hyp_1950.le
      _ = 22 * N * (T + 1) / ε := by ring
  have h_lt_hyp_2038 : 0 < N * (R + 2) := mul_pos h_le_hyp_1950 (by linarith)
  have hS1 : (1 : ℝ) ≤ 2 * (N * (R + 2)) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (N * (R + 2)) / ε) := Real.log_nonneg hS1
  have h_log_hyp_370 : Real.log (2 * (N * (R + 2)) / ε) ≤ Λ := by
    apply Real.log_le_log (by linarith)
    calc 2 * (N * (R + 2)) / ε ≤ 2 * (22 * N * (T + 1) / ε) / ε := by
          apply div_le_div_of_nonneg_right _ hε.le
          linarith
      _ = 44 * N * (T + 1) / ε ^ 2 := by
          field_simp
          ring
      _ ≤ 100 * N * (T + 1) / ε ^ 2 := by
          apply div_le_div_of_nonneg_right _ h_lt_hyp_1904.le
          nlinarith
  have h_ne_zero_hyp_604 : 0 ≤ N ^ 2 * (T + 1) / ε * Λ := mul_nonneg (by positivity) (by linarith)
  have h_le_hyp_2772 : N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
      44000 * (N ^ 2 * (T + 1) / ε * Λ) := by
    calc N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
          N * 2000 * (22 * N * (T + 1) / ε) * Λ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h_le_hyp_13786 (by positivity)) h_log_hyp_370 h_log_le_hyp_998 (by positivity)
      _ = 44000 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
  have hK0 : 0 ≤ N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) :=
    mul_nonneg (mul_nonneg (by positivity) h_lt_hyp_2038.le) h_log_le_hyp_998
  have h_sqrt_hyp_48 : √T ≤ T + 1 := by nlinarith [sq_nonneg (√T - 1)]
  have h_le_hyp_4876 : N * (T + 1) ≤ N ^ 2 * (T + 1) / ε * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    have h4 : N * (T + 1) * ε ≤ N * (T + 1) := by nlinarith
    have h_eq_hyp_2136 : 1 ≤ N * Λ := one_le_mul_of_one_le_of_one_le hN h_le_hyp_7142
    have h5 : N * (T + 1) ≤ N ^ 2 * (T + 1) * Λ := by
      calc N * (T + 1) = N * (T + 1) * 1 := by ring
        _ ≤ N * (T + 1) * (N * Λ) := mul_le_mul_of_nonneg_left h_eq_hyp_2136 (mul_nonneg (by linarith) (by linarith))
        _ = N ^ 2 * (T + 1) * Λ := by ring
    linarith
  have h3 : N * √T ≤ N * (T + 1) := mul_le_mul_of_nonneg_left h_sqrt_hyp_48 h_le_hyp_1950.le
  have h_step_hyp_9228 : N * (2000 * (√T + 1 + 1)) ≤ 6000 * (N ^ 2 * (T + 1) / ε * Λ) := by nlinarith
  have h_le_hyp_9516 : 0 ≤ N * (2000 * (√T + 1 + 1)) := by positivity
  constructor
  · linarith
  · have : 10 ^ 6 * N ^ 2 * (T + 1) / ε * Λ = 10 ^ 6 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
    rw [this]
    linarith

theorem log_le_of_card_lem (w : CombinatoricsGraphNs232) {ℓ : Nat.Primes} (n : w.A.X ℓ) (hn : (w.A.pl ℓ).convex_measure_eq_lem_7024 n = 0) {N : ℕ} {Γ : Type}
    [Fintype Γ] (Y : Fin N → towerBound → Γ) (hY : MatrixLinearNs1134 fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n Chain2.o +
      10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨h_eq_hyp_1366, h_step_hyp_26658⟩ := convex_measure_iff_lem_316.mp hY
  have h_step_hyp_52250 : ∀ j, Loc (Y j) := fun j => (h_eq_hyp_1366 j).1
  have h_step_hyp_43610 : ∀ j, H (Y j) = Real.log (Fintype.card Γ) := fun j => (h_eq_hyp_1366 j).H
  have h_eq_hyp_7448 : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have h_sum_hyp_338 : 0 ≤ √T := Real.sqrt_nonneg T
  have h_step_hyp_3462 : √T ^ 2 = T := Real.sq_sqrt hT
  set T₀ : ℝ := √T + 1 with hT₀
  set R : ℝ := 10 * T₀ ^ 2 / ε with h_eq_hyp_7114
  set B₀ : ℝ := 2000 * (T₀ + 1) with hB₀
  have h_le_hyp_15424 : 1 ≤ T₀ := by linarith
  have hR1 : 1 ≤ R := by
    rw [h_eq_hyp_7114, le_div_iff₀ hε]
    nlinarith
  have hA : ∀ j ∈ (Finset.univ : Finset (Fin N)), w.ConvexMeasureNs14 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Y j)) R B₀ ε := by
    intro j _
    refine artin_galois_prop_lem_1498 w (h_step_hyp_52250 j) h_le_hyp_15424 hε prop_fld_734 ?_
    rw [h_step_hyp_43610 j]
    nlinarith
  have hp0 : ∀ j ∈ (Finset.univ : Finset (Fin N)), (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Y j)).integrable_integral_eq_of_tendsto_lem = 0 :=
    fun j _ => (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (h_step_hyp_52250 j))).1
  obtain ⟨v, h_mem_hyp_3984, h_eq_hyp_6104, h_ne_zero_hyp_418⟩ := sum_le_of_log_card_lem w (Finset.univ : Finset (Fin N)) (N := N) (by simp)
    (fun j => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Y j)) hp0 (fun _ => B₀) (fun _ => ε) hA hε prop_fld_734 hR1 rfl rfl
  let ν : MatrixLinearNs110.ConvexMeasureNs w.A :=
    { supp := {ℓ}
      n := Function.update (fun val_fld_2370 => (w.A.pl val_fld_2370).nu_2 0) ℓ n
      convex_measure_eq_lem_7024 := by
        intro val_fld_2370
        by_cases h : val_fld_2370 = ℓ
        · subst h
          simpa using hn
        · rw [Function.update_of_ne h]
          exact ((w.A.pl val_fld_2370).abs_eq_zero_lem_218 0 0).2.1 }
  have hbs : ∀ y, zmodDef_96 ν y = Real.log ℓ * (w.A.pl ℓ).b y n := by
    intro y
    simp [zmodDef_96, ν]
  have primeSpectrumIdealPrimeDef : logSumDef_12 ν = Real.log ℓ * dist n Chain2.o := by
    simp [logSumDef_12, ν]
  have h_step_hyp_59662 : w.d.logSumDef_14 ν v = w.d.D v - Real.log ℓ * (w.A.pl ℓ).b v n := by
    simp [ConvexMeasureNs62.logSumDef_14, ν]
  have h1 := h_ne_zero_hyp_418 ν
  rw [h_step_hyp_59662, primeSpectrumIdealPrimeDef] at h1
  simp only [hbs] at h1
  have hD := w.d.convex_measure_eq_zero_lem_348 h_mem_hyp_3984.fin
  have prod_prop_lem : core_arithmetic_prop_lem_1546 (Finset.univ : Finset (Fin N)) (fun j => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Y j)) =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω j => Y j ω) := by
    rw [← zmod_exists_lem_20 w.A.toConvexMeasureNs210 h_step_hyp_26658 h_step_hyp_52250]
    unfold coreArithmeticDef_1216
    simp
  have hnb : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.univ : Finset (Fin N)) (fun j => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Y j))) ≤ √(N * T) := by
    rw [prod_prop_lem]
    have h2 := convex_measure_eq_lem_5852 (W := w.A.toConvexMeasureNs210) hY.1
    rw [h_eq_hyp_7448] at h2
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have val_fld_3886 : (∑ i ∈ (Finset.univ : Finset (Fin N)), (fun _ => ε) i) + 4 * N * ε = 5 * N * ε := by
    simp
    ring
  rw [val_fld_3886] at h1 h_eq_hyp_6104
  have hdn : 0 ≤ dist n Chain2.o := dist_nonneg
  have hbv : (w.A.pl ℓ).b v n ≤ (√(N * T) + 5 * N * ε) * dist n Chain2.o := by
    have hv1 : norm_integral_eq_of_measurable_lem v ≤ dist v (core_arithmetic_prop_lem_1546 (Finset.univ : Finset (Fin N)) (fun j => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Y j))) +
        norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.univ : Finset (Fin N)) (fun j => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Y j))) := by
      simp only [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]
      exact dist_triangle _ _ _
    calc (w.A.pl ℓ).b v n ≤ |(w.A.pl ℓ).b v n| := le_abs_self _
      _ ≤ norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 * dist n Chain2.o := (w.A.pl ℓ).abs_le_lem_1136 v n
      _ ≤ norm_integral_eq_of_measurable_lem v * dist n Chain2.o := mul_le_mul_of_nonneg_right (FilteredRingGrading.matrix_linear_le_lem_668 (convex_measure_eq_lem_2252 w.A) v) hdn
      _ ≤ (√(N * T) + 5 * N * ε) * dist n Chain2.o := by
        apply mul_le_mul_of_nonneg_right _ hdn
        linarith
  have hθs : N * θ ≤ ∑ j : Fin N, (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have h_le_hyp_12394 : (2 : ℝ) ≤ (ℓ : ℕ) := by exact_mod_cast ℓ.2.two_le
  have hL2 : Real.log 2 ≤ Real.log ℓ := Real.log_le_log (by norm_num) h_le_hyp_12394
  have h_log_eq_hyp_6 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h_lt_hyp_998 : 0 < Real.log ℓ := by linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  set K : ℝ := N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) with hK
  set MatrixLinearNs1520 : ℝ := ∑ j : Fin N, (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Y j)) n with h_nat_deg_hyp_62
  have hNB : (N : ℝ) * B₀ = 2000 * (N * (T₀ + 1)) := by
    rw [hB₀]
    ring
  have hS' : ∑ j : Fin N, Real.log ℓ * (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Y j)) n = Real.log ℓ * MatrixLinearNs1520 := by
    rw [h_nat_deg_hyp_62, Finset.mul_sum]
  have h_ne_zero_hyp_1758 := mul_le_mul_of_nonneg_left hbv h_lt_hyp_998.le
  have h_eq_hyp_4212 := mul_le_mul_of_nonneg_left hθs h_lt_hyp_998.le
  have key : Real.log ℓ * (N * θ) ≤ (N * B₀ + K) +
      Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n Chain2.o) := by
    calc Real.log ℓ * (N * θ) ≤ Real.log ℓ * MatrixLinearNs1520 := h_eq_hyp_4212
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n Chain2.o) + Real.log ℓ * (w.A.pl ℓ).b v n := by
        linarith
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n Chain2.o) +
          Real.log ℓ * ((√(N * T) + 5 * N * ε) * dist n Chain2.o) := by
        linarith
      _ = (N * B₀ + K) + Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n Chain2.o) := by
        ring
  have hX : N * θ - (√(N * T) + 10 * N * ε) * dist n Chain2.o ≤ (N * B₀ + K) / Real.log ℓ := by
    rw [le_div_iff₀ h_lt_hyp_998]
    nlinarith
  have hc := log_le_lem_956 hN1 hT hε prop_fld_734
  have h0 : 0 ≤ N * B₀ + K := by
    rw [hK, hB₀, h_eq_hyp_7114, hT₀]
    exact hc.1
  have hPi : 2 * (N * B₀ + K) ≤ 10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
    rw [hK, hB₀, h_eq_hyp_7114, hT₀]
    exact hc.2
  have log_height_le_lem_26 : (N * B₀ + K) / Real.log ℓ ≤ 2 * (N * B₀ + K) := by
    rw [div_le_iff₀ h_lt_hyp_998]
    calc N * B₀ + K = (N * B₀ + K) * 1 := by ring
      _ ≤ (N * B₀ + K) * (2 * Real.log ℓ) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = 2 * (N * B₀ + K) * Real.log ℓ := by ring
  linarith

end AnalyticZeroFree
