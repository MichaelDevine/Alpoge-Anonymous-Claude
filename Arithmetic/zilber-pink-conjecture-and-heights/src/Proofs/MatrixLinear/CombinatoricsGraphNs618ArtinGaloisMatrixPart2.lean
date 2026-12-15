module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPolySum
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeLogSumLePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LatConvexMeasureLat
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618MatrixMatrix212
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.MatrixLinearNs370DataInj48

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A}

set_option maxHeartbeats 800000 in
open Classical in
theorem artin_galois_prop_of_matrix_det_lem_20 (hA : d.IsLogLePred30 2000) (ω : ConvexMeasureNs10) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) {Hn : ℕ} (h_le_hyp_10888 : 1 ≤ Hn)
    (hH : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ Hn) (diff_on_diff_exists_lem_8 : Real.log Hn ≤ S) (hoff : ∀ v, submoduleZmodDef_2 v 0 1 ≠ 0)
    {u : A.M.F} (matrixLinearDef_580 : A.ConvexMeasureReductionNs2 u) {h_step_hyp_17918 : ℝ} (hu : ConvexMeasureExactNs u h_step_hyp_17918) {t ρ₀ : ℝ} (ht : 1 ≤ t) (h_le_hyp_2296 : 1 ≤ ρ₀)
    {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ} (hy : ∀ v, IsRat d (y v) R (B v))
    (h_step_hyp_42640 : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          80 * (k * t) * (h_step_hyp_17918 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.ConvexMeasureNs2124 δ fun P => ∀ nd : Fin k → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
        (∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ s : OnePoint (PrimeZmodPrimeStruct P), s ∉ Set.range nd →
        (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 = 0 → ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F,
          dist (A.primeDef_126 P w) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.primeDef_126 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem| := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_step_hyp_14068 : 0 ≤ R := CoreArithmeticNs1702.core_arithmetic_le_lem_1932 (convex_measure_eq_lem_2252 A) (hy ⟨0, hk⟩).range
  have h_le_hyp_12676 : 0 ≤ h_step_hyp_17918 := CoreArithmeticNs1702.core_arithmetic_le_lem_1932 (convex_measure_eq_lem_2252 A) hu
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set R' : ℕ := ⌈R⌉₊ + 2 with h_step_hyp_42748
  have h_le_hyp_7244 : R + 2 * 1 ≤ (R' : ℝ) := by
    have := Nat.le_ceil R
    rw [h_step_hyp_42748]
    push_cast
    linarith
  have h_le_hyp_8144 : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one h_step_hyp_14068
    rw [h_step_hyp_42748]
    push_cast
    linarith
  choose z h_step_hyp_51068 h_step_hyp_62768 h_step_hyp_12788 h_step_hyp_59648 h_step_hyp_19340 h_step_hyp_25284 using
    fun v => abs_exists_lem_114 hA (hy v) one_pos h_le_hyp_7244
  simp only [mul_one] at h_step_hyp_59648 h_step_hyp_19340 h_step_hyp_25284
  unfold ConvexMeasureLatNs at h_step_hyp_25284
  have hzint : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R' := fun v => CoreArithmeticNs1702.core_arithmetic_prop_lem_3780 (h_step_hyp_62768 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint ℚ := fun v => CoreArithmeticNs1702.matrixMatrixDef_212 (submoduleZmodDef_2 v) with h_step_hyp_25986
  have hnd : ∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0 := fun v => CoreArithmeticNs1702.core_arithmetic_prop_of_matrix_lem_76 (submoduleZmodDef_2 v)
  have h_inj_hyp_250 : Function.Injective nd := CoreArithmeticNs1702.inj_eq_of_matrix_lem_2 hap
  set Z : OnePoint ℚ → A.M.F := fun s => z (Function.invFun nd s) with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : ∀ v, Z (nd v) = z v := fun v => by simp only [h_step_hyp_32496, Function.leftInverse_invFun h_inj_hyp_250 v]
  set s₀ : OnePoint ℚ := ((0 : ℚ) : OnePoint ℚ) with h_step_hyp_57274
  have h_step_hyp_57108 : ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s₀ = (0, 1) := rfl
  have h_step_hyp_48600 : ∀ v, submoduleZmodDef_2 v 0 0 * (0, 1).1 + submoduleZmodDef_2 v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  obtain ⟨h_step_hyp_35148, h_step_hyp_22030, h_step_hyp_12258, IsSumPrimeExistsPred2, h_step_hyp_11650, h_step_hyp_33420, h_step_hyp_48086⟩ :=
    convex_measure_prop_of_matrix_det_lem_10 (p := (0, 1)) hA submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap hH (by simp [isCoprime_zero_left]) h_step_hyp_48600 nd hnd Z
      (fun v => by rw [IsConvexMeasureExistsPred82]; exact h_step_hyp_51068 v) (fun v => by rw [IsConvexMeasureExistsPred82]; exact hzint v) s₀ (by simp [h_step_hyp_57108])
  set F := coreArithmeticDef_210 nd Z R' s₀ with h_step_hyp_33128
  let E : A.WittSubspaceNs624 k :=
    { g := fun v => matrixMatrixDef_262 ℚ (submoduleZmodDef_2 v)
      det := fun v => by
        have h := diff_det_eq_of_matrix_lem_6 v
        rw [Matrix.det_fin_two] at h
        rw [Matrix.det_fin_two]
        change ((submoduleZmodDef_2 v 0 0 : ℚ) * submoduleZmodDef_2 v 1 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v 1 0) ≠ 0
        exact_mod_cast h.symm ▸ one_ne_zero
      IsMatrixLePred24 := fun v w hvw => by
        change ((submoduleZmodDef_2 v 0 0 : ℚ) * submoduleZmodDef_2 w 0 1) ≠ submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0
        intro e
        exact hap hvw (by exact_mod_cast sub_eq_zero.2 e)
      z := z
      R := fun _ => R'
      int := hzint
      submoduleZmodDef_2 := submoduleZmodDef_2
      cast := fun _ => rfl
      one := diff_det_eq_of_matrix_lem_6
      fin := h_step_hyp_51068
      H := Hn
      bound := hH }
  have zmodZmodDef_144 : E.MatrixLinearNs2764 (0, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    change (submoduleZmodDef_2 v 0 0 : ℚ) * 0 + (submoduleZmodDef_2 v 0 1 : ℚ) * 1 ≠ 0
    simpa using hoff v
  have hFE : F = E.convex_measure_eq_lem_120 (0, 1) := by
    rw [h_step_hyp_33128]
    unfold coreArithmeticDef_210
    rw [convex_measure_eq_lem_220 E.toData2 _ Z R' nd (fun x => by simp) (fun v => hnd v) (fun v => (IsConvexMeasureExistsPred82 v).symm)
      (fun v => le_rfl) s₀, h_step_hyp_57108]
    exact E.toData2.convex_measure_ne_zero_lem_170 zmodZmodDef_144
  set t' : ℝ≥0 := ⟨t, by linarith⟩ with h_step_hyp_34364
  have h_eq_hyp_8184 : (t' : ℝ) = t := rfl
  have h_ne_zero_hyp_1562 : t' ≠ 0 := by
    intro h
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [h_eq_hyp_8184, NNReal.coe_zero] at this
    linarith
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  set h_step_hyp_38022 : ℕ := ⌈t * ρ₀⌉₊ + 2 with h_step_hyp_26232
  have h_le_hyp_1142 : t * ρ₀ + 2 ≤ (h_step_hyp_38022 : ℝ) := by
    have := Nat.le_ceil (t * ρ₀)
    rw [h_step_hyp_26232]
    push_cast
    linarith
  have h_le_hyp_1106 : (h_step_hyp_38022 : ℝ) ≤ 2 * t * (ρ₀ + 1) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * ρ₀)
    rw [h_step_hyp_26232]
    push_cast
    have := one_le_mul_of_one_le_of_one_le ht h_le_hyp_2296
    linarith
  have core_arithmetic_exists_lem_630 : ∀ a, (t' • u).step a = u.step (a / t) := fun a => FilteredRingGrading.convex_measure_eq_lem_7182 h_ne_zero_hyp_1562 u a
  have hlo : ∀ v a, ((t' • u).convex_measure_eq_lem_126 (-(h_step_hyp_38022 : ℝ))).step a ≤ (E.z v).step a := by
    intro v a
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, core_arithmetic_exists_lem_630]
    refine le_trans (u.anti ?_) (le_trans (h_step_hyp_42640 v (a + 2)).1 ((h_step_hyp_25284 v) a).1)
    have e : (a + 2) / t + ρ₀ = (a + 2 + t * ρ₀) / t := by field_simp
    rw [e, sub_neg_eq_add]
    exact div_le_div_of_nonneg_right (by linarith) matrix_linear_exists_lem_1318.le
  have hhi : ∀ v a, (E.z v).step a ≤ ((t' • u).convex_measure_eq_lem_126 (h_step_hyp_38022 : ℝ)).step a := by
    intro v a
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, core_arithmetic_exists_lem_630]
    refine le_trans ((h_step_hyp_25284 v) a).2 (le_trans (h_step_hyp_42640 v (a - 2)).2 (u.anti ?_))
    have e : (a - 2) / t - ρ₀ = (a - 2 - t * ρ₀) / t := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) matrix_linear_exists_lem_1318.le
  have h_step_hyp_2592 := log_sum_le_lem_72 d hk E zmodZmodDef_144 (u := t' • u) (R := t * h_step_hyp_17918) (ρ := h_step_hyp_38022) (by rw [h_step_hyp_26232]; omega)
    (matrixLinearDef_580.smul t') (hu.smul t') hlo hhi
  have h_le_hyp_3378 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_hyp_10888
  have h_le_hyp_2268 : (1 : ℝ) ≤ h_step_hyp_38022 := by linarith [mul_pos matrix_linear_exists_lem_1318 (by linarith : (0 : ℝ) < ρ₀)]
  have hDF : d.D F ≤ ∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      80 * (k * t) * (h_step_hyp_17918 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine h_step_hyp_2592.trans ?_
    have h1 : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => h_step_hyp_12788 v
    have h_step_hyp_39216 : (k : ℝ) * h_step_hyp_38022 ≤ 2 * (k * t * (ρ₀ + 1)) :=
      calc (k : ℝ) * h_step_hyp_38022 ≤ k * (2 * t * (ρ₀ + 1)) := mul_le_mul_of_nonneg_left h_le_hyp_1106 core_arithmetic_exists_lem_758.le
        _ = 2 * (k * t * (ρ₀ + 1)) := by ring
    have hL : 0 ≤ Real.log (2 * (Hn : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 60 * ((k : ℝ) * h_step_hyp_38022) ^ 2 * Real.log (2 * (E.H : ℝ)) ≤
        240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) := by
      change 60 * ((k : ℝ) * h_step_hyp_38022) ^ 2 * Real.log (2 * (Hn : ℝ)) ≤ _
      have hsq : ((k : ℝ) * h_step_hyp_38022) ^ 2 ≤ 4 * (k * t * (ρ₀ + 1)) ^ 2 := by
        have h0 : 0 ≤ (k : ℝ) * h_step_hyp_38022 := by positivity
        calc ((k : ℝ) * h_step_hyp_38022) ^ 2 ≤ (2 * (k * t * (ρ₀ + 1))) ^ 2 := pow_le_pow_left₀ h0 h_step_hyp_39216 2
          _ = 4 * (k * t * (ρ₀ + 1)) ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right hsq hL
      linarith
    have h3 : 80 * (k : ℝ) * (t * h_step_hyp_17918 + 4 * h_step_hyp_38022) * Real.log (24 * k * h_step_hyp_38022) ≤
        80 * (k * t) * (h_step_hyp_17918 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
      have hpos : (0 : ℝ) < 24 * k * h_step_hyp_38022 := by positivity
      have h_log_hyp_282 : Real.log (24 * k * h_step_hyp_38022) ≤ Real.log (48 * (k * t) * (ρ₀ + 1)) :=
        Real.log_le_log hpos (by linarith)
      have h_log_le_hyp_998 : 0 ≤ Real.log (24 * k * h_step_hyp_38022) := Real.log_nonneg (by
        have := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk : (1 : ℝ) ≤ k) h_le_hyp_2268
        linarith)
      have ha : 0 ≤ (k : ℝ) * (t * h_step_hyp_17918 + 4 * h_step_hyp_38022) := by positivity
      have hb : (k : ℝ) * (t * h_step_hyp_17918 + 4 * h_step_hyp_38022) ≤ k * t * (h_step_hyp_17918 + 8 * (ρ₀ + 1)) := by linarith
      calc 80 * (k : ℝ) * (t * h_step_hyp_17918 + 4 * h_step_hyp_38022) * Real.log (24 * k * h_step_hyp_38022)
          = 80 * ((k : ℝ) * (t * h_step_hyp_17918 + 4 * h_step_hyp_38022)) * Real.log (24 * k * h_step_hyp_38022) := by ring
        _ ≤ 80 * (k * t * (h_step_hyp_17918 + 8 * (ρ₀ + 1))) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
          apply mul_le_mul (by linarith) h_log_hyp_282 h_log_le_hyp_998 (by positivity)
        _ = 80 * (k * t) * (h_step_hyp_17918 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by ring
    linarith
  have h_eq_hyp_4502 : |F.integrable_integral_eq_of_tendsto_lem| ≤ 2 * k := by
    rw [h_step_hyp_12258]
    calc |∑ v, (Z (nd v)).integrable_integral_eq_of_tendsto_lem| ≤ ∑ v, |(Z (nd v)).integrable_integral_eq_of_tendsto_lem| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [IsConvexMeasureExistsPred82]; exact h_step_hyp_19340 v
      _ = 2 * k := by simp [mul_comm]
  have hmono : ∀ {x : A.M.F} {r r' : ℝ}, ConvexMeasureExactNs x r → r ≤ r' → ConvexMeasureExactNs x r' := fun {x r r'} h hr =>
    ⟨top_unique (by rw [← h.1]; exact x.anti (by linarith)), fun a ha => h.2 a (by linarith)⟩
  have h_le_hyp_14672 : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left h_le_hyp_8144 core_arithmetic_exists_lem_758.le
  refine ⟨F.matrix_linear_eq_lem_3254, ⟨h_step_hyp_35148.convex_measure_eq_lem_126 _, FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_2252 A) F, ?_, ?_⟩, ?_⟩
  · refine hmono (h_step_hyp_22030.convex_measure_eq_lem_126 (-F.integrable_integral_eq_of_tendsto_lem)) ?_
    rw [abs_neg]
    linarith
  · have hc : d.D F.matrix_linear_eq_lem_3254 = d.D F := by simpa [FilteredRingGrading.matrix_linear_eq_lem_3254] using d.convex_measure_eq_lem_1554 1 (-F.integrable_integral_eq_of_tendsto_lem) F
    rw [hc]
    exact hDF
  set absDef_100 := (Finset.univ : Finset (Fin k × Fin k)).filter (fun matrixDetDef_36 => matrixDetDef_36.1 ≠ matrixDetDef_36.2) with h_sum_hyp_72
  set cr : Fin k × Fin k → ℤ := fun matrixDetDef_36 => submoduleZmodDef_2 matrixDetDef_36.1 0 0 * submoduleZmodDef_2 matrixDetDef_36.2 0 1 - submoduleZmodDef_2 matrixDetDef_36.1 0 1 * submoduleZmodDef_2 matrixDetDef_36.2 0 0 with h_step_hyp_41694
  have hm1 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 ω absDef_100 (fun matrixDetDef_36 => Real.log |(cr matrixDetDef_36 : ℝ)| / ω.Λ)
    (fun matrixDetDef_36 P => ¬ ((P : ℕ) : ℤ) ∣ cr matrixDetDef_36)
    fun matrixDetDef_36 hvw => CoreArithmeticNs1702.convex_measure_dvd_of_log_lem ω (hap (Finset.mem_filter.1 hvw).2)
  have matrix_linear_eq_zero_lem_508 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 ω Finset.univ (fun v => Real.log |(submoduleZmodDef_2 v 0 1 : ℝ)| / ω.Λ)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ submoduleZmodDef_2 v 0 1) fun v _ => CoreArithmeticNs1702.convex_measure_dvd_of_log_lem ω (hoff v)
  have h_step_hyp_32862 : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with h_step_hyp_26958
  have hK : 0 < K := by positivity
  have prop_fld_212 := ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem ω IsSumPrimeExistsPred2 h_step_hyp_11650 hK (h_step_hyp_33420 ω.S)
  have hm := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω hm1 matrix_linear_eq_zero_lem_508) prop_fld_212
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hm ?_ ?_
  · have h_step_hyp_19120 : (k : ℝ) ≤ S := by nlinarith [mul_nonneg core_arithmetic_exists_lem_758.le h_step_hyp_14068]
    have h_le_hyp_1600 : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have h_le_hyp_9420 : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_le_hyp_14218 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have e1 : ∑ matrixDetDef_36 ∈ absDef_100, Real.log |(cr matrixDetDef_36 : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply CoreArithmeticNs1702.core_arithmetic_le_lem_6316 hS hδ hΛ
      have hcard : (absDef_100.card : ℝ) ≤ S ^ 2 := by
        have h1 : absDef_100.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (absDef_100.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc ∑ matrixDetDef_36 ∈ absDef_100, Real.log |(cr matrixDetDef_36 : ℝ)| ≤ ∑ matrixDetDef_36 ∈ absDef_100, (1 + 2 * S) :=
            Finset.sum_le_sum fun matrixDetDef_36 hvw =>
              (CoreArithmeticNs1702.log_abs_le_of_matrix_lem_6 h_le_hyp_10888 (hH _) (hH _) (hap (Finset.mem_filter.1 hvw).2)).trans
                (by linarith)
        _ = absDef_100.card * (1 + 2 * S) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S ^ 2 * (1 + 2 * S) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = S ^ 2 + 2 * S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith
    have e2 : ∑ v, Real.log |(submoduleZmodDef_2 v 0 1 : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply CoreArithmeticNs1702.core_arithmetic_le_lem_6316 hS hδ hΛ
      calc ∑ v, Real.log |(submoduleZmodDef_2 v 0 1 : ℝ)| ≤ ∑ _v : Fin k, S :=
            Finset.sum_le_sum fun v _ => (CoreArithmeticNs1702.log_abs_le_of_matrix_lem_2 (hH v) (hoff v)).trans diff_on_diff_exists_lem_8
        _ = k * S := by simp
        _ ≤ S * S := mul_le_mul_of_nonneg_right h_step_hyp_19120 hS0.le
        _ = S ^ 2 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, d.D (Z (nd v)) ≤ S := by
      simp only [IsConvexMeasureExistsPred82]
      exact (Finset.sum_le_sum fun v _ => h_step_hyp_12788 v).trans hB
    have h_lt_hyp_1818 : (0 : ℝ) < k * R' := mul_pos core_arithmetic_exists_lem_758 h_step_hyp_32862
    have h_le_hyp_4022 : 0 ≤ Real.log (2 * Hn * k * R') := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (1 : ℝ) ≤ R' := by linarith
      have := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ 2 * Hn) h1) h2
      linarith
    have hL : Real.log (2 * Hn * k * R') ≤ 2 * S + 1 := by
      rw [show (2 : ℝ) * Hn * k * R' = (2 * Hn) * (k * R') by ring,
        Real.log_mul (by positivity) h_lt_hyp_1818.ne', Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos h_lt_hyp_1818
      linarith [Real.log_two_lt_d9]
    have hX : ∑ v, d.D (Z (nd v)) + 2000 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5000 * S ^ 3 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_lt_hyp_1818.le h_le_hyp_1600 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL h_le_hyp_4022 (by positivity)
      have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
        calc 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
          _ = S ^ 3 := by ring
      have h_eq_hyp_4278 : 100 * S ≤ S ^ 2 := by
        calc 100 * S ≤ S * S := mul_le_mul_of_nonneg_right hS hS0.le
          _ = S ^ 2 := by ring
      linarith
    have matrix_linear_eq_lem_9940 := CoreArithmeticNs1702.convex_measure_le_lem_1280 hS hδ hΛ h_lt_hyp_1818 h_le_hyp_1600 hX
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, h_eq_hyp_1636⟩ matrix_linear_eq_zero_lem_434 hinj artin_galois_le_lem_3434 s hs hs1 submoduleDef_176
    have h_step_hyp_9322 : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 :=
      fun v w hvw => hP1 (v, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw⟩)
    have h_le_hyp_5894 : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ submoduleZmodDef_2 v 0 0 * (0, 1).1 + submoduleZmodDef_2 v 0 1 * (0, 1).2 := fun v => by
      simpa using hP2 v (Finset.mem_univ v)
    set h_step_hyp_54474 : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F := fun x => A.primeDef_126 P (z (Function.invFun matrix_linear_eq_zero_lem_434 x))
      with h_step_hyp_57658
    have h_step_hyp_31188 : ∀ v, h_step_hyp_54474 (matrix_linear_eq_zero_lem_434 v) = A.primeDef_126 P (Z (nd v)) := fun v => by
      simp only [h_step_hyp_57658, Function.leftInverse_invFun hinj v, IsConvexMeasureExistsPred82]
    have h_norm_lt_hyp_26 := h_step_hyp_48086 P h_step_hyp_9322 h_le_hyp_5894 matrix_linear_eq_zero_lem_434 artin_galois_le_lem_3434 h_step_hyp_54474 h_step_hyp_31188 s (by simp [hs1])
    have hint : convexMeasureDef_844 (P : ℕ) (Finset.univ.image matrix_linear_eq_zero_lem_434) h_step_hyp_54474 s = coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 h_step_hyp_54474 R' s := by
      unfold coreArithmeticDef_210
      refine convex_measure_iff_lem_100 (P : ℕ) _ h_step_hyp_54474 s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [h_step_hyp_31188, IsConvexMeasureExistsPred82]
      exact MatrixLinearNs110.convex_measure_eq_lem_2164 P (hzint v)
    have core_arithmetic_eq_lem_3242 : dist (A.primeDef_126 P F) (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 h_step_hyp_54474 R' s) ≤ δ := by
      have hlt : 4 * k * R' * IsSumPrimeExistsPred2 P < δ ^ 2 := by
        have h := h_eq_hyp_1636
        rw [h_step_hyp_26958, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt prop_fld_1244.le two_ne_zero
      linarith
    set G := convexMeasureDef_844 (P : ℕ) (Finset.univ.image matrix_linear_eq_zero_lem_434) submoduleDef_176 s with h_step_hyp_17858
    have has_deriv_eq_lem_62 : dist (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 h_step_hyp_54474 R' s) G ≤ ∑ v, dist (A.primeDef_126 P (y v)) (submoduleDef_176 (matrix_linear_eq_zero_lem_434 v)) + 2 * k := by
      rw [← hint]
      refine (sum_eq_zero_lem_60 (P : ℕ) _ h_step_hyp_54474 submoduleDef_176 s).trans ?_
      rw [Finset.sum_image fun v _ w _ h => hinj h]
      calc ∑ v, dist (h_step_hyp_54474 (matrix_linear_eq_zero_lem_434 v)) (submoduleDef_176 (matrix_linear_eq_zero_lem_434 v)) ≤ ∑ v, (dist (A.primeDef_126 P (y v)) (submoduleDef_176 (matrix_linear_eq_zero_lem_434 v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [h_step_hyp_31188, IsConvexMeasureExistsPred82]
            have h1 := convex_measure_le_lem_2554 P (z v) (y v)
            have h2 := dist_triangle (A.primeDef_126 P (z v)) (A.primeDef_126 P (y v)) (submoduleDef_176 (matrix_linear_eq_zero_lem_434 v))
            linarith [h_step_hyp_59648 v]
        _ = ∑ v, dist (A.primeDef_126 P (y v)) (submoduleDef_176 (matrix_linear_eq_zero_lem_434 v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have h_eq_hyp_2726 : G.integrable_integral_eq_of_tendsto_lem = ∑ v, (submoduleDef_176 (matrix_linear_eq_zero_lem_434 v)).integrable_integral_eq_of_tendsto_lem := by
      rw [h_step_hyp_17858, sum_mem_lem_2038, Finset.sum_image fun v _ w _ h => hinj h]
    have h_le_hyp_4530 : mass_2 ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
    rw [Lift.core_arithmetic_eq_zero_lem_838]
    calc dist (A.primeDef_126 P F).matrix_linear_eq_lem_3254 G ≤ dist (A.primeDef_126 P F).matrix_linear_eq_lem_3254 G.matrix_linear_eq_lem_3254 + dist G.matrix_linear_eq_lem_3254 G := dist_triangle _ _ _
      _ ≤ dist (A.primeDef_126 P F) G + |G.integrable_integral_eq_of_tendsto_lem| :=
          add_le_add (FilteredRingGrading.abs_le_lem_1176 h_le_hyp_4530 _ _) (le_of_eq (Lift.abs_le_lem_2408 h_le_hyp_4530 G))
      _ ≤ dist (A.primeDef_126 P F) (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 h_step_hyp_54474 R' s) + dist (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 h_step_hyp_54474 R' s) G + |G.integrable_integral_eq_of_tendsto_lem| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [h_eq_hyp_2726]
          linarith

end AnalyticZeroFree
