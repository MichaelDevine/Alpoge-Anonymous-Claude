module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
public import Proofs.ConvexMeasure.AnalyticZeroFreeMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeSmul
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs230LogCardLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.CoreArithmetic.AnalyticZeroFreeSqrtLe192
public import Proofs.ConvexMeasure.CoreArithmeticNs2428SumLe320

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1578

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable (w : AnalyticZeroFree.CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_card_zmod_lem_16 {sc : CoreArithmeticNs3364} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (s α)) {B : ∀ α, towerBound → ZMod (q α)} (hB : MatrixLinearNs1134 fun ω α => B α ω)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : towerBound → Γ}
    (hV : Loc V) (val_fld_5230 : H V ≤ sc.T) (x : w.A.M.F) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hP : sc.ω.ConvexMeasureNs2124 (1 / 4) fun P =>
      ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω α => E α ω) →
        (∀ α, card_abs_prod_le_lem (fun ω => E α ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (B α)) ω) ≤ sc.τ) →
        tensorLiouvilleDef_126 (w.A.primeDef_126 P x) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) ≤
          A * tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (s α) (E α)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) + δ) :
    tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ≤
      A * tensorLiouvilleDef_126 (w.IsZmodEqPred2 J B) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) + δ + 100 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  set N := Fintype.card σ with h_step_hyp_12946
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
  have he1 : sc.e ≤ 1 / 100 := h_ideal_eq_hyp_18.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans h_step_hyp_47444
  have h_step_hyp_3462 : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_le_hyp_3612 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have h_sum_hyp_338 : 1 ≤ √sc.T := by nlinarith only [h_step_hyp_3462, h_le_hyp_3612, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [h_sum_hyp_338, h_le_hyp_3612, h_step_hyp_3462]
  set f := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V with h_step_hyp_3754
  have h_step_hyp_45112 : norm_integral_eq_of_measurable_lem f ^ 2 = H V := convex_measure_eq_lem_5852 hV
  have matrix_linear_prop_lem_2316 : 0 ≤ norm_integral_eq_of_measurable_lem f := convex_measure_eq_zero_lem_728 f
  have submodule_le_lem_172 : norm_integral_eq_of_measurable_lem f ≤ √sc.T := by nlinarith only [h_step_hyp_45112, val_fld_5230, h_step_hyp_3462, matrix_linear_prop_lem_2316, h_le_hyp_3612]
  have h_step_hyp_8128 : ∀ (P : Nat.Primes) (a b : w.A.M.F), tensorLiouvilleDef_126 a b ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P a) (w.A.primeDef_126 P b) := by
    intro P a b
    have h1 := abs_le_lem_16 a b
    have h2 := abs_le_lem_16 (w.A.primeDef_126 P a) (w.A.primeDef_126 P b)
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584, MatrixLinearNs110.convex_measure_eq_lem_3584] at h2
    have h3 := w.core_arithmetic_le_of_prime_lem_46 P a b
    have h4 := dist_nonneg (x := w.A.primeDef_126 P a) (y := w.A.primeDef_126 P b)
    nlinarith
  have artin_galois_ne_lem_14 : ∀ P ∈ sc.ω.S, ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω α => E α ω) ∧
      ∀ α, card_abs_prod_le_lem (fun ω => E α ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (B α)) ω) ≤ sc.τ := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have h_mem_hyp_3346 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 h_step_hyp_49020 _
    have h_mem_hyp_2608 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_hyp_3346
    have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * q α := fun α => by
      have := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h1 := hle α
      have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
      have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
      have hτ1 : sc.τ ≤ 1 := by
        have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
        have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        exact sc.prop_fld_2020.trans (pow_le_one₀ h0 h1)
      have h2 : sc.τ * q α ≤ q α := by nlinarith
      have h3 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ q α := h1.trans h2
      exact_mod_cast h3
    obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := zmod_ne_of_prime_lem_2 hB hm
    refine ⟨E, h_step_hyp_57612, fun α => (h_le_hyp_11748 α).trans ?_⟩
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    exact hle α
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have h_step_hyp_45964 : w.IsZmodEqPred2 J B = 0 := by
      unfold CombinatoricsGraphNs232.IsZmodEqPred2 core_arithmetic_prop_lem_1546
      simp [Finset.univ_eq_empty]
    obtain ⟨P, h_step_hyp_36616, h_eq_hyp_7050⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω hP (by norm_num)
    obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := artin_galois_ne_lem_14 P h_step_hyp_36616
    have val_fld_5594 : (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (s α) (E α)) = 0 := by
      unfold core_arithmetic_prop_lem_1546
      simp [Finset.univ_eq_empty]
    have h1 := h_eq_hyp_7050 E h_step_hyp_57612 h_le_hyp_11748
    rw [val_fld_5594] at h1
    have h2 : tensorLiouvilleDef_126 (0 : (w.A.res P).M.F) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) = 0 := by simp
    have h3 : tensorLiouvilleDef_126 (0 : w.A.M.F) f = 0 := by simp
    have h4 : tensorLiouvilleDef_126 x f ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P x) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) := by
      rw [← convex_measure_eq_lem_3152 P hV]
      exact h_step_hyp_8128 P x f
    have val_fld_4070 : (N : ℝ) = 0 := by simp [h_step_hyp_12946, Fintype.card_eq_zero]
    rw [h_step_hyp_45964, h3, val_fld_4070]
    rw [h2] at h1
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have h_le_hyp_13202 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left h_ideal_eq_hyp_18 (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have h_dvd_hyp_186 : 10 * (N : ℝ) ≤ sc.G := hN.trans h_step_hyp_47444
  have h_eq_hyp_1406 : ∀ α, MatrixLinearNs1134 (B α) := convex_measure_prop_of_zmod_lem_206 hB
  obtain ⟨h_step_hyp_38004, hcomm⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (B α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_eq_hyp_1406 α)) (fun α _ => (J α).approx _ (h_eq_hyp_1406 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (log_le_lem_132 hG he he1 hN1 h_dvd_hyp_186 sc.prop_fld_1558)
  simp only [one_smul] at h_step_hyp_38004 hcomm
  obtain ⟨IsAbsLtPred38, h_eq_hyp_7758⟩ : ∃ b : ℝ, b = (N : ℝ) * sc.G + 2000 * N * (N * (sc.G + 2)) *
      Real.log (2 * (N * (sc.G + 2)) / sc.e) := ⟨_, rfl⟩
  have h_eq_hyp_3608 : w.ConvexMeasureNs14 (w.IsZmodEqPred2 J B) (2 * (N * (sc.G + 2))) IsAbsLtPred38 (20 * N * sc.e) := by
    rw [h_eq_hyp_7758]
    exact h_step_hyp_38004
  obtain ⟨ArtinGaloisNs1484, hBf⟩ : ∃ b : ℝ, b = 2000 * (√sc.T + 1) := ⟨_, rfl⟩
  have hf : w.ConvexMeasureNs14 f (10 * √sc.T ^ 2 / sc.e) ArtinGaloisNs1484 sc.e := by
    rw [hBf]
    exact artin_galois_prop_lem_1498 w hV h_sum_hyp_338 he (by linarith) (by rw [h_step_hyp_3462]; exact val_fld_5230)
  have h_step_hyp_41354 : norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J B) ≤ 2 * N * √sc.T := by
    have h1 := AnalyticZeroFree.CombinatoricsGraphNs230.sum_le_lem_1500 Finset.univ fun α => (J α).Y (B α)
    have h2 : ∑ α ∈ Finset.univ, norm_integral_eq_of_measurable_lem ((J α).Y (B α)) ≤ ∑ _α ∈ Finset.univ, 2 * √sc.T :=
      Finset.sum_le_sum fun α _ => (J α).abs_le_lem_2132 w (h_eq_hyp_1406 α)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_hyp_12946] at h2
    have h3 : norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J B) = norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y (B α)) := rfl
    linarith
  obtain ⟨u, h_step_hyp_27284⟩ : ∃ u, u = sc.G / sc.e := ⟨_, rfl⟩
  have h_step_hyp_13926 : u * sc.e = sc.G := by rw [h_step_hyp_27284, div_mul_cancel₀ _ he.ne']
  have hu : 10 ^ 4 ≤ u := by rw [h_step_hyp_27284, le_div_iff₀ he]; linarith only [he1, hG]
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hΛ : u ^ 20 ≤ sc.ω.Λ := by rw [h_step_hyp_27284]; exact sc.prop_fld_1558
  have h_det_hyp_70 : 100 * sc.G ≤ u := by nlinarith [h_step_hyp_13926, he1, hu0]
  have hu2 : 10 ^ 8 ≤ u ^ 2 := by nlinarith [hu]
  have h_le_hyp_6418 : (N : ℝ) * (sc.G + 2) ≤ sc.G * sc.G := by
    have h1 := mul_le_mul (show (N : ℝ) ≤ sc.G / 10 by linarith) (show sc.G + 2 ≤ 2 * sc.G by linarith)
      (by linarith) (by linarith)
    have h2 := mul_self_nonneg sc.G
    linarith
  have h_le_hyp_10954 : sc.G * sc.G ≤ u ^ 2 := by
    have h_step_hyp_22676 : sc.G ≤ u := by linarith
    have h1 := mul_le_mul h_step_hyp_22676 h_step_hyp_22676 (by linarith) (by linarith)
    nlinarith only [h1]
  have h_le_hyp_9800 : (N : ℝ) * (sc.G + 2) ≤ u ^ 2 := h_le_hyp_6418.trans h_le_hyp_10954
  obtain ⟨IsMultiplicativeSpectrumPoint, hSp⟩ : ∃ S : ℝ, S = 3 * u ^ 2 := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_48746, h_mem_hyp_3054⟩ : ∃ d : ℝ, d = sc.e / 100 := ⟨_, rfl⟩
  have h_step_hyp_47410 : 0 < h_step_hyp_48746 := by rw [h_mem_hyp_3054]; positivity
  have hS1 : 2 * (N * (sc.G + 2)) + 2 * h_step_hyp_48746 ≤ IsMultiplicativeSpectrumPoint := by rw [hSp, h_mem_hyp_3054]; linarith
  have h_poly_hyp_88 : 10 * √sc.T ^ 2 / sc.e ≤ 10 * u := by
    rw [h_step_hyp_3462, h_step_hyp_27284, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_step_hyp_47444 he.le) (by norm_num)
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * h_step_hyp_48746 ≤ IsMultiplicativeSpectrumPoint := by
    have h1 := mul_le_mul_of_nonneg_left hu hu0.le
    have h2 : u * u = u ^ 2 := by ring
    rw [hSp, h_mem_hyp_3054]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hrp⟩ := w.card_le_lem_90 h_eq_hyp_3608 hf h_step_hyp_47410 hS1 hS2
  obtain ⟨K, h_step_hyp_22068⟩ : ∃ K : ℝ, K = sc.e / (8 * IsMultiplicativeSpectrumPoint) := ⟨_, rfl⟩
  have h_lt_hyp_754 : 0 < IsMultiplicativeSpectrumPoint := by rw [hSp]; positivity
  have hK : 0 < K := by rw [h_step_hyp_22068]; positivity
  have h_step_hyp_23010 : 8 * IsMultiplicativeSpectrumPoint * K = sc.e := by rw [h_step_hyp_22068]; field_simp
  have h_step_hyp_34028 : (IsAbsLtPred38 + ArtinGaloisNs1484 + 2000 * IsMultiplicativeSpectrumPoint * (2 * IsMultiplicativeSpectrumPoint / h_step_hyp_48746)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    have hpos : 0 < 2 * (N * (sc.G + 2)) / sc.e := by positivity
    have diff_on_diff_exists_lem_8 := Real.log_le_sub_one_of_pos hpos
    have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (N * (sc.G + 2)) / sc.e) :=
      Real.log_nonneg (by
        have h1 := mul_le_mul hN1 hG (by norm_num) (by linarith)
        rw [le_div_iff₀ he]; linarith)
    have h_step_hyp_1052 : u ^ 3 * sc.e = u ^ 2 * sc.G := by rw [← h_step_hyp_13926]; ring
    have hA : 2 * (N * (sc.G + 2)) / sc.e ≤ 2 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ he]; linarith
    have h_le_hyp_1094 : (N : ℝ) ≤ u := by linarith
    have hB1 : 2000 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e) ≤
        2000 * u * u ^ 2 * (2 * u ^ 3) := by
      have a1 : 2000 * (N : ℝ) ≤ 2000 * u := by linarith
      have a2 : 2000 * (N : ℝ) * (N * (sc.G + 2)) ≤ 2000 * u * u ^ 2 :=
        mul_le_mul a1 h_le_hyp_9800 (by positivity) (by positivity)
      exact mul_le_mul a2 (by linarith) h_log_le_hyp_998 (by positivity)
    have val_fld_2436 : (N : ℝ) * sc.G ≤ u ^ 2 := by
      have h0 : (0 : ℝ) ≤ N := by positivity
      linarith
    have h_le_hyp_9850 : IsAbsLtPred38 ≤ u ^ 2 + 4000 * u ^ 6 := by
      rw [h_eq_hyp_7758]
      have : 2000 * u * u ^ 2 * (2 * u ^ 3) = 4000 * u ^ 6 := by ring
      linarith
    have h_step_hyp_5058 : ArtinGaloisNs1484 ≤ 4000 * u := by rw [hBf]; linarith
    have hq3 : 2 * IsMultiplicativeSpectrumPoint / h_step_hyp_48746 ≤ 600 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ h_step_hyp_47410, hSp, h_mem_hyp_3054]; linarith
    have val_fld_3972 : 2000 * IsMultiplicativeSpectrumPoint * (2 * IsMultiplicativeSpectrumPoint / h_step_hyp_48746) ≤ 3600000 * u ^ 5 := by
      have := mul_le_mul_of_nonneg_left hq3 (by positivity : (0 : ℝ) ≤ 2000 * IsMultiplicativeSpectrumPoint)
      have matrix_linear_eq_lem_8308 : 2000 * (3 * u ^ 2) * (600 * u ^ 3) = 3600000 * u ^ 5 := by ring
      rw [hSp] at this ⊢
      linarith
    have hp2 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hp1 : u ^ 1 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have prop_fld_1748 : u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at hp1
    have hHs : IsAbsLtPred38 + ArtinGaloisNs1484 + 2000 * IsMultiplicativeSpectrumPoint * (2 * IsMultiplicativeSpectrumPoint / h_step_hyp_48746) ≤ 10 ^ 7 * u ^ 6 := by linarith
    have h_le_hyp_94 : K * u ^ 20 ≤ K * sc.ω.Λ := mul_le_mul_of_nonneg_left hΛ hK.le
    have h_step_hyp_29048 : K * u ^ 20 = sc.G * u ^ 17 / 24 := by
      rw [h_step_hyp_22068, hSp, ← h_step_hyp_13926]; field_simp; ring
    have h_step_hyp_4026 : 10 ^ 8 ≤ u ^ 11 := by
      have := pow_le_pow_left₀ (by norm_num) hu 11
      norm_num at this
      linarith
    have core_arithmetic_eq_lem_23628 : 0 ≤ u ^ 6 := by positivity
    have h_le_hyp_4630 : u ^ 6 * 10 ^ 8 ≤ u ^ 17 := by
      have := mul_le_mul_of_nonneg_left h_step_hyp_4026 core_arithmetic_eq_lem_23628
      have h_le_hyp_10626 : u ^ 6 * u ^ 11 = u ^ 17 := by ring
      linarith
    have h_le_hyp_11866 : 100 * u ^ 17 ≤ sc.G * u ^ 17 := mul_le_mul_of_nonneg_right hG (by positivity)
    rw [div_le_iff₀ (mul_pos hK (lt_of_lt_of_le (by positivity) hΛ))]
    linarith
  have h_step_hyp_38256 : sc.ω.ConvexMeasureNs2124 (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 (B α)) →
        dist (w.A.primeDef_126 P ((J α).Y (B α))) (w.cone_2 P sc.n (s α) E) ≤ sc.e :=
    ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 sc.τ E (core_arithmetic_iff_lem_206 (B α)) →
        dist (w.A.primeDef_126 P ((J α).Y (B α))) (w.cone_2 P sc.n (s α) E) ≤ sc.e)
      fun α _ => (J α).names (B α) (h_eq_hyp_1406 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_hyp_12946] at h_step_hyp_38256
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hP h_step_hyp_38256) hcomm)
    (ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (hrp sc.ω K hK) h_step_hyp_34028 fun _ _ h => h)
  obtain ⟨P, h_step_hyp_36616, ⟨⟨h_eq_hyp_7050, h_mem_hyp_3346⟩, hPc⟩, h_eq_hyp_4996⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω core_arithmetic_eq_lem_7230 (by linarith)
  obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := artin_galois_ne_lem_14 P h_step_hyp_36616
  set IsCombinatoricsGraphLePred42 := IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V with h_step_hyp_36788
  have hrf : w.A.primeDef_126 P f = IsCombinatoricsGraphLePred42 := convex_measure_eq_lem_3152 P hV
  have h_step_hyp_49560 : norm_integral_eq_of_measurable_lem IsCombinatoricsGraphLePred42 = norm_integral_eq_of_measurable_lem f := by rw [← hrf, MatrixLinearNs110.convex_measure_eq_lem_3584]
  set pop := w.IsZmodEqPred2 J B with h_step_hyp_6898
  set C := core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (s α) (E α) with h_step_hyp_20810
  set PolynomialRingsNs1604 := core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P ((J α).Y (B α)) with h_step_hyp_8836
  have s1 : tensorLiouvilleDef_126 x f ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P x) IsCombinatoricsGraphLePred42 := by rw [← hrf]; exact h_step_hyp_8128 P x f
  have s2 : tensorLiouvilleDef_126 (w.A.primeDef_126 P x) IsCombinatoricsGraphLePred42 ≤ A * tensorLiouvilleDef_126 C IsCombinatoricsGraphLePred42 + δ := h_eq_hyp_7050 E h_step_hyp_57612 h_le_hyp_11748
  have zmodDef_324 : dist C PolynomialRingsNs1604 ≤ N * sc.e := by
    have h1 := ArtinDedekindLSeries.CoreArithmeticNs2428.sum_le_lem_320 Finset.univ
      (fun α => w.cone_2 P sc.n (s α) (E α)) (fun α => w.A.primeDef_126 P ((J α).Y (B α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.cone_2 P sc.n (s α) (E α)) (w.A.primeDef_126 P ((J α).Y (B α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact h_mem_hyp_3346 α hα (E α) ⟨convex_measure_prop_of_zmod_lem_206 h_step_hyp_57612 α, h_le_hyp_11748 α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_hyp_12946] at h2
    linarith only [h1, h2]
  have h_step_hyp_29856 : dist PolynomialRingsNs1604 (w.A.primeDef_126 P pop) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have h_mvpoly_poly_hyp_58 : dist C (w.A.primeDef_126 P pop) ≤ 22 * (N * sc.e) := by
    refine (dist_triangle C PolynomialRingsNs1604 (w.A.primeDef_126 P pop)).trans ((add_le_add zmodDef_324 h_step_hyp_29856).trans ?_)
    linarith only [h_le_hyp_13202, he]
  have witt_subspace_eq_lem_2272 : tensorLiouvilleDef_126 C IsCombinatoricsGraphLePred42 ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P pop) IsCombinatoricsGraphLePred42 + norm_integral_eq_of_measurable_lem IsCombinatoricsGraphLePred42 * dist C (w.A.primeDef_126 P pop) := by
    have h1 := convex_measure_le_lem_66 IsCombinatoricsGraphLePred42 C (w.A.primeDef_126 P pop)
    rw [convex_measure_eq_lem_500 IsCombinatoricsGraphLePred42, convex_measure_eq_lem_500 IsCombinatoricsGraphLePred42] at h1
    exact sub_le_iff_le_add'.mp h1
  have hd := h_eq_hyp_4996.2
  rw [h_step_hyp_23010] at hd
  have u1 : tensorLiouvilleDef_126 (w.A.primeDef_126 P pop) IsCombinatoricsGraphLePred42 ≤
      tensorLiouvilleDef_126 (w.A.primeDef_126 P y) IsCombinatoricsGraphLePred42 + norm_integral_eq_of_measurable_lem IsCombinatoricsGraphLePred42 * dist (w.A.primeDef_126 P pop) (w.A.primeDef_126 P y) := by
    have h1 := convex_measure_le_lem_66 IsCombinatoricsGraphLePred42 (w.A.primeDef_126 P pop) (w.A.primeDef_126 P y)
    rw [convex_measure_eq_lem_500 IsCombinatoricsGraphLePred42, convex_measure_eq_lem_500 IsCombinatoricsGraphLePred42] at h1
    exact sub_le_iff_le_add'.mp h1
  have core_arithmetic_eq_lem_20322 : tensorLiouvilleDef_126 (w.A.primeDef_126 P y) IsCombinatoricsGraphLePred42 ≤
      tensorLiouvilleDef_126 (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) + norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P y) * dist IsCombinatoricsGraphLePred42 (w.A.primeDef_126 P z) := by
    have h1 := convex_measure_le_lem_66 (w.A.primeDef_126 P y) IsCombinatoricsGraphLePred42 (w.A.primeDef_126 P z)
    exact sub_le_iff_le_add'.mp h1
  have wittMvpolyPolyDef_84 : tensorLiouvilleDef_126 (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) ≤ tensorLiouvilleDef_126 y z + sc.e / 2 := by
    have h1 := abs_le_lem_16 y z
    have h2 := abs_le_lem_16 (w.A.primeDef_126 P y) (w.A.primeDef_126 P z)
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584, MatrixLinearNs110.convex_measure_eq_lem_3584] at h2
    linarith only [h1, h2, hd]
  have u4 : tensorLiouvilleDef_126 y z ≤ tensorLiouvilleDef_126 pop z + norm_integral_eq_of_measurable_lem z * dist y pop := by
    have h1 := convex_measure_le_lem_66 z y pop
    rw [convex_measure_eq_lem_500 z, convex_measure_eq_lem_500 z] at h1
    exact sub_le_iff_le_add'.mp h1
  have h_lt_hyp_1872 : tensorLiouvilleDef_126 pop z ≤ tensorLiouvilleDef_126 pop f + norm_integral_eq_of_measurable_lem pop * dist z f := by
    have h1 := convex_measure_le_lem_66 pop z f
    exact sub_le_iff_le_add'.mp h1
  have h_step_hyp_44056 : (N : ℝ) ≤ N * sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_le_hyp_3702 : (N : ℝ) * sc.e ≤ N / 100 := by
    have := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ N)
    linarith only [this]
  have prop_fld_734 : dist y pop ≤ 21 * (N * sc.e) := by rw [h_mem_hyp_3054] at hy; exact hy.trans (by linarith only [h_le_hyp_13202, he])
  have hε2 : dist z f ≤ 2 * sc.e := by rw [h_mem_hyp_3054] at hz; exact hz.trans (by linarith only [he])
  have hb1 : dist (w.A.primeDef_126 P pop) (w.A.primeDef_126 P y) ≤ 21 * (N * sc.e) := by
    rw [dist_comm]; exact (w.core_arithmetic_le_of_prime_lem_46 P y pop).trans prop_fld_734
  have hb2 : dist IsCombinatoricsGraphLePred42 (w.A.primeDef_126 P z) ≤ 2 * sc.e := by
    rw [← hrf]; exact (w.core_arithmetic_le_of_prime_lem_46 P f z).trans (by rw [dist_comm]; exact hε2)
  have h_le_hyp_10516 : norm_integral_eq_of_measurable_lem pop ≤ 2 * N * sc.T := by
    have : 2 * (N : ℝ) * √sc.T ≤ 2 * N * sc.T := mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith only [this, h_step_hyp_41354]
  have hny : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P y) ≤ 3 * N * sc.T := by
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584]
    have h1 := dist_triangle y pop 0
    have h2 : norm_integral_eq_of_measurable_lem y = dist y 0 := rfl
    have h3 : norm_integral_eq_of_measurable_lem pop = dist pop 0 := rfl
    linarith only [h1, h2, h3, h_le_hyp_10516, prop_fld_734, h_le_hyp_3702, h_step_hyp_44056, hN1]
  have hnz : norm_integral_eq_of_measurable_lem z ≤ 2 * sc.T := by
    have h1 := dist_triangle z f 0
    have h2 : norm_integral_eq_of_measurable_lem z = dist z 0 := rfl
    have h3 : norm_integral_eq_of_measurable_lem f = dist f 0 := rfl
    linarith only [h1, h2, h3, submodule_le_lem_172, hε2, hsq, he1, hT]
  have h_le_hyp_1172 : norm_integral_eq_of_measurable_lem IsCombinatoricsGraphLePred42 ≤ sc.T := by rw [h_step_hyp_49560]; linarith only [submodule_le_lem_172, hsq]
  have val_fld_2864 : 0 ≤ sc.T := by linarith only [hT]
  have PolynomialRingsNs244 : norm_integral_eq_of_measurable_lem IsCombinatoricsGraphLePred42 * dist C (w.A.primeDef_126 P pop) ≤ 22 * (N * sc.e * sc.T) := by
    have := mul_le_mul h_le_hyp_1172 h_mvpoly_poly_hyp_58 dist_nonneg val_fld_2864
    linarith only [this]
  have BinaryPolynomial : norm_integral_eq_of_measurable_lem IsCombinatoricsGraphLePred42 * dist (w.A.primeDef_126 P pop) (w.A.primeDef_126 P y) ≤ 21 * (N * sc.e * sc.T) := by
    have := mul_le_mul h_le_hyp_1172 hb1 dist_nonneg val_fld_2864
    linarith only [this]
  have MatrixLinearNs1854 : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P y) * dist IsCombinatoricsGraphLePred42 (w.A.primeDef_126 P z) ≤ 6 * (N * sc.e * sc.T) := by
    have := mul_le_mul hny hb2 dist_nonneg (by positivity)
    linarith only [this]
  have CoreArithmeticNs1156 : norm_integral_eq_of_measurable_lem z * dist y pop ≤ 42 * (N * sc.e * sc.T) := by
    have := mul_le_mul hnz prop_fld_734 dist_nonneg (by positivity)
    linarith only [this]
  have PolynomialRingsNs612 : norm_integral_eq_of_measurable_lem pop * dist z f ≤ 4 * (N * sc.e * sc.T) := by
    have := mul_le_mul h_le_hyp_10516 hε2 dist_nonneg (by positivity)
    linarith only [this]
  have ArtinGaloisNs2836 : sc.e / 2 ≤ N * sc.e * sc.T := by
    have : N * sc.e ≤ N * sc.e * sc.T := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith only [this, h_le_hyp_13202, he]
  have hchain : tensorLiouvilleDef_126 C IsCombinatoricsGraphLePred42 ≤ tensorLiouvilleDef_126 pop f + 100 * (N * sc.e * sc.T) := by
    have h0 : 0 ≤ N * sc.e * sc.T := by positivity
    linarith only [witt_subspace_eq_lem_2272, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872, PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854, CoreArithmeticNs1156, PolynomialRingsNs612, ArtinGaloisNs2836, h0]
  have hA' := mul_le_mul_of_nonneg_left hchain hA
  linarith only [s1, s2, hA']

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1578
