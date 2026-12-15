module
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogExpPrime
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.AnalyticZeroFreeWittSubspaceEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeMonoPart4
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart16
public import Proofs.ConvexMeasure.AnalyticZeroFreeMono
public import Proofs.CoreArithmetic.AnalyticZeroFreeMonoPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs916PolynomialRings1234
public import Proofs.ConvexMeasure.AnalyticZeroFreeMeasurableLe40

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem artin_galois_prop_of_galois_lem (h : IsLogExpPrimeExistsPred) : IsLogExpGaloisExistsPred := by
  obtain ⟨coreArithmeticDef_1054, hW⟩ := h
  refine ⟨CoreArithmeticNs916.polynomialRingsDef_1234 coreArithmeticDef_1054, ?_⟩
  intro w T hT n j lam lo hi Y Y₀ ω q _ h_le_hyp_8126 hjn val_fld_4140 hlo hlh hhi hwi h_step_hyp_7972 h_log_hyp_74 hΛ h_step_hyp_10548 h_step_hyp_43328
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (coreArithmeticDef_1054 + 1) := ⟨_, rfl⟩
  have coeff_ne_zero_of_val_lem : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.artin_galois_eq_of_sum_lem_26
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := coeff_ne_zero_of_val_lem
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have hc0 : CoreArithmeticNs916.polynomialRingsDef_1234 coreArithmeticDef_1054 ≠ 0 := by have := CoreArithmeticNs916.core_arithmetic_le_lem_3614 coreArithmeticDef_1054; omega
  have h_le_hyp_6888 : T ≤ lam := (le_self_pow₀ val_fld_5822 hc0).trans val_fld_4140
  have h_le_hyp_9244 : (1 : ℝ) ≤ lam := by linarith
  have h_log_hyp_438 : lam ≤ lam ^ CoreArithmeticNs916.polynomialRingsDef_1234 coreArithmeticDef_1054 := le_self_pow₀ h_le_hyp_9244 hc0
  have h_le_hyp_12556 : (1 : ℝ) ≤ lam ^ CoreArithmeticNs916.polynomialRingsDef_1234 coreArithmeticDef_1054 := one_le_pow₀ h_le_hyp_9244
  have h_eq_hyp_9498 := (hwi P₀ hP₀).1
  have h_eq_hyp_6538 := (hwi P₀ hP₀).2
  have h_lt_hyp_2004 : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.prop_fld_2172 P₀ hP₀
    linarith
  have h_exp_le_hyp_64 : Y ≤ Real.exp T := by
    rw [← Real.exp_log h_lt_hyp_2004]; exact Real.exp_le_exp.2 h_log_hyp_74
  have hD : CoreArithmeticNs916.Data2 coreArithmeticDef_1054 T lam lo hi S := ⟨hT, val_fld_4140, hlo, hlh, hhi, by linarith, hS⟩
  have h_mem_hyp_2086 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_log_hyp_70 : Real.log q ≤ T := (Real.log_le_iff_le_exp h_mem_hyp_2086).2 h_step_hyp_43328
  have h_step_hyp_32994 : 0 ≤ Y ^ n := pow_nonneg h_lt_hyp_2004.le n
  have h_mem_hyp_3346 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := fun P hP =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hwi P hP).2 n
  have h_step_hyp_63368 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ T := by
    intro P hP
    have h_lt_hyp_200 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (pow_pos h_lt_hyp_200 n) ?_) h_log_hyp_70
    calc ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := h_mem_hyp_3346 P hP
      _ ≤ Y ^ n * lam ^ CoreArithmeticNs916.polynomialRingsDef_1234 coreArithmeticDef_1054 := le_mul_of_one_le_right h_step_hyp_32994 h_le_hyp_12556
      _ ≤ q := h_step_hyp_10548
  have hS0 : 0 < S := by linarith [hD.artin_galois_le_lem_2186]
  have hreg : ConvexMeasureNs2052 ω S ((hi * S) ^ 50) :=
    ⟨by nlinarith [hD.core_arithmetic_le_lem_6776], hD.core_arithmetic_le_lem_6616, hD.log_le_lem_982, hD.core_arithmetic_le_lem_2790.trans hΛ⟩
  have hst : ConvexMeasureShapesNs ω S n (fun (_ : Nat.Primes) (_ : Unit) => core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => convex_measure_lt_of_measurable_lem hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.artin_galois_le_lem_2186,
      fun P hP => (h_step_hyp_63368 P hP).trans hD.core_arithmetic_le_lem_1930⟩
    have h1 : ((core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast measurable_le_lem_40 j _ m μ
    linarith [hD.artin_galois_le_lem_2186]
  have h_eq_hyp_5914 : ArtinGaloisNs1154 ω S n (fun _ : Unit => q) := fun _ => ⟨h_log_hyp_70.trans hD.core_arithmetic_le_lem_1930, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ CoreArithmeticNs916.polynomialRingsDef_1234 coreArithmeticDef_1054 := mul_le_mul (h_mem_hyp_3346 P hP) hD.core_arithmetic_le_lem_328 (by positivity) h_step_hyp_32994
      _ ≤ q := h_step_hyp_10548⟩
  have h_step_hyp_26376 : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have h_mem_hyp_342 : w.ConvexMeasureNs74 ω S n (fun (_ : Nat.Primes) (_ : Unit) => core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) (fun _ => q)
      (hi * (100 * T ^ 2) ^ coreArithmeticDef_1054) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => core_arithmetic_prop_of_matrix_lem 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact convex_measure_eq_zero_lem_58 _
      rw [hz]
      intro X _
      exact (w.artin_galois_prop_lem_682 ω hS0.le n _).mono
        (mul_nonneg (by linarith [hD.core_arithmetic_le_lem_5812]) (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ CoreArithmeticNs916.polynomialRingsDef_1234 coreArithmeticDef_1054)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ val_fld_5822)
      have h_le_hyp_3710 : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have h_lt_hyp_1850 : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (h_step_hyp_7972 P₀ hP₀).1
      have h_le_hyp_5164 : (Y₀ : ℝ) ≤ Y := by linarith
      have h_step_hyp_51022 : lam ^ CoreArithmeticNs916.polynomialRingsDef_1234 coreArithmeticDef_1054 ≤ 2 * Y₀ := by
        nlinarith [(h_step_hyp_7972 P₀ hP₀).2, mul_le_of_le_one_right h_le_hyp_3710 hinv]
      have h_step_hyp_14172 : ω.CoreArithmeticNs198 Y₀ (S ^ coreArithmeticDef_1054)⁻¹ := fun P hP =>
        ⟨(h_step_hyp_7972 P hP).1, (h_step_hyp_7972 P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith [hD.core_arithmetic_le_lem_4678]) h_le_hyp_3710)⟩
      have h_log_eq_hyp_6 : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T   ^ 2 := by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2    : ℝ) * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) h_lt_hyp_2004.ne'] at e
          linarith [Real.log_two_lt_d9]
        have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) :=    mul_le_mul h_le_hyp_8126 hl h_ne_zero_hyp_608 (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have h_mem_hyp_3916 : (hi * S) ^ coreArithmeticDef_1054 ≤ Y₀ := by linarith [hD.core_arithmetic_le_lem_5110]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ coreArithmeticDef_1054 ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ h_le_hyp_3710 h_le_hyp_5164 n) hD.core_arithmetic_le_lem_5276
          (pow_nonneg (by linarith [hD.core_arithmetic_le_lem_1854]) _) h_step_hyp_32994).trans h_step_hyp_10548
      have h_step_hyp_20922 : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := h_step_hyp_43328.trans (Real.exp_le_exp.2 (by nlinarith))
      exact hW w ω S ((hi * S) ^ 50) (100 * T ^ 2) lo hi     Y₀ n j q hreg (by nlinarith) hD.core_arithmetic_le_lem_1778 h_step_hyp_14172 h_log_eq_hyp_6
        hj hjn hD.artin_galois_le_lem_28 hD.exp_le_lem_518 hlh h_mem_hyp_3916 (hD.core_arithmetic_le_lem_5276.trans hΛ) hq' h_step_hyp_20922
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos h_step_hyp_26376
  have h_eq_hyp_3552 := CombinatoricsGraphNs232.ConvexMeasureNs74.exit hreg hst h_eq_hyp_5914 hD.log_le_lem_836 (by positivity) he1 h_mem_hyp_342
  have h_eq_hyp_4374 : ∀ X : towerBound → ZMod q, MatrixLinearNs1134 X → ∀ P ∈ ω.S, ∃ E : towerBound → ZMod ((P : ℕ) ^ n), ConvexMeasureNs634 (tau_2 S) E (core_arithmetic_iff_lem_206 X) := by
    intro X hX P hP
    obtain ⟨E, hE⟩ := prime_exists_lem_16 (m := (P : ℕ) ^ n) hX
    refine ⟨E, hE.mono ?_⟩
    have hf := (h_eq_hyp_5914 ()).2 P hP
    have h_le_hyp_4048 : (0 : ℝ) < S ^ 20 := pow_pos hS0 20
    have h_ne_zero_hyp_1918 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
    unfold tau_2
    rw [inv_pow, div_le_iff₀ h_mem_hyp_2086]
    push_cast
    calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (S ^ 20 * ((P : ℕ) : ℝ) ^ n) := (inv_mul_cancel_left₀ h_le_hyp_4048.ne' _).symm
      _ ≤ (S ^ 20)⁻¹ * q :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h_ne_zero_hyp_1918 h_le_hyp_4048.le]) (inv_nonneg.2 h_le_hyp_4048.le)
  obtain ⟨ζ⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.artin_galois_nonempty_of_log_zmod_lem (convex_measure_lt_of_measurable_lem hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => measurable_le_lem_40 j _ i μ) (S := T) h_step_hyp_63368 hD.norm_le_of_poly_log_height_lem hD.core_arithmetic_le_lem_5620 h_eq_hyp_4374 h_eq_hyp_3552
  have h_sum_hyp_8 := hD.core_arithmetic_le_lem_4212
  have h_le_hyp_8318 := hD.core_arithmetic_le_lem_1436
  have val_fld_2864 : 0 < T := by linarith
  have e : 1 / (4 * T) + 1 / (2 * T) = 3 / 4 * T⁻¹ := by field_simp; ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 val_fld_2864.le
  have matrix_linear_eq_lem_662 : 1 / (4 * T) = 1 / 4 * T⁻¹ := by field_simp
  obtain ⟨ζ', -⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.mono w ζ hD.core_arithmetic_eventually_lem_2 hD.polynomial_rings_le_lem
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end AnalyticZeroFree
