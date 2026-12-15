module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLogPrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart13
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart46
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Drop
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SplitZmodZmodLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618WittSubspaceEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3804LogSqrtLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666

set_option maxHeartbeats 800000 in
theorem measurable_log_ne_zero_lem : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G L l B e : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (f : ℝ → ℝ≥0),
    ConvexMeasureNs2052 ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → e ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => f μ / l.toNNReal) (fun _ => q₀) B e →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => convex_measure_eq_lem_5644 k f μ / l.toNNReal) (fun _ => q)
      (B + Real.log (Nat.sqrt q) * (2 * (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ c)
      (e + 10 / S) := by
  obtain ⟨coreArithmeticDef_1054, hW⟩ := measurable_log_prime_ne_zero_lem_2
  refine ⟨coreArithmeticDef_1054 + 1, ?_⟩
  intro w ω S G L l B e k b q q₀ _ _ f hreg hL2 hLc h_log_hyp_372 h_log_le_hyp_12 h_log_le_hyp_1126 polynomial_rings_mem_of_mvpoly_poly_lem_170 hfm hfl hfμ matrix_eq_lem_1888 hPl prop_fld_1940 h_lt_hyp_880 h_le_hyp_8214 h_log_hyp_354
    hbq h_log_hyp_70 hB he hq₀ h_mem_hyp_342 L' hL'
  set a₀ : ℝ → ℝ≥0 := fun μ => f μ / l.toNNReal with ha₀
  set a₁ : ℝ → ℝ≥0 := fun μ => convex_measure_eq_lem_5644 k f μ / l.toNNReal with ha₁
  set a₂ : ℝ → ℝ≥0 := fun μ => (f μ - convex_measure_eq_lem_5644 k f μ) / l.toNNReal with ha₂
  set Q : ℕ := Nat.sqrt q with hQ
  have hS : 100 ≤ S := hreg.1
  have coeff_ne_zero_of_val_lem : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := coeff_ne_zero_of_val_lem
  have val_fld_1682 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) h_log_le_hyp_1126
  have h_le_hyp_1506 : (7 : ℝ) ≤ P₀ := by
    have h1 := hPl P₀ hP₀
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    linarith
  have hb2 : 2 ≤ b := by
    have h1 := h_le_hyp_8214 P₀ hP₀
    have h2 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have h3 : (2 : ℝ) ≤ b := by nlinarith
    exact_mod_cast h3
  have polynomial_rings_eq_lem_774 : 1 ≤ q := le_trans (Nat.one_le_pow _ _ (by omega)) hbq
  have h_step_hyp_29076 : 2 ≤ b ∧ 1 ≤ q / Nat.sqrt q := by
    refine ⟨hb2, ?_⟩
    exact Nat.div_pos (Nat.sqrt_le_self q) (Nat.sqrt_pos.2 (by omega))
  haveI : NeZero (q / Nat.sqrt q) := ⟨by have := h_step_hyp_29076.2; omega⟩
  have h_finrank_le_hyp_28 : L ≤ S := le_trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero coreArithmeticDef_1054)) hLc
  have h_step_hyp_8564 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := hPl P hP
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    exact_mod_cast (by linarith : (7 : ℝ) ≤ P)
  have h_measurable_hyp_4 : Measurable a₀ := hfm.div_const _
  have h_le_hyp_8520 : ∀ μ, a₀ μ ≤ 1 := fun μ =>
    div_le_one_of_le₀ ((Real.le_toNNReal_iff_coe_le (by linarith)).2 (hfl μ)) bot_le
  set h_eq_hyp_7516 : towerBound → ZMod q := L' ()
  have h_le_hyp_4022 : MatrixLinearNs1134 h_eq_hyp_7516 := convex_measure_eq_lem_4042 hL' (Equiv.funUnique Unit (ZMod q))
  obtain ⟨X, Y, hXY, hm⟩ := zmod_ne_lem_82 (k := k) (q₀ := q₀) (q' := q / Nat.sqrt q) h_step_hyp_29076.1 hbq hq₀ rfl h_le_hyp_4022
  have h_det_hyp_82 : MatrixLinearNs1134 fun o (_ : Unit) => X o := convex_measure_eq_lem_4042 (convex_measure_eq_lem_6298 hXY) (Equiv.funUnique Unit (ZMod q₀)).symm
  have h_cont_hyp_184 := h_mem_hyp_342 (fun _ => X) h_det_hyp_82
  obtain ⟨y, f₀, hy, hf₀, h_step_hyp_36178, h_step_hyp_33938⟩ : ∃ (y : w.A.M.F) (f₀ : Nat.Primes → ℝ), IsRat w.d y (100 * L ^ 2) B ∧
      (∀ P, 0 ≤ f₀ P) ∧ ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : towerBound → ZMod ((P : ℕ) ^ 1), ConvexMeasureNs634 (tau_2 S) E (core_arithmetic_iff_lem_206 X) →
        dist (w.A.primeDef_126 P y) (w.zmod_eq_of_measurable_lem_2 P a₀ (zmodZmodDef_58 (P : ℕ) 0 ∘ E)) ≤ f₀ P := by
    have h_eq_hyp_506 : ConvexMeasureShapesNs ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 a₀) := by
      refine ⟨fun P _ => ⟨fun _ => convex_measure_prop_of_measurable_lem_30 h_measurable_hyp_4 ⟨1, h_le_hyp_8520⟩, fun _ m μ => ?_⟩, ?_, fun P hP => ?_⟩
      · by_cases hm0 : m = 0
        · simp only [convexMeasureDef_644, hm0, if_true]
          have h1 : (a₀ μ : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_8520 μ
          linarith
        · simp only [convexMeasureDef_644, hm0, if_false]
          simp; linarith
      · simp; linarith
      · have := h_log_le_hyp_12 P hP
        simp only [Nat.cast_one, one_mul]
        linarith
    have h_step_hyp_18252 : ArtinGaloisNs1154 ω S 1 (fun (_ : Unit) => q₀) := by
      have h_le_hyp_14630 : b ≤ q₀ := by
        rw [hq₀]
        exact Nat.le_mul_of_pos_left b (Nat.sqrt_pos.2 (by omega))
      have h_le_hyp_9472 : q₀ ≤ q * q := by
        rw [hq₀]
        exact Nat.mul_le_mul (Nat.sqrt_le_self q) (le_trans (Nat.le_self_pow (by norm_num) b) hbq)
      intro _
      refine ⟨?_, fun P hP => ?_⟩
      · have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
        have h1 : Real.log q₀ ≤ Real.log   ((q : ℝ) * q) :=
          Real.log_le_log polynomial_rings_eq_lem_1442 (by exact_mod_cast h_le_hyp_9472)
        rw [Real.log_mul (by positivity)   (by positivity)] at h1
        have h2 := CoreArithmeticNs3804.core_arithmetic_le_lem_6362         (S := S) (by linarith)
        linarith
      · have h1 := h_le_hyp_8214 P hP
        have h2 : (b : ℝ) ≤ q₀ := by exact_mod_cast h_le_hyp_14630
        have h3 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h4 : (0 : ℝ) ≤ P := by positivity
        simp only [pow_one]
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    have val_fld_2864 := artin_galois_prop_lem_3100 (by linarith) h_eq_hyp_506 h_step_hyp_18252 h_det_hyp_82
    have polynomial_rings_eq_lem_148 := CombinatoricsGraphNs232.ConvexMeasureNs1088.convex_measure_le_lem_8 hreg val_fld_2864 (le_trans he (le_trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by norm_num))) h_cont_hyp_184 (ν := Real.sqrt L)
      (Real.one_le_sqrt.2 (by linarith))
      ((Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 1 ≤ 4)]⟩)
      (fun P hP E hE => by
        rw [CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_10]
        have h_step_hyp_4904 : MatrixLinearNs1134 (E ()) := convex_measure_eq_lem_4042 hE (Equiv.funUnique Unit _)
        rw [w.convex_measure_eq_of_measurable_prime_lem_6 (h_step_hyp_8564 P hP) h_measurable_hyp_4 ⟨1, h_le_hyp_8520⟩ h_step_hyp_4904]
        exact le_trans (w.log_sqrt_le_of_measurable_prime_lem P h_measurable_hyp_4 h_le_hyp_8520 (CombinatoricsGraphVarNs.combinatorics_graph_subset_lem_4 h_step_hyp_4904 Nat.one_pos))
          (Real.sqrt_le_sqrt (h_log_le_hyp_12 P hP)))
    obtain ⟨y, f₀, hy, hf₀, h_step_hyp_36178, h_step_hyp_33938⟩ := polynomial_rings_eq_lem_148.mono (CoreArithmeticNs3804.log_sqrt_le_lem_26 hS hL2 h_log_hyp_372) le_rfl le_rfl
    refine ⟨y, f₀, hy, hf₀, h_step_hyp_36178, fun P hP E hE => ?_⟩
    have h := h_step_hyp_33938 P hP (fun _ => E) (convex_measure_eq_of_zmod_lem_394 hE)
    rw [CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_10] at h
    dsimp only at h
    rwa [w.convex_measure_eq_of_measurable_prime_lem_6 (h_step_hyp_8564 P hP) h_measurable_hyp_4 ⟨1, h_le_hyp_8520⟩ hE.1] at h
  have h_sum_hyp_72 : ∀ P ∈ ω.S, ∃ E E₀ : towerBound → ZMod ((P : ℕ) ^ 1), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₀) ∧
      Indep E₀ (mvpoly_poly_eq_lem_28 (core_arithmetic_iff_lem_206 h_eq_hyp_7516) E) ∧ ConvexMeasureNs634 (tau_2 S) E (core_arithmetic_iff_lem_206 h_eq_hyp_7516) ∧ ConvexMeasureNs634 (tau_2 S) E₀ (core_arithmetic_iff_lem_206 Y) ∧
      ∀ v : ℕ, v < k → ConvexMeasureNs634 (tau_2 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun o => -(v : ℤ) * core_arithmetic_iff_lem_206 Y o)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hPb := h_le_hyp_8214 P hP
    have h_le_hyp_14404 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hmb : (P : ℕ) ^ 1 ≤ b := by
      have : (P : ℝ) ≤ b := by nlinarith
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ b)
    obtain ⟨E, E₀, h1, h2, h3, h4, h5⟩ := hm ((P : ℕ) ^ 1) hmb
    have primeZmodDef_58 : (k : ℝ) ≤ P := by
      have h1 := hPl P hP
      have h2 : L ^ 2 ≤ l ^ 2 := by
        have : L ≤ l := le_trans h_finrank_le_hyp_28 (le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_log_le_hyp_1126)
        gcongr
      nlinarith [h_lt_hyp_880, h1, h2, sq_nonneg l]
    have hqb : (b : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_self_pow (by norm_num) b) hbq
    have polynomial_rings_eq_lem_496 : (0 : ℝ) < b := by linarith [mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) hP0) (by positivity : (0:ℝ) < S ^ 21)]
    have hm1 : ((P : ℕ) ^ 1 : ℕ) = (P : ℕ) := pow_one _
    have h_le_hyp_8702 := CoreArithmeticNs3804.core_arithmetic_le_lem_6476 (S := S) (k := 0) (by linarith) hP0 hPb (by linarith) le_rfl
    have h_step_hyp_30222 := CoreArithmeticNs3804.core_arithmetic_le_lem_6476 (S := S) (by linarith) hP0 hPb primeZmodDef_58 (Nat.cast_nonneg k)
    refine ⟨E, E₀, h1, h2, ⟨convex_measure_eq_lem_6298 h1, ?_⟩, ⟨convex_measure_eq_lem_7358 h1, ?_⟩, fun v core_arithmetic_eq_lem_15176 => ⟨?_, ?_⟩⟩
    · refine le_trans h3 (le_trans ?_ h_le_hyp_8702)
      push_cast [hm1]
      rw [div_le_div_iff₀ (by positivity) polynomial_rings_eq_lem_496]
      nlinarith
    · refine le_trans h4 (le_trans ?_ h_le_hyp_8702)
      push_cast [hm1]
      rw [div_le_div_iff_of_pos_right polynomial_rings_eq_lem_496]
      nlinarith
    · set c : ZMod ((P : ℕ) ^ 1) := ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1))
      let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) :=
        ⟨fun x => (x.1 - c * x.2, x.2), fun x => (x.1 + c * x.2, x.2), fun x => by simp, fun x => by simp⟩
      exact convex_measure_eq_lem_6298 (convex_measure_eq_lem_4042 h1 e)
    · refine le_trans (h5 v core_arithmetic_eq_lem_15176.le) (le_trans ?_ h_step_hyp_30222)
      push_cast [hm1]
      exact le_rfl
  obtain ⟨u, g, hu, hg, IsSumExistsPred28, hgm⟩ := hW w ω S G L l B (e + 1 / S) (100 * L ^ 2) k q₀ (q / Nat.sqrt q) Q f X Y y f₀
    hreg hL2 (CoreArithmeticNs3804.core_arithmetic_le_lem_1412 (by linarith) hLc) h_log_hyp_372 h_log_le_hyp_12 h_log_le_hyp_1126 polynomial_rings_mem_of_mvpoly_poly_lem_170 hfm hfl hfμ matrix_eq_lem_1888 hPl prop_fld_1940 h_lt_hyp_880
    (Nat.sqrt_pos.2 (by omega))
    (le_trans (Real.log_le_log (by exact_mod_cast Nat.sqrt_pos.2 (by omega)) (by exact_mod_cast Nat.sqrt_le_self q)) h_log_hyp_70)
    hB (by have := CoreArithmeticNs3804.core_arithmetic_le_lem_4558 (S := S) (by linarith); linarith)
    hXY hy le_rfl hf₀ h_step_hyp_36178 h_step_hyp_33938 (fun P hP => by
      obtain ⟨E, E₀, h1, -, -, -, h5⟩ := h_sum_hyp_72 P hP
      exact ⟨E, E₀, h1, h5⟩)
  have h_step_hyp_41498 : Loc (core_arithmetic_iff_lem_206 h_eq_hyp_7516) := by
    obtain ⟨I, hI⟩ := h_le_hyp_4022.1
    exact ⟨I, fun ω ω' h => by simp only [core_arithmetic_iff_lem_206, hI h]⟩
  have h_step_hyp_42066 : Loc (core_arithmetic_iff_lem_206 Y) := by
    obtain ⟨I, hI⟩ := (convex_measure_eq_lem_7358 hXY).1
    exact ⟨I, fun ω ω' h => by simp only [core_arithmetic_iff_lem_206, hI h]⟩
  have h_le_hyp_13380 : ∀ μ, convex_measure_eq_lem_5644 k f μ ≤ f μ := fun μ => max_le tsub_le_self (half_le_self bot_le)
  have core_arithmetic_eq_lem_19180 : Measurable (convex_measure_eq_lem_5644 k f) :=
    (hfm.sub (measurable_id.real_toNNReal.div_const _)).max (hfm.div_const _)
  have h_measurable_hyp_36 : Measurable a₁ := core_arithmetic_eq_lem_19180.div_const _
  have h_measurable_hyp_18 : Measurable a₂ := (hfm.sub core_arithmetic_eq_lem_19180).div_const _
  have h_le_hyp_12388 : ∀ μ, a₁ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right (h_le_hyp_13380 μ) bot_le) (h_le_hyp_8520 μ)
  have h_le_hyp_3028 : ∀ μ, a₂ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right tsub_le_self bot_le) (h_le_hyp_8520 μ)
  choose WittSubspaceNs1200 h_step_hyp_48820 hp1 hp2 hp3 h_le_hyp_6776 prop_fld_1748 using h_sum_hyp_72
  set MatrixLinearNs1474 : Unit ⊕ Unit → towerBound → ℤ := Sum.elim (fun _ => core_arithmetic_iff_lem_206 h_eq_hyp_7516) (fun _ => core_arithmetic_iff_lem_206 Y) with hV2
  set E2 : (P : Nat.Primes) → Unit ⊕ Unit → towerBound → ZMod ((P : ℕ) ^ 1) := fun P =>
    if hP : P ∈ ω.S then Sum.elim (fun _ => WittSubspaceNs1200 P hP) (fun _ => h_step_hyp_48820 P hP) else fun _ _ => 0 with val_fld_1674
  have val_fld_6406 : ArtinGaloisNs2378 ω S 1 (fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 a₁) P)
      ((fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 a₂) P)) MatrixLinearNs1474 := by
    refine ⟨fun α => ?_, ?_, fun P hP => ⟨fun α => ?_, fun α m μ => ?_, ?_, ?_⟩⟩
    · cases α with
      | inl _ => exact h_step_hyp_41498
      | inr _ => exact h_step_hyp_42066
    · simp; linarith
    · cases α with
      | inl _ => exact convex_measure_prop_of_measurable_lem_30 h_measurable_hyp_36 ⟨1, h_le_hyp_12388⟩
      | inr _ => exact convex_measure_prop_of_measurable_lem_30 h_measurable_hyp_18 ⟨1, h_le_hyp_3028⟩
    · have h1 : ∀ γ : ℝ → ℝ≥0, (∀ μ, γ μ ≤ 1) → ∀ m μ, (convexMeasureDef_644 γ m μ : ℝ) ≤ S := fun γ hγ m μ => by
        by_cases hm0 : m = 0
        · simp only [convexMeasureDef_644, hm0, if_true]
          have : (γ μ : ℝ) ≤ 1 := by exact_mod_cast hγ μ
          linarith
        · simp only [convexMeasureDef_644, hm0, if_false]
          simp; linarith
      cases α with
      | inl _ => exact h1 a₁ h_le_hyp_12388 m μ
      | inr _ => exact h1 a₂ h_le_hyp_3028 m μ
    · have := h_log_le_hyp_12 P hP
      simp only [Nat.cast_one, one_mul]
      linarith
    · exact ⟨Sum.elim (fun _ => WittSubspaceNs1200 P hP) (fun _ => h_step_hyp_48820 P hP), convex_measure_eq_of_zmod_lem_598 (hp3 P hP) (h_le_hyp_6776 P hP) (hp1 P hP)⟩
  have val_fld_5822 : ArtinGaloisNs2378 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 a₁) (fun _ => core_arithmetic_iff_lem_206 h_eq_hyp_7516) := by
    refine ⟨fun _ => h_step_hyp_41498, ?_, fun P hP => ⟨fun _ => convex_measure_prop_of_measurable_lem_30 h_measurable_hyp_36 ⟨1, h_le_hyp_12388⟩, fun _ m μ => ?_, ?_,
      ⟨fun _ => WittSubspaceNs1200 P hP, convex_measure_eq_of_zmod_lem_394 (hp3 P hP)⟩⟩⟩
    · simp; linarith
    · by_cases hm0 : m = 0
      · simp only [convexMeasureDef_644, hm0, if_true]
        have : (a₁ μ : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_12388 μ
        linarith
      · simp only [convexMeasureDef_644, hm0, if_false]
        simp; linarith
    · have := h_log_le_hyp_12 P hP
      simp only [Nat.cast_one, one_mul]
      linarith
  have h_le_hyp_1980 : 0 ≤ tau_2 S := by unfold tau_2; positivity
  have val_fld_1674 : ∀ P ∈ ω.S, CombinatoricsGraphNs150 (4 * tau_2 S) (E2 P) MatrixLinearNs1474 := by
    intro P hP
    have h := convex_measure_eq_of_zmod_lem_598 (hp3 P hP) (h_le_hyp_6776 P hP) (hp1 P hP)
    show CombinatoricsGraphNs150 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => WittSubspaceNs1200 P hP) (fun _ => h_step_hyp_48820 P hP) else fun _ _ => 0) MatrixLinearNs1474
    rw [dif_pos hP]
    exact ⟨h.1, fun α => le_trans (h.2 α) (by linarith)⟩
  have h_closed_hyp_28 : ω.ConvexMeasureNs2124 (S⁻¹ ^ 9) fun P => dist (w.A.primeDef_126 P u)
      (w.ideal_mem_of_mvpoly_poly_lem P 1 ((fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 a₁) P)
        ((fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 a₂) P)) P) (E2 P)) ≤ g P + S⁻¹ ^ 2 := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := ω) hgm (by rw [inv_pow]) fun P hP hQ => ?_
    have h := hQ (WittSubspaceNs1200 P hP) (h_step_hyp_48820 P hP) (hp1 P hP) (prop_fld_1748 P hP)
    show dist _ (w.ideal_mem_of_mvpoly_poly_lem P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => WittSubspaceNs1200 P hP) (fun _ => h_step_hyp_48820 P hP) else fun _ _ => 0)) ≤ _
    rw [dif_pos hP, CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_40]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [w.convex_measure_eq_of_measurable_prime_lem_6 (h_step_hyp_8564 P hP) h_measurable_hyp_36 ⟨1, h_le_hyp_12388⟩ (convex_measure_eq_lem_6298 (hp1 P hP)),
      w.convex_measure_eq_of_measurable_prime_lem_6 (h_step_hyp_8564 P hP) h_measurable_hyp_18 ⟨1, h_le_hyp_3028⟩ (convex_measure_eq_lem_7358 (hp1 P hP)), inv_pow]
    exact h
  have he1 : e ≤ 1 := le_trans he (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have h_step_hyp_1202 : 1 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_le_hyp_7978 : 7 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.sqrt_pos.2 (by omega)
  have h_log_le_hyp_76 : 0 ≤ Real.log Q := Real.log_nonneg h_step_hyp_9322
  have h_log_hyp_64 : Real.log Q ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sqrt_le_self q)) h_log_hyp_70
  have h_step_hyp_48920 := CoreArithmeticNs3804.core_arithmetic_le_lem_6362 (S := S) (by linarith)
  have h_le_hyp_14656 : L ^ coreArithmeticDef_1054 ≤ S := CoreArithmeticNs3804.core_arithmetic_le_lem_1412 (by linarith) hLc
  have h_le_hyp_1868 : 1 ≤ L ^ coreArithmeticDef_1054 := one_le_pow₀ (by linarith)
  have h_step_hyp_18126 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_log_le_hyp_1126
  have h_integrable_hyp_140 : 0 ≤ ∫ μ, (f μ : ℝ) := integral_nonneg fun μ => (f μ).2
  have h_step_hyp_57042 : ∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ) ≤ 2 * l ^ 2 := by
    have hle : ∀ μ, (convex_measure_eq_lem_5644 k f μ : ℝ) ≤ Set.indicator (Set.Icc 1 (2 * l)) (fun _ => l) μ := by
      intro μ
      by_cases hμ : μ ∈ Set.Icc 1 (2 * l)
      · rw [Set.indicator_of_mem hμ]
        exact le_trans (by exact_mod_cast h_le_hyp_13380 μ) (hfl μ)
      · rw [Set.indicator_of_notMem hμ]
        have h0 : f μ = 0 := by
          by_contra h0
          exact hμ (matrix_eq_lem_1888 μ h0)
        have h3 := h_le_hyp_13380 μ
        rw [h0] at h3
        have h2 : convex_measure_eq_lem_5644 k f μ = 0 := le_antisymm h3 bot_le
        simp [h2]
    have hint : Integrable (Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l)) :=
      (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc
    calc ∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ) ≤ ∫ μ, Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l) μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (convex_measure_eq_lem_5644 k f μ).2) hint
            (Filter.Eventually.of_forall hle)
      _ = (2 * l - 1) * l := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      _ ≤ 2 * l ^ 2 := by nlinarith
  have h_step_hyp_47926 : 2 * (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l ≤ 4 * l := by
    rw [div_sub_div_same, div_le_iff₀ (by linarith)]
    nlinarith
  have hT : Real.log Q * (2 * (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) ≤ 2 * l * S := by
    have h1 := mul_le_mul_of_nonneg_left h_step_hyp_47926 h_log_le_hyp_76
    have h2 := mul_le_mul_of_nonneg_right h_log_hyp_64 (by linarith : (0 : ℝ) ≤ 4 * l)
    have h3 := mul_le_mul_of_nonneg_left h_step_hyp_48920 (by linarith : (0 : ℝ) ≤ 2 * l)
    nlinarith
  have h_ne_zero_hyp_2002 : B + Real.log Q * (2 * (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ coreArithmeticDef_1054 ≤ 4 * G := by
    have h2 : l * L ^ coreArithmeticDef_1054 ≤ l * S := mul_le_mul_of_nonneg_left h_le_hyp_14656 (by linarith)
    have h4 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h_step_hyp_18126 (by linarith)
    nlinarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → towerBound → ZMod ((P : ℕ) ^ 1)),
      CombinatoricsGraphNs150 (tau_2 S) (Sum.elim E E') (Sum.elim (fun _ => core_arithmetic_iff_lem_206 h_eq_hyp_7516) (fun _ => core_arithmetic_iff_lem_206 Y)) ∧
        Indep (fun o α => E' α o) (mvpoly_poly_eq_lem_28 (fun o (_ : Unit) => core_arithmetic_iff_lem_206 h_eq_hyp_7516 o) (fun o α => E α o)) := by
    intro P hP
    refine ⟨fun _ => WittSubspaceNs1200 P hP, fun _ => h_step_hyp_48820 P hP, convex_measure_eq_of_zmod_lem_598 (hp3 P hP) (h_le_hyp_6776 P hP) (hp1 P hP), ?_⟩
    refine (hp2 P hP).mono (fun o o' h => ?_) (fun o o' h => ?_)
    · funext _
      simp only [h]
    · have h1 : core_arithmetic_iff_lem_206 h_eq_hyp_7516 o = core_arithmetic_iff_lem_206 h_eq_hyp_7516 o' := congrArg Prod.fst h
      have h2 : WittSubspaceNs1200 P hP o = WittSubspaceNs1200 P hP o' := congrArg Prod.snd h
      simp only [mvpoly_poly_eq_lem_28, h1, h2]
  have h_eq_hyp_3334 := w.convex_measure_prop_of_prime_sum_lem_2 hreg val_fld_6406 hu le_rfl E2 val_fld_1674 hg (e := e + 1 / S + 7 / S) (by linarith)
    (by linarith) h_closed_hyp_28
  have h_step_hyp_35236 := CombinatoricsGraphNs232.ConvexMeasureNs1088.drop (a := fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 a₁)
    (a' := fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 a₂) (V := fun _ => core_arithmetic_iff_lem_206 h_eq_hyp_7516) (V' := fun _ => core_arithmetic_iff_lem_206 Y)
    hreg val_fld_6406 val_fld_5822 hind h_ne_zero_hyp_2002 (by linarith) h_eq_hyp_3334
  have hV : (fun α => core_arithmetic_iff_lem_206 (L' α)) = fun (_ : Unit) => core_arithmetic_iff_lem_206 h_eq_hyp_7516 := by
    funext α
    rfl
  rw [hV]
  refine h_step_hyp_35236.mono ?_ ?_
  · have h_le_hyp_14602 : S ^ 30 ≤ l := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num : 30 ≤ 60)) h_log_le_hyp_1126
    have hA : l ≤ l * L ^ coreArithmeticDef_1054 := le_mul_of_one_le_right (by linarith) h_le_hyp_1868
    have val_fld_2436 := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ l * L ^ coreArithmeticDef_1054)
    rw [pow_succ L coreArithmeticDef_1054]
    have val_fld_5392 : l * (L ^ coreArithmeticDef_1054 * L) = l * L ^ coreArithmeticDef_1054 * L := by ring
    rw [val_fld_5392]
    linarith
  · exact le_of_eq (by ring)

end AnalyticZeroFree
