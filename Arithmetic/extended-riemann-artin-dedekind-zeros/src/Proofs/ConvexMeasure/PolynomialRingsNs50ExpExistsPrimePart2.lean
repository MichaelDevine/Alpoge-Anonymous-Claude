module

public import Proofs.ConvexMeasure.ConvexMeasureNs1654ExpExistsPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs1984AbsLeLog
public import Proofs.CoreArithmetic.CoreArithmeticNs3190CoreArithmeticLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart4
public import Proofs.ConvexMeasure.AnalyticZeroFreePrimeZmodLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

set_option maxHeartbeats 800000 in
theorem exp_exists_of_prime_lem_8 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → ConvexMeasureNs1910 m a → (∀ j μ, a j μ ≤ 1) → g.CoreArithmeticNs2604 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.absDef_114 i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q →
    ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.ConvexMeasureNs1206 sc Q a) (B : towerBound → ZMod Q) (X : towerBound → ZMod q), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) →
      tensorLiouvilleDef_126 (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨IsSumEqPred54, hE⟩ := ConvexMeasureNs1654.exp_exists_of_prime_lem_6 hS (c₁ + 1)
  refine ⟨IsSumEqPred54 + 4 * (c₁ + 5) + 2, ?_⟩
  intro w sc g hR hG q₀ hq₀ h_le_hyp_7478 l L h_step_hyp_45838 h_le_hyp_860 a m hm hst h_val_hyp_138 hon hsupp q _ hq Q _ hQ h_log_hyp_64 J B X hBX
  haveI : NeZero q₀ := ⟨hq₀.ne_zero⟩
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hc : 4 * (c₁ + 5) + 1 ≤ IsSumEqPred54 + 4 * (c₁ + 5) + 2 := by omega
  have h_step_hyp_45072 : (1 : ℝ) ≤ sc.T ^ (IsSumEqPred54 + 4 * (c₁ + 5) + 2) := one_le_pow₀ val_fld_5822
  have h_mem_hyp_2086 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_diff_hyp_98 : (q₀ : ℝ) ^ m ≤ q := le_trans (le_mul_of_one_le_right (by positivity) h_step_hyp_45072) hq
  have h_diff_hyp_96 : q₀ ^ m ≤ q := by exact_mod_cast h_diff_hyp_98
  have hs0 : 0 < q / q₀ ^ m := Nat.div_pos h_diff_hyp_96 (pow_pos hq₀.pos m)
  haveI : NeZero (q / q₀ ^ m) := ⟨hs0.ne'⟩
  obtain ⟨X', h_step_hyp_45218, h_step_hyp_37514⟩ := ConvexMeasureNs1984.abs_le_of_log_card_lem (d := q₀ ^ m) (s := q / q₀ ^ m) h_diff_hyp_96 rfl hBX
  have h_step_hyp_4534 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right h_mem_hyp_2086.le (one_le_pow₀ val_fld_5822)) hQ
  have h_le_hyp_532 : q₀ ^ m * (q / q₀ ^ m) ≤ Q := by
    have : q₀ ^ m * (q / q₀ ^ m) ≤ q := Nat.mul_div_le q (q₀ ^ m)
    have hq' : q ≤ Q := by exact_mod_cast h_step_hyp_4534
    omega
  have matrix_linear_eq_lem_12664 : ((q₀ ^ m : ℕ) : ℝ) * sc.T ^ IsSumEqPred54 ≤ Q := by
    rw [Nat.cast_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by omega)) (by positivity)) (hq.trans h_step_hyp_4534)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := hE w sc g (ConvexMeasureNs326.mono (by omega) hR)
    (le_trans (pow_le_pow_right₀ (by
      obtain ⟨⟨-, -⟩, -, -, h_step_hyp_55652, -⟩ := hR
      have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
      exact one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822) (by omega)) hG)
    q₀ hq₀ h_le_hyp_7478 l L h_step_hyp_45838 h_le_hyp_860 a m hm hst h_val_hyp_138 hon hsupp (q / q₀ ^ m) Q (by rw [← Nat.cast_pow]; exact matrix_linear_eq_lem_12664) h_le_hyp_532
    h_log_hyp_64 J B X' h_step_hyp_45218
  obtain ⟨h_ne_zero_hyp_2002, h_det_hyp_82, h_step_hyp_35438⟩ := convex_measure_iff_lem_102.1 hBX
  obtain ⟨-, h_step_hyp_16320, h_step_hyp_39462⟩ := convex_measure_iff_lem_102.1 h_step_hyp_45218
  have hY := (Indep.wittSubspaceDef_454 h_ne_zero_hyp_2002 h_step_hyp_35438 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have hY' := (Indep.wittSubspaceDef_454 h_ne_zero_hyp_2002 h_step_hyp_39462 fun x : ZMod (q₀ ^ m * (q / q₀ ^ m)) =>
    Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have he := hR.1.1
  have h_le_hyp_13262 : (sc.T ^ (4 * (c₁ + 5) + 1)) ≤ sc.T ^ (IsSumEqPred54 + 4 * (c₁ + 5) + 2) := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_step_hyp_4266 : (sc.T ^ (IsSumEqPred54 + 4 * (c₁ + 5) + 2))⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ :=
    inv_anti₀ (by positivity) h_le_hyp_13262
  have h_step_hyp_15398 : ((q₀ ^ m : ℕ) : ℝ) / q ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := by
    refine le_trans ?_ h_step_hyp_4266
    rw [Nat.cast_pow, div_le_iff₀ h_mem_hyp_2086, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hq
  have hK1 : (1 : ℝ) ≤ sc.T ^ (4 * (c₁ + 5) + 1) := one_le_pow₀ val_fld_5822
  have h_le_hyp_4414 : ((q₀ ^ m : ℕ) : ℝ) / q ≤ 1 / 4 := by
    refine h_step_hyp_15398.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (le_trans h_le_hyp_13692 (le_self_pow₀ val_fld_5822 (by omega))))
  have h_not_hyp_156 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ω ≠ core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X')) ω) ≤ ((q₀ ^ m : ℕ) : ℝ) / q := by
    refine le_trans (AnalyticZeroFree.prime_zmod_le_lem_10 fun ω h => ?_) h_step_hyp_37514
    intro hc
    apply h
    simp only [core_arithmetic_iff_lem_206, mvpolyPolyDef_12] at hc ⊢
    rw [hc]
  have hdist := CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 w J J hY hY' h_le_hyp_4414 h_not_hyp_156
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ Real.sqrt sc.T := by
    have := AnalyticZeroFree.core_arithmetic_le_of_log_zmod_lem_4 w.A.toConvexMeasureNs210 h_ne_zero_hyp_2002 (fun x => x) (T := sc.T) (by linarith)
    simpa using this
  have hab := abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X))) (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X')))
  rw [convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 _ _) (J.Y _), convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 _ _) (J.Y _)] at hab
  have core_arithmetic_exists_lem_828 : 0 ≤ dist (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X))) (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X'))) := dist_nonneg
  have hmul := mul_le_mul h_ne_zero_hyp_980 hdist core_arithmetic_exists_lem_828 (Real.sqrt_nonneg _)
  have matrix_linear_mem_of_ideal_lem_42 := (le_abs_self _).trans hab
  have h_le_hyp_2834 : sc.e ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have he0 : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
  have h_step_hyp_1286 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [sc.tot_deg_le_lem_36, one_div_le_one_div_of_le (by norm_num) val_fld_5822]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self he0 val_fld_5822
  have hx0 : 0 ≤ 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ := by
    have := sc.core_arithmetic_lt_lem_244; positivity
  have hxK : 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := he.trans h_step_hyp_4266
    have h2 : (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ = (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ := by
      rw [pow_succ, mul_inv]
    have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) h_le_hyp_13692
    have h4 : 0 ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by positivity
    have h5 : (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ * (1 / 100) :=
      mul_le_mul_of_nonneg_left h3 h4
    linarith
  have hnum := CoreArithmeticNs3190.sqrt_le_lem_108 h_le_hyp_13692 he0 h_le_hyp_2834 hx0 hxK
  calc tensorLiouvilleDef_126 (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B)
      ≤ tensorLiouvilleDef_126 (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X'))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) +
        norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) * dist (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X))) (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X'))) := by linarith [matrix_linear_mem_of_ideal_lem_42]
    _ ≤ (sc.T ^ (c₁ + 1))⁻¹ + Real.sqrt sc.T * (20 * sc.e + 20 * coreArithmeticDef_620 (2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ) sc.T) :=
        add_le_add matrix_linear_eq_of_mvpoly_poly_lem_12 hmul
    _ ≤ (sc.T ^ c₁)⁻¹ := hnum

end ArtinDedekindLSeries.PolynomialRingsNs50
