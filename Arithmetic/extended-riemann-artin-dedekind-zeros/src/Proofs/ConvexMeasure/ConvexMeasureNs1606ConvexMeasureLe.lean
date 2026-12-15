module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.FilterLogAbsLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1606LogAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1132ConvexMeasureEq
public import Proofs.ConvexMeasure.FilterMono
public import Proofs.CoreArithmetic.ConvexMeasureNs1226ArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1606

theorem convex_measure_le_lem_3266 {T x : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) : 400 ≤ T ^ x := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le val_fld_5822 hx
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h3] at h2
  linarith

theorem convex_measure_le_lem_2570 {T Θ e b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (h_eq_hyp_7168 : Θ ^ 6000 ≤ T)
    (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ)) (polynomial_rings_eq_lem_496 : 0 ≤ b)
    (hb : b ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * T ^ (1 / 1000 : ℝ) + 2) :
    T ^ (-((1 / 3 : ℝ) ^ 5)) * (2 * b + 3) + Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  have h_step_hyp_37632 : ∀ k : ℕ, (T ^ (1 / 6000 : ℝ)) ^ k = T ^ ((k : ℝ) / 6000) := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    congr 1
    ring
  set u := T ^ (1 / 6000 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos val_fld_2864 _
  have h_step_hyp_36694 : Θ ≤ u := by
    have h := Real.rpow_le_rpow (by positivity) h_eq_hyp_7168 (by norm_num : (0 : ℝ) ≤ 1 / 6000)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((6000 : ℕ) : ℝ) * (1 / 6000) = 1 by norm_num, Real.rpow_one] at h
  have h_le_hyp_13306 : 100 ≤ u := le_trans hΘ h_step_hyp_36694
  have core_arithmetic_eq_lem_23628 : T ^ (1 / 1000 : ℝ) = u ^ 6 := by
    rw [h_step_hyp_37632]
    norm_num
  have a1 : Θ ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by linarith) h_step_hyp_36694 8
  have a2 : Θ * (Θ + 1) ≤ 2 * u ^ 2 := by nlinarith
  have a3 : Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 8 := by
    have := mul_le_mul_of_nonneg_right a2 (by positivity : (0 : ℝ) ≤ u ^ 6)
    calc Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 2 * u ^ 6 := this
      _ = 2 * u ^ 8 := by ring
  have polynomial_rings_le_lem_1128 : (100 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) h_le_hyp_13306 8
  have hb' : b ^ 2 ≤ (2 * u ^ 4) ^ 2 := by
    rw [core_arithmetic_eq_lem_23628] at hb
    nlinarith
  have hb2 : b ≤ 2 * u ^ 4 := (pow_le_pow_iff_left₀ polynomial_rings_eq_lem_496 (by positivity) (by norm_num)).1 hb'
  have polynomial_rings_le_lem_1056 : (100 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) h_le_hyp_13306 4
  have h_mem_hyp_4052 : 2 * b + 3 ≤ u ^ 5 := by
    have : u ^ 5 = u * u ^ 4 := by ring
    rw [this]
    nlinarith
  have h5 : u ^ 5 = T ^ ((5 : ℝ) / 6000) := by
    rw [h_step_hyp_37632]
    norm_num
  have matrix_linear_eq_lem_8308 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  have core_arithmetic_eq_lem_18972 : -((1 / 3 : ℝ) ^ 6) = -(1 / 729) := by norm_num
  rw [matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972]
  have t1 : T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-(1 / 243) + 5 / 6000 : ℝ) * T ^ ((2 / 729 - 1 / 1200) : ℝ) := by
      rw [← Real.rpow_add val_fld_2864]
      congr 1
      ring
    have h_eq_hyp_3446 : 400 ≤ T ^ ((2 / 729 - 1 / 1200) : ℝ) := convex_measure_le_lem_3266 hT (by norm_num)
    have hpos : 0 ≤ T ^ (-(1 / 243) + 5 / 6000 : ℝ) := (Real.rpow_pos_of_pos val_fld_2864 _).le
    calc T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 243) : ℝ) * u ^ 5 :=
          mul_le_mul_of_nonneg_left h_mem_hyp_4052 (Real.rpow_pos_of_pos val_fld_2864 _).le
      _ = T ^ (-(1 / 243) + 5 / 6000 : ℝ) := by rw [h5, ← Real.rpow_add val_fld_2864]
      _ ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
          rw [hsplit, le_div_iff₀ (by norm_num)]
          nlinarith
  have t2 : Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
    have hu2 : u ^ 2 ≤ T := by
      rw [h_step_hyp_37632]
      calc T ^ ((2 : ℕ) / 6000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = T := Real.rpow_one T
    have h_eq_hyp_1590 : e * T ^ 3 ≤ 1 := by
      have h1 : T ^ (-20 : ℝ) ≤ T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      have h2 : T ^ (-3 : ℝ) * T ^ 3 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add val_fld_2864]
        norm_num
      have h3 : e * T ^ 3 ≤ T ^ (-3 : ℝ) * T ^ 3 :=
        mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      linarith
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-1 : ℝ) * T ^ ((728 / 729) : ℝ) := by
      rw [← Real.rpow_add val_fld_2864]
      congr 1
      ring
    have h_eq_hyp_3446 : 400 ≤ T ^ ((728 / 729) : ℝ) := convex_measure_le_lem_3266 hT (by norm_num)
    have hinv : T ^ (-1 : ℝ) * T = 1 := by
      rw [Real.rpow_neg_one]
      exact inv_mul_cancel₀ val_fld_2864.ne'
    have hm1 : 0 ≤ T ^ (-1 : ℝ) := (Real.rpow_pos_of_pos val_fld_2864 _).le
    have linear_recurrence_eq_lem_486 : Θ * (Θ + 1) * (100 * e * T) ≤ 2 * T * (100 * e * T) :=
      mul_le_mul_of_nonneg_right (a2.trans (by linarith)) (by positivity)
    have linear_recurrence_eq_lem_500 : 2 * T * (100 * e * T) * T = 200 * (e * T ^ 3) := by ring
    have linear_recurrence_eq_lem_320 : 2 * T * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := by
      have : 2 * T * (100 * e * T) * T ≤ 200 * T ^ (-1 : ℝ) * T := by
        rw [linear_recurrence_eq_lem_500, mul_assoc, hinv]
        linarith
      exact le_of_mul_le_mul_right this val_fld_2864
    calc Θ * (Θ + 1) * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := linear_recurrence_eq_lem_486.trans linear_recurrence_eq_lem_320
      _ ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
          rw [hsplit]
          have := mul_le_mul_of_nonneg_left h_eq_hyp_3446 hm1
          linarith
  have hpos : 0 ≤ T ^ (-(1 / 729) : ℝ) := (Real.rpow_pos_of_pos val_fld_2864 _).le
  calc _ ≤ T ^ (-(1 / 729) : ℝ) / 400 + T ^ (-(1 / 729) : ℝ) / 2 := add_le_add t1 t2
    _ ≤ _ := by linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1606

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem log_abs_le_of_inj_lem_28 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), 𝓔.Nonempty → Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
      |PolynomialRingsNs52.coreArithmeticDef_414 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) ^ 2 -
          ∑ α : MatrixLinearNs1586 κ m, sumIntegralDef sc.n (IsSumZmodLePred g i₀ kl val_fld_1420 α) (IsSumZmodLePred g i₀ kl val_fld_1420 α)| ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
  classical
  obtain ⟨LinearRecurrenceNs138, cs, hs⟩ := log_abs_le_of_inj_lem_32 hH
  obtain ⟨MatrixLinearNs730, cf, hf⟩ := ConvexMeasureNs1606.log_abs_le_of_inj_lem_12 hH
  refine ⟨LinearRecurrenceNs138 + MatrixLinearNs730, cs + cf + 6000, ?_⟩
  intro w sc g hE ε Θ r κ m N val_fld_4070 ϖ i₀ kl val_fld_1420 hS 𝓔 coeff_ne_zero_of_val_lem hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 Q h_ne_zero_hyp_604 h_step_hyp_9322 h_le_hyp_5894 J
  have h_mem_hyp_4196 := hS.mono (C' := LinearRecurrenceNs138) (c' := cs) (by omega) (by omega)
  have h_finite_hyp_88 := hS.mono (C' := MatrixLinearNs730) (c' := cf) (by omega) (by omega)
  have h_step_hyp_53932 := hE.mono (c' := cs) (by omega)
  have h_step_hyp_48128 := hE.mono (c' := cf) (by omega)
  have hQs : ∀ i, IsMatrixLinearNePred4 * sc.T ^ cs ≤ Q i := fun i => convex_measure_le_lem_1656 sc (Nat.cast_nonneg _) (by omega) (h_step_hyp_9322 i)
  have hQf : ∀ i, IsMatrixLinearNePred4 * sc.T ^ cf ≤ Q i := fun i => convex_measure_le_lem_1656 sc (Nat.cast_nonneg _) (by omega) (h_step_hyp_9322 i)
  obtain ⟨e0, he0⟩ := coeff_ne_zero_of_val_lem
  haveI : Nonempty (MatrixLinearNs2330 𝓔 N) := ⟨(⟨e0, he0⟩, 0)⟩
  obtain ⟨U, hU, -⟩ := sum_eq_zero_of_submodule_card_lem (MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) (ConvexMeasureNs72.measurable_abs_eq_lem_2 ())
  set B' : towerBound → MatrixLinearNs796 (κ := κ) Q := fun o => (U o).1 with h_step_hyp_36772
  set X : towerBound → MatrixLinearNs2330 𝓔 N := fun o => (U o).2 with h_step_hyp_50914
  have hBX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' X) := hU
  have hB' : MatrixLinearNs1134 B' := (convex_measure_iff_lem_102.1 hBX).1
  have hX : MatrixLinearNs1134 X := (convex_measure_iff_lem_102.1 hBX).2.1
  have hind : Indep B' X := (convex_measure_iff_lem_102.1 hBX).2.2
  set y := IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988 with h_step_hyp_42512
  set a := y.Y X with h_step_hyp_23216
  set f := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' with h_step_hyp_37962
  set MatrixLinearNs2108 : towerBound → MatrixLinearNs796 (κ := κ) Q := fun o => convexMeasureDef_326 1 (B' o) (X o) with h_step_hyp_18990
  set b := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y MatrixLinearNs2108 with h_step_hyp_48624
  have h_step_hyp_16176 : PolynomialRingsNs52.coreArithmeticDef_414 y = norm_integral_eq_of_measurable_lem a := PolynomialRingsNs52.matrix_linear_exists_lem_1344 y X hX
  have h_ne_zero_hyp_872 : MatrixLinearNs1134 MatrixLinearNs2108 := PolynomialRingsNs52.convex_measure_eq_lem_5558 convex_measure_prop_lem_1638 (mvpoly_poly_eq_lem_28 B' X) hBX
  have h_step_hyp_49200 : tensorLiouvilleDef_126 a f = 0 :=
    ConvexMeasureNs1482.ConvexMeasureNs1226.artin_galois_eq_zero_lem_1006 hind.symm (convex_measure_eq_lem_3976 (y.mean X hX)) (y.fix X hX) (convex_measure_eq_lem_6708 hB'.1)
  have h_step_hyp_15028 := hs w sc g h_step_hyp_53932 ε Θ r κ m N ϖ i₀ kl val_fld_1420 h_mem_hyp_4196 𝓔 hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 Q hQs h_le_hyp_5894 J B' X hBX
  have h_step_hyp_22042 := hf w sc g h_step_hyp_48128 ε Θ r κ m N ϖ i₀ kl val_fld_1420 h_finite_hyp_88 𝓔 hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 Q hQf h_le_hyp_5894 J B' X hBX
  have hBc := (convex_measure_iff_lem_316 (E := fun α ω => MatrixLinearNs2108 ω α)).1 h_ne_zero_hyp_872
  have h_step_hyp_22870 : ∀ α, (J α).Y (fun o => MatrixLinearNs2108 o α) ∈ absDef_476 w.A (fun o => MatrixLinearNs2108 o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : norm_integral_eq_of_measurable_lem b ^ 2 = ∑ α, norm_integral_eq_of_measurable_lem ((J α).Y fun o => MatrixLinearNs2108 o α) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266]
    simp only [← convex_measure_eq_zero_lem_266]
    exact ConvexMeasureNs1482.ConvexMeasureNs1524.sum_eq_lem_1202 hBc.2 h_step_hyp_22870 h_step_hyp_22870
  have val_fld_5458 : (10 : ℝ) ^ 5000 ≤ sc.T := hE.polynomial_rings_exists_lem_300.1
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) val_fld_5458
  have hΘ := hS.core_arithmetic_le_lem_686
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
  have h_card_le_hyp_188 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hS.val_fld_5624 (by linarith) (by positivity) (by linarith)
  have h_ideal_eq_hyp_18 : 0 ≤ 100 * sc.e * sc.T := mul_nonneg (mul_nonneg (by norm_num) sc.polynomial_rings_lt_lem_40.le) val_fld_2864.le
  set G := ∑ α : MatrixLinearNs1586 κ m, sumIntegralDef sc.n (IsSumZmodLePred g i₀ kl val_fld_1420 α) (IsSumZmodLePred g i₀ kl val_fld_1420 α) with h_step_hyp_24394
  have h_sum_mem_hyp_164 : |norm_integral_eq_of_measurable_lem b ^ 2 - G| ≤ Θ * (Θ + 1) * (100 * sc.e * sc.T) := by
    rw [P, h_step_hyp_24394, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => (J α).abs_le_of_zmod_lem w (hBc.1 α)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right h_card_le_hyp_188 h_ideal_eq_hyp_18
  have h_le_hyp_1124 : norm_integral_eq_of_measurable_lem b ≤ Θ ^ 4 := ConvexMeasureNs1132.convex_measure_prop_lem_132 hE.polynomial_rings_exists_lem_300 hS J MatrixLinearNs2108 h_ne_zero_hyp_872
  have hf2 : norm_integral_eq_of_measurable_lem f ^ 2 ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := convex_measure_eq_lem_5852 (W := w.A.toConvexMeasureNs210) hB'.1
    rw [MatrixLinearNs1134.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card] at h1
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))] at h1
    rw [h1]
    have ht : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
    calc ∑ α : MatrixLinearNs1586 κ m, Real.log (Q α.2) ≤ ∑ _α : MatrixLinearNs1586 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => h_le_hyp_5894 α.2
      _ = (κ * (m + 1) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_right h_card_le_hyp_188 ht
          have h3 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
          nlinarith
  have h_le_hyp_1418 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ 1 := log_abs_le_lem_178 sc 5
  have h_le_hyp_12278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := convex_measure_le_lem_1566 sc 5
  have hA2 : norm_integral_eq_of_measurable_lem (a ⊞₂ f) ^ 2 = norm_integral_eq_of_measurable_lem a ^ 2 + norm_integral_eq_of_measurable_lem f ^ 2 := by
    rw [convex_measure_le_lem_3988, h_step_hyp_49200]
    ring
  have val_fld_2436 : norm_integral_eq_of_measurable_lem (b ⊞₂ f) ^ 2 = norm_integral_eq_of_measurable_lem b ^ 2 + norm_integral_eq_of_measurable_lem f ^ 2 + 2 * tensorLiouvilleDef_126 b f := convex_measure_le_lem_3988 b f
  have hd : |norm_integral_eq_of_measurable_lem (a ⊞₂ f) - norm_integral_eq_of_measurable_lem (b ⊞₂ f)| ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    show |dist (a ⊞₂ f) 0 - dist (b ⊞₂ f) 0| ≤ ConvexMeasureNs1482.tendstoDef sc 5
    exact (abs_dist_sub_le _ _ 0).trans h_step_hyp_15028
  set A := norm_integral_eq_of_measurable_lem (a ⊞₂ f) with h_step_hyp_43928
  set ArtinGaloisNs2372 := norm_integral_eq_of_measurable_lem (b ⊞₂ f) with h_step_hyp_58032
  have h_ne_zero_hyp_1368 : 0 ≤ A := convex_measure_eq_zero_lem_728 _
  have h_le_hyp_4644 : 0 ≤ ArtinGaloisNs2372 := convex_measure_eq_zero_lem_728 _
  have hAB : |A ^ 2 - ArtinGaloisNs2372 ^ 2| ≤ ConvexMeasureNs1482.tendstoDef sc 5 * (2 * ArtinGaloisNs2372 + 1) := by
    have h1 : A ^ 2 - ArtinGaloisNs2372 ^ 2 = (A - ArtinGaloisNs2372) * (A + ArtinGaloisNs2372) := by ring
    have h_eq_hyp_76 : A ≤ ArtinGaloisNs2372 + ConvexMeasureNs1482.tendstoDef sc 5 := by linarith [(abs_le.1 hd).2]
    rw [h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ A + ArtinGaloisNs2372)]
    calc |A - ArtinGaloisNs2372| * (A + ArtinGaloisNs2372) ≤ ConvexMeasureNs1482.tendstoDef sc 5 * (A + ArtinGaloisNs2372) := mul_le_mul_of_nonneg_right hd (by linarith)
      _ ≤ ConvexMeasureNs1482.tendstoDef sc 5 * (2 * ArtinGaloisNs2372 + 1) := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_12278
  have h_le_hyp_8650 : ArtinGaloisNs2372 ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) + 2 := by
    rw [val_fld_2436]
    have h1 : norm_integral_eq_of_measurable_lem b ^ 2 ≤ Θ ^ 8 :=
      calc norm_integral_eq_of_measurable_lem b ^ 2 ≤ (Θ ^ 4) ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 b) h_le_hyp_1124 2
        _ = Θ ^ 8 := by ring
    have h2 : tensorLiouvilleDef_126 b f ≤ 1 := le_trans (le_abs_self _) (h_step_hyp_22042.trans h_le_hyp_1418)
    linarith
  have h_eq_hyp_7168 : Θ ^ 6000 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 6000 ≤ cs + cf + 6000)) hS.prop_fld_538
  have h_eq_hyp_4688 := ConvexMeasureNs1606.convex_measure_le_lem_2570 val_fld_5458 hΘ h_eq_hyp_7168 sc.polynomial_rings_lt_lem_40.le hE.polynomial_rings_exists_lem_300.2.2 h_le_hyp_4644 h_le_hyp_8650
  have key : norm_integral_eq_of_measurable_lem a ^ 2 - G = (A ^ 2 - ArtinGaloisNs2372 ^ 2) + 2 * tensorLiouvilleDef_126 b f + (norm_integral_eq_of_measurable_lem b ^ 2 - G) := by
    rw [hA2, val_fld_2436]
    ring
  rw [h_step_hyp_16176, key]
  have h3 := abs_add_three (A ^ 2 - ArtinGaloisNs2372 ^ 2) (2 * tensorLiouvilleDef_126 b f) (norm_integral_eq_of_measurable_lem b ^ 2 - G)
  rw [abs_mul, abs_two] at h3
  have h4 : ConvexMeasureNs1482.tendstoDef sc 6 = sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := rfl
  have h5 : ConvexMeasureNs1482.tendstoDef sc 5 = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  rw [h4]
  rw [h5] at hAB h_step_hyp_22042
  nlinarith

end ArtinDedekindLSeries.Filter
