module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs378SumLe822
public import Proofs.ConvexMeasure.ConvexMeasureNs378ConvexMeasureLt
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1522

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem log_abs_le_of_inj_lem_30 (hH : IsExpGaloisExistsPred) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (B : towerBound → MatrixLinearNs796 (κ := κ) Q) (X : towerBound → MatrixLinearNs2330 𝓔 N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) →
      tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B o) (X o)))
        (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ (sc.T ^ c₁)⁻¹ := by
  classical
  obtain ⟨cF, h_eq_hyp_6282⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_8 hH (c₁ + 1)
  refine ⟨10, cF + c₁ + 100, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 Q _ hQ h_log_hyp_64 J B X hU
  have hε := hS.ε_pos
  have h_eq_hyp_2366 : (10 : ℝ) ≤ C := by exact_mod_cast hC
  obtain ⟨q₀, h_step_hyp_15492, h_le_hyp_13914, h_step_hyp_57422⟩ : ∃ q₀ : ℕ, q₀.Prime ∧ 4 / ε ≤ q₀ ∧ (q₀ : ℝ) ≤ 10 / ε := by
    have hn : ⌈4 / ε⌉₊ ≠ 0 := by
      have : 0 < 4 / ε := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) < p := by exact_mod_cast hlt
      linarith
    · have h1 : (⌈4 / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (p : ℝ) ≤ 2 * ⌈4 / ε⌉₊ := by exact_mod_cast hle
      have h3 : 2 ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [hS.card_le_lem_534]
      have h4 : (10 : ℝ) / ε = 2 * (4 / ε) + 2 / ε := by ring
      linarith
  have h_step_hyp_22670 : ∀ α : MatrixLinearNs1586 κ m, ArtinDedekindLSeries.ConvexMeasureNs1388.MatrixLinearNs708 cF sc g q₀ (i₀ - kl) (kl + val_fld_1420) m (IsSumZmodLePred g i₀ kl val_fld_1420 α) N :=
    fun α => ArtinDedekindLSeries.ConvexMeasureNs378.convex_measure_prop_of_prime_lem_42 hE hS hC (by omega) h_step_hyp_15492 h_le_hyp_13914 h_step_hyp_57422 α
  have h_le_hyp_12414 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.polynomial_rings_exists_lem_300.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_12414
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_mem_hyp_1064 : sc.T ^ 100 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_le_hyp_13692 : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans h_le_hyp_12414 (le_self_pow₀ val_fld_5822 (by norm_num)))
    rw [h1]; nlinarith [pow_pos val_fld_2864 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      linarith [hS.card_le_lem_534]
    have h2 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
    have h4 := hS.convex_measure_le_lem_1188
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_12414
    have core_arithmetic_eq_lem_23628 : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) h2
    linarith
  have h_le_hyp_7934 : (N : ℝ) / 2 ≤ IsMatrixLinearNePred4 := by
    obtain ⟨h_step_hyp_41136⟩ : Nonempty towerBound := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.prop_fld_498]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : MatrixLinearNs1586 κ m := (⟨0, hκ'⟩, 0)
    let e := (X h_step_hyp_41136).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have zmodDef_48 : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := h_abs_hyp_42 (e, fun _ => 0) α₁
    have h2 := h_abs_hyp_42 (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
    simp only [convexMeasureDef_790, ZMod.val_zero, zmodDef_48] at h1 h2
    push_cast [Nat.cast_sub hN1] at h1 h2
    set z : ℤ := (e : MatrixLinearNs1586 κ m → ℤ) α₁
    rcases le_or_gt 0 z with hz | hz
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
      have h3 := le_abs_self ((N : ℝ) * z + ((N : ℝ) - 1))
      have h4 : (0 : ℝ) ≤ N * z := by positivity
      linarith
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [add_zero] at h1
      have h3 := neg_le_abs ((N : ℝ) * z)
      have h4 : (N : ℝ) * z ≤ -N := by nlinarith
      linarith
  have h_le_hyp_4876 : ∀ i, (N : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans ?_ (hQ i)
    have val_fld_4070 : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) * sc.T ^ 10 = (N / 2) * (2 * sc.T ^ 10) := by ring
      _ ≤ IsMatrixLinearNePred4 * sc.T ^ c := by
        apply mul_le_mul h_le_hyp_7934 (h_le_hyp_13692.trans h_mem_hyp_1064) (by positivity) (by linarith)
  have h_log_le_hyp_894 : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (h_log_hyp_64 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have h_step_hyp_22042 : ∀ α (B₀ : towerBound → ZMod (Q α.2)) (X₀ : towerBound → ZMod N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ X₀) →
      tensorLiouvilleDef_126 ((J α).toArtinGaloisNs814.toConvexMeasureNs1988.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X₀))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, h_cont_hyp_150, hp, h_le_hyp_7478, h_step_hyp_45838, matrix_linear_eq_lem_5150, hmn, hst, h_val_hyp_138, hon, hsupp, h_dvd_hyp_110, -⟩ := h_step_hyp_22670 α
    exact h_eq_hyp_6282 w sc g hR h_cont_hyp_150 q₀ hp h_le_hyp_7478 (i₀ - kl) (kl + val_fld_1420) h_step_hyp_45838 matrix_linear_eq_lem_5150 (IsSumZmodLePred g i₀ kl val_fld_1420 α) m hmn hst h_val_hyp_138 hon
      hsupp N h_dvd_hyp_110 (Q α.2) (h_le_hyp_4876 α.2) (h_log_le_hyp_894 α.2) (J α) B₀ X₀ hu
  have h_step_hyp_49200 := ArtinDedekindLSeries.ConvexMeasureNs378.convex_measure_prop_of_zmod_lem_72 w (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (N := N) (B := B)
    (E := fun ω => (X ω).1) (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) h_step_hyp_22042
  have hV : (fun ω α => B ω α + (((N : ℤ) * ((X ω).1 : MatrixLinearNs1586 κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = fun o => convexMeasureDef_326 1 (B o) (X o) := by
    funext ω α
    simp [convexMeasureDef_326, convexMeasureDef_790]
  rw [hV] at h_step_hyp_49200
  have hΘ := hS.core_arithmetic_le_lem_686
  have h_step_hyp_29554 : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by
      simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.val_fld_5624
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.prop_fld_538
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have core_arithmetic_eq_lem_23628 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hlast : sc.T * (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ]
    field_simp
  calc _ ≤ (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ := h_step_hyp_49200
    _ ≤ sc.T * (sc.T ^ (c₁ + 1))⁻¹ := mul_le_mul_of_nonneg_right h_step_hyp_29554 (by positivity)
    _ = (sc.T ^ c₁)⁻¹ := hlast

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1522
