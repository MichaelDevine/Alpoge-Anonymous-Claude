module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart42
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2888 :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834)
      (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → towerBound → convexMeasureDef_696 w.D ω),
      ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W →
    ∀ (IsExpNormExistsPred16 : WittSubspaceNs122), IsExpNormExistsPred16.Is (fun o α => W α o) → ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      norm_integral_eq_of_measurable_lem (IsExpNormExistsPred16.top (w.A.res p.1.P)) ≤ val_fld_3224 ^ 2 ∧ norm_integral_eq_of_measurable_lem (artinGaloisDef_440 w p X pos t) ≤ val_fld_3224 ∧
        100 * sc.e * (3 * val_fld_3224 ^ 3 + val_fld_3224 ^ 2) ≤ sc.T ^ (-10 : ℤ) ∧
        Fintype.card κ * (2 * coreArithmeticDef_620 (sc.τ / 4) sc.T) * (2 * val_fld_3224 ^ 3 + val_fld_3224 ^ 2) ≤ sc.T ^ (-10 : ℤ) := by
  refine ⟨1000, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X pos ω _ W hG IsExpNormExistsPred16 h_mem_hyp_3230 t ht
  have h_le_hyp_8404 : (100 : ℝ) ≤ val_fld_3224 := K.prop_fld_1224
  have val_fld_2864 : (0 : ℝ) < val_fld_3224 := by linarith
  have h_le_hyp_15374 : (1 : ℝ) ≤ val_fld_3224 := by linarith
  have h_step_hyp_61742 : sc.T = val_fld_3224 ^ 30 := K.T_eq
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hκ : (Fintype.card κ : ℝ) ≤ val_fld_3224 := K.card
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he : sc.e ≤ (sc.T ^ 1000)⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := K.exp_eventually_lem_18.1.1.1
    have h2 : sc.T ^ 1000 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have h_eq_hyp_3496 : (100 : ℝ) ^ 26 ≤ val_fld_3224 ^ 26 := pow_le_pow_left₀ (by norm_num) h_le_hyp_8404 26
  have hx : 400 * val_fld_3224 ^ 4 ≤ sc.T := by
    rw [h_step_hyp_61742]
    have h4 : 0 ≤ val_fld_3224 ^ 4 := by positivity
    have h_eq_hyp_3446 : (400 : ℝ) ≤ val_fld_3224 ^ 26 := le_trans (by norm_num) h_eq_hyp_3496
    calc 400 * val_fld_3224 ^ 4 ≤ val_fld_3224 ^ 26 * val_fld_3224 ^ 4 := mul_le_mul_of_nonneg_right h_eq_hyp_3446 h4
      _ = val_fld_3224 ^ 30 := by ring
  have h23 : val_fld_3224 ^ 2 ≤ val_fld_3224 ^ 3 := pow_le_pow_right₀ h_le_hyp_15374 (by norm_num)
  have complex_analytic_lt_lem_12 : val_fld_3224 ^ 3 ≤ val_fld_3224 ^ 4 := pow_le_pow_right₀ h_le_hyp_15374 (by norm_num)
  have h_step_hyp_62370 : sc.T ^ (-10 : ℤ) = (sc.T ^ 10)⁻¹ := by
    rw [zpow_neg]; norm_cast
  have h_step_hyp_53286 : (sc.T ^ 1000)⁻¹ * sc.T ≤ (sc.T ^ 10)⁻¹ := by
    have h_eq_hyp_4274 : (sc.T ^ 1000)⁻¹ * sc.T = (sc.T ^ 999)⁻¹ := by
      rw [show sc.T ^ 1000 = sc.T ^ 999 * sc.T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ h_lt_hyp_1728.ne',
        mul_one]
    rw [h_eq_hyp_4274]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have hk : Setoid.ker (fun o α => W α o) = IsExpNormExistsPred16.polynomialRingsDef_42 := h_mem_hyp_3230
  have htop : IsExpNormExistsPred16.top (w.A.res p.1.P) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (fun o α => W α o) := by
    rw [WittSubspaceNs122.top, IsMvpolyPolyIdealEqZeroPred12, hk]
  have hH : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (fun o α => W α o)) ^ 2 = H (fun o α => W α o) := convex_measure_eq_lem_5852 h_mem_hyp_3230.core_arithmetic_eq_lem_236
  have hcard : Real.log (Fintype.card (κ → convexMeasureDef_696 w.D ω)) =
      Fintype.card κ * (Fintype.card w.D * Real.log ω) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
      Real.log_pow]
  have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one h_lt_hyp_1728]; exact val_fld_5822)
  have hτ1 : sc.τ ≤ 1 := by
    have hq : sc.e / sc.T ≤ 1 := by rw [div_le_one h_lt_hyp_1728]; linarith
    exact sc.prop_fld_2020.trans (pow_le_one₀ (div_nonneg he0.le h_lt_hyp_1728.le) hq)
  have h_log_abs_le_hyp_6 : (Fintype.card w.D : ℝ) * Real.log ω ≤ val_fld_3224 ∨ Fintype.card κ = 0 := by
    rcases isEmpty_or_nonempty κ with h_step_hyp_22132 | ⟨⟨α⟩⟩
    · exact Or.inr Fintype.card_eq_zero
    · left
      have hs := hG.side α
      have hQ := (hG.prop_fld_76.2 (pos α)).2.2
      have h_eq_hyp_6882 : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
      · rw [hd]; simp only [Nat.cast_zero, zero_mul]; exact val_fld_2864.le
      · have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
        have h_ne_zero_hyp_604 : (0 : ℝ) ≤ AlgebraicNumbers (pos α) := Nat.cast_nonneg _
        have h_le_hyp_13434 : (ω : ℝ) ≤ AlgebraicNumbers (pos α) := by
          have core_arithmetic_le_lem_4728 := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_3242 (show (0 : ℝ) ≤ ω by linarith)
          have core_arithmetic_le_lem_2850 := mul_le_mul_of_nonneg_right hτ1 h_ne_zero_hyp_604
          linarith
        calc (Fintype.card w.D : ℝ) * Real.log ω ≤ Fintype.card w.D * Real.log (AlgebraicNumbers (pos α)) :=
              mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_le_hyp_13434) (Nat.cast_nonneg _)
          _ ≤ val_fld_3224 := hQ
  have h_step_hyp_41530 : norm_integral_eq_of_measurable_lem (IsExpNormExistsPred16.top (w.A.res p.1.P)) ^ 2 ≤ val_fld_3224 ^ 2 := by
    rw [htop, hH]
    refine (AnalyticZeroFree.log_card_sum_le_lem_20 h_mem_hyp_3230.core_arithmetic_eq_lem_236).trans ?_
    rw [hcard]
    rcases h_log_abs_le_hyp_6 with h | h
    · calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log ω) ≤ val_fld_3224 * val_fld_3224 :=
            mul_le_mul hκ h (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) val_fld_2864.le
        _ = val_fld_3224 ^ 2 := by ring
    · rw [h, Nat.cast_zero, zero_mul]; positivity
  have core_arithmetic_le_lem_1142 := convex_measure_eq_zero_lem_728 (IsExpNormExistsPred16.top (w.A.res p.1.P))
  have hTop : norm_integral_eq_of_measurable_lem (IsExpNormExistsPred16.top (w.A.res p.1.P)) ≤ val_fld_3224 := by nlinarith
  have hA2 := ArtinGaloisNs2446.log_card_le_of_inj_lem_2 w p X hG.val_fld_2108 pos hG.inj t ht
  have hR := ArtinGaloisNs2446.log_card_le_lem_144 K
  have h_step_hyp_28804 : norm_integral_eq_of_measurable_lem (artinGaloisDef_440 w p X pos t) ^ 2 ≤ val_fld_3224 ^ 2 := by
    refine hA2.trans ?_
    calc (Fintype.card κ : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ val_fld_3224 * val_fld_3224 :=
          mul_le_mul hκ hR (Real.log_natCast_nonneg _) val_fld_2864.le
      _ = val_fld_3224 ^ 2 := by ring
  have hm0 := convex_measure_eq_zero_lem_728 (artinGaloisDef_440 w p X pos t)
  have hA : norm_integral_eq_of_measurable_lem (artinGaloisDef_440 w p X pos t) ≤ val_fld_3224 := by nlinarith
  have hf : coreArithmeticDef_620 (sc.τ / 4) sc.T ≤ 2 * sc.e / sc.T :=
    convex_measure_le_lem_2466 h_le_hyp_13692 he0 sc.tot_deg_le_lem_36 (by linarith [sc.core_arithmetic_lt_lem_244]) (by linarith [sc.prop_fld_2020, sc.core_arithmetic_lt_lem_244])
  have hf' : coreArithmeticDef_620 (sc.τ / 4) sc.T ≤ 2 * sc.e := hf.trans (div_le_self (by linarith) val_fld_5822)
  have core_arithmetic_eq_zero_lem_46 : 0 ≤ coreArithmeticDef_620 (sc.τ / 4) sc.T := Real.sqrt_nonneg _
  refine ⟨hTop.trans (by nlinarith), hA, ?_, ?_⟩
  · rw [h_step_hyp_62370]
    calc 100 * sc.e * (3 * val_fld_3224 ^ 3 + val_fld_3224 ^ 2) ≤ sc.e * (400 * val_fld_3224 ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := h_step_hyp_53286
  · rw [h_step_hyp_62370]
    have a1 : (Fintype.card κ : ℝ) * (2 * coreArithmeticDef_620 (sc.τ / 4) sc.T) ≤ val_fld_3224 * (4 * sc.e) :=
      mul_le_mul hκ (by linarith) (by linarith) val_fld_2864.le
    calc (Fintype.card κ : ℝ) * (2 * coreArithmeticDef_620 (sc.τ / 4) sc.T) * (2 * val_fld_3224 ^ 3 + val_fld_3224 ^ 2)
        ≤ val_fld_3224 * (4 * sc.e) * (3 * val_fld_3224 ^ 3) :=
          mul_le_mul a1 (by linarith) (by positivity) (mul_nonneg val_fld_2864.le (by linarith))
      _ ≤ sc.e * (400 * val_fld_3224 ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := h_step_hyp_53286

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760
