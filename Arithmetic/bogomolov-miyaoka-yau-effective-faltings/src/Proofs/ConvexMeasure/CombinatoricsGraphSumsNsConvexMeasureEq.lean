import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.CoreArithmetic.WittSubspaceLawsNs2Done
import Proofs.ArtinGalois.CombinatoricsGraphSumsNsArtinGaloisEq
import Proofs.ArtinGalois.CombinatoricsGraphSumsNsArtinGaloisEqPart3
import Proofs.ConvexMeasure.CombinatoricsGraphSumsNsNormIntegralEq

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2.CombinatoricsGraphSumsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial EffectiveForm
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

theorem convex_measure_eq_lem_5940 {α : Type} [PolynomialRingsNs10 α] {f g : α → ℝ} (hf : ArtinGaloisNs2378 fun a => expDef_4 (f a)) (hg : ArtinGaloisNs2378 fun a => expDef_4 (g a)) :
    ArtinGaloisNs2378 fun a => expDef_4 (min (f a) (g a)) := (hf.mvpoly_poly_eq_lem_28 hg).polynomial_rings_eq_lem_4632 fun a => by
  rcases min_choice (f a) (g a) with h | h <;> rw [h]
  exacts [Nat.le_add_right _ _, Nat.le_add_left _ _]

theorem convex_measure_eq_lem_6686 {α : Type} [PolynomialRingsNs10 α] {f : α → ℝ} {g : α → ℕ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) (h : ∀ a, 1 ≤ f a) :
    ArtinGaloisNs2378 fun a => f a ^ ((g a : ℝ) / 2) := (hf.polynomial_rings_eq_lem_7318 hg).polynomial_rings_eq_of_abs_lem_12 fun a => by
  rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (h a)) _), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (h a) (half_le_self (Nat.cast_nonneg _))

theorem convex_measure_eq_lem_4640 : ArtinGaloisNs2378 fun p : ℕ × ℕ × ℕ × ArtinGaloisNs2132 =>
    expDef_4 (min (2 * p.2.2.2.val / p.2.2.1) (1 / p.1 * (2 / p.2.2.1))) := by
  have h1 := ArtinGaloisNs2378.core_arithmetic_le_lem_772 fun p : ℕ × ℕ × ℕ × ArtinGaloisNs2132 => p.1
  have h2 := ArtinGaloisNs2378.core_arithmetic_le_lem_772 fun p : ℕ × ℕ × ℕ × ArtinGaloisNs2132 => p.2.2.1
  have h3 : ArtinGaloisNs2378 fun p : ℕ × ℕ × ℕ × ArtinGaloisNs2132 => p.2.2.2.val⁻¹ := ArtinGaloisNs2378.core_arithmetic_eq_lem_6826 (by fun_prop)
  have h4 : ArtinGaloisNs2378 fun p : ℕ × ℕ × ℕ × ArtinGaloisNs2132 => (p.1 : ℝ) := by fun_prop
  have h5 : ArtinGaloisNs2378 fun p : ℕ × ℕ × ℕ × ArtinGaloisNs2132 => (p.2.2.1 : ℝ) := by fun_prop
  refine convex_measure_eq_lem_5940 (ArtinGaloisNs2378.core_arithmetic_eq_lem_816 ?_ ?_) (ArtinGaloisNs2378.core_arithmetic_eq_lem_816 ?_ ?_) <;> simp only [div_eq_mul_inv, mul_inv, inv_inv]
  · exact ArtinGaloisNs2378.polynomial_rings_eq_lem_2186 (by fun_prop) h2
  · exact ((ArtinGaloisNs2378.const _).polynomial_rings_eq_lem_2186 h3).polynomial_rings_eq_lem_2186 h5
  · exact ((ArtinGaloisNs2378.const _).polynomial_rings_eq_lem_2186 h1).polynomial_rings_eq_lem_2186 ((ArtinGaloisNs2378.const _).polynomial_rings_eq_lem_2186 h2)
  · exact ((ArtinGaloisNs2378.const _).polynomial_rings_eq_lem_2186 h4).polynomial_rings_eq_lem_2186 ((ArtinGaloisNs2378.const _).polynomial_rings_eq_lem_2186 h5)

theorem convex_measure_eq_lem_824 (hV : Val.CoreArithmeticNs134) (hIP : IsNormExistsPred90) (h_step_hyp_31214 : IsNormIntegralExistsPred4) : IsNormAbsExistsPred16 := by
  obtain ⟨c₁, t₁, hIP⟩ := hIP
  obtain ⟨c₂, t₂, h_step_hyp_31214⟩ := h_step_hyp_31214
  refine ⟨fun p => max (c₁ (p.1, p.2.1, p.2.2.1)) 0 * ((p.1 : ℝ) ^ 2 *
    max (c₂ (expDef_4 (min (2 * p.2.2.2.val / p.2.2.1) (1 / p.1 * (2 / p.2.2.1))))) 0 + 1) ^ ((p.2.2.1 : ℝ) / 2),
    ArtinGaloisNs2378.polynomial_rings_eq_lem_2186 (by fun_prop) (convex_measure_eq_lem_6686 (ArtinGaloisNs2378.polynomial_rings_eq_lem_6698 (ArtinGaloisNs2378.polynomial_rings_eq_lem_2186 (by fun_prop)
      ((t₂.comp convex_measure_eq_lem_4640).exp_eq_lem_86 (.const _))) (.const _)) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)),
    fun N₀ N w δ hδ => ?_⟩
  obtain ⟨A₁, e₁, hA₁⟩ := hIP N₀ N w
  by_cases h_le_hyp_9900 : 0 < w ∧ 0 < N₀
  swap
  · refine ⟨_, rfl, ?_⟩
    intro K _ _ _ X s b hB IsPolyCoeffNatDegLePred6 hN hw
    exfalso
    apply h_le_hyp_9900
    have := hB.two
    exact ⟨hw, by omega⟩
  obtain ⟨hw0, val_fld_4070⟩ := h_le_hyp_9900
  have h_step_hyp_28538 : (0 : ℝ) < w := by exact_mod_cast hw0
  have h_le_hyp_11796 : (0 : ℝ) < N₀ := by exact_mod_cast val_fld_4070
  set d : ℝ := min (2 * δ / w) (1 / N₀ * (2 / w)) with hd
  have core_arithmetic_exists_lem_828 : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨A₂, e₂, hA₂⟩ := h_step_hyp_31214 d core_arithmetic_exists_lem_828
  set A₁' := max A₁ 0 with h_step_hyp_42466
  set A₂' := max A₂ 0 with h_step_hyp_12468
  set B : ℝ := (N₀ : ℝ) ^ 2 * A₂' + 1 with h_step_hyp_21066
  have h_le_hyp_124 : 0 ≤ A₁' := le_max_right _ _
  have h_le_hyp_1908 : 0 ≤ A₂' := le_max_right _ _
  have hB0 : 0 < B := by positivity
  refine ⟨A₁' * B ^ ((w : ℝ) / 2), by rw [h_step_hyp_21066, h_step_hyp_12468, h_step_hyp_42466, e₁, e₂], ?_⟩
  clear e₁ e₂
  intro K _ _ _ X s b hB IsPolyCoeffNatDegLePred6 hN hw σ r R φ hφ h_step_hyp_29500 h_eq_hyp_6110 q hq
  have hfin : FiniteDimensional ArtinGaloisStruct462⟮X.x⟯ K := (hV.coreArithmeticDef_992 ArtinGaloisStruct462 K X s b hB).2.1
  have det_eq_lem_132 := hB.two
  have hrR : r ≤ R := by
    have coeff_ne_zero_of_val_lem : (⟨1, by omega⟩ : Fin s) ≠ ⟨0, by omega⟩ := by simp
    exact (h_eq_hyp_6110.2 ⟨0, by omega⟩ ⟨1, by omega⟩ coeff_ne_zero_of_val_lem).1.trans (h_eq_hyp_6110.2 _ _ coeff_ne_zero_of_val_lem).2
  have hr : 0 < r := h_eq_hyp_6110.1
  have hR : 0 < R := hr.trans_le hrR
  set g : Fin s → ℂ → ℝ := fun i T =>
    min (‖T - σ (b i)‖ / r) (R / ‖T - σ (b i)‖) ^ d / ‖T - σ (b i)‖ ^ 2 with hg
  have hg0 : ∀ i T, 0 ≤ g i T := fun i T => by
    simp only [hg]
    positivity
  set CoreArithmeticNs816 : ℝ := (|(q : ℝ)| * A₁') ^ (2 / w : ℝ) with h_step_hyp_5396
  have h_le_hyp_2980 : 0 ≤ CoreArithmeticNs816 := by positivity
  have matrix_linear_exists_lem_288 : ∀ T : ℂ, ∀ χ : {χ : SmoothCurve.AbelianHeightsNs2 K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : ArtinGaloisStruct462) • φ)‖ₑ ^ (2 / w : ℝ) ≤ ENNReal.ofReal (CoreArithmeticNs816 * ∑ i, g i T) := by
    intro T χ
    have core_arithmetic_eq_lem_15176 : (fun a => ‖χ.1.1 (algebraMap ArtinGaloisStruct462 K a)‖) = fun a => ‖σ a‖ :=
      funext fun a => by rw [← RingHom.comp_apply, χ.1.2]
    obtain ⟨i, hi⟩ := hA₁ K X s b hB IsPolyCoeffNatDegLePred6 hN hw χ.1.1 r R φ hφ (core_arithmetic_eq_lem_15176 ▸ h_step_hyp_29500) (core_arithmetic_eq_lem_15176 ▸ h_eq_hyp_6110)
    have hρ : ‖χ.1.1 (X.x - algebraMap ArtinGaloisStruct462 K (b i))‖ = ‖T - σ (b i)‖ := by
      rw [map_sub, χ.2, ← RingHom.comp_apply, χ.1.2]
    obtain ⟨h_lt_hyp_894, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := hi _ rfl
    rw [hρ] at h_lt_hyp_894 supp_coeff_le_of_mvpoly_poly_lem_80
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ‖χ.1.1 ((q : ArtinGaloisStruct462) • φ)‖ = |(q : ℝ)| * ‖χ.1.1 φ‖ := by
      rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, χ.1.2, norm_mul, map_ratCast]
      simp
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]
    calc (|(q : ℝ)| * ‖χ.1.1 φ‖) ^ (2 / w : ℝ) ≤ CoreArithmeticNs816 * g i T := by
          have hbd' := supp_coeff_le_of_mvpoly_poly_lem_80.trans (mul_le_mul_of_nonneg_right (le_max_left A₁ 0)
            (by positivity))
          exact ConvexMeasureNs1114.IsConvexMeasureExistsPred2 hw (norm_nonneg _) h_lt_hyp_894 hr hR h_le_hyp_124 (abs_nonneg _)
            core_arithmetic_exists_lem_828.le (min_le_right _ _) hbd'
      _ ≤ CoreArithmeticNs816 * ∑ j, g j T := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hg0 j T) (Finset.mem_univ i)) h_le_hyp_2980
  have h_le_hyp_9762 : deg_ne_lem X ≤ N₀ := by omega
  have h_card_hyp_132 : ∀ T : ℂ, (∑' χ : {χ : SmoothCurve.AbelianHeightsNs2 K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : ArtinGaloisStruct462) • φ)‖ₑ ^ (2 / w : ℝ)) ≤
        (N₀ : ENNReal) * ENNReal.ofReal (CoreArithmeticNs816 * ∑ i, g i T) := by
    intro T
    calc _ ≤ ∑' _ : {χ : SmoothCurve.AbelianHeightsNs2 K σ // χ.1 X.x = T},
          ENNReal.ofReal (CoreArithmeticNs816 * ∑ i, g i T) := ENNReal.tsum_le_tsum (matrix_linear_exists_lem_288 T)
      _ = _ := ENNReal.tsum_const _
      _ ≤ _ := by
          gcongr
          have h1 := ConvexMeasureNs1114.card_le_of_matrix_lem_2 σ X.x T
          have h2 : (finrank ArtinGaloisStruct462⟮X.x⟯ K : ℕ∞) ≤ N₀ := by exact_mod_cast h_le_hyp_9762
          exact_mod_cast h1.trans h2
  have hG : ∀ T, ENNReal.ofReal (CoreArithmeticNs816 * ∑ i, g i T) =
      ENNReal.ofReal CoreArithmeticNs816 * ∑ i, ENNReal.ofReal (g i T) := fun T => by
    rw [ENNReal.ofReal_mul h_le_hyp_2980, ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 i T)]
  have measurable_exp_eq_of_cont_lem_2 : ∀ i, Measurable fun T : ℂ => ENNReal.ofReal (g i T) := fun i => by
    simp only [hg]
    fun_prop
  have h_eq_hyp_6764 : (N₀ : ℝ) * CoreArithmeticNs816 * (s * (A₂' * (R / r) ^ d)) ≤ 1 := by
    have hsN : (s : ℝ) ≤ N₀ := by exact_mod_cast (show s ≤ N₀ by omega)
    have h_step_hyp_38272 : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
    have polynomial_rings_eq_lem_1442 : 0 ≤ |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) := by positivity
    have deriv_coeff_nat_deg_le_lem_6 := Real.rpow_le_one polynomial_rings_eq_lem_1442 hq (show (0 : ℝ) ≤ 2 / w by positivity)
    have hsplit : (|(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ)) ^ (2 / w : ℝ) =
        CoreArithmeticNs816 * B * (R / r) ^ (δ * (2 / w)) := by
      have hw' : (w : ℝ) / 2 * (2 / w) = 1 := by field_simp
      rw [show |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) =
          (|(q : ℝ)| * A₁') * B ^ ((w : ℝ) / 2) * (R / r) ^ δ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hB0.le, hw', Real.rpow_one, ← Real.rpow_mul (by positivity)]
    have h_le_hyp_7622 : (R / r) ^ d ≤ (R / r) ^ (δ * (2 / w)) := by
      apply Real.rpow_le_rpow_of_exponent_le h_step_hyp_38272
      calc d ≤ 2 * δ / w := min_le_left _ _
        _ = δ * (2 / w) := by ring
    calc (N₀ : ℝ) * CoreArithmeticNs816 * (s * (A₂' * (R / r) ^ d))
        ≤ (N₀ : ℝ) * CoreArithmeticNs816 * (N₀ * (A₂' * (R / r) ^ d)) := by gcongr
      _ = CoreArithmeticNs816 * ((N₀ : ℝ) ^ 2 * A₂') * (R / r) ^ d := by ring
      _ ≤ CoreArithmeticNs816 * B * (R / r) ^ (δ * (2 / w)) := by
          gcongr
          simp only [h_step_hyp_21066]
          linarith
      _ ≤ 1 := hsplit ▸ deriv_coeff_nat_deg_le_lem_6
  unfold SmoothCurve.IsNormSumIntegralEqPred
  calc ∫⁻ T : ℂ, ∑' χ : {χ : SmoothCurve.AbelianHeightsNs2 K σ // χ.1 X.x = T},
          ‖χ.1.1 ((q : ArtinGaloisStruct462) • φ)‖ₑ ^ (2 / w : ℝ)
      ≤ ∫⁻ T : ℂ, (N₀ : ENNReal) * ENNReal.ofReal (CoreArithmeticNs816 * ∑ i, g i T) :=
        MeasureTheory.lintegral_mono h_card_hyp_132
    _ = (N₀ : ENNReal) * ENNReal.ofReal CoreArithmeticNs816 * ∑ i, ∫⁻ T : ℂ, ENNReal.ofReal (g i T) := by
        simp_rw [hG, ← mul_assoc]
        rw [MeasureTheory.lintegral_const_mul' _ _ (by finiteness),
          MeasureTheory.lintegral_finsetSum _ (fun i _ => measurable_exp_eq_of_cont_lem_2 i)]
    _ ≤ (N₀ : ENNReal) * ENNReal.ofReal CoreArithmeticNs816 * ∑ _i : Fin s, ENNReal.ofReal (A₂' * (R / r) ^ d) := by
        gcongr with i
        exact (hA₂ (σ (b i)) r R hr hrR).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    _ = ENNReal.ofReal ((N₀ : ℝ) * CoreArithmeticNs816 * (s * (A₂' * (R / r) ^ d))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (N₀ : ℝ) * CoreArithmeticNs816) (by positivity),
          ENNReal.ofReal_mul (p := (N₀ : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := (s : ℝ)) (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h_eq_hyp_6764
    _ = 1 := ENNReal.ofReal_one

end Arithmetic2.Parshin.WittSubspaceLawsNs2.CombinatoricsGraphSumsNs2

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceLawsNs2

theorem convex_measure_eq_lem_3248 : IsWittSubspaceEqPred230 := fun g =>
  CombinatoricsGraphSumsNs2.convex_measure_eq_lem_824 g.val (CombinatoricsGraphSumsNs2.artin_galois_eq_lem_8828 g.val (CombinatoricsGraphSumsNs2.artin_galois_eq_lem_6210 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val artin_galois_eq_lem_1092) (ArtinGaloisNs856 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val) artin_galois_lt_lem_200)
    CombinatoricsGraphSumsNs2.norm_integral_eq_lem_18

end Arithmetic2.EffectiveForm
