module

public import Proofs.AbelianHeights.CorollariesNumberFieldProd90
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.NumberTheory.NumberField.ProductFormula

public section

namespace Corollaries

open IsDedekindDomain NumberField Real Module WeierstrassCurve

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma val_eq_lem_450 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-valPrimeSpectrumDef_6 v x) := by
  rw [valPrimeSpectrumDef_6, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma abelian_heights_iff_lem_142 {x : F} (hx : x ≠ 0) (n : ℕ) :
    DivAt v x n ↔ (n : ℤ) ≤ valPrimeSpectrumDef_6 v x := by
  rw [DivAt, val_eq_lem_450 v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma abelian_heights_eq_lem_2696 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 v (x * y) = valPrimeSpectrumDef_6 v x + valPrimeSpectrumDef_6 v y := by
  simp only [valPrimeSpectrumDef_6, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma abelian_heights_eq_lem_2252 (x : F) (k : ℕ) : valPrimeSpectrumDef_6 v (x ^ k) = k * valPrimeSpectrumDef_6 v x := by
  simp only [valPrimeSpectrumDef_6, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma abelian_heights_eq_lem_2634 (x : F) (k : ℤ) : valPrimeSpectrumDef_6 v (x ^ k) = k * valPrimeSpectrumDef_6 v x := by
  simp only [valPrimeSpectrumDef_6, map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private lemma abelian_heights_eq_lem_2654 (x : F) : valPrimeSpectrumDef_6 v x⁻¹ = -valPrimeSpectrumDef_6 v x := by
  simp only [valPrimeSpectrumDef_6, map_inv₀, WithZero.log_inv]

private lemma abelian_heights_ne_zero_lem_246 (x : F) : valPrimeSpectrumDef_6 v (-x) = valPrimeSpectrumDef_6 v x := by
  simp only [valPrimeSpectrumDef_6, Valuation.map_neg]

private lemma abelian_heights_le_lem_142 (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ valPrimeSpectrumDef_6 v (k : F) := by
  have h : v.valuation F (k : F) ≤ 1 := by
    simpa using v.valuation_le_one (K := F) (k : 𝓞 F)
  rw [val_eq_lem_450 v hk, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma abelian_heights_le_lem_664 : 0 ≤ valPrimeSpectrumDef_6 v (6 : F) := by
  simpa using abelian_heights_le_lem_142 v 6 (by norm_num)

private lemma abelian_heights_le_lem_1014 (k m : ℕ) (h : (k : F) * m = 6 ^ 12) :
    valPrimeSpectrumDef_6 v (k : F) ≤ 12 * valPrimeSpectrumDef_6 v (6 : F) := by
  have core_arithmetic_eq_lem_23628 : (6 : F) ^ 12 ≠ 0 := by norm_num
  rw [← h] at core_arithmetic_eq_lem_23628
  have hk : (k : F) ≠ 0 := left_ne_zero_of_mul core_arithmetic_eq_lem_23628
  have hm : (m : F) ≠ 0 := right_ne_zero_of_mul core_arithmetic_eq_lem_23628
  have e := congrArg (valPrimeSpectrumDef_6 v) h
  rw [abelian_heights_eq_lem_2696 v hk hm, abelian_heights_eq_lem_2252] at e
  have := abelian_heights_le_lem_142 v m hm
  push_cast at e
  linarith

private lemma val_iff_lem_82 (x : F) : DivAt v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAt, Valuation.mem_integer_iff]

private lemma abelian_heights_prop_lem_96 {W : WeierstrassCurve F} (h : IntegralAt v W) :
    DivAt v W.c₄ 0 ∧ DivAt v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [val_iff_lem_82] at h₁ h₂ h₃ h₄ h₆
  rw [val_iff_lem_82, val_iff_lem_82]
  let W₀ : WeierstrassCurve (v.valuation F).integer :=
    ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.Δ.2⟩

private lemma abelian_heights_le_lem_762 {W W' : WeierstrassCurve F} (hW' : IsModelAt v W W')
    (h_step_hyp_55418 : W'.Δ ≠ 0) (h0 : 0 ≤ valPrimeSpectrumDef_6 v W'.Δ) : (minDiscOrd v W : ℤ) ≤ valPrimeSpectrumDef_6 v W'.Δ := by
  have hmem : (valPrimeSpectrumDef_6 v W'.Δ).toNat ∈
      {n : ℕ | ∃ W'', IsModelAt v W W'' ∧ ¬ DivAt v W''.Δ (n + 1)} := by
    refine ⟨W', hW', ?_⟩
    rw [abelian_heights_iff_lem_142 v h_step_hyp_55418]
    omega
  have := Nat.sInf_le hmem
  rw [← minDiscOrd] at this
  omega

end Local


private lemma abelian_heights_prop_lem_442 {K : Type*} [Field K] (W : WeierstrassCurve K) (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {c : K} (hc : c ≠ 0) :
    let C : VariableChange K := ⟨(Units.mk0 c hc)⁻¹, 0, 0, 0⟩
    (C • W).a₁ = 0 ∧ (C • W).a₂ = 0 ∧ (C • W).a₃ = 0 ∧ (C • W).a₄ = c ^ 4 * W.a₄ ∧
      (C • W).a₆ = c ^ 6 * W.a₆ ∧ (C • W).Δ = c ^ 12 * W.Δ := by
  intro C
  simp [C, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_Δ, h₁, h₂, h₃]

section Model

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma abelian_heights_exists_lem_182 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    ∃ W', IsModelAt v W W' ∧ W'.Δ ≠ 0 ∧ 0 ≤ valPrimeSpectrumDef_6 v W'.Δ ∧
      valPrimeSpectrumDef_6 v W'.Δ ≤ 10 + 12 * valPrimeSpectrumDef_6 v (6 : F) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  obtain ⟨C₀, hC₀⟩ := W.exists_variableChange_isShortNF
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have h_step_hyp_49914 : valPrimeSpectrumDef_6 v ϖ = 1 := by simp [valPrimeSpectrumDef_6, hϖ]
  have h_ne_zero_hyp_810 : ((C₀.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h_step_hyp_52592 : (C₀ • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_810) hΔ
  have e₄ : (C₀ • W).c₄ = -48 * (C₀ • W).a₄ := c₄_of_isShortNF (W := C₀ • W)
  have e₆ : (C₀ • W).c₆ = -864 * (C₀ • W).a₆ := c₆_of_isShortNF (W := C₀ • W)
  have h_eq_hyp_5196 : (C₀ • W).Δ = -16 * (4 * (C₀ • W).a₄ ^ 3 + 27 * (C₀ • W).a₆ ^ 2) :=
    Δ_of_isShortNF (W := C₀ • W)
  have f₄ : (C₀ • W).c₄ = ((C₀.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄ := variableChange_c₄ W C₀
  have f₆ : (C₀ • W).c₆ = ((C₀.u⁻¹ : Fˣ) : F) ^ 6 * W.c₆ := variableChange_c₆ W C₀
  obtain ⟨h₁, h₂, h₃⟩ := hC₀
  have hc : ∀ m : ℤ, (ϖ ^ m)⁻¹ ≠ 0 := fun m => inv_ne_zero (zpow_ne_zero m h_ne_zero_hyp_1776)
  have h_step_hyp_52472 : ∀ m : ℤ, valPrimeSpectrumDef_6 v (ϖ ^ m)⁻¹ = -m := by
    intro m
    rw [abelian_heights_eq_lem_2654, abelian_heights_eq_lem_2634, h_step_hyp_49914, mul_one]
  have h_step_hyp_7706 : ∀ m : ℤ, IsModelAt v W
      ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) ↔
      IntegralAt v ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) := by
    intro m
    exact ⟨fun h => h.2, fun h => ⟨⟨_, (mul_smul _ _ _).symm⟩, h⟩⟩
  rcases hj with h4 | core_arithmetic_eq_lem_23628
  · have h_eq_zero_hyp_52 : (C₀ • W).a₄ = 0 := by
      have : (-48 : F) * (C₀ • W).a₄ = 0 := by rw [← e₄, f₄, h4, mul_zero]
      simpa using this
    have h_ne_zero_hyp_1466 : (C₀ • W).a₆ ≠ 0 := by
      intro h
      apply h_step_hyp_52592
      rw [h_eq_hyp_5196, h_eq_zero_hyp_52, h]
      ring
    set m : ℤ := valPrimeSpectrumDef_6 v (C₀ • W).a₆ / 6
    obtain ⟨s₁, s₂, s₃, s₄, s₆, h_step_hyp_28800⟩ := abelian_heights_prop_lem_442 (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have h_ne_zero_hyp_922 : W'.a₆ ≠ 0 := by
      rw [s₆]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) h_ne_zero_hyp_1466
    have core_arithmetic_le_lem_6436 : valPrimeSpectrumDef_6 v W'.a₆ = -6 * m + valPrimeSpectrumDef_6 v (C₀ • W).a₆ := by
      rw [s₆, abelian_heights_eq_lem_2696 v (pow_ne_zero _ (hc m)) h_ne_zero_hyp_1466, abelian_heights_eq_lem_2252, h_step_hyp_52472]
      push_cast
      ring
    have h_step_hyp_43064 : W'.Δ = -(((432 : ℕ) : F) * W'.a₆ ^ 2) := by
      rw [h_step_hyp_28800, s₆, h_eq_hyp_5196, h_eq_zero_hyp_52]
      push_cast
      ring
    have h_step_hyp_55418 : W'.Δ ≠ 0 := by
      rw [h_step_hyp_43064]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ h_ne_zero_hyp_922))
    have h_eq_hyp_5344 : valPrimeSpectrumDef_6 v W'.Δ = valPrimeSpectrumDef_6 v ((432 : ℕ) : F) + 2 * valPrimeSpectrumDef_6 v W'.a₆ := by
      rw [h_step_hyp_43064, abelian_heights_ne_zero_lem_246, abelian_heights_eq_lem_2696 v (by norm_num) (pow_ne_zero _ h_ne_zero_hyp_922),
        abelian_heights_eq_lem_2252]
      push_cast
      ring
    have h_eq_hyp_3338 := abelian_heights_le_lem_1014 v 432 5038848 (by norm_num)
    have h_eq_hyp_1368 := abelian_heights_le_lem_142 v 432 (by norm_num)
    refine ⟨W', (h_step_hyp_7706 m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, h_step_hyp_55418, by omega, by omega⟩
    · rw [s₁]; simp [DivAt]
    · rw [s₂]; simp [DivAt]
    · rw [s₃]; simp [DivAt]
    · rw [s₄, h_eq_zero_hyp_52, mul_zero]; simp [DivAt]
    · rw [abelian_heights_iff_lem_142 v h_ne_zero_hyp_922]
      omega
  · have h_ne_zero_hyp_1466 : (C₀ • W).a₆ = 0 := by
      have : (-864 : F) * (C₀ • W).a₆ = 0 := by rw [← e₆, f₆, core_arithmetic_eq_lem_23628, mul_zero]
      simpa using this
    have h_eq_zero_hyp_52 : (C₀ • W).a₄ ≠ 0 := by
      intro h
      apply h_step_hyp_52592
      rw [h_eq_hyp_5196, h_ne_zero_hyp_1466, h]
      ring
    set m : ℤ := valPrimeSpectrumDef_6 v (C₀ • W).a₄ / 4
    obtain ⟨s₁, s₂, s₃, s₄, s₆, h_step_hyp_28800⟩ := abelian_heights_prop_lem_442 (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have h_eq_hyp_1048 : W'.a₄ ≠ 0 := by
      rw [s₄]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) h_eq_zero_hyp_52
    have core_arithmetic_le_lem_2942 : valPrimeSpectrumDef_6 v W'.a₄ = -4 * m + valPrimeSpectrumDef_6 v (C₀ • W).a₄ := by
      rw [s₄, abelian_heights_eq_lem_2696 v (pow_ne_zero _ (hc m)) h_eq_zero_hyp_52, abelian_heights_eq_lem_2252, h_step_hyp_52472]
      push_cast
      ring
    have h_step_hyp_43064 : W'.Δ = -(((64 : ℕ) : F) * W'.a₄ ^ 3) := by
      rw [h_step_hyp_28800, s₄, h_eq_hyp_5196, h_ne_zero_hyp_1466]
      push_cast
      ring
    have h_step_hyp_55418 : W'.Δ ≠ 0 := by
      rw [h_step_hyp_43064]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ h_eq_hyp_1048))
    have h_eq_hyp_5344 : valPrimeSpectrumDef_6 v W'.Δ = valPrimeSpectrumDef_6 v ((64 : ℕ) : F) + 3 * valPrimeSpectrumDef_6 v W'.a₄ := by
      rw [h_step_hyp_43064, abelian_heights_ne_zero_lem_246, abelian_heights_eq_lem_2696 v (by norm_num) (pow_ne_zero _ h_eq_hyp_1048),
        abelian_heights_eq_lem_2252]
      push_cast
      ring
    have h_eq_hyp_480 := abelian_heights_le_lem_1014 v 64 34012224 (by norm_num)
    have h_eq_hyp_6978 := abelian_heights_le_lem_142 v 64 (by norm_num)
    refine ⟨W', (h_step_hyp_7706 m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, h_step_hyp_55418, by omega, by omega⟩
    · rw [s₁]; simp [DivAt]
    · rw [s₂]; simp [DivAt]
    · rw [s₃]; simp [DivAt]
    · rw [abelian_heights_iff_lem_142 v h_eq_hyp_1048]
      omega
    · rw [s₆, h_ne_zero_hyp_1466, mul_zero]; simp [DivAt]

end Model

section Conductor

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma abelian_heights_eq_lem_3094 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) (h0 : minDiscOrd v W ≠ 0) : condExp v W = 2 := by
  unfold condExp
  split_ifs with h1 h2
  · exact absurd h1 h0
  swap
  · rfl
  exfalso
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hnc⟩ := h2
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rcases hj with h4 | core_arithmetic_eq_lem_23628
  · apply hnc
    rw [variableChange_c₄, h4, mul_zero]
    simp [DivAt]
  · have h_ne_zero_hyp_922 : (C • W).c₆ = 0 := by rw [variableChange_c₆, core_arithmetic_eq_lem_23628, mul_zero]
    have h_step_hyp_55418 : (C • W).Δ ≠ 0 := by
      rw [variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero     _ hu) hΔ
    have h_ne_zero_hyp_108 : (C • W).c₄ ≠ 0 := by
      intro h
      apply hnc
      rw [h]
      simp [DivAt]
    obtain ⟨i₄, h_step_hyp_14238⟩ := abelian_heights_prop_lem_96      v hint
    rw [abelian_heights_iff_lem_142 v h_ne_zero_hyp_108] at            i₄ hnc
    rw [abelian_heights_iff_lem_142 v h_step_hyp_55418] at            h_step_hyp_14238
    have rel : (1728 : F) * (C • W).Δ    = (C • W).c₄ ^ 3 := by
      rw [c_relation, h_ne_zero_hyp_922]
      ring
    have e := congrArg (valPrimeSpectrumDef_6 v) rel
    rw [abelian_heights_eq_lem_2696 v (by norm_num)          h_step_hyp_55418, abelian_heights_eq_lem_2252] at e
    have h_eq_hyp_3158 : 0 ≤ valPrimeSpectrumDef_6 v (1728 : F) := by
      simpa using abelian_heights_le_lem_142                v 1728 (by norm_num)
    have hle := abelian_heights_le_lem_762 v                ⟨⟨C, rfl⟩, hint⟩ h_step_hyp_55418 (by simpa using h_step_hyp_14238)
    push_cast at i₄ hnc h_step_hyp_14238 e
    omega

private lemma abelian_heights_le_lem_1058 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    (minDiscOrd v W : ℤ) ≤ 5 * condExp v W + 12 * valPrimeSpectrumDef_6 v (6 : F) := by
  have core_arithmetic_eq_lem_23628 := abelian_heights_le_lem_664 v
  by_cases h0 : minDiscOrd v W = 0
  · rw [h0]
    push_cast
    omega
  · rw [abelian_heights_eq_lem_3094 v W hΔ hj h0]
    obtain ⟨W', hW', h_step_hyp_55418, hpos, hle⟩ := abelian_heights_exists_lem_182 v W hΔ hj
    have := abelian_heights_le_lem_762 v hW' h_step_hyp_55418 hpos
    push_cast
    omega

end Conductor

section ProductFormula

variable {F : Type} [Field F] [NumberField F]

private lemma abelian_heights_eq_lem_1896 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma fin_place_ideal_norm_eq_of_prime_spectrum_lem_20 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    Real.log ‖FinitePlace.embedding v x‖ =
      -((valPrimeSpectrumDef_6 v x : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) := by
  have core_arithmetic_eq_lem_15176 : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176, NNReal.coe_zpow,
    Real.log_zpow, abelian_heights_eq_lem_1896 core_arithmetic_eq_lem_15176, valPrimeSpectrumDef_6]
  push_cast
  ring

private lemma prime_spectrum_ideal_norm_eq_of_sum_lem :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (valPrimeSpectrumDef_6 v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * Real.log 6 := by
  have core_arithmetic_eq_lem_23628 : (6 : F) ≠ 0 := by norm_num
  have h_eq_hyp_9734 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (valPrimeSpectrumDef_6 v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) =
      fun v => -Real.log ‖FinitePlace.embedding v (6 : F)‖ := by
    funext v
    rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_20 v core_arithmetic_eq_lem_23628, neg_neg]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      |(Algebra.norm ℚ (6 : F) : ℝ)|⁻¹ := by
    have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w (6 : F))
    rw [FinitePlace.prod_eq_inv_abs_norm core_arithmetic_eq_lem_23628] at h
    push_cast at h
    rw [← h]
    exact finprod_congr fun v => FinitePlace.equivHeightOneSpectrum_symm_apply v (6 : F)
  have hnorm : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [h_eq_hyp_9734, finsum_neg_distrib, ← Real.log_finprod fun v =>
    norm_pos_iff.mpr ((map_ne_zero _).mpr core_arithmetic_eq_lem_23628), mvpoly_poly_tot_deg_le_lem_206, hnorm, Real.log_inv, neg_neg]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_pow]

end ProductFormula

theorem prime_spectrum_eq_lem_20 : AbelianHeightsStruct186 := by
  intro F _ _ W hΔ hj
  classical
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set n : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (minDiscOrd v W : ℝ) * L v with hn
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (condExp v W : ℝ) * L v with hf
  set o : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (valPrimeSpectrumDef_6 v (6 : F) : ℝ) * L v with ho
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_le_hyp_4022 : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  have core_arithmetic_eq_zero_lem_46 : ∀ v, 0 ≤ f v := fun v => mul_nonneg (Nat.cast_nonneg _) (h_le_hyp_4022 v)
  have h_le_hyp_1724 : ∀ v, 0 ≤ o v := fun v =>
    mul_nonneg (Int.cast_nonneg (abelian_heights_le_lem_664 v)) (h_le_hyp_4022 v)
  have matrix_linear_exists_lem_288 : ∀ v, n v ≤ 5 * f v + 12 * o v := by
    intro v
    have h := abelian_heights_le_lem_1058 v W hΔ hj
    have h' : (minDiscOrd v W : ℝ) ≤ 5 * (condExp v W : ℝ) + 12 * (valPrimeSpectrumDef_6 v (6 : F) : ℝ) := by
      exact_mod_cast h
    simp only [hn, hf, ho]
    nlinarith [h_le_hyp_4022 v]
  have hO : ∑ᶠ v, o v = finrank ℚ F * Real.log 6 := prime_spectrum_ideal_norm_eq_of_sum_lem
  have h_eq_hyp_1320 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have key : ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := by
    by_cases hfin : (Function.support n).Finite
    · have h_supp_eq_hyp_26 : (Function.support o).Finite := by
        by_contra h
        rw [finsum_of_infinite_support h] at hO
        exact (mul_pos hd h_eq_hyp_1320).ne' hO.symm
      have hsub : Function.support f ⊆ Function.support n := by
        intro v core_arithmetic_eq_lem_15176
        simp only [Function.mem_support, hf, hn, ne_eq, mul_eq_zero, not_or] at core_arithmetic_eq_lem_15176 ⊢
        refine ⟨fun h => core_arithmetic_eq_lem_15176.1 ?_, core_arithmetic_eq_lem_15176.2⟩
        have h0 : minDiscOrd v W = 0 := by exact_mod_cast h
        simp [condExp, h0]
      set s := hfin.toFinset ∪ h_supp_eq_hyp_26.toFinset
      have en : ∑ᶠ v, n v = ∑ v ∈ s, n v :=
        finsum_eq_sum_of_support_subset n (by simp [s])
      have coreArithmeticDef_570 : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
        finsum_eq_sum_of_support_subset f (fun v core_arithmetic_eq_lem_15176 => by simpa [s] using Or.inl (hsub core_arithmetic_eq_lem_15176))
      have sumZmodDef_10 : ∑ᶠ v, o v = ∑ v ∈ s, o v :=
        finsum_eq_sum_of_support_subset o (by simp [s])
      rw [en, coreArithmeticDef_570, ← hO, sumZmodDef_10, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => matrix_linear_exists_lem_288 v
    · rw [finsum_of_infinite_support hfin]
      have := finsum_nonneg core_arithmetic_eq_zero_lem_46
      positivity
  unfold logMinDisc logTameCond
  rw [div_le_iff₀ hd]
  calc ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := key
    _ = (5 * ((∑ᶠ v, f v) / finrank ℚ F) + 12 * Real.log 6) * finrank ℚ F := by
      field_simp

end Corollaries
