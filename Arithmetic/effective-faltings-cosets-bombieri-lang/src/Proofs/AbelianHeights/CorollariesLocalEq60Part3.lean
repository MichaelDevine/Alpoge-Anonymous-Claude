module
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90
import Proofs.WittSubspace.CoreArithmeticNs174LogHeightFinrank
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma val_eq_lem_60 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-valPrimeSpectrumDef_6 v x) := by
  rw [valPrimeSpectrumDef_6, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma abelian_heights_iff_lem_12 {x : F} (hx : x ≠ 0) (n : ℕ) : DivAt v x n ↔ (n : ℤ) ≤ valPrimeSpectrumDef_6 v x := by
  rw [DivAt, val_eq_lem_60 v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma abelian_heights_eq_lem_828 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 v (x * y) = valPrimeSpectrumDef_6 v x + valPrimeSpectrumDef_6 v y := by
  simp only [valPrimeSpectrumDef_6, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma val_iff_lem_470 (x : F) (k : ℕ) : valPrimeSpectrumDef_6 v (x ^ k) = k * valPrimeSpectrumDef_6 v x := by
  simp only [valPrimeSpectrumDef_6, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma val_iff_lem_382 (x : F) : valPrimeSpectrumDef_6 v x⁻¹ = -valPrimeSpectrumDef_6 v x := by
  simp only [valPrimeSpectrumDef_6, map_inv₀, WithZero.log_inv]

private lemma val_iff_lem_6 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ valPrimeSpectrumDef_6 v x = 0 := by
  rw [val_eq_lem_60 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma abelian_heights_ne_zero_lem_358 {x : F} (n : ℕ) (h : x ≠ 0 → (n : ℤ) ≤ valPrimeSpectrumDef_6 v x) : DivAt v x n := by
  by_cases hx : x = 0
  · simp [DivAt, hx]
  · exact (abelian_heights_iff_lem_12 v hx n).2 (h hx)

private lemma abelian_heights_ne_zero_lem_106 {x : F} (hx : x ≠ 0) (h : DivAt v x 0) : 0 ≤ valPrimeSpectrumDef_6 v x := by
  simpa using (abelian_heights_iff_lem_12 v hx 0).1 h

private lemma abelian_heights_le_lem_142 (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ valPrimeSpectrumDef_6 v (k : F) := by
  refine abelian_heights_ne_zero_lem_106 v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAt] using h

private lemma val_iff_lem_200 (x : F) : DivAt v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAt, Valuation.mem_integer_iff]

private lemma abelian_heights_prop_lem_190 {W : WeierstrassCurve F} (h : IntegralAt v W) :
    DivAt v W.c₄ 0 ∧ DivAt v W.c₆ 0 ∧ DivAt v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [val_iff_lem_200] at h₁ h₂ h₃ h₄ h₆
  rw [val_iff_lem_200, val_iff_lem_200, val_iff_lem_200]
  let W₀ : WeierstrassCurve (v.valuation F).integer := ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.c₆.2, W₀.Δ.2⟩

private lemma abelian_heights_le_lem_66 : 0 ≤ valPrimeSpectrumDef_6 v (1728 : F) ∧ valPrimeSpectrumDef_6 v (1728 : F) ≤ 6 * valPrimeSpectrumDef_6 v (6 : F) := by
  have h_eq_hyp_3496 := abelian_heights_le_lem_142 v 27 (by norm_num)
  have h1728 := abelian_heights_le_lem_142 v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (valPrimeSpectrumDef_6 v) h
  rw [abelian_heights_eq_lem_828 v (by norm_num) (by norm_num), val_iff_lem_470] at h'
  push_cast at h_eq_hyp_3496 h1728 h'
  constructor <;> omega

private lemma abelian_heights_exists_lem_34 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have h_step_hyp_49914 : valPrimeSpectrumDef_6 v ϖ = 1 := by simp [valPrimeSpectrumDef_6, hϖ]
  set N : ℕ := (valPrimeSpectrumDef_6 v W.a₁).natAbs + (valPrimeSpectrumDef_6 v W.a₂).natAbs + (valPrimeSpectrumDef_6 v W.a₃).natAbs +
    (valPrimeSpectrumDef_6 v W.a₄).natAbs + (valPrimeSpectrumDef_6 v W.a₆).natAbs
  have hc : ϖ ^ N ≠ 0 := pow_ne_zero _ h_ne_zero_hyp_1776
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ valPrimeSpectrumDef_6 v y → DivAt v ((ϖ ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [DivAt, hy0]
    rw [abelian_heights_iff_lem_12 v (mul_ne_zero (pow_ne_zero _ hc) hy0), abelian_heights_eq_lem_828 v (pow_ne_zero _ hc) hy0,
      val_iff_lem_470, val_iff_lem_470, h_step_hyp_49914]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have h_eq_hyp_7768 : ((C.u⁻¹ : Fˣ) : F) = ϖ ^ N := by simp [C]
  refine ⟨(valPrimeSpectrumDef_6 v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [WeierstrassCurve.variableChange_a₁, h_eq_hyp_7768, C] using key 1 W.a₁ le_rfl (by omega)
    · simpa [WeierstrassCurve.variableChange_a₂, h_eq_hyp_7768, C] using key 2 W.a₂ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₃, h_eq_hyp_7768, C] using key 3 W.a₃ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₄, h_eq_hyp_7768, C] using key 4 W.a₄ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₆, h_eq_hyp_7768, C] using key 6 W.a₆ (by norm_num) (by omega)
  · have h_step_hyp_55418 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [abelian_heights_iff_lem_12 v h_step_hyp_55418]
    omega

private lemma abelian_heights_le_lem_256 {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_ne_zero_hyp_1800 : W.c₆ ≠ 0) (hW' : IsModelAt v W W') (artin_galois_exists_of_submodule_matrix_lem : ¬ DivAt v W'.Δ (minDiscOrd v W + 1)) :
    0 ≤ primeSpectrumPrimeSpectrumDef_2 v W ∧ 0 ≤ primeSpectrumPrimeSpectrumDef_16 v W := by
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h_step_hyp_55418 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have h_ne_zero_hyp_108 : (C • W).c₄ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ hu) hc₄
  have h_ne_zero_hyp_1064 : (C • W).c₆ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₆]
    exact mul_ne_zero (pow_ne_zero _ hu) h_ne_zero_hyp_1800
  obtain ⟨i₄, i₆, h_step_hyp_14238⟩ := abelian_heights_prop_lem_190 v hint
  have h_eq_hyp_6526 := abelian_heights_ne_zero_lem_106 v h_ne_zero_hyp_108 i₄
  have h_eq_hyp_2130 := abelian_heights_ne_zero_lem_106 v h_ne_zero_hyp_1064 i₆
  have h_eq_hyp_5344 := abelian_heights_ne_zero_lem_106 v h_step_hyp_55418 h_step_hyp_14238
  have hle : valPrimeSpectrumDef_6 v (C • W).Δ ≤ minDiscOrd v W := by
    rw [abelian_heights_iff_lem_12 v h_step_hyp_55418] at artin_galois_exists_of_submodule_matrix_lem
    push_cast at artin_galois_exists_of_submodule_matrix_lem
    omega
  have IsSumExistsPred28 : (minDiscOrd v W : ℤ) ≤ valPrimeSpectrumDef_6 v (C • W).Δ := by
    have hmem : (valPrimeSpectrumDef_6 v (C • W).Δ).toNat ∈
        {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)} := by
      refine ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
      rw [abelian_heights_iff_lem_12 v h_step_hyp_55418]
      omega
    have := Nat.sInf_le hmem
    rw [← minDiscOrd] at this
    omega
  have h_eq_hyp_5196 := congrArg (valPrimeSpectrumDef_6 v) (WeierstrassCurve.variableChange_Δ W C)
  have e₄ := congrArg (valPrimeSpectrumDef_6 v) (WeierstrassCurve.variableChange_c₄ W C)
  have e₆ := congrArg (valPrimeSpectrumDef_6 v) (WeierstrassCurve.variableChange_c₆ W C)
  rw [abelian_heights_eq_lem_828 v (pow_ne_zero _ hu) hΔ, val_iff_lem_470] at h_eq_hyp_5196
  rw [abelian_heights_eq_lem_828 v (pow_ne_zero _ hu) hc₄, val_iff_lem_470] at e₄
  rw [abelian_heights_eq_lem_828 v (pow_ne_zero _ hu) h_ne_zero_hyp_1800, val_iff_lem_470] at e₆
  push_cast at h_eq_hyp_5196 e₄ e₆
  have hs : primeSpectrumPrimeSpectrumDef_12 v W = -valPrimeSpectrumDef_6 v ((C.u : F))⁻¹ := by
    unfold primeSpectrumPrimeSpectrumDef_12
    omega
  simp only [primeSpectrumPrimeSpectrumDef_2, primeSpectrumPrimeSpectrumDef_16, hs]
  exact ⟨by omega, by omega⟩

private lemma abelian_heights_le_lem_898 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_ne_zero_hyp_1800 : W.c₆ ≠ 0) : 0 ≤ primeSpectrumDef_28 v W := by
  obtain ⟨W₀, h_step_hyp_49882, artin_galois_exists_of_submodule_matrix_lem⟩ : ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) :=
    Nat.sInf_mem (abelian_heights_exists_lem_34 v W hΔ)
  obtain ⟨ha0, polynomial_rings_eq_lem_496⟩ := abelian_heights_le_lem_256 v hΔ hc₄ h_ne_zero_hyp_1800 h_step_hyp_49882 artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨convexMeasureDef_642, -⟩ := abelian_heights_le_lem_66 v
  unfold primeSpectrumDef_28
  omega

private lemma abelian_heights_eq_lem_2200 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    jInv W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ ∧
      jInv W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨by rw [jInv]; ring, ?_⟩
  rw [jInv]
  field_simp
  linear_combination -W.c_relation

private lemma abelian_heights_ne_zero_lem_162 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_ne_zero_hyp_1800 : W.c₆ ≠ 0) : jInv W / 1728 ≠ 0 ∧ jInv W / 1728 - 1 ≠ 0 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := abelian_heights_eq_lem_2200 hΔ
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  · rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1800) (inv_ne_zero hΔ)) (inv_ne_zero h1728)

private lemma abelian_heights_eq_lem_146 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_ne_zero_hyp_1800 : W.c₆ ≠ 0) :
    valPrimeSpectrumDef_6 v (jInv W / 1728) = 3 * valPrimeSpectrumDef_6 v W.c₄ - valPrimeSpectrumDef_6 v W.Δ - valPrimeSpectrumDef_6 v (1728 : F) ∧
      valPrimeSpectrumDef_6 v (jInv W / 1728 - 1) = 2 * valPrimeSpectrumDef_6 v W.c₆ - valPrimeSpectrumDef_6 v W.Δ - valPrimeSpectrumDef_6 v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := abelian_heights_eq_lem_2200 hΔ
  refine ⟨?_, ?_⟩
  · rw [hx, abelian_heights_eq_lem_828 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      abelian_heights_eq_lem_828 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), val_iff_lem_470, val_iff_lem_382, val_iff_lem_382]
    push_cast
    ring
  · rw [hx1, abelian_heights_eq_lem_828 v (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1800) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      abelian_heights_eq_lem_828 v (pow_ne_zero _ h_ne_zero_hyp_1800) (inv_ne_zero hΔ), val_iff_lem_470, val_iff_lem_382, val_iff_lem_382]
    push_cast
    ring

private lemma val_eq_zero_lem_22 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_ne_zero_hyp_1800 : W.c₆ ≠ 0)
    (core_arithmetic_eq_lem_15176 : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], x ≠ 0 → valPrimeSpectrumDef_6 v x = 0) :
    minDiscOrd v W = 0 ∧ condExp v W = 0 ∧ primeSpectrumPrimeSpectrumDef_2 v W = 0 ∧ primeSpectrumPrimeSpectrumDef_16 v W = 0 ∧
      primeSpectrumDef_28 v W = 0 ∧ valPrimeSpectrumDef_6 v (6 : F) = 0 ∧ v.valuation F (jInv W / 1728) = 1 ∧
      v.valuation F (jInv W / 1728 - 1) = 1 := by
  have hint : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], DivAt v x 0 :=
    fun x hx => abelian_heights_ne_zero_lem_358 v 0 fun h0 => by rw [core_arithmetic_eq_lem_15176 x hx h0]; simp
  have hW : IsModelAt v W W :=
    ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp), hint _ (by simp), hint _ (by simp),
      hint _ (by simp), hint _ (by simp)⟩
  have h_eq_hyp_5344 := core_arithmetic_eq_lem_15176 _ (by simp) hΔ
  have h_eq_hyp_6526 := core_arithmetic_eq_lem_15176 _ (by simp) hc₄
  have h_eq_hyp_2130 := core_arithmetic_eq_lem_15176 _ (by simp) h_ne_zero_hyp_1800
  have core_arithmetic_le_lem_6436 := core_arithmetic_eq_lem_15176 _ (by simp) (by norm_num : (6 : F) ≠ 0)
  have artin_galois_exists_of_submodule_matrix_lem : minDiscOrd v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨W, hW, ?_⟩)
    rw [abelian_heights_iff_lem_12 v hΔ, h_eq_hyp_5344]
    norm_num
  obtain ⟨convexMeasureDef_642, core_arithmetic_le_lem_4034⟩ := abelian_heights_le_lem_66 v
  have hs : primeSpectrumPrimeSpectrumDef_12 v W = 0 := by simp [primeSpectrumPrimeSpectrumDef_12, h_eq_hyp_5344, artin_galois_exists_of_submodule_matrix_lem]
  obtain ⟨hx0, h_ne_zero_hyp_1438⟩ := abelian_heights_ne_zero_lem_162 hΔ hc₄ h_ne_zero_hyp_1800
  obtain ⟨h_step_hyp_9448, h_step_hyp_7598⟩ := abelian_heights_eq_lem_146 v hΔ hc₄ h_ne_zero_hyp_1800
  refine ⟨artin_galois_exists_of_submodule_matrix_lem, by simp [condExp, artin_galois_exists_of_submodule_matrix_lem], by simp [primeSpectrumPrimeSpectrumDef_2, h_eq_hyp_6526, hs],
    by simp [primeSpectrumPrimeSpectrumDef_16, h_eq_hyp_2130, hs], ?_, core_arithmetic_le_lem_6436, ?_, ?_⟩
  · simp only [primeSpectrumDef_28, primeSpectrumPrimeSpectrumDef_2, primeSpectrumPrimeSpectrumDef_16, h_eq_hyp_6526, h_eq_hyp_2130, hs, artin_galois_exists_of_submodule_matrix_lem]
    omega
  · rw [val_iff_lem_6 v hx0, h_step_hyp_9448]
    omega
  · rw [val_iff_lem_6 v h_ne_zero_hyp_1438, h_step_hyp_7598]
    omega

end Local

section Sums

variable {F : Type} [Field F] [NumberField F]

private lemma abelian_heights_eq_lem_4 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma fin_place_ideal_norm_eq_of_prime_spectrum_lem_18 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((valPrimeSpectrumDef_6 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
  have core_arithmetic_eq_lem_15176 : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176, NNReal.coe_zpow,
    Real.log_zpow, abelian_heights_eq_lem_4 core_arithmetic_eq_lem_15176, valPrimeSpectrumDef_6]
  push_cast
  ring

private lemma prime_spectrum_fin_place_norm_eq_lem {x : F} (hx : x ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v x‖ =
        |(Algebra.norm ℚ x : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖) =
      (fun w : FinitePlace F => w x) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v x).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w x)
    rw [FinitePlace.prod_eq_inv_abs_norm hx] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma prime_spectrum_ideal_norm_ideal_eq_lem_14 {x : F} (hx : x ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (valPrimeSpectrumDef_6 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (valPrimeSpectrumDef_6 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        log |(Algebra.norm ℚ x : ℝ)| := by
  obtain ⟨hfin, mvpoly_poly_tot_deg_le_lem_206⟩ := prime_spectrum_fin_place_norm_eq_lem hx
  have h_eq_hyp_9734 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (valPrimeSpectrumDef_6 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) =
      fun v => -log ‖FinitePlace.embedding v x‖ := by
    funext v
    rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_18 v hx, neg_neg]
  rw [h_eq_hyp_9734]
  refine ⟨hfin.subset fun v core_arithmetic_eq_lem_15176 => ?_, ?_⟩
  · intro h1
    apply core_arithmetic_eq_lem_15176
    simp [show ‖FinitePlace.embedding v x‖ = 1 from h1]
  · rw [finsum_neg_distrib,
      ← Real.log_finprod fun v => norm_pos_iff.mpr ((map_ne_zero _).mpr hx), mvpoly_poly_tot_deg_le_lem_206, Real.log_inv,
      neg_neg]

private lemma prime_spectrum_ideal_norm_ideal_eq_lem_2 (n : ℕ) (hn : n ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (valPrimeSpectrumDef_6 v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (valPrimeSpectrumDef_6 v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        finrank ℚ F * log n := by
  have hx : (n : F) ≠ 0 := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := prime_spectrum_ideal_norm_ideal_eq_lem_14 hx
  refine ⟨h1, ?_⟩
  rw [h2]
  have hN : Algebra.norm ℚ (n : F) = (n : ℚ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
  rw [hN]
  push_cast
  rw [abs_pow, abs_of_nonneg (Nat.cast_nonneg _), Real.log_pow]

private lemma prime_spectrum_abs_ne_zero_lem (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | x ≠ 0 ∧ valPrimeSpectrumDef_6 v x ≠ 0}.Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine (prime_spectrum_ideal_norm_ideal_eq_lem_14 hx).1.subset fun v core_arithmetic_eq_lem_15176 => ?_
    simp only [Function.mem_support]
    exact mul_ne_zero (by exact_mod_cast core_arithmetic_eq_lem_15176.2)
      (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)).ne'

private lemma prime_spectrum_abs_exists_lem_2 (l : List F) :
    {v : HeightOneSpectrum (𝓞 F) | ∃ x ∈ l, x ≠ 0 ∧ valPrimeSpectrumDef_6 v x ≠ 0}.Finite := by
  refine ((List.finite_toSet l).biUnion fun x _ => prime_spectrum_abs_ne_zero_lem x).subset ?_
  rintro v ⟨x, hx, h⟩
  exact Set.mem_biUnion hx h

omit [NumberField F] in
private lemma sum_mem_of_prime_spectrum_lem_8 {f : HeightOneSpectrum (𝓞 F) → ℝ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (h : ∀ v ∉ S, f v = 0) :
    ∑ᶠ v, f v = ∑ v ∈ S, f v :=
  finsum_eq_sum_of_support_subset f fun v core_arithmetic_eq_lem_15176 => by
    by_contra hS
    exact core_arithmetic_eq_lem_15176 (h v hS)

open scoped Classical in
private lemma prime_spectrum_ideal_norm_ne_of_finrank_sum_lem (x : F) :
    logarithmicRadical x * finrank ℚ F = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [logarithmicRadical, div_mul_cancel₀ _ hd]
  congr 1
  funext v
  exact finsum_eq_if

private lemma abelian_heights_ne_zero_lem_156 : logarithmicRadical (-1 : F) ≤ log 2 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hfin, hsum⟩ := prime_spectrum_ideal_norm_ideal_eq_lem_2 (F := F) 2 (by norm_num)
  simp only [Nat.cast_ofNat] at hfin hsum
  have h2 : (2 : F) ≠ 0 := by norm_num
  have matrix_linear_exists_lem_288 : ∀ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
        (valPrimeSpectrumDef_6 v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ∧
      ((if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≠ 0 →
        (valPrimeSpectrumDef_6 v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0) := by
    intro v
    have hL : 0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
      Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
    have polynomial_rings_le_lem_1078 := abelian_heights_le_lem_142 v 2 (by norm_num)
    simp only [Nat.cast_ofNat] at polynomial_rings_le_lem_1078
    have hm : (-1 - 1 : F) = -2 := by norm_num
    have hiff : (v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1) ↔
        valPrimeSpectrumDef_6 v (2 : F) ≠ 0 := by
      rw [hm, Valuation.map_neg, Valuation.map_neg, map_one]
      simp only [ne_eq, not_true_eq_false, false_or, val_iff_lem_6 v h2]
    simp only [hiff]
    split_ifs with hc
    · have : (1 : ℝ) ≤ valPrimeSpectrumDef_6 v (2 : F) := by exact_mod_cast (by omega : (1 : ℤ) ≤ _)
      exact ⟨by nlinarith, fun _ => mul_ne_zero (by positivity) hL.ne'⟩
    · exact ⟨mul_nonneg (by exact_mod_cast polynomial_rings_le_lem_1078) hL.le, fun h => absurd rfl h⟩
  have hle := finsum_le_finsum (hfin.subset fun v core_arithmetic_eq_lem_15176 => (matrix_linear_exists_lem_288 v).2 core_arithmetic_eq_lem_15176) hfin fun v => (matrix_linear_exists_lem_288 v).1
  rw [hsum, ← prime_spectrum_ideal_norm_ne_of_finrank_sum_lem] at hle
  rw [mul_comm (finrank ℚ F : ℝ)] at hle
  exact le_of_mul_le_mul_right hle hd

private lemma prime_spectrum_ideal_norm_ideal_le_lem_40 (h_ne_zero_hyp_538 : PrimeSpectrumValStruct20) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0) (h_ne_zero_hyp_1800 : W.c₆ ≠ 0) :
    logarithmicRadical (jInv W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumPrimeSpectrumDef_16 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        logTameCond W + 4 * log 6 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set S := (prime_spectrum_abs_exists_lem_2
    [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)]).toFinset with hS
  have hout : ∀ v ∉ S, ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)],
      x ≠ 0 → valPrimeSpectrumDef_6 v x = 0 := by
    intro v core_arithmetic_eq_lem_15176 x hx h0
    rw [hS, Set.Finite.mem_toFinset] at core_arithmetic_eq_lem_15176
    by_contra h
    exact core_arithmetic_eq_lem_15176 ⟨x, hx, h0, h⟩
  have z := fun v core_arithmetic_eq_lem_15176 => val_eq_zero_lem_22 v hΔ hc₄ h_ne_zero_hyp_1800 (hout v core_arithmetic_eq_lem_15176)
  have core_arithmetic_eq_lem_18972 : ((6 : ℕ) : F) = 6 := by norm_num
  have core_arithmetic_eq_lem_5898 := (prime_spectrum_ideal_norm_ideal_eq_lem_2 (F := F) 6 (by norm_num)).2
  rw [core_arithmetic_eq_lem_18972] at core_arithmetic_eq_lem_5898
  rw [sum_mem_of_prime_spectrum_lem_8 S fun v core_arithmetic_eq_lem_15176 => by simp [(z v core_arithmetic_eq_lem_15176).2.2.2.2.2.1]] at core_arithmetic_eq_lem_5898
  have matrixLinearDef_1608 := prime_spectrum_ideal_norm_ne_of_finrank_sum_lem (jInv W / 1728)
  rw [sum_mem_of_prime_spectrum_lem_8 S fun v core_arithmetic_eq_lem_15176 => by simp [(z v core_arithmetic_eq_lem_15176).2.2.2.2.2.2]] at matrixLinearDef_1608
  rw [sum_mem_of_prime_spectrum_lem_8 S fun v core_arithmetic_eq_lem_15176 => by simp [(z v core_arithmetic_eq_lem_15176).2.2.2.2.1],
    sum_mem_of_prime_spectrum_lem_8 S fun v core_arithmetic_eq_lem_15176 => by simp [(z v core_arithmetic_eq_lem_15176).2.2.1],
    sum_mem_of_prime_spectrum_lem_8 S fun v core_arithmetic_eq_lem_15176 => by simp [(z v core_arithmetic_eq_lem_15176).2.2.2.1], logTameCond,
    sum_mem_of_prime_spectrum_lem_8 S fun v core_arithmetic_eq_lem_15176 => by simp [(z v core_arithmetic_eq_lem_15176).2.1]]
  have matrix_linear_exists_lem_288 : ∀ v ∈ S,
      (if v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (primeSpectrumPrimeSpectrumDef_16 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        4 * ((valPrimeSpectrumDef_6 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
    intro v _
    have hL : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    have h := h_ne_zero_hyp_538 F v W hΔ hc₄ h_ne_zero_hyp_1800
    split_ifs at h ⊢ with hc
    · have h' : (primeSpectrumDef_28 v W : ℝ) + 1 ≤
          primeSpectrumPrimeSpectrumDef_2 v W + primeSpectrumPrimeSpectrumDef_16 v W + (condExp v W : ℝ) + 4 * valPrimeSpectrumDef_6 v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (primeSpectrumDef_28 v W : ℝ) + 0 ≤
          primeSpectrumPrimeSpectrumDef_2 v W + primeSpectrumPrimeSpectrumDef_16 v W + (condExp v W : ℝ) + 4 * valPrimeSpectrumDef_6 v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum matrix_linear_exists_lem_288
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← matrixLinearDef_1608, core_arithmetic_eq_lem_5898] at hsum
  refine le_of_mul_le_mul_right ?_ hd
  simp only [add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma prime_spectrum_ideal_norm_ideal_le_lem_26 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_ne_zero_hyp_1800 : W.c₆ ≠ 0) :
    0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F :=
  div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast abelian_heights_le_lem_898 v hΔ hc₄ h_ne_zero_hyp_1800)
    (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

end Sums

section Heights

variable {F : Type} [Field F] [NumberField F]

private lemma finrank_le_lem_212 : ht (1728 : F) ≤ log 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Arithmetic2.V.CoreArithmeticNs174.log_height_finrank_log_le_lem_24 F 1728 (by norm_num)
  push_cast at h
  rw [ht, div_le_iff₀ hd]
  linarith

private lemma abelian_heights_le_lem_730 (W : WeierstrassCurve F) :
    ht (jInv W) - log 1728 ≤ ht (jInv W / 1728) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hj : jInv W = jInv W / 1728 * 1728 := (div_mul_cancel₀ _ (by norm_num)).symm
  have h := Height.logHeight₁_mul_le (jInv W / 1728) (1728 : F)
  rw [← hj] at h
  have h1728 := finrank_le_lem_212 (F := F)
  simp only [ht] at h1728 ⊢
  rw [div_le_iff₀ hd] at h1728
  rw [sub_le_iff_le_add, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end Heights

private lemma abelian_heights_le_lem_1036 : log 2 + 8 * log 6 ≤ 16 := by
  have h : log 2 + 8 * log 6 = log (2 * 6 ^ 8) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h, Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hp : (2.7 : ℝ) ^ 16 ≤ exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) he 16
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp ⊢
  linarith

theorem abelian_heights_le_lem_116 : IsAbelianHeightsLtPred38 := by
  intro d ε C hε h_le_hyp_15370 h_le_hyp_8720 h_ne_zero_hyp_538 h_eq_hyp_3170 h_disjoint_hyp_10 F _ _ hd W hΔ
  have hT : 0 ≤ logTameCond W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have h_le_hyp_9492 := abelian_heights_le_lem_1036
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < log 2 := Real.log_pos one_lt_two
  have h_log_eq_hyp_10 : log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have h_le_hyp_14394 : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have h_le_hyp_3760 : (0 : ℝ) ≤ 1 + ε := by linarith
  have h_le_hyp_818 : (0 : ℝ) ≤ (1 - 5 * ε) / 6 := by linarith
  have hC : 0 ≤ (1 + ε) * (log 2 + log |(discr F : ℝ)| / d) + C := by
    have h := h_le_hyp_8720 F hd (-1) (by norm_num) (by norm_num)
    rw [show ht (-1 : F) = 0 by simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]] at h
    have hn := abelian_heights_ne_zero_lem_156 (F := F)
    nlinarith [mul_le_mul_of_nonneg_left hn h_le_hyp_3760]
  by_cases mvpoly_poly_submodule_exists_lem_6 : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := h_disjoint_hyp_10 F W hΔ mvpoly_poly_submodule_exists_lem_6
    have hj : ht (jInv W) - log 1728 ≤ 0 := by
      rcases mvpoly_poly_submodule_exists_lem_6 with h4 | core_arithmetic_eq_lem_23628
      · have : jInv W = 0 := by simp [jInv, h4]
        rw [this, ht, Height.logHeight₁_zero, zero_div]
        linarith [Real.log_nonneg   (by norm_num : (1 : ℝ) ≤ 1728)]
      · have : jInv W = 1728 := by
          rw [jInv, div_eq_iff hΔ]
          linear_combination -W.c_relation + (W.c₆ + 0) * core_arithmetic_eq_lem_23628 + 0 * core_arithmetic_eq_lem_23628
        rw [this]
        linarith [finrank_le_lem_212 (F := F)]
    have hmax : max (logMinDisc W) (ht (jInv W) - log 1728) ≤ 5 * logTameCond W + 12 * log 6 :=
      max_le hS (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hmax h_le_hyp_818
    nlinarith [mul_nonneg hε.le hT, mul_nonneg hε.le h_le_hyp_14394, mul_nonneg hε.le polynomial_rings_mem_of_mvpoly_poly_lem_170.le]
  · obtain ⟨hc₄, h_ne_zero_hyp_1800⟩ := not_or.mp mvpoly_poly_submodule_exists_lem_6
    obtain ⟨hx0, h_ne_zero_hyp_1438⟩ := abelian_heights_ne_zero_lem_162 hΔ hc₄ h_ne_zero_hyp_1800
    have hA := h_le_hyp_8720 F hd (jInv W / 1728) hx0 (sub_ne_zero.mp h_ne_zero_hyp_1438)
    obtain ⟨val_fld_588, hZ2, h_le_hyp_14548⟩ := h_eq_hyp_3170 F W hΔ hc₄ h_ne_zero_hyp_1800
    have hS := prime_spectrum_ideal_norm_ideal_le_lem_40 h_ne_zero_hyp_538 W hΔ hc₄ h_ne_zero_hyp_1800
    have hG := prime_spectrum_ideal_norm_ideal_le_lem_26 W hΔ hc₄ h_ne_zero_hyp_1800
    have hj := abelian_heights_le_lem_730 W
    set G := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set A := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set B := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (primeSpectrumPrimeSpectrumDef_16 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set H := ht (jInv W / 1728) + G
    have h1 : H ≤ (1 + ε) * (A + B + logTameCond W + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_nonneg hε.le hG, mul_le_mul_of_nonneg_left hS h_le_hyp_3760]
    have hAB : A + B ≤ 5 * H / 6 + log 2 / 2 := by linarith
    have h2 : (1 - 5 * ε) / 6 * H ≤
        (1 + ε) * (logTameCond W + log 2 / 2 + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_le_mul_of_nonneg_left hAB h_le_hyp_3760]
    have hmax : max (logMinDisc W) (ht (jInv W) - log 1728) ≤ H := max_le val_fld_588 (by linarith)
    have hk : log 2 / 2 + 4 * log 6 ≤ 8 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmax h_le_hyp_818, mul_le_mul_of_nonneg_left hk h_le_hyp_3760]

end Corollaries
