module
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.NumberField.ProductFormula

@[expose] public section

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

private lemma val_iff_lem_6 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ valPrimeSpectrumDef_6 v x = 0 := by
  rw [val_eq_lem_60 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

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
    (valPrimeSpectrumDef_6 v W.a₄).natAbs + (valPrimeSpectrumDef_6 v W.a₆).natAbs with hN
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
    · have := key 1 W.a₁ le_rfl (by omega)
      simpa [WeierstrassCurve.variableChange_a₁, h_eq_hyp_7768, C] using this
    · have := key 2 W.a₂ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₂, h_eq_hyp_7768, C] using this
    · have := key 3 W.a₃ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₃, h_eq_hyp_7768, C] using this
    · have := key 4 W.a₄ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₄, h_eq_hyp_7768, C] using this
    · have := key 6 W.a₆ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₆, h_eq_hyp_7768, C] using this
  · have h_step_hyp_55418 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [abelian_heights_iff_lem_12 v h_step_hyp_55418]
    omega

private lemma abelian_heights_le_lem_256 {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_ne_zero_hyp_1800 : W.c₆ ≠ 0) (hW' : IsModelAt v W W') (artin_galois_exists_of_submodule_matrix_lem : ¬ DivAt v W'.Δ (minDiscOrd v W + 1)) :
    valPrimeSpectrumDef_6 v W.Δ = minDiscOrd v W + 12 * primeSpectrumPrimeSpectrumDef_12 v W ∧
      valPrimeSpectrumDef_6 v W'.c₄ = primeSpectrumPrimeSpectrumDef_2 v W ∧ valPrimeSpectrumDef_6 v W'.c₆ = primeSpectrumPrimeSpectrumDef_16 v W ∧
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
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩


end Local

variable {F : Type} [Field F] [NumberField F]

private lemma prime_spectrum_val_abs_ne_lem_8 (y : F) (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) y).union
    (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹)).subset fun v core_arithmetic_eq_lem_15176 => ?_
  rcases lt_or_gt_of_ne core_arithmetic_eq_lem_15176 with h | h
  · right
    change 1 < v.valuation F y⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
  · exact Or.inl h

private lemma prime_spectrum_val_eq_zero_lem (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0)
    (core_arithmetic_eq_lem_23628 : W.c₆ ≠ 0) : ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S,
      minDiscOrd v W = 0 ∧ condExp v W = 0 ∧ primeSpectrumPrimeSpectrumDef_2 v W = 0 ∧ primeSpectrumPrimeSpectrumDef_16 v W = 0 ∧
      primeSpectrumDef_28 v W = 0 ∧ valPrimeSpectrumDef_6 v (6 : F) = 0 ∧
      v.valuation F (jInv W / 1728) = 1 ∧ v.valuation F (jInv W / 1728 - 1) = 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : jInv W / 1728 ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero _ h4) hΔ) h1728
  have hx1 : jInv W / 1728 - 1 ≠ 0 := by
    have e : jInv W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
      rw [jInv, div_div, div_sub_one (mul_ne_zero hΔ h1728), mul_comm W.Δ]
      congr 1
      linear_combination -W.c_relation
    rw [e]
    exact div_ne_zero (pow_ne_zero _ core_arithmetic_eq_lem_23628) (mul_ne_zero h1728 hΔ)
  set L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 1728, 6, jInv W / 1728,
    jInv W / 1728 - 1] with hL
  have hfin : (⋃ y ∈ {y | y ∈ L}, {v : HeightOneSpectrum (𝓞 F) |
      y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite := by
    refine (L.finite_toSet).biUnion fun y _ => ?_
    by_cases hy : y = 0
    · simp [hy]
    · exact (prime_spectrum_val_abs_ne_lem_8 y hy).subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.2
  refine ⟨hfin.toFinset, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  have hu : ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro y hy hy0
    by_contra coeff_ne_zero_of_val_lem
    exact core_arithmetic_eq_lem_15176 (hfin.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, coeff_ne_zero_of_val_lem⟩))
  have hint : ∀ y ∈ L, DivAt v y 0 := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [DivAt, hy0]
    · simp [DivAt, hu y hy hy0]
  have o : ∀ y ∈ L, y ≠ 0 → valPrimeSpectrumDef_6 v y = 0 := fun y hy hy0 =>
    (val_iff_lem_6 v hy0).1 (hu y hy hy0)
  have h_eq_hyp_5344 := o W.Δ (by simp [hL]) hΔ
  have core_arithmetic_le_lem_2942 := o W.c₄ (by simp [hL]) h4
  have core_arithmetic_le_lem_6436 := o W.c₆ (by simp [hL]) core_arithmetic_eq_lem_23628
  have h_eq_hyp_3158 := o 1728 (by simp [hL]) h1728
  have h_eq_hyp_1386 := o 6 (by simp [hL]) (by norm_num)
  have artin_galois_exists_of_submodule_matrix_lem : minDiscOrd v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
    refine ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp [hL]), hint _ (by simp [hL]),
      hint _ (by simp [hL]), hint _ (by simp [hL]), hint _ (by simp [hL])⟩, ?_⟩
    rw [abelian_heights_iff_lem_12 v hΔ, h_eq_hyp_5344]
    norm_num
  have hs : primeSpectrumPrimeSpectrumDef_12 v W = 0 := by simp [primeSpectrumPrimeSpectrumDef_12, h_eq_hyp_5344, artin_galois_exists_of_submodule_matrix_lem]
  refine ⟨artin_galois_exists_of_submodule_matrix_lem, by simp [condExp, artin_galois_exists_of_submodule_matrix_lem], by simp [primeSpectrumPrimeSpectrumDef_2, core_arithmetic_le_lem_2942, hs],
    by simp [primeSpectrumPrimeSpectrumDef_16, core_arithmetic_le_lem_6436, hs], by simp [primeSpectrumDef_28, primeSpectrumPrimeSpectrumDef_2, primeSpectrumPrimeSpectrumDef_16, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_6436, hs, artin_galois_exists_of_submodule_matrix_lem, h_eq_hyp_3158],
    h_eq_hyp_1386, hu _ (by simp [hL]) hx, hu _ (by simp [hL]) hx1⟩

private lemma abelian_heights_eq_lem_4 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma fin_place_ideal_norm_eq_of_prime_spectrum_lem_18 (v : HeightOneSpectrum (𝓞 F)) {c : F} (hc : c ≠ 0) :
    log ‖FinitePlace.embedding v c‖ =
      -((valPrimeSpectrumDef_6 v c : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have core_arithmetic_eq_lem_15176 : v.valuation F c ≠ 0 := (v.valuation F).ne_zero_iff.mpr hc
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176, NNReal.coe_zpow,
    Real.log_zpow, abelian_heights_eq_lem_4 core_arithmetic_eq_lem_15176, valPrimeSpectrumDef_6]
  push_cast
  ring

private lemma prime_spectrum_fin_place_norm_eq_lem {c : F} (hc : c ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v c‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v c‖ =
        |(Algebra.norm ℚ c : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v c‖) =
      (fun w : FinitePlace F => w c) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v c).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hc).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w c)
    rw [FinitePlace.prod_eq_inv_abs_norm hc] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma prime_spectrum_ideal_norm_ideal_eq_lem_12 {c : F} (hc : c ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (valPrimeSpectrumDef_6 v c : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (valPrimeSpectrumDef_6 v c : ℝ) * log (Ideal.absNorm v.asIdeal) =
        log |(Algebra.norm ℚ c : ℝ)| := by
  obtain ⟨hfin, mvpoly_poly_tot_deg_le_lem_206⟩ := prime_spectrum_fin_place_norm_eq_lem hc
  have h_eq_hyp_9734 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (valPrimeSpectrumDef_6 v c : ℝ) * log (Ideal.absNorm v.asIdeal)) =
      fun v => -log ‖FinitePlace.embedding v c‖ := by
    funext v
    rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_18 v hc, neg_neg]
  rw [h_eq_hyp_9734]
  refine ⟨hfin.subset fun v core_arithmetic_eq_lem_15176 => ?_, ?_⟩
  · intro h1
    apply core_arithmetic_eq_lem_15176
    simp [show ‖FinitePlace.embedding v c‖ = 1 from h1]
  · rw [finsum_neg_distrib, ← Real.log_finprod fun v =>
      norm_pos_iff.mpr ((map_ne_zero _).mpr hc), mvpoly_poly_tot_deg_le_lem_206, Real.log_inv, neg_neg]

private lemma abelian_heights_le_of_prime_spectrum_val_lem_2 (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (hm : 0 < m)
    (h : v.valuation F (m : F) ≠ 1) : 1 ≤ valPrimeSpectrumDef_6 v (m : F) := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h0 := abelian_heights_le_lem_142 v m hm0
  have h1 : valPrimeSpectrumDef_6 v (m : F) ≠ 0 := fun h' => h ((val_iff_lem_6 v hm0).2 h')
  omega

private lemma ideal_norm_ideal_le_of_prime_spectrum_lem_80 (m : ℕ) (hm : 0 < m) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, (valPrimeSpectrumDef_6 v (m : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ F * log m := by
  classical
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨hfin, hsum⟩ := prime_spectrum_ideal_norm_ideal_eq_lem_12 hm0
  have hnorm : (Algebra.norm ℚ (m : F) : ℝ) = (m : ℝ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
    push_cast
    rfl
  rw [hnorm, abs_of_nonneg (by positivity), Real.log_pow] at hsum
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F),
      0 ≤ (valPrimeSpectrumDef_6 v (m : F) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    refine mul_nonneg (by exact_mod_cast abelian_heights_le_lem_142 v m hm0) (Real.log_nonneg ?_)
    have : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  rw [← hsum, finsum_eq_sum_of_support_subset _ (s := S ∪ hfin.toFinset)
    (fun v core_arithmetic_eq_lem_15176 => Finset.mem_union_right _ (hfin.mem_toFinset.2 core_arithmetic_eq_lem_15176))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun v _ _ => hnn v)

private lemma log_height_finrank_le_lem_40 : Height.logHeight₁ (1728 : F) ≤ finrank ℚ F * log 1728 := by
  have h := Height.logHeight₁_sum_le (K := F) (Finset.range 1728) (fun _ => (1 : F))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    mul_zero, add_zero] at h
  rw [totalWeight_eq_finrank] at h
  push_cast at h
  exact h

private lemma abelian_heights_le_lem_338 (y : F) : ht y - log 1728 ≤ ht (y / 1728) := by
  have h := Height.logHeight₁_mul_le (1728 : F) (y / 1728)
  rw [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0)] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h1 := log_height_finrank_le_lem_40 (F := F)
  unfold ht
  rw [sub_le_iff_le_add, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

private lemma abelian_heights_ne_zero_lem_156 : logarithmicRadical (-1 : F) ≤ log 2 := by
  have h2 : ((2 : ℕ) : F) ≠ 0 := by norm_num
  set T := (prime_spectrum_val_abs_ne_lem_8 ((2 : ℕ) : F) h2).toFinset
  have h_closed_hyp_32 : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1} = {v | v.valuation F ((2 : ℕ) : F) ≠ 1} := by
    ext v
    have : (-1 - 1 : F) = -((2 : ℕ) : F) := by norm_num
    simp [this, Valuation.map_neg]
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1), log (Ideal.absNorm v.asIdeal)) =
      ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) := by
    change (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1}, log (Ideal.absNorm v.asIdeal)) = _
    rw [h_closed_hyp_32]
    exact finsum_mem_eq_finite_toFinset_sum _ _
  have hle : ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ T, (valPrimeSpectrumDef_6 v ((2 : ℕ) : F) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
    have hv' : v.valuation F ((2 : ℕ) : F) ≠ 1 := by simpa [T] using core_arithmetic_eq_lem_15176
    have h1 : (1 : ℝ) ≤ valPrimeSpectrumDef_6 v ((2 : ℕ) : F) := by
      exact_mod_cast abelian_heights_le_of_prime_spectrum_val_lem_2 v 2 (by norm_num) hv'
    nlinarith [Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal)]
  have hS := ideal_norm_ideal_le_of_prime_spectrum_lem_80 (F := F) 2 (by norm_num) T
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logarithmicRadical
  rw [hsum, div_le_iff₀ hd]
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hS
  linarith

private lemma abelian_heights_le_lem_904 (ε E h G I MatrixLinearNs224 MatrixLinearNs1214 MatrixLinearNs730 O D J : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 5)
    (hG : 0 ≤ G) (hO : O ≤ log 6) (hloc : I + G ≤ MatrixLinearNs224 + MatrixLinearNs1214 + MatrixLinearNs730 + 4 * O) (hD : D ≤ h + G)
    (hA : 3 * MatrixLinearNs224 ≤ h + G) (hB : 2 * MatrixLinearNs1214 ≤ h + G + log 2) (h_le_hyp_8720 : h ≤ (1 + ε) * I + E)
    (matrix_eq_zero_lem_168 : J ≤ h) (diff_on_diff_exists_lem_8 : log 2 / 2 + 4 * log 6 ≤ 8) :
    (1 - 5 * ε) / 6 * max D J ≤ (1 + ε) * (MatrixLinearNs730 + 8) + E := by
  have hmax : max D J ≤ h + G := max_le hD (by linarith)
  have hc : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : 0 ≤ 1 + ε := by linarith
  have key : (1 - 5 * ε) / 6 * (h + G) ≤ (1 + ε) * (MatrixLinearNs730 + 8) + E := by
    nlinarith [mul_le_mul_of_nonneg_left hloc h1, mul_le_mul_of_nonneg_left hA h1,
      mul_le_mul_of_nonneg_left hB h1, mul_le_mul_of_nonneg_left hO h1,
      mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h1, mul_nonneg hε0.le hG]
  exact (mul_le_mul_of_nonneg_left hmax hc).trans key

private lemma abelian_heights_le_lem_230 : log 2 / 2 + 4 * log 6 ≤ 8 := by
  have h2 := Real.log_two_lt_d9
  have h_step_hyp_15478 : log (9 / 8) ≤ 9 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h_eq_hyp_32 : log 9 = 3 * log 2 + log (9 / 8) := by
    rw [show (9 : ℝ) = 2 ^ 3 * (9 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have h3 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have core_arithmetic_eq_lem_23628 : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  nlinarith

theorem abelian_heights_eq_lem_1248 : IsAbelianHeightsLtPred18 := by
  intro d ε A hε0 hε h_le_hyp_8720 h_ne_zero_hyp_538 h_eq_hyp_3170 h_disjoint_hyp_10 F _ _ hd W hΔ
  have diff_on_diff_exists_lem_8 := abelian_heights_le_lem_230
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < log 2 := Real.log_pos (by norm_num)
  have h_le_hyp_9492 : log 2 ≤ log 6 := Real.log_le_log (by norm_num) (by norm_num)
  have h_lt_hyp_842 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hwt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have hCf : 0 ≤ logTameCond W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _) (hwt v)) h_lt_hyp_842.le
  by_cases mvpoly_poly_submodule_exists_lem_6 : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := h_disjoint_hyp_10 F W hΔ mvpoly_poly_submodule_exists_lem_6
    have hE : -((1 + ε) * log 2) ≤ A * (1 + log |(discr F : ℝ)|) := by
      have h1 := h_le_hyp_8720 F hd (-1) (by norm_num) (by norm_num)
      have h0 : ht (-1 : F) = 0 := by simp [ht, Height.logHeight₁_neg]
      have h2 := abelian_heights_ne_zero_lem_156 (F := F)
      nlinarith
    have matrix_eq_zero_lem_168 : ht (jInv W) - log 1728 ≤ 0 := by
      rcases mvpoly_poly_submodule_exists_lem_6 with h4 | core_arithmetic_eq_lem_23628
      · have : jInv W = 0 := by simp [jInv, h4]
        rw [this]
        simp [ht, Real.log_nonneg]
      · have : jInv W = 1728 := by
          unfold jInv
          rw [div_eq_iff hΔ]
          linear_combination -(W.c_relation) + W.c₆ * core_arithmetic_eq_lem_23628
        have h := abelian_heights_le_lem_338 (1728 : F)
        rw [this]
        rw [div_self (by norm_num)] at h
        simpa [ht] using h
    have hM : max (logMinDisc W) (ht (jInv W) - log 1728) ≤ 5 * logTameCond W + 12 * log 6 :=
      max_le hS (by linarith)
    have hc : 0 ≤ (1 - 5 * ε) / 6 := by linarith
    refine (mul_le_mul_of_nonneg_left hM hc).trans ?_
    nlinarith [mul_nonneg hε0.le hCf, mul_nonneg hε0.le (polynomial_rings_mem_of_mvpoly_poly_lem_170.le.trans h_le_hyp_9492),
      mul_nonneg hε0.le polynomial_rings_mem_of_mvpoly_poly_lem_170.le]
  simp only [not_or] at mvpoly_poly_submodule_exists_lem_6
  obtain ⟨h4, core_arithmetic_eq_lem_23628⟩ := mvpoly_poly_submodule_exists_lem_6
  have hx0 : jInv W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) (by norm_num)
  have h_step_hyp_8388 : jInv W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    unfold jInv
    field_simp
    linear_combination -W.c_relation
  have hx1 : jInv W / 1728 ≠ 1 := by
    intro h
    rw [h, sub_self] at h_step_hyp_8388
    exact div_ne_zero (pow_ne_zero 2 core_arithmetic_eq_lem_23628) (mul_ne_zero (by norm_num) hΔ) h_step_hyp_8388.symm
  have h_eq_hyp_4814 := h_le_hyp_8720 F hd _ hx0 hx1
  obtain ⟨hD, hA, hB⟩ := h_eq_hyp_3170 F W hΔ h4 core_arithmetic_eq_lem_23628
  obtain ⟨S, hS⟩ := prime_spectrum_val_eq_zero_lem W hΔ h4 core_arithmetic_eq_lem_23628
  have conv : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ S, f v = 0) →
      ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v core_arithmetic_eq_lem_15176 => by
      by_contra h
      exact core_arithmetic_eq_lem_15176 (hf v h)
  have absDef_164 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ primeSpectrumPrimeSpectrumDef_2 v W ∧ 0 ≤ primeSpectrumPrimeSpectrumDef_16 v W := by
    intro v
    obtain ⟨W₀, h_step_hyp_49882, artin_galois_exists_of_submodule_matrix_lem⟩ : ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) :=
      Nat.sInf_mem (abelian_heights_exists_lem_34 v W hΔ)
    obtain ⟨-, -, -, ha0, polynomial_rings_eq_lem_496⟩ := abelian_heights_le_lem_256 v hΔ h4 core_arithmetic_eq_lem_23628 h_step_hyp_49882 artin_galois_exists_of_submodule_matrix_lem
    exact ⟨ha0, polynomial_rings_eq_lem_496⟩
  have hg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ primeSpectrumDef_28 v W := by
    intro v
    have h1728 := (abelian_heights_le_lem_66 v).1
    have := absDef_164 v
    unfold primeSpectrumDef_28
    omega
  have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast hg v) (hwt v)) h_lt_hyp_842.le
  have hO : (∑ v ∈ S, (valPrimeSpectrumDef_6 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      log 6 := by
    have h := ideal_norm_ideal_le_of_prime_spectrum_lem_80 (F := F) 6 (by norm_num) S
    push_cast at h
    rw [div_le_iff₀ h_lt_hyp_842]
    linarith
  have key : ∀ v ∈ S, ((if v.valuation F (jInv W / 1728) ≠ 1 ∨
        v.valuation F (jInv W / 1728 - 1) ≠ 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) ≤
      (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (primeSpectrumPrimeSpectrumDef_16 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((valPrimeSpectrumDef_6 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have hl := h_ne_zero_hyp_538 F v W hΔ h4 core_arithmetic_eq_lem_23628
    have hw := hwt v
    split_ifs at hl ⊢
    · have h' : ((primeSpectrumDef_28 v W : ℤ) : ℝ) + 1 ≤ (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) + primeSpectrumPrimeSpectrumDef_16 v W +
          (condExp v W : ℝ) + 4 * (valPrimeSpectrumDef_6 v (6 : F) : ℝ) := by exact_mod_cast hl
      nlinarith
    · have h' : ((primeSpectrumDef_28 v W : ℤ) : ℝ) ≤ (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) + primeSpectrumPrimeSpectrumDef_16 v W +
          (condExp v W : ℝ) + 4 * (valPrimeSpectrumDef_6 v (6 : F) : ℝ) := by exact_mod_cast (by simpa using hl)
      nlinarith
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have combinatoricsGraphDef_556 : logarithmicRadical (jInv W / 1728) = (∑ v ∈ S, if v.valuation F (jInv W / 1728) ≠ 1 ∨
      v.valuation F (jInv W / 1728 - 1) ≠ 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0) /
      finrank ℚ F := by
    unfold logarithmicRadical
    congr 1
    rw [conv]
    · exact Finset.sum_congr rfl fun v _ => finsum_eq_if
    · intro v core_arithmetic_eq_lem_15176
      obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hS v core_arithmetic_eq_lem_15176
      rw [finsum_eq_if]
      simp [h1, h2]
  have h_le_hyp_10430 := conv (fun v => (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v core_arithmetic_eq_lem_15176 => by simp [(hS v core_arithmetic_eq_lem_15176).2.2.2.2.1]
  have eA := conv (fun v => (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v core_arithmetic_eq_lem_15176 => by simp [(hS v core_arithmetic_eq_lem_15176).2.2.1]
  have eB := conv (fun v => (primeSpectrumPrimeSpectrumDef_16 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v core_arithmetic_eq_lem_15176 => by simp [(hS v core_arithmetic_eq_lem_15176).2.2.2.1]
  have polynomialRingsDef_244 := conv (fun v => (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v core_arithmetic_eq_lem_15176 => by simp [(hS v core_arithmetic_eq_lem_15176).2.1]
  have hloc : logarithmicRadical (jInv W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumPrimeSpectrumDef_16 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F + logTameCond W +
        4 * ((∑ v ∈ S, (valPrimeSpectrumDef_6 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) := by
    rw [combinatoricsGraphDef_556, h_le_hyp_10430, eA, eB, logTameCond, polynomialRingsDef_244, mul_div_assoc', ← add_div, ← add_div,
      ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hsum h_lt_hyp_842.le
  exact abelian_heights_le_lem_904 ε _ _ _ _ _ _ _ _ _ _ hε0 hε hG hO hloc hD hA hB h_eq_hyp_4814
    (abelian_heights_le_lem_338 _) diff_on_diff_exists_lem_8

end Corollaries
