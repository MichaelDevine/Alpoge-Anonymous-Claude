module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic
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
  have h1728 := abelian_heights_le_lem_142 v 1728 (by norm_num)
  push_cast at h1728
  unfold primeSpectrumDef_28
  omega

private lemma abelian_heights_eq_zero_of_val_lem {W : WeierstrassCurve F} (hint : IntegralAt v W)
    (hΔ : v.valuation F W.Δ = 1) (h₄ : v.valuation F W.c₄ = 1) (h₆ : v.valuation F W.c₆ = 1)
    (h1728 : v.valuation F (1728 : F) = 1) :
    condExp v W = 0 ∧ primeSpectrumPrimeSpectrumDef_2 v W = 0 ∧ primeSpectrumPrimeSpectrumDef_16 v W = 0 ∧ primeSpectrumDef_28 v W = 0 := by
  have ho : ∀ y : F, v.valuation F y = 1 → valPrimeSpectrumDef_6 v y = 0 := fun y h => by simp [valPrimeSpectrumDef_6, h]
  have hn : minDiscOrd v W = 0 := by
    unfold minDiscOrd
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ W).symm⟩, hint⟩, ?_⟩)
    rw [DivAt, hΔ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  have hs : primeSpectrumPrimeSpectrumDef_12 v W = 0 := by simp [primeSpectrumPrimeSpectrumDef_12, ho _ hΔ, hn]
  refine ⟨by simp [condExp, hn], ?_, ?_, ?_⟩
  · simp [primeSpectrumPrimeSpectrumDef_2, hs, ho _ h₄]
  · simp [primeSpectrumPrimeSpectrumDef_16, hs, ho _ h₆]
  · simp [primeSpectrumDef_28, primeSpectrumPrimeSpectrumDef_2, primeSpectrumPrimeSpectrumDef_16, hs, ho _ h₄, ho _ h₆, ho _ h1728, hn]

end Local

variable {F : Type} [Field F] [NumberField F]

private lemma prime_spectrum_val_abs_ne_lem_8 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
  have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hy
  have hfin : ∀ c : 𝓞 F, c ≠ 0 → {v : HeightOneSpectrum (𝓞 F) | c ∈ v.asIdeal}.Finite :=
    fun c hc => (Ideal.finite_factors (I := Ideal.span {c}) (by simpa using hc)).subset
      fun v core_arithmetic_eq_lem_15176 => Ideal.dvd_span_singleton.2 core_arithmetic_eq_lem_15176
  have matrix_linear_le_lem_796 : ∀ (v : HeightOneSpectrum (𝓞 F)) (c : 𝓞 F), c ∉ v.asIdeal →
      v.valuation F (algebraMap (𝓞 F) F c) = 1 := fun v c hc =>
    le_antisymm (v.valuation_le_one c) (not_lt.1 fun h => hc ((v.valuation_lt_one_iff_mem c).1 h))
  refine ((hfin a ha0).union (hfin b polynomial_rings_eq_lem_496)).subset fun v core_arithmetic_eq_lem_15176 => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
  exact core_arithmetic_eq_lem_15176 (by rw [map_div₀, matrix_linear_le_lem_796 v a h.1, matrix_linear_le_lem_796 v b h.2, div_one])

private lemma ideal_norm_ideal_mem_of_prime_spectrum_val_lem_8 (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∉ T, v.valuation F (6 : F) = 1) :
    ∑ v ∈ T, (valPrimeSpectrumDef_6 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) = finrank ℚ F * log 6 := by
  have core_arithmetic_eq_lem_23628 : (6 : F) ≠ 0 := by norm_num
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  have hnorm : ∀ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-valPrimeSpectrumDef_6 v (6 : F)) := by
    intro v
    rw [FinitePlace.norm_embedding', val_eq_lem_60 v core_arithmetic_eq_lem_23628,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    have key : ∀ (k : ℤ) (h : WithZero.exp k ≠ 0), Multiplicative.toAdd (WithZero.unzero h) = k :=
      fun k h => rfl
    simp [key]
  have hp := FinitePlace.prod_eq_inv_abs_norm core_arithmetic_eq_lem_23628
  simp only [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    FinitePlace.equivHeightOneSpectrum_symm_apply] at hp
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun v core_arithmetic_eq_lem_15176 => by
      by_contra h
      exact (Function.mem_mulSupport.1 core_arithmetic_eq_lem_15176) (by rw [hnorm]; simp [valPrimeSpectrumDef_6, hT v h])] at hp
  have hn : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [hn] at hp
  have diff_on_diff_exists_lem_8 := congrArg Real.log hp
  rw [Real.log_prod fun v _ => by rw [hnorm]; exact (zpow_pos (hpos v) _).ne'] at diff_on_diff_exists_lem_8
  simp only [hnorm, Real.log_zpow] at diff_on_diff_exists_lem_8
  push_cast at diff_on_diff_exists_lem_8
  rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow] at diff_on_diff_exists_lem_8
  have e : ∑ v ∈ T, (valPrimeSpectrumDef_6 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      -∑ v ∈ T, (-(valPrimeSpectrumDef_6 v (6 : F) : ℝ)) * log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, diff_on_diff_exists_lem_8]
  ring

private lemma prime_spectrum_ideal_norm_ideal_le_lem_10 (hloc : PrimeSpectrumValStruct20) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (h_ne_zero_hyp_1800 : W.c₆ ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + logarithmicRadical (jInv W / 1728) ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F +
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumPrimeSpectrumDef_16 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + logTameCond W + 4 * log 6 := by
  classical
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : jInv W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h1728
  have hx1 : jInv W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    rw [jInv]
    field_simp
    linear_combination (-1 : F) * W.c_relation
  have h_ne_zero_hyp_1438 : jInv W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact div_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1800) (mul_ne_zero h1728 hΔ)
  set x := jInv W / 1728 with hx
  let L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 6, 1728, x, x - 1]
  have hS : (⋃ y ∈ {y | y ∈ L},
      {v : HeightOneSpectrum (𝓞 F) | y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite :=
    Set.Finite.biUnion (List.finite_toSet L) fun y _ => by
      by_cases hy : y = 0
      · simp [hy]
      · exact (prime_spectrum_val_abs_ne_lem_8 hy).subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.2
  set T := hS.toFinset
  have good : ∀ v ∉ T, ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro v core_arithmetic_eq_lem_15176 y hy hy0
    by_contra h
    exact core_arithmetic_eq_lem_15176 (hS.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, h⟩))
  have hint : ∀ v ∉ T, IntegralAt v W := by
    intro v core_arithmetic_eq_lem_15176
    have hd : ∀ y ∈ L, DivAt v y 0 := by
      intro y hy
      by_cases hy0 : y = 0
      · simp [DivAt, hy0]
      · simp [DivAt, good v core_arithmetic_eq_lem_15176 y hy hy0]
    exact ⟨hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]),
      hd _ (by simp [L])⟩
  have witt_subspace_eq_zero_lem_174 : ∀ v ∉ T, condExp v W = 0 ∧ primeSpectrumPrimeSpectrumDef_2 v W = 0 ∧ primeSpectrumPrimeSpectrumDef_16 v W = 0 ∧
      primeSpectrumDef_28 v W = 0 := fun v core_arithmetic_eq_lem_15176 =>
    abelian_heights_eq_zero_of_val_lem v (hint v core_arithmetic_eq_lem_15176) (good v core_arithmetic_eq_lem_15176 _ (by simp [L]) hΔ) (good v core_arithmetic_eq_lem_15176 _ (by simp [L]) hc₄)
      (good v core_arithmetic_eq_lem_15176 _ (by simp [L]) h_ne_zero_hyp_1800) (good v core_arithmetic_eq_lem_15176 _ (by simp [L]) h1728)
  have h_val_hyp_232 : ∀ v ∉ T, v.valuation F (6 : F) = 1 := fun v core_arithmetic_eq_lem_15176 =>
    good v core_arithmetic_eq_lem_15176 _ (by simp [L]) (by norm_num)
  have h_step_hyp_23802 : ∀ v ∉ T, ¬ (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := fun v core_arithmetic_eq_lem_15176 => by
    rw [not_or, not_not, not_not]
    exact ⟨good v core_arithmetic_eq_lem_15176 _ (by simp [L]) hx0, good v core_arithmetic_eq_lem_15176 _ (by simp [L]) h_ne_zero_hyp_1438⟩
  have hsupp : ∀ φ : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ T, φ v = 0) →
      ∑ᶠ v, φ v * log (Ideal.absNorm v.asIdeal) = ∑ v ∈ T, φ v * log (Ideal.absNorm v.asIdeal) := by
    intro φ hφ
    refine finsum_eq_sum_of_support_subset _ fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra h
    exact (Function.mem_support.1 core_arithmetic_eq_lem_15176) (by simp [hφ v h])
  have h_le_hyp_10430 := hsupp (fun v => (primeSpectrumDef_28 v W : ℝ)) fun v core_arithmetic_eq_lem_15176 => by simp [(witt_subspace_eq_zero_lem_174 v core_arithmetic_eq_lem_15176).2.2.2]
  have eA := hsupp (fun v => (primeSpectrumPrimeSpectrumDef_2 v W : ℝ)) fun v core_arithmetic_eq_lem_15176 => by simp [(witt_subspace_eq_zero_lem_174 v core_arithmetic_eq_lem_15176).2.1]
  have eB := hsupp (fun v => (primeSpectrumPrimeSpectrumDef_16 v W : ℝ)) fun v core_arithmetic_eq_lem_15176 => by simp [(witt_subspace_eq_zero_lem_174 v core_arithmetic_eq_lem_15176).2.2.1]
  have IsArtinGaloisLtPred82 := hsupp (fun v => (condExp v W : ℝ)) fun v core_arithmetic_eq_lem_15176 => by simp [(witt_subspace_eq_zero_lem_174 v core_arithmetic_eq_lem_15176).1]
  have coreArithmeticDef_782 : logarithmicRadical x = (∑ v ∈ T, if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
      log (Ideal.absNorm v.asIdeal : ℝ) else 0) / finrank ℚ F := by
    rw [logarithmicRadical]
    congr 1
    rw [finsum_congr fun v => finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra h
    exact (Function.mem_support.1 core_arithmetic_eq_lem_15176) (ite_eq_right (h_step_hyp_23802 v h))
  rw [h_le_hyp_10430, eA, eB, coreArithmeticDef_782, logTameCond, IsArtinGaloisLtPred82]
  have matrix_linear_exists_lem_288 : ∀ v ∈ T, (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (primeSpectrumPrimeSpectrumDef_16 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((valPrimeSpectrumDef_6 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have h := hloc F v W hΔ hc₄ h_ne_zero_hyp_1800
    rw [← hx] at h
    have hw : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    split_ifs at h ⊢
    · have h' : (primeSpectrumDef_28 v W : ℝ) + 1 ≤
          (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) + primeSpectrumPrimeSpectrumDef_16 v W + condExp v W + 4 * valPrimeSpectrumDef_6 v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (primeSpectrumDef_28 v W : ℝ) + 0 ≤
          (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) + primeSpectrumPrimeSpectrumDef_16 v W + condExp v W + 4 * valPrimeSpectrumDef_6 v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum matrix_linear_exists_lem_288
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [ideal_norm_ideal_mem_of_prime_spectrum_val_lem_8 T h_val_hyp_232] at hsum
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h4 : 4 * log 6 = 4 * ((finrank ℚ F : ℝ) * log 6) / finrank ℚ F := by
    field_simp
  rw [h4, ← add_div, ← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem abelian_heights_lt_lem_120 : IsAbelianHeightsEqPred778 := by
  intro hloc h_eq_hyp_3384 h_step_hyp_32562 hgcd F _ _ W ε B hΔ hε h_le_hyp_15370 hB habc
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have he := Real.exp_one_gt_d9
  have h_le_hyp_9492 : log 6 < 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), h2]
    nlinarith
  have h_lt_hyp_896 : log 1728 < 9 := by
    have h_eq_hyp_32 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), h_eq_hyp_32]
    have h_eq_hyp_3496 : (2.7 : ℝ) ^ 9 < Real.exp 1 ^ 9 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    norm_num at h_eq_hyp_3496 ⊢
    linarith
  have h_le_hyp_11692 : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have h_le_hyp_8606 : 0 ≤ log 1728 := Real.log_nonneg (by norm_num)
  have hf : 0 ≤ logTameCond W := div_nonneg (finsum_nonneg fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have h_step_hyp_40776 : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  by_cases hc : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0
  · obtain ⟨hc₄, h_ne_zero_hyp_1800⟩ := hc
    have h_eq_hyp_7622 := habc hc₄ h_ne_zero_hyp_1800
    obtain ⟨-, h3, h2⟩ := h_eq_hyp_3384 F W hΔ hc₄ h_ne_zero_hyp_1800
    have hn := hgcd F W hΔ hc₄ h_ne_zero_hyp_1800
    have hl := prime_spectrum_ideal_norm_ideal_le_lem_10 hloc hΔ hc₄ h_ne_zero_hyp_1800
    have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumDef_28 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
      div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast abelian_heights_le_lem_898 v hΔ hc₄ h_ne_zero_hyp_1800)
        (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumDef_28 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = G at hl hG h3 h2 hn
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = A at hl h3
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumPrimeSpectrumDef_16 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = matrixDetMatrixDef_18 at hl h2
    generalize logarithmicRadical (jInv W / 1728) = N at hl h_eq_hyp_7622
    generalize ht (jInv W / 1728) = h at h_eq_hyp_7622 h3 h2 hn
    generalize logTameCond W = f at hl hf ⊢
    generalize naiveCurveHeight W = n at hn ⊢
    have e1 : N ≤ (h + G) / 3 + (h + G + log 2) / 2 + f + 4 * log 6 - G := by linarith
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 1 + ε)
    have matrix_linear_eq_lem_9940 : 0 ≤ ε * G := mul_nonneg hε.le hG
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left hn h_step_hyp_40776
    nlinarith
  · have hc' : W.c₄ = 0 ∨ W.c₆ = 0 := by tauto
    have hs := h_step_hyp_32562 F W hΔ hc'
    have h_abs_hyp_36 : ∀ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖) ≤ log 1728 := by
      intro σ
      rcases hc' with h | h
      · simp [jInv, h, h_le_hyp_8606]
      · have hj : jInv W = 1728 := by
          rw [jInv, div_eq_iff hΔ]
          linear_combination (-1 : F) * W.c_relation + W.c₆ * h
        rw [hj, map_ofNat]
        norm_num
    have h_mem_hyp_368 : (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖)) / finrank ℚ F ≤ log 1728 := by
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      rw [div_le_iff₀ hd]
      calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖) ≤ ∑ _σ : F →+* ℂ, log 1728 :=
            Finset.sum_le_sum fun σ _ => h_abs_hyp_36 σ
        _ = log 1728 * finrank ℚ F := by
            rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
            ring
    have h_eq_hyp_8556 : naiveCurveHeight W ≤ 5 * logTameCond W + 12 * log 6 + log 1728 := by
      rw [naiveCurveHeight]
      linarith
    generalize logTameCond W = f at hf h_eq_hyp_8556 ⊢
    generalize naiveCurveHeight W = n at h_eq_hyp_8556 ⊢
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left h_eq_hyp_8556 h_step_hyp_40776
    have matrix_linear_eq_lem_8308 : 0 ≤ ε * (5 * f + 12 * log 6 + log 1728) := mul_nonneg hε.le (by linarith)
    have core_arithmetic_eq_lem_18972 : 0 ≤ ε * (f + 9 - log 2) := mul_nonneg hε.le (by linarith)
    nlinarith

end Corollaries
