module
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module Height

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

private lemma val_iff_lem_224 (x : F) : valPrimeSpectrumDef_6 v (-x) = valPrimeSpectrumDef_6 v x := by
  simp only [valPrimeSpectrumDef_6, Valuation.map_neg]

private lemma val_iff_lem_6 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ valPrimeSpectrumDef_6 v x = 0 := by
  rw [val_eq_lem_60 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma abelian_heights_ne_zero_lem_106 {x : F} (hx : x ≠ 0) (h : DivAt v x 0) : 0 ≤ valPrimeSpectrumDef_6 v x := by
  simpa using (abelian_heights_iff_lem_12 v hx 0).1 h

private lemma abelian_heights_le_lem_142 (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ valPrimeSpectrumDef_6 v (k : F) := by
  refine abelian_heights_ne_zero_lem_106 v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAt] using h

private lemma abelian_heights_le_lem_776 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (valPrimeSpectrumDef_6 v x) (valPrimeSpectrumDef_6 v y) ≤ valPrimeSpectrumDef_6 v (x - y) := by
  have h := Valuation.map_sub (v.valuation F) x y
  rw [val_eq_lem_60 v hx, val_eq_lem_60 v hy, val_eq_lem_60 v hxy] at h
  rcases le_max_iff.1 h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega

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

private lemma abelian_heights_eq_lem_1360 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    valPrimeSpectrumDef_6 v W.Δ = minDiscOrd v W + 12 * primeSpectrumPrimeSpectrumDef_12 v W := by
  obtain ⟨W', hW', artin_galois_exists_of_submodule_matrix_lem⟩ : ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) :=
    Nat.sInf_mem (abelian_heights_exists_lem_34 v W hΔ)
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h_step_hyp_55418 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have h_eq_hyp_5344 : 0 ≤ valPrimeSpectrumDef_6 v (C • W).Δ := by
    refine abelian_heights_ne_zero_lem_106 v h_step_hyp_55418 ?_
    obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hint
    have hmem : ∀ y : F, DivAt v y 0 → y ∈ (v.valuation F).integer := fun y h => by
      simpa [DivAt, Valuation.mem_integer_iff] using h
    let W₀ : WeierstrassCurve (v.valuation F).integer :=
      ⟨⟨_, hmem _ h₁⟩, ⟨_, hmem _ h₂⟩, ⟨_, hmem _ h₃⟩, ⟨_, hmem _ h₄⟩, ⟨_, hmem _ h₆⟩⟩
    have hW : W₀.map (v.valuation F).integer.subtype = C • W := by
      ext <;> rfl
    have := W₀.Δ.2
    rw [Valuation.mem_integer_iff] at this
    simpa [DivAt, ← hW, WeierstrassCurve.map_Δ] using this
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
  rw [abelian_heights_eq_lem_828 v (pow_ne_zero _ hu) hΔ, val_iff_lem_470] at h_eq_hyp_5196
  push_cast at h_eq_hyp_5196
  unfold primeSpectrumPrimeSpectrumDef_12
  omega

private lemma abelian_heights_ne_zero_lem_342 : 0 ≤ valPrimeSpectrumDef_6 v (1728 : F) := by
  exact_mod_cast abelian_heights_le_lem_142 v 1728 (by norm_num)

private lemma abelian_heights_eq_lem_1002 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_ne_zero_hyp_1800 : W.c₆ ≠ 0) :
    valPrimeSpectrumDef_6 v (jInv W / 1728) = 3 * valPrimeSpectrumDef_6 v W.c₄ - valPrimeSpectrumDef_6 v W.Δ - valPrimeSpectrumDef_6 v (1728 : F) ∧
      valPrimeSpectrumDef_6 v (jInv W / 1728 - 1) = 2 * valPrimeSpectrumDef_6 v W.c₆ - valPrimeSpectrumDef_6 v W.Δ - valPrimeSpectrumDef_6 v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : jInv W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv]
    ring
  have hx1 : jInv W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv]
    field_simp
    linear_combination -W.c_relation
  constructor
  · rw [hx, abelian_heights_eq_lem_828 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      abelian_heights_eq_lem_828 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), val_iff_lem_470, val_iff_lem_382, val_iff_lem_382]
    push_cast
    ring
  · rw [hx1, abelian_heights_eq_lem_828 v (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1800) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      abelian_heights_eq_lem_828 v (pow_ne_zero _ h_ne_zero_hyp_1800) (inv_ne_zero hΔ), val_iff_lem_470, val_iff_lem_382, val_iff_lem_382]
    push_cast
    ring

private lemma abelian_heights_le_lem_1072 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_ne_zero_hyp_1800 : W.c₆ ≠ 0) :
    (minDiscOrd v W : ℤ) ≤ max 0 (-valPrimeSpectrumDef_6 v (jInv W / 1728)) + primeSpectrumDef_28 v W ∧
      3 * primeSpectrumPrimeSpectrumDef_2 v W ≤ max 0 (valPrimeSpectrumDef_6 v (jInv W / 1728)) + primeSpectrumDef_28 v W ∧
      2 * primeSpectrumPrimeSpectrumDef_16 v W ≤ max 0 (valPrimeSpectrumDef_6 v (jInv W / 1728 - 1)) + primeSpectrumDef_28 v W := by
  have hshift := abelian_heights_eq_lem_1360 v hΔ
  have o := abelian_heights_ne_zero_lem_342 v
  obtain ⟨h_step_hyp_9448, h_step_hyp_7598⟩ := abelian_heights_eq_lem_1002 v hΔ hc₄ h_ne_zero_hyp_1800
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hk : (1728 : F) * W.Δ ≠ 0 := mul_ne_zero h1728 hΔ
  have e₁ := W.c_relation
  have u₁ := abelian_heights_le_lem_776 v (pow_ne_zero 3 hc₄) (pow_ne_zero 2 h_ne_zero_hyp_1800) (e₁ ▸ hk)
  rw [← e₁, abelian_heights_eq_lem_828 v h1728 hΔ, val_iff_lem_470, val_iff_lem_470] at u₁
  have e₂ : W.c₄ ^ 3 - 1728 * W.Δ = W.c₆ ^ 2 := by linear_combination -e₁
  have tensorLiouvilleDef_56 := abelian_heights_le_lem_776 v (pow_ne_zero 3 hc₄) hk (e₂ ▸ pow_ne_zero 2 h_ne_zero_hyp_1800)
  rw [e₂, abelian_heights_eq_lem_828 v h1728 hΔ, val_iff_lem_470, val_iff_lem_470] at tensorLiouvilleDef_56
  have e₃ : W.c₆ ^ 2 - -(1728 * W.Δ) = W.c₄ ^ 3 := by linear_combination e₁
  have u₃ := abelian_heights_le_lem_776 v (pow_ne_zero 2 h_ne_zero_hyp_1800) (neg_ne_zero.2 hk)
    (e₃ ▸ pow_ne_zero 3 hc₄)
  rw [e₃, val_iff_lem_224, abelian_heights_eq_lem_828 v h1728 hΔ, val_iff_lem_470, val_iff_lem_470] at u₃
  unfold primeSpectrumDef_28 primeSpectrumPrimeSpectrumDef_2 primeSpectrumPrimeSpectrumDef_16
  rw [h_step_hyp_9448, h_step_hyp_7598]
  push_cast at u₁ tensorLiouvilleDef_56 u₃ ⊢
  omega

private lemma prime_spectrum_fin_place_ideal_norm_ne_zero_lem : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

private lemma prime_spectrum_fin_place_ideal_norm_eq_lem_4 {y : F} (hy : y ≠ 0) :
    log⁺ (FinitePlace.equivHeightOneSpectrum.symm v y) =
      ((max 0 (-valPrimeSpectrumDef_6 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding',
    val_eq_lem_60 v hy, WithZero.exp_eq_coe_ofAdd,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [show ∀ r : ℝ, log⁺ r = max 0 (log r) from fun r => rfl, Real.log_zpow, Int.cast_max,
    Int.cast_zero, max_mul_of_nonneg _ _ (prime_spectrum_fin_place_ideal_norm_ne_zero_lem v), zero_mul]

end Local

section IsPrimeSpectrumIdealNormIdealExistsPred50

variable {F : Type} [Field F] [NumberField F]

private lemma prime_spectrum_log_height_le_of_sum_lem_2 {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (-valPrimeSpectrumDef_6 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w y) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hfin : ∑ᶠ w : FinitePlace F, log⁺ (w y) = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      ((max 0 (-valPrimeSpectrumDef_6 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_congr fun v => prime_spectrum_fin_place_ideal_norm_eq_lem_4 v hy
  linarith

private lemma prime_spectrum_log_height_le_of_sum_lem {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (valPrimeSpectrumDef_6 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  have h := prime_spectrum_log_height_le_of_sum_lem_2 (inv_ne_zero hy)
  simp only [val_iff_lem_382, neg_neg] at h
  rwa [Height.logHeight₁_inv] at h

private lemma prime_spectrum_val_abs_ne_lem_8 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  have h : (Function.mulSupport fun w : FinitePlace F => w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  refine (h.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset ?_
  intro v core_arithmetic_eq_lem_15176
  simp only [Set.mem_preimage, Function.mem_mulSupport, Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', ne_eq,
    NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
      (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v))]
  exact core_arithmetic_eq_lem_15176

private lemma prime_spectrum_abs_not_lem_2 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt v y 0}.Finite := by
  by_cases hy : y = 0
  · simp [DivAt, hy]
  refine (prime_spectrum_val_abs_ne_lem_8 hy).subset fun v core_arithmetic_eq_lem_15176 => ?_
  simp only [Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
  intro h
  exact core_arithmetic_eq_lem_15176 (by simp [DivAt, h])

private lemma ideal_norm_ideal_le_of_prime_spectrum_lem_62 {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
    {f g h : HeightOneSpectrum (𝓞 F) → ℤ} (hf : ∀ v ∉ S, f v = 0) (hg : ∀ v ∉ S, g v = 0)
    (hh : ∀ v ∉ S, h v = 0) (hle : ∀ v, f v ≤ g v + h v) :
    ∑ᶠ v, (f v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v, (g v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        ∑ᶠ v, (h v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have fin : ∀ k : HeightOneSpectrum (𝓞 F) → ℤ, (∀ v ∉ S, k v = 0) →
      (Function.support fun v => (k v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite :=
    fun k hk => hS.subset fun v core_arithmetic_eq_lem_15176 => by
      by_contra h_mem_hyp_2832
      exact core_arithmetic_eq_lem_15176 (by simp [hk v h_mem_hyp_2832])
  rw [← finsum_add_distrib (fin g hg) (fin h hh)]
  refine finsum_le_finsum (fin f hf) ?_ fun v => ?_
  · refine (fin (g + h) fun v core_arithmetic_eq_lem_15176 => by simp [hg v core_arithmetic_eq_lem_15176, hh v core_arithmetic_eq_lem_15176]).subset fun v core_arithmetic_eq_lem_15176 => ?_
    simp only [Function.mem_support, Pi.add_apply, Int.cast_add] at core_arithmetic_eq_lem_15176 ⊢
    rwa [← add_mul] at core_arithmetic_eq_lem_15176
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by rw [← Int.cast_add]; exact Int.cast_le.2 (hle v))
      (prime_spectrum_fin_place_ideal_norm_ne_zero_lem v)

end IsPrimeSpectrumIdealNormIdealExistsPred50

theorem abelian_heights_eq_lem_2426 : PrimeSpectrumIdealNormIdealStruct12 := by
  intro F _ _ W hΔ hc₄ h_ne_zero_hyp_1800
  set x := jInv W / 1728 with h_step_hyp_6264
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := by
    rw [h_step_hyp_6264, jInv]
    exact div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h1728
  have h_ne_zero_hyp_1438 : x - 1 ≠ 0 := by
    rw [h_step_hyp_6264, jInv, sub_ne_zero]
    intro h
    rw [div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
    apply h_ne_zero_hyp_1800
    have := W.c_relation
    have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | ¬ DivAt v W.a₁ 0} ∪ {v | ¬ DivAt v W.a₂ 0} ∪ {v | ¬ DivAt v W.a₃ 0} ∪
      {v | ¬ DivAt v W.a₄ 0} ∪ {v | ¬ DivAt v W.a₆ 0} ∪ {v | v.valuation F W.Δ ≠ 1} ∪
      {v | v.valuation F W.c₄ ≠ 1} ∪ {v | v.valuation F W.c₆ ≠ 1} ∪
      {v | v.valuation F (1728 : F) ≠ 1} with h_step_hyp_43226
  have hS : S.Finite := by
    simp only [h_step_hyp_43226]
    exact ((((((((prime_spectrum_abs_not_lem_2 _).union (prime_spectrum_abs_not_lem_2 _)).union
      (prime_spectrum_abs_not_lem_2 _)).union (prime_spectrum_abs_not_lem_2 _)).union (prime_spectrum_abs_not_lem_2 _)).union
      (prime_spectrum_val_abs_ne_lem_8 hΔ)).union (prime_spectrum_val_abs_ne_lem_8 hc₄)).union
      (prime_spectrum_val_abs_ne_lem_8 h_ne_zero_hyp_1800)).union (prime_spectrum_val_abs_ne_lem_8 h1728)
  have out : ∀ v ∉ S, minDiscOrd v W = 0 ∧ primeSpectrumPrimeSpectrumDef_2 v W = 0 ∧ primeSpectrumPrimeSpectrumDef_16 v W = 0 ∧
      primeSpectrumDef_28 v W = 0 ∧ valPrimeSpectrumDef_6 v x = 0 ∧ valPrimeSpectrumDef_6 v (x - 1) = 0 := by
    intro v core_arithmetic_eq_lem_15176
    simp only [h_step_hyp_43226, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at core_arithmetic_eq_lem_15176
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, h_val_hyp_224⟩, h_step_hyp_4412⟩, h_step_hyp_45040⟩, h_step_hyp_12192⟩ := core_arithmetic_eq_lem_15176
    rw [val_iff_lem_6 v hΔ] at h_val_hyp_224
    rw [val_iff_lem_6 v hc₄] at h_step_hyp_4412
    rw [val_iff_lem_6 v h_ne_zero_hyp_1800] at h_step_hyp_45040
    rw [val_iff_lem_6 v h1728] at h_step_hyp_12192
    have hn : minDiscOrd v W = 0 := by
      refine Nat.le_zero.1 (Nat.sInf_le ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, h₁, h₂, h₃, h₄, h₆⟩, ?_⟩)
      rw [abelian_heights_iff_lem_12 v hΔ]
      omega
    have hs : primeSpectrumPrimeSpectrumDef_12 v W = 0 := by
      simp [primeSpectrumPrimeSpectrumDef_12, hn, h_val_hyp_224]
    obtain ⟨h_step_hyp_9448, h_step_hyp_7598⟩ := abelian_heights_eq_lem_1002 v hΔ hc₄ h_ne_zero_hyp_1800
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
    · simp [primeSpectrumPrimeSpectrumDef_2, hs, h_step_hyp_4412]
    · simp [primeSpectrumPrimeSpectrumDef_16, hs, h_step_hyp_45040]
    · simp [primeSpectrumDef_28, primeSpectrumPrimeSpectrumDef_2, primeSpectrumPrimeSpectrumDef_16, hs, h_step_hyp_4412, h_step_hyp_45040, hn, h_step_hyp_12192]
    · rw [h_step_hyp_9448]
      omega
    · rw [h_step_hyp_7598]
      omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hH : ht x = logHeight₁ x / finrank ℚ F := rfl
  rw [hH]
  set G := ∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal)
  refine ⟨?_, ?_, ?_⟩
  · have key := ideal_norm_ideal_le_of_prime_spectrum_lem_62 hS (f := fun v => (minDiscOrd v W : ℤ))
      (g := fun v => max 0 (-valPrimeSpectrumDef_6 v x)) (h := fun v => primeSpectrumDef_28 v W)
      (fun v core_arithmetic_eq_lem_15176 => by simp [(out v core_arithmetic_eq_lem_15176).1]) (fun v core_arithmetic_eq_lem_15176 => by simp [(out v core_arithmetic_eq_lem_15176).2.2.2.2.1])
      (fun v core_arithmetic_eq_lem_15176 => (out v core_arithmetic_eq_lem_15176).2.2.2.1) (fun v => (abelian_heights_le_lem_1072 v hΔ hc₄ h_ne_zero_hyp_1800).1)
    have hp := prime_spectrum_log_height_le_of_sum_lem_2 (F := F) hx0
    simp only [Int.cast_natCast] at key
    rw [logMinDisc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · have key := ideal_norm_ideal_le_of_prime_spectrum_lem_62 hS (f := fun v => 3 * primeSpectrumPrimeSpectrumDef_2 v W)
      (g := fun v => max 0 (valPrimeSpectrumDef_6 v x)) (h := fun v => primeSpectrumDef_28 v W)
      (fun v core_arithmetic_eq_lem_15176 => by simp [(out v core_arithmetic_eq_lem_15176).2.1]) (fun v core_arithmetic_eq_lem_15176 => by simp [(out v core_arithmetic_eq_lem_15176).2.2.2.2.1])
      (fun v core_arithmetic_eq_lem_15176 => (out v core_arithmetic_eq_lem_15176).2.2.2.1) (fun v => (abelian_heights_le_lem_1072 v hΔ hc₄ h_ne_zero_hyp_1800).2.1)
    have hz := prime_spectrum_log_height_le_of_sum_lem (F := F) hx0
    rw [mul_div_assoc', mul_finsum, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    linarith
  · have key := ideal_norm_ideal_le_of_prime_spectrum_lem_62 hS (f := fun v => 2 * primeSpectrumPrimeSpectrumDef_16 v W)
      (g := fun v => max 0 (valPrimeSpectrumDef_6 v (x - 1))) (h := fun v => primeSpectrumDef_28 v W)
      (fun v core_arithmetic_eq_lem_15176 => by simp [(out v core_arithmetic_eq_lem_15176).2.2.1]) (fun v core_arithmetic_eq_lem_15176 => by simp [(out v core_arithmetic_eq_lem_15176).2.2.2.2.2])
      (fun v core_arithmetic_eq_lem_15176 => (out v core_arithmetic_eq_lem_15176).2.2.2.1) (fun v => (abelian_heights_le_lem_1072 v hΔ hc₄ h_ne_zero_hyp_1800).2.2)
    have hz := prime_spectrum_log_height_le_of_sum_lem (F := F) h_ne_zero_hyp_1438
    have hsub := Height.logHeight₁_sub_le x (1 : F)
    rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at hsub
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    rw [mul_div_assoc', mul_finsum, ← add_div,
      show log 2 = (finrank ℚ F : ℝ) * log 2 / finrank ℚ F by field_simp, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    linarith

end Corollaries
