module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

public section

namespace Corollaries

open IsDedekindDomain NumberField Real Module Height AbcStatement

variable {F : Type} [Field F] [NumberField F]

section Local

variable (v : HeightOneSpectrum (𝓞 F))

private lemma val_eq_lem_60 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-valPrimeSpectrumDef_6 v x) := by
  rw [valPrimeSpectrumDef_6, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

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

private lemma abelian_heights_ne_zero_of_val_lem {x : F} (hx : x ≠ 0) (h : v.valuation F x = 1) : valPrimeSpectrumDef_6 v x = 0 := by
  rw [val_eq_lem_60 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero] at h
  exact h

private lemma abelian_heights_le_lem_776 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) :
    min (valPrimeSpectrumDef_6 v a) (valPrimeSpectrumDef_6 v b) ≤ valPrimeSpectrumDef_6 v (a - b) := by
  have h := Valuation.map_sub (v.valuation F) a b
  rw [val_eq_lem_60 v hab, val_eq_lem_60 v ha, val_eq_lem_60 v hb] at h
  rcases le_total (-valPrimeSpectrumDef_6 v a) (-valPrimeSpectrumDef_6 v b) with h' | h'
  · rw [max_eq_right (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega
  · rw [max_eq_left (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega

private lemma abelian_heights_eq_lem_146 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (h_eq_hyp_1426 : W.c₄ ≠ 0) :
    valPrimeSpectrumDef_6 v (jInv W / 1728) = 3 * valPrimeSpectrumDef_6 v W.c₄ - valPrimeSpectrumDef_6 v W.Δ - valPrimeSpectrumDef_6 v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have e : jInv W / 1728 = W.c₄ ^ 3 * (W.Δ⁻¹ * (1728 : F)⁻¹) := by
    rw [jInv]
    ring
  rw [e, abelian_heights_eq_lem_828 v (pow_ne_zero 3 h_eq_hyp_1426) (mul_ne_zero (inv_ne_zero hΔ) (inv_ne_zero h1728)),
    abelian_heights_eq_lem_828 v (inv_ne_zero hΔ) (inv_ne_zero h1728), val_iff_lem_470, val_iff_lem_382, val_iff_lem_382]
  push_cast
  ring

private lemma abelian_heights_le_lem_668 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (h_eq_hyp_1426 : W.c₄ ≠ 0)
    (h_step_hyp_53056 : W.c₆ ≠ 0) :
    (minDiscOrd v W : ℤ) + valPrimeSpectrumDef_6 v (1728 : F) ≤
      max 0 (-valPrimeSpectrumDef_6 v (jInv W / 1728)) + primeSpectrumDef_28 v W := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
  have core_arithmetic_eq_lem_23628 : min (valPrimeSpectrumDef_6 v (W.c₄ ^ 3)) (valPrimeSpectrumDef_6 v (1728 * W.Δ)) ≤ valPrimeSpectrumDef_6 v (W.c₆ ^ 2) := by
    rw [hrel]
    exact abelian_heights_le_lem_776 v (pow_ne_zero 3 h_eq_hyp_1426) (mul_ne_zero h1728 hΔ)
      (hrel ▸ pow_ne_zero 2 h_step_hyp_53056)
  rw [val_iff_lem_470, val_iff_lem_470, abelian_heights_eq_lem_828 v h1728 hΔ] at core_arithmetic_eq_lem_23628
  rw [abelian_heights_eq_lem_146 v hΔ h_eq_hyp_1426]
  simp only [primeSpectrumDef_28, primeSpectrumPrimeSpectrumDef_2, primeSpectrumPrimeSpectrumDef_16, primeSpectrumPrimeSpectrumDef_12]
  push_cast at core_arithmetic_eq_lem_23628 ⊢
  omega

end Local

section Finite

private lemma ideal_norm_ideal_lt_of_fin_place_lem_2 (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma abelian_heights_eq_lem_1498 {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma fin_place_ideal_norm_eq_of_prime_spectrum_lem_26 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    FinitePlace.mk v y = (Ideal.absNorm v.asIdeal : ℝ) ^ (-valPrimeSpectrumDef_6 v y) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', val_eq_lem_60 v hy, abelian_heights_eq_lem_1498]
  push_cast
  rfl

private lemma fin_place_ideal_norm_eq_of_prime_spectrum_lem_30 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    log (FinitePlace.mk v y) = -(valPrimeSpectrumDef_6 v y : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_26 v hy, Real.log_zpow]
  push_cast
  ring

private lemma prime_spectrum_fin_place_ideal_norm_eq_lem_4 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    posLog (FinitePlace.mk v y) =
      ((max 0 (-valPrimeSpectrumDef_6 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [posLog, fin_place_ideal_norm_eq_of_prime_spectrum_lem_30 v hy]
  have hL := ideal_norm_ideal_lt_of_fin_place_lem_2 v
  rcases le_total 0 (-valPrimeSpectrumDef_6 v y) with h | h
  · rw [max_eq_right h, max_eq_right]
    · push_cast
      ring
    · have : (0 : ℝ) ≤ -(valPrimeSpectrumDef_6 v y : ℝ) := by exact_mod_cast h
      nlinarith
  · rw [max_eq_left h, max_eq_left]
    · simp
    · have : -(valPrimeSpectrumDef_6 v y : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith

private lemma prime_spectrum_fin_place_supp_finite_lem (y : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace F ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 F) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v core_arithmetic_eq_lem_15176 ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at core_arithmetic_eq_lem_15176 ⊢
  intro h1
  exact core_arithmetic_eq_lem_15176 (by rw [h1, Real.posLog_one])

private lemma prime_spectrum_val_abs_ne_lem_8 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((prime_spectrum_fin_place_supp_finite_lem y).union (prime_spectrum_fin_place_supp_finite_lem y⁻¹)).subset fun v core_arithmetic_eq_lem_15176 ↦ ?_
  have hv' : valPrimeSpectrumDef_6 v y ≠ 0 := by
    intro h
    apply core_arithmetic_eq_lem_15176
    rw [val_eq_lem_60 v hy, h, neg_zero, WithZero.exp_zero]
  have hL := ideal_norm_ideal_lt_of_fin_place_lem_2 v
  simp only [Set.mem_union, Function.mem_support]
  rw [prime_spectrum_fin_place_ideal_norm_eq_lem_4 v hy, prime_spectrum_fin_place_ideal_norm_eq_lem_4 v (inv_ne_zero hy), val_iff_lem_382]
  rcases lt_or_gt_of_ne hv' with h | h
  · left
    have : (0 : ℝ) < ((max 0 (-valPrimeSpectrumDef_6 v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity
  · right
    have : (0 : ℝ) < ((max 0 (- -valPrimeSpectrumDef_6 v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity

private lemma prime_spectrum_abs_not_lem_4 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt v y 0}.Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [DivAt, hy]
  refine (prime_spectrum_val_abs_ne_lem_8 hy).subset fun v core_arithmetic_eq_lem_15176 h ↦ core_arithmetic_eq_lem_15176 ?_
  simp [DivAt, h]

private lemma abelian_heights_eq_zero_of_prime_spectrum_val_lem_6 {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hW : IntegralAt v W) (hΔ : v.valuation F W.Δ = 1) : minDiscOrd v W = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hW⟩, ?_⟩)
  simp only [DivAt, hΔ, zero_add, Nat.cast_one]
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private def IsPrimeValAbsExistsPred2 (W : WeierstrassCurve F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | ¬ IntegralAt v W} ∪ {v | v.valuation F W.Δ ≠ 1} ∪ {v | v.valuation F W.c₄ ≠ 1} ∪
    {v | v.valuation F W.c₆ ≠ 1} ∪ {v | v.valuation F (1728 : F) ≠ 1}

private lemma prime_spectrum_prime_abs_mem_lem {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (h_eq_hyp_1426 : W.c₄ ≠ 0)
    (h_step_hyp_53056 : W.c₆ ≠ 0) : (IsPrimeValAbsExistsPred2 W).Finite := by
  refine ((((?_ : Set.Finite _).union (prime_spectrum_val_abs_ne_lem_8 hΔ)).union
    (prime_spectrum_val_abs_ne_lem_8 h_eq_hyp_1426)).union (prime_spectrum_val_abs_ne_lem_8 h_step_hyp_53056)).union
    (prime_spectrum_val_abs_ne_lem_8 (by norm_num))
  refine ((((prime_spectrum_abs_not_lem_4 W.a₁).union (prime_spectrum_abs_not_lem_4 W.a₂)).union
    (prime_spectrum_abs_not_lem_4 W.a₃)).union ((prime_spectrum_abs_not_lem_4 W.a₄).union
    (prime_spectrum_abs_not_lem_4 W.a₆))).subset fun v core_arithmetic_eq_lem_15176 ↦ ?_
  simp only [Set.mem_ofPred_eq, IntegralAt, not_and_or] at core_arithmetic_eq_lem_15176
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

private lemma abelian_heights_eq_zero_of_prime_spectrum_lem_8 {W : WeierstrassCurve F} {v : HeightOneSpectrum (𝓞 F)}
    (hΔ : W.Δ ≠ 0) (h_eq_hyp_1426 : W.c₄ ≠ 0) (h_step_hyp_53056 : W.c₆ ≠ 0) (core_arithmetic_eq_lem_15176 : v ∉ IsPrimeValAbsExistsPred2 W) :
    minDiscOrd v W = 0 ∧ valPrimeSpectrumDef_6 v (1728 : F) = 0 ∧ primeSpectrumDef_28 v W = 0 := by
  simp only [IsPrimeValAbsExistsPred2, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at core_arithmetic_eq_lem_15176
  obtain ⟨⟨⟨⟨hW, h_val_hyp_224⟩, h_val_hyp_28⟩, h_le_hyp_9886⟩, h_step_hyp_12192⟩ := core_arithmetic_eq_lem_15176
  have hn := abelian_heights_eq_zero_of_prime_spectrum_val_lem_6 hW h_val_hyp_224
  have h1728 := abelian_heights_ne_zero_of_val_lem v (by norm_num) h_step_hyp_12192
  have h_eq_hyp_6662 := abelian_heights_ne_zero_of_val_lem v hΔ h_val_hyp_224
  have h_eq_hyp_1866 := abelian_heights_ne_zero_of_val_lem v h_eq_hyp_1426 h_val_hyp_28
  have h_eq_hyp_2874 := abelian_heights_ne_zero_of_val_lem v h_step_hyp_53056 h_le_hyp_9886
  refine ⟨hn, h1728, ?_⟩
  simp only [primeSpectrumDef_28, primeSpectrumPrimeSpectrumDef_2, primeSpectrumPrimeSpectrumDef_16, primeSpectrumPrimeSpectrumDef_12, hn, h1728, h_eq_hyp_6662, h_eq_hyp_1866, h_eq_hyp_2874]
  norm_num

private lemma prime_spectrum_ideal_norm_eq_of_sum_lem_6 :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (valPrimeSpectrumDef_6 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have mvpoly_poly_tot_deg_le_lem_206 := FinitePlace.prod_eq_inv_abs_norm h1728
  have hnorm : Algebra.norm ℚ (1728 : F) = 1728 ^ finrank ℚ F := by
    rw [show (1728 : F) = algebraMap ℚ F 1728 by norm_num, Algebra.norm_algebraMap]
  rw [hnorm] at mvpoly_poly_tot_deg_le_lem_206
  have diff_on_diff_exists_lem_8 := congrArg Real.log mvpoly_poly_tot_deg_le_lem_206
  rw [Real.log_finprod (f := fun w : FinitePlace F ↦ w (1728 : F))
    fun w ↦ FinitePlace.pos_iff.2 h1728] at diff_on_diff_exists_lem_8
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk v (1728 : F)) =
      ∑ᶠ w : FinitePlace F, log (w (1728 : F)) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log (w (1728 : F)))
  rw [← h1] at diff_on_diff_exists_lem_8
  have h2 : ∀ v : HeightOneSpectrum (𝓞 F), (valPrimeSpectrumDef_6 v (1728 : F) : ℝ) *
      log (Ideal.absNorm v.asIdeal) = -log (FinitePlace.mk v (1728 : F)) := by
    intro v
    rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_30 v h1728]
    ring
  simp_rw [h2]
  rw [finsum_neg_distrib, diff_on_diff_exists_lem_8]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_inv, Real.log_pow]
  ring

end Finite

private lemma inf_place_prop_of_norm_sum_lem (f : ℝ → ℝ) (y : F) :
    ∑ σ : F →+* ℂ, f ‖σ y‖ = ∑ w : InfinitePlace F, (w.mult : ℝ) * f (w y) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun φ ↦ InfinitePlace.mk φ)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ f (w y)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  obtain rfl := (Finset.mem_filter.1 hφ).2
  rfl

private lemma inf_place_finrank_prop_of_norm_sum_lem (W : WeierstrassCurve F) :
    ∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w (jInv W / 1728)) +
        finrank ℚ F * log 1728 := by
  rw [← inf_place_prop_of_norm_sum_lem (fun t ↦ posLog t)]
  have h : ∀ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖) ≤ log 1728 + posLog ‖σ (jInv W / 1728)‖ := by
    intro σ
    have e : jInv W = 1728 * (jInv W / 1728) := by
      rw [mul_div_cancel₀ _ (by norm_num)]
    rw [← Real.posLog_eq_log_max_one (norm_nonneg _), e, map_mul, norm_mul, map_ofNat,
      mul_div_cancel_left₀ _ (by norm_num : (1728 : F) ≠ 0)]
    calc posLog (‖(1728 : ℂ)‖ * ‖σ (jInv W / 1728)‖)
        ≤ posLog ‖(1728 : ℂ)‖ + posLog ‖σ (jInv W / 1728)‖ := Real.posLog_mul
      _ = log 1728 + posLog ‖σ (jInv W / 1728)‖ := by
        rw [Real.posLog_eq_log (by norm_num)]
        norm_num
  calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖)
      ≤ ∑ σ : F →+* ℂ, (log 1728 + posLog ‖σ (jInv W / 1728)‖) := Finset.sum_le_sum fun σ _ ↦ h σ
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card,
        nsmul_eq_mul]
      ring

theorem abelian_heights_eq_lem_1602 : PrimeSpectrumIdealNormIdealStruct := by
  intro F _ _ W hΔ h_eq_hyp_1426 h_step_hyp_53056
  set x := jInv W / 1728 with hx
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hS := prime_spectrum_prime_abs_mem_lem hΔ h_eq_hyp_1426 h_step_hyp_53056
  have hsub : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v, v ∉ IsPrimeValAbsExistsPred2 W → f v = 0) →
      (Function.support f).Finite := fun f hf ↦
    hS.subset fun v core_arithmetic_eq_lem_15176 ↦ by_contra fun h ↦ core_arithmetic_eq_lem_15176 (hf v h)
  have exp_le_lem_374 :
      (Function.support fun v ↦ (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v core_arithmetic_eq_lem_15176 ↦ by simp [(abelian_heights_eq_zero_of_prime_spectrum_lem_8 hΔ h_eq_hyp_1426 h_step_hyp_53056 core_arithmetic_eq_lem_15176).1]
  have val_fld_640 :
      (Function.support fun v ↦ (valPrimeSpectrumDef_6 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v core_arithmetic_eq_lem_15176 ↦ by simp [(abelian_heights_eq_zero_of_prime_spectrum_lem_8 hΔ h_eq_hyp_1426 h_step_hyp_53056 core_arithmetic_eq_lem_15176).2.1]
  have h_step_hyp_51716 :
      (Function.support fun v ↦ (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v core_arithmetic_eq_lem_15176 ↦ by simp [(abelian_heights_eq_zero_of_prime_spectrum_lem_8 hΔ h_eq_hyp_1426 h_step_hyp_53056 core_arithmetic_eq_lem_15176).2.2]
  have polynomial_rings_eq_lem_5456 := prime_spectrum_fin_place_supp_finite_lem x
  have hloc : ∀ v, (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (valPrimeSpectrumDef_6 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      posLog (FinitePlace.mk v x) + (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    have hx0 : x ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero 3 h_eq_hyp_1426) hΔ) (by norm_num)
    rw [prime_spectrum_fin_place_ideal_norm_eq_lem_4 v hx0]
    have h := abelian_heights_le_lem_668 v hΔ h_eq_hyp_1426 h_step_hyp_53056
    have h_step_hyp_62280 := ideal_norm_ideal_lt_of_fin_place_lem_2 v
    have h' : (minDiscOrd v W : ℝ) + (valPrimeSpectrumDef_6 v (1728 : F) : ℝ) ≤
        ((max 0 (-valPrimeSpectrumDef_6 v x) : ℤ) : ℝ) + (primeSpectrumDef_28 v W : ℝ) := by
      exact_mod_cast h
    have key := mul_le_mul_of_nonneg_right h' h_step_hyp_62280.le
    linarith [key]
  have hfin : ∑ᶠ v, (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      ∑ᶠ v, (valPrimeSpectrumDef_6 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      ∑ᶠ v, posLog (FinitePlace.mk v x) +
        ∑ᶠ v, (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    rw [← finsum_add_distrib exp_le_lem_374 val_fld_640, ← finsum_add_distrib polynomial_rings_eq_lem_5456 h_step_hyp_51716]
    exact finsum_le_finsum (exp_le_lem_374.union val_fld_640 |>.subset (Function.support_add _ _))
      (polynomial_rings_eq_lem_5456.union h_step_hyp_51716 |>.subset (Function.support_add _ _)) hloc
  have h1728 : ∑ᶠ v, (valPrimeSpectrumDef_6 v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 :=
    prime_spectrum_ideal_norm_eq_of_sum_lem_6
  have h_eq_hyp_7622 : logHeight₁ x = ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w x) +
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), posLog (FinitePlace.mk v x) := by
    rw [NumberField.logHeight₁_eq]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w ↦ posLog (w x))).symm
  have h_mem_hyp_368 := inf_place_finrank_prop_of_norm_sum_lem W
  rw [← hx] at h_mem_hyp_368
  unfold naiveCurveHeight logMinDisc ht
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [h_eq_hyp_7622]
  linarith

end Corollaries
