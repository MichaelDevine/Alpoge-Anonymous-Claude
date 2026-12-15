module

public import Proofs.AbelianHeights.CorollariesNumberFieldSchemesCurvesStruct92

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma abelian_heights_le_lem_274 {x : WithZero (Multiplicative ℤ)}
    (h : WithZero.exp (-1) < x) : 1 ≤ x := by
  have hx : x ≠ 0 := ne_zero_of_lt h
  rw [← WithZero.exp_zero, ← WithZero.le_log_iff_exp_le hx]
  have := (WithZero.lt_log_iff_exp_lt hx).2 h
  omega

private lemma prime_spectrum_fin_place_ideal_norm_ne_zero_lem (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_natCast_nonneg _

private lemma abelian_heights_eq_zero_of_prime_spectrum_val_lem_8 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h₁ : v.valuation F W.a₁ ≤ 1) (h₂ : v.valuation F W.a₂ ≤ 1)
    (h₃ : v.valuation F W.a₃ ≤ 1) (h₄ : v.valuation F W.a₄ ≤ 1) (h₆ : v.valuation F W.a₆ ≤ 1)
    (hinv : v.valuation F W.Δ⁻¹ ≤ 1) : condExp v W = 0 := by
  have artin_galois_exists_of_submodule_matrix_lem : minDiscOrd v W = 0 := by
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, ?_⟩, ?_⟩)
    · simp only [IntegralAt, DivAt, Nat.cast_zero, neg_zero, WithZero.exp_zero]
      exact ⟨h₁, h₂, h₃, h₄, h₆⟩
    · have hpos : 0 < v.valuation F W.Δ := by
        rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
        exact hΔ
      rw [map_inv₀, inv_le_one₀ hpos] at hinv
      simp only [DivAt, not_le]
      exact lt_of_lt_of_le (by simp) hinv
  simp [condExp, artin_galois_exists_of_submodule_matrix_lem]

private lemma val_lt_of_prime_spectrum_lem_32 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h : condExp v W = 1) : 1 < v.valuation F (jInv W) := by
  have artin_galois_exists_of_submodule_matrix_lem : minDiscOrd v W ≠ 0 := by
    intro h0
    simp [condExp, h0] at h
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hc₄⟩ : ∃ W', IsModelAt v W W' ∧
      ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 := by
    by_contra coeff_ne_zero_of_val_lem
    simp [condExp, artin_galois_exists_of_submodule_matrix_lem, coeff_ne_zero_of_val_lem] at h
  have log_height_le_lem_26 : DivAt v (C • W).Δ 1 := by
    by_contra hnd
    exact artin_galois_exists_of_submodule_matrix_lem (Nat.sInf_eq_zero.2 (Or.inl ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, by simpa using hnd⟩))
  have h_step_hyp_55418 : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (by simp) hΔ
  have hj : jInv W = (C • W).c₄ ^ 3 / (C • W).Δ := by
    rw [jInv, variableChange_c₄, variableChange_Δ]
    field_simp
  have hc : 1 ≤ v.valuation F (C • W).c₄ :=
    abelian_heights_le_lem_274 (by simpa [DivAt] using hc₄)
  rw [hj, map_div₀, map_pow, lt_div_iff₀ ((Valuation.pos_iff _).2 h_step_hyp_55418), one_mul]
  calc v.valuation F (C • W).Δ ≤ WithZero.exp (-1) := by simpa [DivAt] using log_height_le_lem_26
    _ < 1 := by simp
    _ ≤ v.valuation F (C • W).c₄ ^ 3 := one_le_pow₀ hc

private lemma val_le_of_prime_spectrum_lem_48 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (condExp v W : ℝ) ≤ (if 1 < v.valuation F (jInv W) then 1 else 0) +
      2 * (if condExp v W = 2 then 1 else 0) := by
  have hle : condExp v W ≤ 2 := by
    unfold condExp
    split_ifs <;> omega
  rcases (by omega : condExp v W = 0 ∨ condExp v W = 1 ∨ condExp v W = 2) with h | h | h
  · rw [h]
    split_ifs <;> norm_num
  · simp only [h, val_lt_of_prime_spectrum_lem_32 v W hΔ h, ↓reduceIte]
    norm_num
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

theorem prime_spectrum_eq_lem_12 : AbelianHeightsStruct210 := by
  intro F _ _ W hΔ
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hL : ∀ v, 0 ≤ L v := fun v => prime_spectrum_fin_place_ideal_norm_ne_zero_lem v
  have matrix_linear_le_lem_250 : 0 ≤ primeSpectrumIdealNormIdealDef_14 W :=
    div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => hL v) (Nat.cast_nonneg _)
  refine ⟨?_, matrix_linear_le_lem_250⟩
  let S : Set (HeightOneSpectrum (𝓞 F)) :=
    HeightOneSpectrum.Support (𝓞 F) W.a₁ ∪ HeightOneSpectrum.Support (𝓞 F) W.a₂ ∪
      HeightOneSpectrum.Support (𝓞 F) W.a₃ ∪ HeightOneSpectrum.Support (𝓞 F) W.a₄ ∪
      HeightOneSpectrum.Support (𝓞 F) W.a₆ ∪ HeightOneSpectrum.Support (𝓞 F) W.Δ⁻¹ ∪
      HeightOneSpectrum.Support (𝓞 F) (jInv W)
  have hS : S.Finite := by
    simp only [S]
    repeat' apply Set.Finite.union
    all_goals exact HeightOneSpectrum.Support.finite _ _
  have h_diff_on_diff_eventually_hyp : ∀ v ∉ S, condExp v W = 0 := by
    intro v core_arithmetic_eq_lem_15176
    simp only [S, Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, not_or,
      not_lt] at core_arithmetic_eq_lem_15176
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, hinv⟩, -⟩ := core_arithmetic_eq_lem_15176
    exact abelian_heights_eq_zero_of_prime_spectrum_val_lem_8 v W hΔ h₁ h₂ h₃ h₄ h₆ hinv
  have h_step_hyp_59630 : ∀ v ∉ S, ¬ 1 < v.valuation F (jInv W) := fun v core_arithmetic_eq_lem_15176 h =>
    core_arithmetic_eq_lem_15176 (Set.mem_union_right _ h)
  have e₁ : ∑ᶠ v, (condExp v W : ℝ) * L v = ∑ v ∈ hS.toFinset, (condExp v W : ℝ) * L v := by
    refine finsum_eq_sum_of_support_subset _ fun v core_arithmetic_eq_lem_15176 => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [h_diff_on_diff_eventually_hyp v h] at core_arithmetic_eq_lem_15176
  have e₂ : ∑ᶠ (v) (_ : 1 < v.valuation F (jInv W)), L v =
      ∑ v ∈ hS.toFinset, if 1 < v.valuation F (jInv W) then L v else 0 := by
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v core_arithmetic_eq_lem_15176 => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [h_step_hyp_59630 v h] at core_arithmetic_eq_lem_15176
  have e₃ : ∑ᶠ (v) (_ : condExp v W = 2), L v =
      ∑ v ∈ hS.toFinset, if condExp v W = 2 then L v else 0 := by
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v core_arithmetic_eq_lem_15176 => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [h_diff_on_diff_eventually_hyp v h] at core_arithmetic_eq_lem_15176
  simp only [logTameCond, IsPrimeSpectrumIdealNormIdealLtPred2, primeSpectrumIdealNormIdealDef_14]
  rw [e₁, e₂, e₃, mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
  calc (condExp v W : ℝ) * L v ≤ ((if 1 < v.valuation F (jInv W) then 1 else 0) +
      2 * (if condExp v W = 2 then 1 else 0)) * L v :=
        mul_le_mul_of_nonneg_right (val_le_of_prime_spectrum_lem_48 v W hΔ) (hL v)
    _ = _ := by split_ifs <;> ring

end Corollaries
