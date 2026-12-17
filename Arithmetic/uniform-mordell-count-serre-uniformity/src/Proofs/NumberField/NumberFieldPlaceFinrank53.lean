module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank17
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma place_ideal_lem_11 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    posLog (FinitePlace.equivHeightOneSpectrum.symm v x⁻¹) =
      ((max 0 (aux_sym_7900 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have aux_sym_1515 : v.valuation F x⁻¹ = WithZero.exp (aux_sym_7900 v x) := by
    rw [map_inv₀, aux_sym_7900, WithZero.exp_neg, WithZero.exp_log h0]
  have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
    log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', aux_sym_1515,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change posLog (((Ideal.absNorm v.asIdeal : NNReal) ^ aux_sym_7900 v x : NNReal) : ℝ) = _
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  change max 0 (log ((Ideal.absNorm v.asIdeal : ℝ) ^ aux_sym_7900 v x)) = _
  rw [log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN.le, zero_mul]

private lemma aux_sym_5645 (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (aux_sym_7900 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
      finrank ℚ F ≤ ht x := by
  rw [ht, ← Height.logHeight₁_inv x, NumberField.logHeight₁_eq,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [place_ideal_lem_11]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

private lemma aux_sym_4979 (x : F) : ht (x - 1728) ≤ ht x + log 3456 := by
  have h1728 : ht (1728 : F) = log 1728 := by
    have h := log_lem_44 (F := F) 1728
    norm_num at h
    exact h
  have h_step_25797 : log (3456 : ℝ) = log 1728 + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h := log_le_lem_657 x 1728
  linarith

private lemma aux_le_lem_1767 (v : HeightOneSpectrum (𝓞 F)) {m : ℕ} (hm : (m : F) ≠ 0)
    (aux_sym_6589 : v.valuation F (m : F) ≠ 1) : 1 ≤ aux_sym_7900 v (m : F) := by
  have h0 : v.valuation F (m : F) ≠ 0 := by simpa using hm
  have hle : v.valuation F (m : F) ≤ 1 := by
    simpa using v.valuation_le_one (m : 𝓞 F)
  have hlt := lt_of_le_of_ne hle aux_sym_6589
  rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at hlt
  rw [aux_sym_7900]
  omega

private lemma aux_sym_8845 (m : ℕ) (hm : 1 ≤ m) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ log m := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h_step_43670 : ht (m : F) = log m := by
    have h := log_lem_44 (F := F) (m : ℤ)
    push_cast at h
    rwa [abs_of_nonneg (Nat.cast_nonneg _), max_eq_left (by exact_mod_cast hm)] at h
  refine le_trans ?_ ((aux_sym_5645 (m : F)).trans h_step_43670.le)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hout (v : HeightOneSpectrum (𝓞 F)) (aux_sym_6589 : v ∉ finsetDef_122 (m : F)) :
      v.valuation F (m : F) = 1 := by
    rw [aux_iff_lem_416 hm0] at aux_sym_6589
    exact not_not.1 aux_sym_6589
  have h1 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ∑ᶠ (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) ⊆ finsetDef_122 (m : F) := by
    intro v aux_sym_6589
    by_contra h
    exact aux_sym_6589 (by simp [hout v h])
  have h2 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ((max 0 (aux_sym_7900 v (m : F)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) ⊆
        finsetDef_122 (m : F) := by
    intro v aux_sym_6589
    by_contra h
    exact aux_sym_6589 (by simp [aux_sym_7900, hout v h])
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hN : (0 : ℝ) ≤ log (Ideal.absNorm v.asIdeal) := log_natCast_nonneg _
  rw [finsum_eq_if]
  split_ifs with aux_sym_6589
  · have h := aux_le_lem_1767 v hm0 aux_sym_6589
    have h' : (1 : ℝ) ≤ ((max 0 (aux_sym_7900 v (m : F)) : ℤ) : ℝ) := by exact_mod_cast le_max_of_le_right h
    nlinarith
  · positivity

theorem aux_lem_4665 : numberFieldFinrankIdealDef_27 :=
  fun _ _ _ x m hm ↦ ⟨aux_sym_5645 x, aux_sym_4979 x, aux_sym_8845 m hm⟩

end aux_sym_5167.AuxNs105.aux_sym_66
