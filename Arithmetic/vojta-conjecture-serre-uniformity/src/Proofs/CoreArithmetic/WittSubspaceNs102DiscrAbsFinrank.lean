module
public import Proofs.WittSubspace.WittSubspaceNs102PrimeSpectrumAbs
public import Proofs.WittSubspace.WittSubspaceNs102MvpolyPolyFinPart2

@[expose] public section

namespace WittSubspaceNs102

open NumberField IsDedekindDomain Real Module AbcStatement

variable {F : Type} [Field F] [NumberField F]

theorem discr_abs_prop_of_finrank_lem_2 {d : ℕ} {ε A : ℝ} (h : ArtinGaloisNs1958 d ε A) (hd : finrank ℚ F = d) :
    IsFinPlaceLogHeightDiscrNeZeroPred F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx0 hx1 => h F hd x hx0 hx1

theorem core_arithmetic_le_lem_2732 {κ c : ℝ} (habc : IsFinPlaceLogHeightDiscrNeZeroPred F κ c) (hκ : 0 ≤ κ) {j : F} (hj0 : j ≠ 0)
    (hj1 : j ≠ 1728) {n M : ℕ} (core_arithmetic_eq_lem_23628 : 6 ∣ n) (hn : n ≠ 0) (hM : 0 < M) {η : ℝ}
    (hE : idealNormIdealDiscrDef (primeSpectrumDef_66 n j) + idealNormIdealDiscrDef (primeSpectrumDef_38 n M j) ≤ η * (ht j + 1))
    (hθ : κ * (5 / 6 + 1 / M + η) < 1) :
    ht j ≤ (κ * (log n + η + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + η)) := by
  set x : F := j / 1728 with h_step_hyp_6264
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := div_ne_zero hj0 h1728
  have hx1 : x ≠ 1 := by
    intro h
    apply hj1
    rw [h_step_hyp_6264, div_eq_one_iff_eq h1728] at h
    exact h
  have h1 := habc x hx0 hx1
  have h2 := witt_subspace_le_lem_518 hj0 hj1 core_arithmetic_eq_lem_23628 hn hM
  have h3 : ht j ≤ ht x + log 1728 := by
    have := witt_subspace_le_lem_250 j (n := 1728) (by norm_num)
    simpa using this
  have h_step_hyp_27092 : 0 < 1 - κ * (5 / 6 + 1 / M + η) := by linarith
  rw [le_div_iff₀ h_step_hyp_27092]
  nlinarith [mul_le_mul_of_nonneg_left h2 hκ, mul_le_mul_of_nonneg_left hE hκ]

noncomputable def IsCoreArithmeticLePred170 (κ : ℝ) : ℕ := ⌈36 * κ / (6 - 5 * κ)⌉₊ + 1

theorem core_arithmetic_le_lem_4684 {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 6 / 5) :
    0 < IsCoreArithmeticLePred170 κ ∧
      κ * (5 / 6 + 1 / IsCoreArithmeticLePred170 κ + 2 / IsCoreArithmeticLePred170 κ) ≤ 1 - (6 - 5 * κ) / 12 := by
  have hpos : 0 < 6 - 5 * κ := by linarith
  have hM : 36 * κ / (6 - 5 * κ) < (IsCoreArithmeticLePred170 κ : ℝ) := by
    unfold IsCoreArithmeticLePred170
    push_cast
    linarith [Nat.le_ceil (36 * κ / (6 - 5 * κ))]
  have h_lt_hyp_2154 : (0 : ℝ) < IsCoreArithmeticLePred170 κ :=
    lt_of_le_of_lt (div_nonneg (by linarith) hpos.le) hM
  refine ⟨by exact_mod_cast h_lt_hyp_2154, ?_⟩
  have hlt : 36 * κ < IsCoreArithmeticLePred170 κ * (6 - 5 * κ) := by rwa [div_lt_iff₀ hpos] at hM
  have key : 3 * κ / IsCoreArithmeticLePred170 κ < (6 - 5 * κ) / 12 := by
    rw [div_lt_div_iff₀ h_lt_hyp_2154 (by norm_num)]
    nlinarith
  have e : κ * (5 / 6 + 1 / (IsCoreArithmeticLePred170 κ : ℝ) + 2 / IsCoreArithmeticLePred170 κ) =
      5 * κ / 6 + 3 * κ / IsCoreArithmeticLePred170 κ := by ring
  rw [e]
  linarith

end WittSubspaceNs102
