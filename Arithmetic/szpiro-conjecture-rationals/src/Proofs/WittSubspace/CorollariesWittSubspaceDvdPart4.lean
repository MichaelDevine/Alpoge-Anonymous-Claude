module
public import Proofs.MatrixLinear.CorollariesMatrixLinear880

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma witt_subspace_dvd_of_padic_val_prime_lem_2 {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (core_arithmetic_eq_lem_15176 : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr core_arithmetic_exists_lem_758), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := core_arithmetic_eq_lem_15176 p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma witt_subspace_le_lem_614 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma witt_subspace_le_lem_720 {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma witt_subspace_dvd_of_prime_lem_18 {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ abelianHeightsDef_422 W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold abelianHeightsDef_422 prodDef_90
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma witt_subspace_le_lem_992 {M : ℝ} (hM : 1 ≤ M) (n : ℕ) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (1 / ((n : ℝ) + 1) / 2) := by
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have prop_fld_1244 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have h := witt_subspace_le_lem_614 hM prop_fld_1244
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have heq : 16 * 2 ^ (δ / 2) / δ ^ 2 = 16 * 2 ^ (δ / 2) * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  rw [heq] at h
  have hMp : 0 ≤ M ^ (δ / 2) := by positivity
  have hn2 : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_nonneg hn2 hMp)]

theorem witt_subspace_eq_lem_1498 : IsMatrixLinearEqPred926 := by
  intro polynomial_rings_eq_of_matrix_lem_166 lc C P h_mem_hyp_4378 hCoeff h_step_hyp_25126 h_step_hyp_43640 h_step_hyp_42308 h_step_hyp_40454 h_step_hyp_12804 h_step_hyp_19830 h_step_hyp_9386 n W L M f G θ hW hG hθ
    Ω h_step_hyp_61992 r hr val_fld_2938 q hq polynomial_rings_eq_lem_1442
  set δ : ℝ := 1 / ((n : ℝ) + 1) with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  have hidx : (1 : ℝ) / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [h_step_hyp_59250]
    push_cast
    field_simp
    ring
  obtain ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : IsPrimeEqZeroPred6 W a := h_mem_hyp_4378 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hR : IsCardAbsLePred a := hCoeff W a hE
  obtain ⟨c, hc1, h_eq_zero_hyp_128, h_step_hyp_54798⟩ := h_step_hyp_42308 W L M f a hΔ hL hM hE hf
  obtain ⟨l, combinatorics_graph_ne_zero_lem_98, h_log_le_hyp_124, h_ne_zero_hyp_908⟩ := h_step_hyp_12804 M hM
  have hNM : abelianHeightsDef_422 W ∣ M := h_step_hyp_43640 W M f a hΔ hE hf
  have h_not_hyp_204 : ¬ (l : ℤ) ∣ W.Δ := fun h => h_log_le_hyp_124 (dvd_trans (witt_subspace_dvd_of_prime_lem_18 combinatorics_graph_ne_zero_lem_98 hΔ h) hNM)
  obtain ⟨γ, hγ, h_step_hyp_29266⟩ := h_step_hyp_40454 W M l f a G hM hE hf hG combinatorics_graph_ne_zero_lem_98 h_log_le_hyp_124 h_not_hyp_204
  obtain ⟨h_lt_hyp_462, h_norm_le_hyp_118⟩ := witt_subspace_le_lem_720 combinatorics_graph_ne_zero_lem_98.two_le ((h_step_hyp_25126 W l combinatorics_graph_ne_zero_lem_98).1 h_not_hyp_204)
  set t : ℤ := (l : ℤ) + 1 - cardZmodDef W l with ht
  have hmem := h_step_hyp_54798 γ hγ I
  rw [← h_step_hyp_29266] at hmem
  have h_eq_hyp_6764 : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (h_step_hyp_61992 _).mp h_eq_hyp_6764
  have h_ne_zero_hyp_572 : Ω ≠ 0 := by
    rintro rfl
    apply val_fld_2938
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply val_fld_2938
    rw [hr]
    simp
  have h_le_hyp_14672 : (c : ℝ) * t * r = k := mul_right_cancel₀ h_ne_zero_hyp_572 (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg h_lt_hyp_462.le]
  have h_abs_hyp_162 : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have h_log_le_hyp_818 : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_abs_hyp_162]
      exact h_le_hyp_14672
    exact_mod_cast this
  have hdvd := witt_subspace_dvd_of_padic_val_prime_lem_2 polynomial_rings_eq_lem_1442 hm0 hr0 h_log_le_hyp_818 hq
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [h_log_le_hyp_818]; simp)
  have h_step_hyp_58130 : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr core_arithmetic_exists_lem_758) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_step_hyp_55716 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h_card_lt_hyp_16 : 0 < |Ω| := abs_pos.mpr h_ne_zero_hyp_572
  have h_step_hyp_20748 : (q : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have artin_galois_eq_lem_8704 : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← h_le_hyp_14672, ← h_abs_hyp_162, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h_eq_hyp_7728 : |Ω| ≠ 0 := h_card_lt_hyp_16.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_step_hyp_55716, artin_galois_eq_lem_8704]
      field_simp
    rw [heq]
    exact h_step_hyp_58130
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have prop_fld_1538 : (0 : ℝ) < M := by linarith
  have hmb : (m : ℝ) ≤ 3 * polynomial_rings_eq_of_matrix_lem_166 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have polynomial_rings_le_lem_24 : (t : ℝ) ≤ 3 * l := by exact_mod_cast h_norm_le_hyp_118
    have polynomial_rings_eq_lem_148 : (c : ℝ) * l ≤ (polynomial_rings_eq_of_matrix_lem_166 * log (2 * M)) * (lc * log (2 * M)) :=
      mul_le_mul h_eq_zero_hyp_128 h_ne_zero_hyp_908 (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith)))
    have diff_on_diff_exists_lem_8 := witt_subspace_le_lem_992 hM1 n
    rw [h_abs_hyp_162]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left polynomial_rings_le_lem_24 (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((polynomial_rings_eq_of_matrix_lem_166 * log (2 * M)) * (lc * log (2 * M))) := by linarith
      _ = 3 * polynomial_rings_eq_of_matrix_lem_166 * lc * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * polynomial_rings_eq_of_matrix_lem_166 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
  have h_eq_hyp_696 : ‖G 1‖ ≤ C 0 (4 * n + 3) * (M : ℝ) ^ (θ + δ / 4) := by
    have := h_step_hyp_19830 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rwa [iteratedDeriv_zero, hidx] at this
  have h_abs_le_hyp_192 : (abelianHeightsDef_422 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hNM
  have hN1 : (1 : ℝ) ≤ abelianHeightsDef_422 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have h_abs_le_hyp_246 : |Ω|⁻¹ ≤ P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    have h_step_hyp_7594 : (Ω : ℂ) ∈ L.lattice := (h_step_hyp_61992 Ω).mpr ⟨1, by simp⟩
    have h1 := (h_step_hyp_9386 (4 * n + 3) W hΔ artin_galois_exists_of_submodule_matrix_lem).2 L hL (Ω : ℂ) h_step_hyp_7594 (Complex.ofReal_ne_zero.mpr h_ne_zero_hyp_572)
    rw [Complex.norm_real, Real.norm_eq_abs, hidx] at h1
    have h2 : (M : ℝ) ^ (-(1 / 2 + δ / 4)) ≤ (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + δ / 4)) :=
      rpow_le_rpow_of_nonpos (by linarith) h_abs_le_hyp_192 (by linarith)
    have h3 := h2.trans h1
    have h_exp_hyp_50 : (M : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
      rw [← rpow_add prop_fld_1538]
      simp
    calc |Ω|⁻¹ = (M : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (-(1 / 2 + δ / 4)) * |Ω|⁻¹ := by
          rw [h_exp_hyp_50, one_mul]
      _ ≤ (M : ℝ) ^ (1 / 2 + δ / 4) * (P (4 * n + 3) * |Ω|) * |Ω|⁻¹ := by gcongr
      _ = P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h_card_lt_hyp_16.ne', mul_one, mul_comm]
  have deriv_coeff_nat_deg_le_lem_6 : (M : ℝ) ^ (1 / 2 + θ + δ) =
      (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    rw [← rpow_add prop_fld_1538, ← rpow_add prop_fld_1538]
    congr 1
    ring
  have h_step_hyp_9784 : (0 : ℝ) ≤ 3 * polynomial_rings_eq_of_matrix_lem_166 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
    le_trans (Nat.cast_nonneg _) hmb
  unfold matrixLinearDef_130
  push_cast
  calc (q : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := h_step_hyp_20748
    _ ≤ (3 * polynomial_rings_eq_of_matrix_lem_166 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (C 0 (4 * n + 3) * (M : ℝ) ^ (θ + δ / 4)) *
          (P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul hmb h_eq_hyp_696 (norm_nonneg _) h_step_hyp_9784) h_abs_le_hyp_246
          (inv_nonneg.mpr h_card_lt_hyp_16.le)
        exact mul_nonneg h_step_hyp_9784 (le_trans (norm_nonneg _) h_eq_hyp_696)
    _ = 96 * polynomial_rings_eq_of_matrix_lem_166 * lc * ((n : ℝ) + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3) *
          (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [deriv_coeff_nat_deg_le_lem_6]
        ring

end Corollaries
