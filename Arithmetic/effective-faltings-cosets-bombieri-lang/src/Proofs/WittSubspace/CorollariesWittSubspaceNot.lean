module
public import Proofs.AbelianHeights.CorollariesLogNormAbs

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private lemma witt_subspace_not_lem {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0)
    (hR : IsPrimeDvdPred4 A B) (val_fld_5668 : IsPadicValPrimeNeZeroPred2) (hL2 : IsPrimeNeZeroPred) {p : ℕ}
    (hp : p ∈ IsPadicValLePred A B) (Q : WittSubspaceStruct44 A B) :
    ¬ IsAbsPropPred18 p ((58).factorial • Q) := by
  simp only [IsPadicValLePred, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hpd, -⟩, h5, hn⟩ := hp
  have h_nat_deg_hyp : (p : ℤ) ∣ wittSubspaceDef_222 A B := Int.natCast_dvd.mpr hpd
  by_cases hA : (p : ℤ) ∣ A
  · obtain ⟨m, hm⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    rw [hm, mul_smul]
    exact hL2 A B hD p hpp h5 h_nat_deg_hyp hA (hR p hpp) (m • Q)
  · obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial
      (show padicValInt p (wittSubspaceDef_222 A B) + 2 ≤ 58 by omega)
    rw [hm, mul_smul]
    exact val_fld_5668 A B hD p hpp h5 h_nat_deg_hyp hA (m • Q)

private lemma witt_subspace_not_lem_8 {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0)
    (hR : IsPrimeDvdPred4 A B) (val_fld_5668 : IsPadicValPrimeNeZeroPred2) (hL2 : IsPrimeNeZeroPred) {p : ℕ}
    (hp : p ∈ IsPadicValLePred A B) (P : WittSubspaceStruct44 A B) (c i : ℕ) :
    ¬ IsAbsPropPred18 p ((2 ^ i) • ((c * (58).factorial) • P)) := by
  have h : (2 ^ i) • ((c * (58).factorial) • P) = (58).factorial • ((2 ^ i * c) • P) := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    ring
  rw [h]
  exact witt_subspace_not_lem hD hR val_fld_5668 hL2 hp _

private lemma witt_subspace_ne_zero_lem_74 {A B : ℤ} {P : WittSubspaceStruct44 A B}
    (hP : ¬ IsOfFinAddOrder P) {c : ℕ} (hc : 0 < c) : c • P ≠ 0 := fun h ↦
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c, hc, h⟩)

private lemma inj_prop_lem_10 {A B : ℤ} {P : WittSubspaceStruct44 A B} (hP : ¬ IsOfFinAddOrder P)
    {ι : Type} (c : ι → ℕ) (hc : ∀ b, 0 < c b) (hinj : Function.Injective c) :
    Function.Injective fun b ↦ (c b • P).xRep := by
  intro b b' h
  have h' : (c b • P).xRep = (c b' • P).xRep := h
  rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep h' with h'' | h''
  · exact hinj (injective_nsmul_iff_not_isOfFinAddOrder.mpr hP h'')
  · exfalso
    have hb := hc b
    refine hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c b + c b', by omega, ?_⟩)
    rw [add_nsmul, h'', neg_add_cancel]

private lemma abs_le_lem_1162 (C : ℝ) (N : ℕ) (hN : 41 + 160 * |C| ≤ (N : ℝ)) :
    1 ≤ (4 : ℝ) ^ N * ((4 : ℝ) ^ N - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (N + 1) * ((N + 1 : ℕ) : ℝ)) := by
  have hc : 0 ≤ |C| := abs_nonneg C
  have deriv_coeff_nat_deg_le_lem_6 : N * (N + 1) ≤ 4 ^ N := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h4 : (4 : ℕ) ^ N = 2 ^ N * 2 ^ N := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    exact Nat.mul_le_mul h1.le h1
  have hn : (N : ℝ) * (N + 1) ≤ (4 : ℝ) ^ N := by exact_mod_cast deriv_coeff_nat_deg_le_lem_6
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA : 40 + 160 * |C| * (N + 1) ≤ (4 : ℝ) ^ N - 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0 : ℝ) ≤ N + 1)]
  have hB : (1 : ℝ) ≤ 4 ^ N := one_le_pow₀ (by norm_num)
  have mvpoly_poly_tot_deg_le_lem_206 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 4 ^ N)
  push_cast
  rw [pow_succ]
  nlinarith

private lemma abs_le_lem_1050 :
    41 + 160 * |((abelianHeightsDef_668 : ℕ) : ℝ)| ≤ ((abelianHeightsDef_550 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  simp only [abelianHeightsDef_550, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, le_refl]

private lemma exp_le_lem_402 {a s k S r h polynomialRingsDef_1176 IsTendstoNeZeroPred2 J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
    (h_le_hyp_5810 : 0 ≤ k * r) (matrix_eq_zero_lem_168 : 0 ≤ J) (prop_fld_1984 : 1 ≤ a / 20 - |polynomialRingsDef_1176| * (k * r))
    (h_lt_hyp_1466 : 2 * (a * |IsTendstoNeZeroPred2|) ≤ J) (h_le_hyp_4502 : a * s ≤ (k - 1) * (S * h) + polynomialRingsDef_1176 * k * r * J)
    (h_sum_hyp_258 : J / 20 - IsTendstoNeZeroPred2 ≤ s) : 1 / (2 * ((k - 1) * S)) * J ≤ h := by
  have h1 : a * (J / 20 - IsTendstoNeZeroPred2) ≤ a * s := mul_le_mul_of_nonneg_left h_sum_hyp_258 ha
  have h2 : polynomialRingsDef_1176 * (k * r) * J ≤ |polynomialRingsDef_1176| * (k * r) * J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self polynomialRingsDef_1176) h_le_hyp_5810) matrix_eq_zero_lem_168
  have h3 : J ≤ (a / 20 - |polynomialRingsDef_1176| * (k * r)) * J := le_mul_of_one_le_left matrix_eq_zero_lem_168 prop_fld_1984
  have h4 : a * IsTendstoNeZeroPred2 ≤ a * |IsTendstoNeZeroPred2| := mul_le_mul_of_nonneg_left (le_abs_self IsTendstoNeZeroPred2) ha
  have h5 : J ≤ 2 * ((k - 1) * S * h) := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

private lemma log_lt_of_prime_lem (m : ℕ) : 0 < ((4 : ℝ) ^ (m + 1) - 1) *
    (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ) := by
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  refine mul_pos (by linarith) (Nat.cast_pos.mpr (Finset.sum_pos (fun i _ ↦ by positivity) ?_))
  exact Finset.nonempty_range_iff.mpr (by positivity)

private lemma witt_subspace_prop_of_abs_lem (K m : ℕ) (hQ : IsWittSubspaceNeZeroPred6)
    (hF : IsLogPrimeInjNeZeroPred abelianHeightsDef_668) (val_fld_5668 : IsPadicValPrimeNeZeroPred2) (hL2 : IsPrimeNeZeroPred)
    (hS : IsLogSumNeZeroPred4 (abelianHeightsDef_782 K))
    (hm : 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |((abelianHeightsDef_668 : ℕ) : ℝ)| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)))
    {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0) (hR : IsPrimeDvdPred4 A B)
    (h_lt_hyp_1466 : 2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((abelianHeightsDef_782 K : ℕ) : ℝ)|) ≤
      logAbsDef A B)
    (P : WittSubspaceStruct44 A B) (hP : ¬ IsOfFinAddOrder P) :
    1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) *
      (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ))) *
        logAbsDef A B ≤ logHeightDef_4 P := by
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * Nat.factorial 58
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have h_inj_hyp_346 : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * Nat.factorial 58 = ((e b' : ℕ) + 1) * Nat.factorial 58 := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with h_step_hyp_43226
  have hcard : Fintype.card (Fin (m + 1) → Fin 4) = 4 ^ (m + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have hw : ∑ b, c b ^ 2 =
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 := by
    rw [← hcard]
    exact (Equiv.sum_comp e (fun i ↦ (((i : ℕ) + 1) * Nat.factorial 58) ^ 2)).trans
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i + 1) * Nat.factorial 58) ^ 2) _)
  have h_eq_hyp_4264 : S = (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 : ℕ))
      : ℝ) := by
    rw [h_step_hyp_43226, ← hw, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (Nat.cast_pow _ _).symm
  rw [← h_eq_hyp_4264]
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := by
    rw [h_eq_hyp_4264]
    exact log_lt_of_prime_lem m
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 with h_step_hyp_44200
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have hT : ∀ p ∈ IsPadicValLePred A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ wittSubspaceDef_222 A B ∧
      ∀ b (i : ℕ), ¬ IsAbsPropPred18 p ((2 ^ i) • (c b • P)) := by
    intro p hp
    have hp' := hp
    simp only [IsPadicValLePred, Finset.mem_filter, Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ witt_subspace_not_lem_8 hD hR val_fld_5668 hL2 hp P _ i⟩
  have h_le_hyp_4502 := hF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ witt_subspace_ne_zero_lem_74 hP (hcpos b))
    (inj_prop_lem_10 hP c hcpos h_inj_hyp_346) (IsPadicValLePred A B) hT
  have hsum : ∑ b, logHeightDef_4 (c b • P) = S * logHeightDef_4 P := by
    rw [h_step_hyp_43226, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at h_le_hyp_4502
  have matrix_eq_zero_lem_168 : 0 ≤ logAbsDef A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact exp_le_lem_402 ha hK (by positivity) matrix_eq_zero_lem_168 hm h_lt_hyp_1466 h_le_hyp_4502 (hS A B hD hR)

private lemma witt_subspace_prop_of_abs_sum_lem (K m S a : ℕ) (hQ : IsWittSubspaceNeZeroPred6)
    (hF : IsLogPrimeInjNeZeroPred abelianHeightsDef_668) (val_fld_5668 : IsPadicValPrimeNeZeroPred2) (hL2 : IsPrimeNeZeroPred)
    (hS : IsLogSumNeZeroPred4 (abelianHeightsDef_782 K))
    (hm : 41 + 160 * |((abelianHeightsDef_668 : ℕ) : ℝ)| ≤ (m : ℝ))
    (h_eq_hyp_4264 : S = ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2)
    (ha : a = 4 ^ m * (4 ^ m - 1) / 2) :
    IsAbelianHeightsNeZeroPred74 (1 / ((2 * (4 ^ (m + 1) - 1) * S : ℕ) : ℝ))
      ((2 * a * abelianHeightsDef_782 K : ℕ) : ℝ) := by
  subst h_eq_hyp_4264 ha
  have h1 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h_eq_hyp_8490 : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have hden : ((2 * (4 ^ (m + 1) - 1) *
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ) : ℝ) =
      2 * (((4 : ℝ) ^ (m + 1) - 1) *
        (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1]
    push_cast
    ring
  have h_step_hyp_18170 : ((4 ^ m * (4 ^ m - 1) / 2 : ℕ) : ℝ) = (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub h_eq_hyp_8490]
    push_cast
    ring
  have hsize : ((2 * (4 ^ m * (4 ^ m - 1) / 2) * abelianHeightsDef_782 K : ℕ) : ℝ) =
      2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((abelianHeightsDef_782 K : ℕ) : ℝ)|) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_mul, h_step_hyp_18170]
    push_cast
    ring
  refine ⟨?_, fun A B hD hR h_lt_hyp_1466 P hP ↦ ?_⟩
  · rw [hden]
    exact one_div_pos.mpr (by linarith [log_lt_of_prime_lem m])
  · rw [hsize] at h_lt_hyp_1466
    rw [hden]
    exact witt_subspace_prop_of_abs_lem K m hQ hF val_fld_5668 hL2 hS (abs_le_lem_1162 _ _ hm) hD hR h_lt_hyp_1466 P hP

theorem witt_subspace_eq_lem_1060 : IsAbelianHeightsEqPred374 := by
  intro K hQ hF val_fld_5668 hL2 hS
  exact witt_subspace_prop_of_abs_sum_lem K abelianHeightsDef_550 ((fun _ : ℕ ↦ sumDef_558) K)
    ((fun _ : ℕ ↦ abelianHeightsDef_140) K) hQ hF val_fld_5668 hL2 hS abs_le_lem_1050 rfl rfl

end Corollaries
