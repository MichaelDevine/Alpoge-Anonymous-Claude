module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

public section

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

private lemma abs_le_lem_2430 (C : ℝ) :
    ∃ m : ℕ, 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) := by
  set N : ℕ := ⌈41 + 160 * |C|⌉₊
  refine ⟨N, ?_⟩
  have hN : 41 + 160 * |C| ≤ (N : ℝ) := Nat.le_ceil _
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

private lemma witt_subspace_le_of_abs_lem_14 {a s k S r h polynomialRingsDef_1176 IsTendstoNeZeroPred2 J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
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

theorem witt_subspace_eq_lem_3002 : IsWittSubspaceEqPred516 := by
  intro hQ hF _ val_fld_5668 hL2 hS
  obtain ⟨polynomialRingsDef_1176, hCF⟩ := hF
  obtain ⟨IsTendstoNeZeroPred2, hCS⟩ := hS
  obtain ⟨m, hm⟩ := abs_le_lem_2430 polynomialRingsDef_1176
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * (58).factorial
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have h_inj_hyp_346 : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * (58).factorial = ((e b' : ℕ) + 1) * (58).factorial := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with h_step_hyp_43226
  have h_lt_hyp_2038 : 0 < S := Finset.sum_pos (fun b _ ↦ by have := hcpos b; positivity)
    Finset.univ_nonempty
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := mul_pos (by linarith) h_lt_hyp_2038
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  refine ⟨1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) * S)), 2 * (a * |IsTendstoNeZeroPred2|), by positivity, ?_⟩
  intro A B hD hR h_lt_hyp_1466 P hP
  have hT : ∀ p ∈ IsPadicValLePred A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ wittSubspaceDef_222 A B ∧
      ∀ b (i : ℕ), ¬ IsAbsPropPred18 p ((2 ^ i) • (c b • P)) := fun p hp ↦ by
    have hp' := Finset.mem_filter.mp hp
    rw [Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ witt_subspace_not_lem_8 hD hR val_fld_5668 hL2 hp P _ i⟩
  have h_le_hyp_4502 := hCF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ witt_subspace_ne_zero_lem_74 hP (hcpos b))
    (inj_prop_lem_10 hP c hcpos h_inj_hyp_346) (IsPadicValLePred A B) hT
  have hsum : ∑ b, logHeightDef_4 (c b • P) = S * logHeightDef_4 P := by
    rw [h_step_hyp_43226, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at h_le_hyp_4502
  have matrix_eq_zero_lem_168 : 0 ≤ logAbsDef A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact witt_subspace_le_of_abs_lem_14 ha hK (by positivity) matrix_eq_zero_lem_168 hm h_lt_hyp_1466 h_le_hyp_4502 (hCS A B hD hR)

end Corollaries
