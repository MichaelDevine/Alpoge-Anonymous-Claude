module
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

public section

namespace AuxNs3019

open WeierstrassCurve

private lemma aux_lem_1940 {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0)
    (hR : aux_sym_1463 A B) (aux_sym_9303 : primeDef_88) (hL2 : primeDef_7) {p : ℕ}
    (hp : p ∈ finsetDef_144 A B) (Q : auxDef_2138 A B) :
    ¬ auxDef_1959 p ((58).factorial • Q) := by
  simp only [finsetDef_144, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hpd, -⟩, h5, hn⟩ := hp
  have h_step_5827 : (p : ℤ) ∣ aux_sym_2112 A B := Int.natCast_dvd.mpr hpd
  by_cases hA : (p : ℤ) ∣ A
  · obtain ⟨m, hm⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    rw [hm, mul_smul]
    exact hL2 A B hD p hpp h5 h_step_5827 hA (hR p hpp) (m • Q)
  · obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial
      (show padicValInt p (aux_sym_2112 A B) + 2 ≤ 58 by omega)
    rw [hm, mul_smul]
    exact aux_sym_9303 A B hD p hpp h5 h_step_5827 hA (m • Q)

private lemma aux_sym_4043 {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0)
    (hR : aux_sym_1463 A B) (aux_sym_9303 : primeDef_88) (hL2 : primeDef_7) {p : ℕ}
    (hp : p ∈ finsetDef_144 A B) (P : auxDef_2138 A B) (c i : ℕ) :
    ¬ auxDef_1959 p ((2 ^ i) • ((c * (58).factorial) • P)) := by
  have h : (2 ^ i) • ((c * (58).factorial) • P) = (58).factorial • ((2 ^ i * c) • P) := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    ring
  rw [h]
  exact aux_lem_1940 hD hR aux_sym_9303 hL2 hp _

private lemma aux_sym_2721 {A B : ℤ} {P : auxDef_2138 A B}
    (hP : ¬ IsOfFinAddOrder P) {c : ℕ} (hc : 0 < c) : c • P ≠ 0 := fun h ↦
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c, hc, h⟩)

private lemma aux_injective_lem_38 {A B : ℤ} {P : auxDef_2138 A B} (hP : ¬ IsOfFinAddOrder P)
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

private lemma aux_le_lem_10581 (C : ℝ) :
    ∃ m : ℕ, 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) := by
  set N : ℕ := ⌈41 + 160 * |C|⌉₊
  refine ⟨N, ?_⟩
  have hN : 41 + 160 * |C| ≤ (N : ℝ) := Nat.le_ceil _
  have hc : 0 ≤ |C| := abs_nonneg C
  have aux_sym_5406 : N * (N + 1) ≤ 4 ^ N := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h4 : (4 : ℕ) ^ N = 2 ^ N * 2 ^ N := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    exact Nat.mul_le_mul h1.le h1
  have hn : (N : ℝ) * (N + 1) ≤ (4 : ℝ) ^ N := by exact_mod_cast aux_sym_5406
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA : 40 + 160 * |C| * (N + 1) ≤ (4 : ℝ) ^ N - 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0 : ℝ) ≤ N + 1)]
  have hB : (1 : ℝ) ≤ 4 ^ N := one_le_pow₀ (by norm_num)
  have aux_sym_8200 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 4 ^ N)
  push_cast
  rw [pow_succ]
  nlinarith

private lemma aux_le_lem_8510 {a s k S r h aux_sym_10302 aux_sym_2308 J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
    (h_step_20869 : 0 ≤ k * r) (aux_sym_5952 : 0 ≤ J) (aux_sym_9291 : 1 ≤ a / 20 - |aux_sym_10302| * (k * r))
    (h_step_35628 : 2 * (a * |aux_sym_2308|) ≤ J) (h_step_16363 : a * s ≤ (k - 1) * (S * h) + aux_sym_10302 * k * r * J)
    (h_step_42243 : J / 20 - aux_sym_2308 ≤ s) : 1 / (2 * ((k - 1) * S)) * J ≤ h := by
  have h1 : a * (J / 20 - aux_sym_2308) ≤ a * s := mul_le_mul_of_nonneg_left h_step_42243 ha
  have h2 : aux_sym_10302 * (k * r) * J ≤ |aux_sym_10302| * (k * r) * J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self aux_sym_10302) h_step_20869) aux_sym_5952
  have h3 : J ≤ (a / 20 - |aux_sym_10302| * (k * r)) * J := le_mul_of_one_le_left aux_sym_5952 aux_sym_9291
  have h4 : a * aux_sym_2308 ≤ a * |aux_sym_2308| := mul_le_mul_of_nonneg_left (le_abs_self aux_sym_2308) ha
  have h5 : J ≤ 2 * ((k - 1) * S * h) := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

theorem aux_lem_28014 : auxDef_4360 := by
  intro hQ hF _ aux_sym_9303 hL2 hS
  obtain ⟨aux_sym_10302, hCF⟩ := hF
  obtain ⟨aux_sym_2308, hCS⟩ := hS
  obtain ⟨m, hm⟩ := aux_le_lem_10581 aux_sym_10302
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * (58).factorial
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have h_step_55393 : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * (58).factorial = ((e b' : ℕ) + 1) * (58).factorial := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with h_step_38171
  have h_step_49122 : 0 < S := Finset.sum_pos (fun b _ ↦ by have := hcpos b; positivity)
    Finset.univ_nonempty
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := mul_pos (by linarith) h_step_49122
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  refine ⟨1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) * S)), 2 * (a * |aux_sym_2308|), by positivity, ?_⟩
  intro A B hD hR h_step_35628 P hP
  have hT : ∀ p ∈ finsetDef_144 A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ aux_sym_2112 A B ∧
      ∀ b (i : ℕ), ¬ auxDef_1959 p ((2 ^ i) • (c b • P)) := fun p hp ↦ by
    have hp' := Finset.mem_filter.mp hp
    rw [Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ aux_sym_4043 hD hR aux_sym_9303 hL2 hp P _ i⟩
  have h_step_16363 := hCF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ aux_sym_2721 hP (hcpos b))
    (aux_injective_lem_38 hP c hcpos h_step_55393) (finsetDef_144 A B) hT
  have hsum : ∑ b, filterDef_7 (c b • P) = S * filterDef_7 P := by
    rw [h_step_38171, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at h_step_16363
  have aux_sym_5952 : 0 ≤ logDef_64 A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact aux_le_lem_8510 ha hK (by positivity) aux_sym_5952 hm h_step_35628 h_step_16363 (hCS A B hD hR)

end AuxNs3019
