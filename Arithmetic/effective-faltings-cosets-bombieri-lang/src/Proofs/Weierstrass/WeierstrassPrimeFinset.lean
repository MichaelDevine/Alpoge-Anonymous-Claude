module
public import Proofs.Weierstrass.WeierstrassDetPrime

@[expose] public section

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

private lemma aux_le_lem_5116 (C : ℝ) (N : ℕ) (hN : 41 + 160 * |C| ≤ (N : ℝ)) :
    1 ≤ (4 : ℝ) ^ N * ((4 : ℝ) ^ N - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (N + 1) * ((N + 1 : ℕ) : ℝ)) := by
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

private lemma aux_le_lem_4648 :
    41 + 160 * |((aux_sym_8617 : ℕ) : ℝ)| ≤ ((auxDef_8848 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  simp only [auxDef_8848, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, le_refl]

private lemma aux_lem_19674 {a s k S r h aux_sym_10302 aux_sym_2308 J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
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

private lemma aux_lt_lem_10 (m : ℕ) : 0 < ((4 : ℝ) ^ (m + 1) - 1) *
    (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ) := by
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  refine mul_pos (by linarith) (Nat.cast_pos.mpr (Finset.sum_pos (fun i _ ↦ by positivity) ?_))
  exact Finset.nonempty_range_iff.mpr (by positivity)

private lemma finset_sum_le_lem_58 (K m : ℕ) (hQ : auxDef_1755)
    (hF : primeLogFinsetDef_9 aux_sym_8617) (aux_sym_9303 : primeDef_88) (hL2 : primeDef_7)
    (hS : logSumDef_22 (aux_sym_10097 K))
    (hm : 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |((aux_sym_8617 : ℕ) : ℝ)| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)))
    {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0) (hR : aux_sym_1463 A B)
    (h_step_35628 : 2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((aux_sym_10097 K : ℕ) : ℝ)|) ≤
      logDef_64 A B)
    (P : auxDef_2138 A B) (hP : ¬ IsOfFinAddOrder P) :
    1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) *
      (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ))) *
        logDef_64 A B ≤ filterDef_7 P := by
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * Nat.factorial 58
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have h_step_55393 : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * Nat.factorial 58 = ((e b' : ℕ) + 1) * Nat.factorial 58 := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with h_step_38171
  have hcard : Fintype.card (Fin (m + 1) → Fin 4) = 4 ^ (m + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have hw : ∑ b, c b ^ 2 =
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 := by
    rw [← hcard]
    exact (Equiv.sum_comp e (fun i ↦ (((i : ℕ) + 1) * Nat.factorial 58) ^ 2)).trans
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i + 1) * Nat.factorial 58) ^ 2) _)
  have h_step_24194 : S = (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 : ℕ))
      : ℝ) := by
    rw [h_step_38171, ← hw, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (Nat.cast_pow _ _).symm
  rw [← h_step_24194]
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := by
    rw [h_step_24194]
    exact aux_lt_lem_10 m
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 with h_step_39045
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have hT : ∀ p ∈ finsetDef_144 A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ aux_sym_2112 A B ∧
      ∀ b (i : ℕ), ¬ auxDef_1959 p ((2 ^ i) • (c b • P)) := by
    intro p hp
    have hp' := hp
    simp only [finsetDef_144, Finset.mem_filter, Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ aux_sym_4043 hD hR aux_sym_9303 hL2 hp P _ i⟩
  have h_step_16363 := hF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ aux_sym_2721 hP (hcpos b))
    (aux_injective_lem_38 hP c hcpos h_step_55393) (finsetDef_144 A B) hT
  have hsum : ∑ b, filterDef_7 (c b • P) = S * filterDef_7 P := by
    rw [h_step_38171, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at h_step_16363
  have aux_sym_5952 : 0 ≤ logDef_64 A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact aux_lem_19674 ha hK (by positivity) aux_sym_5952 hm h_step_35628 h_step_16363 (hS A B hD hR)

private lemma of_finset_sum_lem_13 (K m S a : ℕ) (hQ : auxDef_1755)
    (hF : primeLogFinsetDef_9 aux_sym_8617) (aux_sym_9303 : primeDef_88) (hL2 : primeDef_7)
    (hS : logSumDef_22 (aux_sym_10097 K))
    (hm : 41 + 160 * |((aux_sym_8617 : ℕ) : ℝ)| ≤ (m : ℝ))
    (h_step_24194 : S = ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2)
    (ha : a = 4 ^ m * (4 ^ m - 1) / 2) :
    auxDef_10544 (1 / ((2 * (4 ^ (m + 1) - 1) * S : ℕ) : ℝ))
      ((2 * a * aux_sym_10097 K : ℕ) : ℝ) := by
  subst h_step_24194 ha
  have h1 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h_step_48525 : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have hden : ((2 * (4 ^ (m + 1) - 1) *
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ) : ℝ) =
      2 * (((4 : ℝ) ^ (m + 1) - 1) *
        (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1]
    push_cast
    ring
  have h_step_16059 : ((4 ^ m * (4 ^ m - 1) / 2 : ℕ) : ℝ) = (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub h_step_48525]
    push_cast
    ring
  have hsize : ((2 * (4 ^ m * (4 ^ m - 1) / 2) * aux_sym_10097 K : ℕ) : ℝ) =
      2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((aux_sym_10097 K : ℕ) : ℝ)|) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_mul, h_step_16059]
    push_cast
    ring
  refine ⟨?_, fun A B hD hR h_step_35628 P hP ↦ ?_⟩
  · rw [hden]
    exact one_div_pos.mpr (by linarith [aux_lt_lem_10 m])
  · rw [hsize] at h_step_35628
    rw [hden]
    exact finset_sum_le_lem_58 K m hQ hF aux_sym_9303 hL2 hS (aux_le_lem_5116 _ _ hm) hD hR h_step_35628 P hP

theorem aux_lem_10171 : auxDef_4640 := by
  intro K hQ hF aux_sym_9303 hL2 hS
  exact of_finset_sum_lem_13 K auxDef_8848 ((fun _ : ℕ ↦ finsetSumDef_133) K)
    ((fun _ : ℕ ↦ auxDef_1983) K) hQ hF aux_sym_9303 hL2 hS aux_le_lem_4648 rfl rfl

end AuxNs3019
