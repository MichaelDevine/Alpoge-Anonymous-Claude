import Proofs.WittSubspace.CoreArithmeticNs6DefsIdealPrimeSpectrum

namespace Arithmetic2.Flat.CoreArithmeticNs6

namespace CoreArithmeticNs3694

private abbrev polynomialRingsDef_20 {r : ℕ} (j : Fin 3) (e' k : ℕ) (he : e' < r ^ 2) (hk : k < r ^ 3 + 1) : WittSubspaceNs76 r :=
  Sum.inl (j, false, ⟨e', he⟩, ⟨k, hk⟩)

private lemma core_arithmetic_exists_lem_48 {r m δ y : ℕ} (j : Fin 3) (e' k : ℕ) (he : e' < r ^ 2) (hk : k < r ^ 3 + 1)
    (h1 : δ + 1 ≤ (e' + 1) * y) (h2 : y ≤ max m (δ + 1)) (h3 : k * y ≤ m)
    (h4 : r * max ((e' + 1) * y) (δ + 1 + m - k * y) ≤ r * min m 1 + (r + 2) * δ + m) :
    ∃ (f : WittSubspaceNs76 r) (y : ℕ), f.matrixDef_10 = j ∧ MatrixLinearNs364 f m δ y ∧ r * IsLogPrimeEqPred f m δ y ≤ r * min m 1 + (r + 2) * δ + m :=
  ⟨polynomialRingsDef_20 j e' k he hk, y, rfl, ⟨rfl, h1, h2, h3⟩, h4⟩

private lemma abs_le_lem_2244 {r a b c : ℕ} (ha : r * a ≤ c) (hb : r * b ≤ c) : r * max a b ≤ c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

end CoreArithmeticNs3694

open CoreArithmeticNs3694 in
theorem core_arithmetic_le_lem_6170 : CoreArithmeticNs3694 := by
  intro r m δ j hr
  have norm_le_lem_480 : 4 ≤ r ^ 2 := by nlinarith
  have h_le_hyp_7932 : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_eq_hyp_2206 : r ≤ r ^ 2 := by nlinarith
  by_cases hA : max (r ^ 2) (r * (δ + 1)) ≤ m
  ·
    have hm1 : r ^ 2 ≤ m := le_trans (le_max_left _ _) hA
    have matrix_linear_eq_zero_lem_508 : r * (δ + 1) ≤ m := le_trans (le_max_right _ _) hA
    have h_finrank_lt_hyp_28 : 0 < r := by omega
    have hdm := Nat.div_add_mod m r
    have absDef_164 := Nat.mod_lt m h_finrank_lt_hyp_28
    set q := m / r
    set s := m % r
    have hq : δ + 1 ≤ q := by
      by_contra hc; push_neg at hc
      have : r * q ≤ r * δ := Nat.mul_le_mul_left r (by omega)
      nlinarith
    have artin_galois_exists_of_submodule_matrix_lem : min m 1 = 1 := by rw [min_eq_right]; nlinarith
    refine core_arithmetic_exists_lem_48 (y := q) j 0 r (by nlinarith) (by nlinarith) (by omega) ?_ ?_ ?_
    · exact le_trans (by nlinarith) (le_max_left _ _)
    · nlinarith
    · rw [artin_galois_exists_of_submodule_matrix_lem]
      have hsub : δ + 1 + m - r * q = δ + 1 + s := by omega
      rw [hsub]
      apply abs_le_lem_2244
      · nlinarith
      · have : r * (δ + 1 + s) ≤ r * (δ + r) := Nat.mul_le_mul_left r (by omega)
        nlinarith
  by_cases hB : r ^ 2 ≤ δ
  ·
    push_neg at hA
    have h_finrank_lt_hyp_28 : 0 < r := by omega
    have h_step_hyp_37684 := Nat.div_add_mod (δ + r) r
    have h_eq_hyp_712 := Nat.mod_lt (δ + r) h_finrank_lt_hyp_28
    set y := (δ + r) / r
    have h_step_hyp_59334 : r * y ≤ δ + r := by omega
    have h_le_hyp_13666 : δ + 1 ≤ r * y := by omega
    have hypos : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h | h
      · rw [h] at h_le_hyp_13666; omega
      · exact h
    have h_lt_hyp_2150 : m < r * (δ + 1) := by
      rcases lt_max_iff.mp hA with h | h
      · nlinarith
      · exact h
    have hdm := Nat.div_add_mod m y
    have absDef_164 := Nat.mod_lt m hypos
    set q := m / y
    set s := m % y
    have hk : q < r ^ 3 + 1 := by
      by_contra hc; push_neg at hc
      have h1 : r ^ 3 * y ≤ q * y := Nat.mul_le_mul_right y (by omega)
      have h2 : r * (δ + 1) ≤ r * (r * y) := Nat.mul_le_mul_left r h_le_hyp_13666
      have h3 : r * (r * y) = r ^ 2 * y := by ring
      have h4 : r ^ 2 * y ≤ r ^ 3 * y := Nat.mul_le_mul_right y h_le_hyp_7932
      have h5 : q * y ≤ m := by nlinarith
      omega
    refine core_arithmetic_exists_lem_48 (y := y) j (r - 1) q (by omega) hk ?_ ?_ ?_ ?_
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]; exact h_le_hyp_13666
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith
    · nlinarith
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have hsub : δ + 1 + m - q * y = δ + 1 + s := by
        have : q * y + s = m := by rw [mul_comm]; exact hdm
        omega
      rw [hsub]
      apply abs_le_lem_2244
      · have h1 : r * (r * y) ≤ r * (δ + r) := Nat.mul_le_mul_left r h_step_hyp_59334
        have h2 : r * (δ + r) = r * δ + r ^ 2 := by ring
        have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
        omega
      · have h1 : r * (δ + 1 + s) ≤ r * (δ + y) := Nat.mul_le_mul_left r (by omega)
        have h2 : r * (δ + y) = r * δ + r * y := by ring
        have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
        omega
  push_neg at hA hB
  have h_lt_hyp_1054 : m < r ^ 3 + 1 := by
    rcases lt_max_iff.mp hA with h | h
    · omega
    · have : r * (δ + 1) ≤ r * r ^ 2 := Nat.mul_le_mul_left r (by omega)
      have : r * r ^ 2 = r ^ 3 := by ring
      omega
  rcases Nat.eq_zero_or_pos m with hm | hm
  ·
    subst hm
    refine ⟨Sum.inl (j, true, ⟨δ, hB⟩, ⟨1, by omega⟩), 1, rfl, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp [WittSubspaceNs76.e]
    · simp
    · simp [WittSubspaceNs76.shift, WittSubspaceNs76.e, WittSubspaceNs76.k]
    · simp only [IsLogPrimeEqPred, WittSubspaceNs76.shift, Sum.elim_inl, if_true]
      have h3 : (r + 2) * δ = r * δ + 2 * δ := by ring
      omega
  ·
    have artin_galois_exists_of_submodule_matrix_lem : min m 1 = 1 := by rw [min_eq_right]; omega
    refine core_arithmetic_exists_lem_48 (y := 1) j δ m hB h_lt_hyp_1054 (by omega) (by simp) (by omega) ?_
    rw [artin_galois_exists_of_submodule_matrix_lem]
    apply abs_le_lem_2244
    · nlinarith
    · have : δ + 1 + m - m * 1 = δ + 1 := by omega
      rw [this]; nlinarith

end Arithmetic2.Flat.CoreArithmeticNs6
