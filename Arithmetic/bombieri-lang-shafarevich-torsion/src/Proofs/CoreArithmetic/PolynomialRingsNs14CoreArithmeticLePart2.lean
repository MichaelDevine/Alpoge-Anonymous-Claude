module

public import Proofs.PolynomialRings.PolynomialRingsNs14ArtinGalois40

public section

namespace Arithmetic2.V.SharpForm.PolynomialRingsNs14

namespace CoreArithmeticNs3070

theorem core_arithmetic_le_lem_6720 {M z D e t : ℕ} (hM : 2 ≤ M) (hz : z ≤ M ^ 2 ^ e) (hD : D ≤ 2 ^ 2 ^ t) :
    4 * z ^ D ≤ M ^ 2 ^ (e + 2 ^ t + 1) := by
  have hM1 : 1 ≤ M := by omega
  have h4 : 4 ≤ M ^ 2 := by nlinarith
  have h_step_hyp_12788 : z ^ D ≤ M ^ 2 ^ (e + 2 ^ t) :=
    calc z ^ D ≤ (M ^ 2 ^ e) ^ D := Nat.pow_le_pow_left hz D
      _ = M ^ (2 ^ e * D) := (pow_mul M _ _).symm
      _ ≤ M ^ (2 ^ e * 2 ^ 2 ^ t) := Nat.pow_le_pow_right hM1 (Nat.mul_le_mul_left _ hD)
      _ = M ^ 2 ^ (e + 2 ^ t) := by rw [pow_add]
  have htwo : 2 ≤ 2 ^ (e + 2 ^ t) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (e + 2 ^ t) := Nat.pow_le_pow_right two_pos (by have := Nat.two_pow_pos t; omega)
  have matrix_linear_eq_lem_5150 : 2 + 2 ^ (e + 2 ^ t) ≤ 2 ^ (e + 2 ^ t + 1) := by rw [pow_succ]; omega
  calc 4 * z ^ D ≤ M ^ 2 * M ^ 2 ^ (e + 2 ^ t) := Nat.mul_le_mul h4 h_step_hyp_12788
    _ = M ^ (2 + 2 ^ (e + 2 ^ t)) := (pow_add M _ _).symm
    _ ≤ M ^ 2 ^ (e + 2 ^ t + 1) := Nat.pow_le_pow_right hM1 matrix_linear_eq_lem_5150

theorem polynomial_rings_prop_lem_456 (primeDef_116 : CoreArithmeticNs2638) {a A L : ℕ} (hA : sumDef_256 a 3 ≤ A) (hL : 0 < L) {i j : ℕ} (hij : i ≤ j) :
    artinGaloisDef_40 a A L i ≤ artinGaloisDef_40 a A L j :=
  monotone_nat_of_le_succ (fun k => (primeDef_116 a A L k hA hL).2.1) hij

theorem abs_le_lem_1216 (a A L m n : ℕ) : ∀ k, m + 1 ≤ absDef_430 a A L m n k
  | 0 => le_rfl
  | k + 1 => by
    have ih := abs_le_lem_1216 a A L m n k
    have hs : size (A * (artinGaloisDef_40 a A L (n - k) + sumDef_256 a 1)) ≠ 0 := by unfold size; positivity
    rw [absDef_430]
    calc m + 1 ≤ absDef_430 a A L m n k + 2 := by omega
      _ ≤ (absDef_430 a A L m n k + 2) ^ size (A * (artinGaloisDef_40 a A L (n - k) + sumDef_256 a 1)) := Nat.le_self_pow hs _
      _ ≤ 2 * (absDef_430 a A L m n k + 2) ^ size (A * (artinGaloisDef_40 a A L (n - k) + sumDef_256 a 1)) :=
        Nat.le_mul_of_pos_left _ two_pos

theorem abs_le_lem_170 {a A L m n t : ℕ}
    (hD : ∀ k ≤ n, size (A * (artinGaloisDef_40 a A L k + sumDef_256 a 1)) ≤ 2 ^ 2 ^ t) :
    ∀ k ≤ n, absDef_430 a A L m n k + 2 ≤ (m + 2) ^ 2 ^ (1 + k * (2 ^ t + 1))
  | 0, _ => by
    simp only [absDef_430, zero_mul, add_zero, pow_one]
    nlinarith
  | k + 1, hk => by
    have ih := abs_le_lem_170 (m := m) hD k (by omega)
    have key := core_arithmetic_le_lem_6720 (M := m + 2) (by omega) ih (hD (n - k) (by omega))
    have hpos : 1 ≤ (absDef_430 a A L m n k + 2) ^ size (A * (artinGaloisDef_40 a A L (n - k) + sumDef_256 a 1)) :=
      Nat.one_le_pow _ _ (by omega)
    have hsum : 1 + k * (2 ^ t + 1) + 2 ^ t + 1 = 1 + (k + 1) * (2 ^ t + 1) := by ring
    rw [absDef_430, ← hsum]
    calc 2 * (absDef_430 a A L m n k + 2) ^ size (A * (artinGaloisDef_40 a A L (n - k) + sumDef_256 a 1)) + 2
        ≤ 4 * (absDef_430 a A L m n k + 2) ^ size (A * (artinGaloisDef_40 a A L (n - k) + sumDef_256 a 1)) := by linarith
      _ ≤ _ := key

end CoreArithmeticNs3070

open CoreArithmeticNs3070 in
theorem core_arithmetic_eq_lem_1702 : CoreArithmeticNs3070 := by
  intro primeDef_116 h_le_hyp_930 a A L m n X J hA hL hX hn matrix_eq_zero_lem_168 i hi
  have val_fld_2332 := h_le_hyp_930 a A L n hA hL hn
  have hsize : ∀ k ≤ n, size (A * (artinGaloisDef_40 a A L k + sumDef_256 a 1)) ≤ 2 ^ 2 ^ (A * (artinGaloisDef_40 a A L n + sumDef_256 a 1)) :=
    fun k hk => by
      unfold size
      exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (polynomial_rings_prop_lem_456 primeDef_116 hA hL hk) _)))
  have hc : 0 < sumDef_256 a 1 := by unfold sumDef_256; positivity
  have h_tendsto_hyp_12 : a + 2 ≤ sumDef_256 a 3 := by
    have : 1000 * (a + 1) ≤ sumDef_256 a 3 := Nat.le_self_pow (by norm_num) _
    omega
  have h_le_hyp_10578 : A ≤ A * (artinGaloisDef_40 a A L n + sumDef_256 a 1) := Nat.le_mul_of_pos_right A (by omega)
  have hℓ : n + 2 ≤ 2 ^ (A * (artinGaloisDef_40 a A L n + sumDef_256 a 1)) := by
    have := Nat.lt_two_pow_self (n := A * (artinGaloisDef_40 a A L n + sumDef_256 a 1))
    omega
  have matrix_linear_eq_lem_5150 : 1 + (n - i + 1) * (2 ^ (A * (artinGaloisDef_40 a A L n + sumDef_256 a 1)) + 1) ≤ 2 ^ (A ^ (2 * n + 2) * L) := by
    have h1 : n + 2 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self (n := n + 1)
    have h2 : n - i + 1 ≤ n + 1 := by omega
    calc 1 + (n - i + 1) * (2 ^ (A * (artinGaloisDef_40 a A L n + sumDef_256 a 1)) + 1)
        ≤ 1 + (n + 1) * (2 ^ (A * (artinGaloisDef_40 a A L n + sumDef_256 a 1)) + 1) := by gcongr
      _ ≤ (n + 2) * 2 ^ (A * (artinGaloisDef_40 a A L n + sumDef_256 a 1)) := by nlinarith
      _ ≤ 2 ^ (n + 1) * 2 ^ (A * (artinGaloisDef_40 a A L n + sumDef_256 a 1)) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (A * (artinGaloisDef_40 a A L n + sumDef_256 a 1) + n + 1) := by ring
      _ ≤ 2 ^ (A ^ (2 * n + 2) * L) := Nat.pow_le_pow_right two_pos val_fld_2332
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := abs_le_lem_1216 a A L m n (n - i)
  refine ⟨by unfold artin_galois_eq_lem_56; omega, by unfold artin_galois_eq_lem_56; omega, ?_, ?_⟩
  · have hr := abs_le_lem_170 (m := m) hsize (n - i) (by omega)
    have key := core_arithmetic_le_lem_6720 (M := m + 2) (by omega) hr (hsize i hi)
    have hN : 4 * (artin_galois_eq_lem_56 a A L m n i + 2) ^ size (A * (artinGaloisDef_40 a A L i + sumDef_256 a 1)) ≤
        (m + 2) ^ size (A ^ (2 * n + 2) * L) := by
      refine key.trans (Nat.pow_le_pow_right (by omega) ?_)
      unfold size
      refine Nat.pow_le_pow_right two_pos (le_trans (le_of_eq ?_) matrix_linear_eq_lem_5150)
      ring
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    calc _ ≤ ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hN) diff_on_diff_exists_lem_8
      _ ≤ J := matrix_eq_zero_lem_168
  · intro core_arithmetic_prop_lem_2620
    have hk : n - i = n - (i + 1) + 1 := by omega
    have core_arithmetic_eq_lem_1694 : n - (n - (i + 1)) = i + 1 := by omega
    unfold artin_galois_eq_lem_56
    rw [hk, absDef_430, core_arithmetic_eq_lem_1694]

end Arithmetic2.V.SharpForm.PolynomialRingsNs14
