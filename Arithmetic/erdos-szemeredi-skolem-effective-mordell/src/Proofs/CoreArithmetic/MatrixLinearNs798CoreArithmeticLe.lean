module
public import Proofs.MatrixLinear.SharpFormCoreArithmeticNs3768
public import Proofs.PolynomialRings.PolynomialRingsSizedNsSizedPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.MatrixLinearNs798
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

theorem core_arithmetic_le_lem_4508 {r a k : ℕ} (hr : r ≤ a) (hk : k ≤ a) :
    4 ^ r + 2 * a + (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ up r a := by
  set b := a + 3 with hb
  have h_mem_hyp_4052 : 3 ≤ b := by omega
  have hb1 : 0 < b := by omega
  have core_arithmetic_eq_lem_22782 : r ≤ b := by omega
  have hab : a ≤ b := by omega
  have hX : a * (2 * (2 * r * a * k) + 1) ≤ b ^ 5 := by
    have h1 : r * a * k ≤ a * a * a := Nat.mul_le_mul (Nat.mul_le_mul hr le_rfl) hk
    calc a * (2 * (2 * r * a * k) + 1) ≤ a * (4 * (a * a * a) + 1) := by
          apply Nat.mul_le_mul le_rfl; nlinarith
      _ ≤ b ^ 5 := by rw [hb]; ring_nf; nlinarith [Nat.zero_le (a ^ 5), Nat.zero_le (a ^ 3), Nat.zero_le (a ^ 2)]
  have h_step_hyp_62182 : r * (a * (2 * (2 * r * a * k) + 1)) ^ r ≤ b ^ (5 * r + 1) := by
    calc r * (a * (2 * (2 * r * a * k) + 1)) ^ r ≤ b * (b ^ 5) ^ r :=
          Nat.mul_le_mul core_arithmetic_eq_lem_22782 (Nat.pow_le_pow_left hX r)
      _ = b ^ (5 * r + 1) := by rw [← pow_mul, pow_succ]; ring
  have hpos : 1 ≤ b ^ (5 * r + 1) := Nat.one_le_pow _ _ hb1
  have hsum : a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r ≤ b ^ (5 * r + 2) := by
    have : a ≤ b ^ (5 * r + 1) := le_trans hab (by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ (5 * r + 1) := Nat.pow_le_pow_right hb1 (by omega))
    calc a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r ≤ 2 * b ^ (5 * r + 1) := by omega
      _ ≤ b * b ^ (5 * r + 1) := Nat.mul_le_mul (by omega) le_rfl
      _ = b ^ (5 * r + 2) := by ring
  have h_le_hyp_6742 : 2 * a + 5 ≤ b ^ 2 := by rw [hb]; nlinarith
  set M := b ^ (5 * r + 4) with hM
  have mvpoly_poly_tot_deg_le_lem_206 : (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ M := by
    calc (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ b ^ 2 * b ^ (5 * r + 2) :=
          Nat.mul_le_mul h_le_hyp_6742 hsum
      _ = M := by rw [hM, ← pow_add]; ring_nf
  have h4 : 4 ^ r ≤ M := by
    calc 4 ^ r ≤ (b ^ 2) ^ r := Nat.pow_le_pow_left (by nlinarith) r
      _ = b ^ (2 * r) := by rw [← pow_mul, mul_comm]
      _ ≤ M := Nat.pow_le_pow_right hb1 (by omega)
  have h_step_hyp_34306 : 2 * a ≤ M := le_trans (by nlinarith : 2 * a ≤ b ^ 2) (Nat.pow_le_pow_right hb1 (by omega))
  calc 4 ^ r + 2 * a + (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ 3 * M := by omega
    _ ≤ b * M := Nat.mul_le_mul h_mem_hyp_4052 le_rfl
    _ = b ^ (5 * r + 5) := by rw [hM]; ring
    _ ≤ up r a := by
      unfold up
      exact Nat.pow_le_pow_right hb1 (by nlinarith)

theorem core_arithmetic_le_lem_4162 {r a' A L : ℕ} (hr : 1 ≤ r) (h4 : 4 ^ r ≤ a') (hA : sumDef_256 a' 10 ≤ A) :
    (2 * A) ^ (2 * (r - 1) + 2) * (sumDef_256 a' 6 * L) ≤ A ^ (2 * r + 3) * L := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  set c := 1000 * (a' + 1) with hc
  have hc1 : 1 ≤ c := by omega
  have hA1 : 1 ≤ A := le_trans (Nat.one_le_pow _ _ (by omega)) hA
  have h_eq_hyp_322 : 4 ^ (s + 1) * sumDef_256 a' 6 ≤ A ^ 3 := by
    calc 4 ^ (s + 1) * sumDef_256 a' 6 ≤ c * c ^ 6 := Nat.mul_le_mul (by omega) le_rfl
      _ = c ^ 7 := by ring
      _ ≤ c ^ 10 := Nat.pow_le_pow_right hc1 (by norm_num)
      _ ≤ A := hA
      _ = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 3 := Nat.pow_le_pow_right hA1 (by norm_num)
  calc (2 * A) ^ (2 * (s + 1 - 1) + 2) * (sumDef_256 a' 6 * L)
        = A ^ (2 * s + 2) * (4 ^ (s + 1) * sumDef_256 a' 6) * L := by
          rw [show 2 * (s + 1 - 1) + 2 = 2 * (s + 1) by omega, mul_pow, pow_mul,
            show 2 ^ 2 = 4 by norm_num]; ring
    _ ≤ A ^ (2 * s + 2) * A ^ 3 * L := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h_eq_hyp_322) le_rfl
    _ = A ^ (2 * (s + 1) + 3) * L := by ring

theorem core_arithmetic_le_lem_942 {𝒢 : Germ ℚ} {a X L L' : ℕ} {J : ℝ} (h : 𝒢.IsMatrixLinearPropPred40 a X L L' J) {N : ℕ} (hN : N ≤ L') :
    (N : ℝ) ≤ J := by
  obtain ⟨-, -, -, hX, m, hm, -⟩ := h
  have h0 : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self (n := N)
  have h_deriv_hyp_28 : L' + 1 ≤ 2 ^ L' := Nat.lt_two_pow_self (n := L')
  have h1 : 2 ^ L' + 1 ≤ 2 ^ 2 ^ L' := Nat.lt_two_pow_self (n := 2 ^ L')
  have hP : 2 * (L' + 1) ≤ (m + 2) ^ size L' := by
    calc 2 * (L' + 1) ≤ 2 * 2 ^ L' := by omega
      _ = 2 ^ (L' + 1) := by ring
      _ ≤ 2 ^ size L' := Nat.pow_le_pow_right (by norm_num) (by unfold size; omega)
      _ ≤ (m + 2) ^ size L' := Nat.pow_le_pow_left (by omega) _
  have hP' : (2 * ((L' : ℝ) + 1)) ≤ ((m + 2) ^ size L' : ℕ) := by exact_mod_cast hP
  have h_log_eq_hyp_6 := Real.log_two_gt_d9
  have h_log_le_hyp_386 : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h_ne_zero_hyp_354 : (N : ℝ) ≤ L' := by exact_mod_cast hN
  have h_lt_hyp_200 : (0 : ℝ) ≤ ((m + 2) ^ size L' : ℕ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h_log_le_hyp_386 h_lt_hyp_200]

theorem core_arithmetic_le_lem_3444 {r c a k : ℕ} {J Λ G S C₁ C₂ : ℝ} (hr : 1 ≤ r) (hc : c + 2 ≤ 2 * r) (ha : 0 < a)
    (hk : 0 < k) (hS : ((2 * r * a * k : ℕ) : ℝ) * S ≤ 2 * (a * J)) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC : k * (C₁ + C₂) ≤ J) :
    G + min Λ (r * Λ) - 2 * J / k ≤ G + ((c / 2 + 1) * Λ - c / 2 * S - C₁) - C₂ := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hc' : (c : ℝ) + 2 ≤ 2 * r := by exact_mod_cast hc
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  push_cast at hS
  have matrix_eq_zero_lem_168 : 0 ≤ J := le_trans (by positivity) hC
  have hrS : r * k * S ≤ J := by
    have : 2 * a * (r * k * S) ≤ 2 * a * J := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h_mem_hyp_1054 : c / 2 * S ≤ J / k := by
    rw [le_div_iff₀ hk']
    rcases le_or_gt S 0 with hS0 | hS0
    · nlinarith [mul_nonneg hc0 hk'.le, mul_nonpos_iff.2 (Or.inr ⟨hS0, mul_nonneg hc0 hk'.le⟩)]
    · have hd : (0 : ℝ) ≤ r - c / 2 := by linarith
      nlinarith [mul_nonneg hd (mul_pos hS0 hk').le]
  have h_step_hyp_53510 : C₁ + C₂ ≤ J / k := by
    rw [le_div_iff₀ hk']; linarith
  have artin_galois_exists_of_submodule_matrix_lem : min Λ (r * Λ) ≤ (c / 2 + 1) * Λ := by
    rcases le_total 0 Λ with hL | hL
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · exact le_trans (min_le_right _ _) (by nlinarith)
  have h2 : 2 * J / k = J / k + J / k := by ring
  linarith

theorem core_arithmetic_le_lem_6004 {a a' n r R : ℕ} {J S₁ S₂ : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (h₁ : S₁ ≤ a * J)
    (h₂ : S₂ ≤ n * ((2 * a + 4) * J + r * R)) (hrR : ((r * R : ℕ) : ℝ) ≤ J) (hn : a + (2 * a + 5) * n ≤ a') :
    S₁ + S₂ ≤ a' * J := by
  push_cast at hrR
  have hn' : (a : ℝ) + (2 * a + 5) * n ≤ a' := by exact_mod_cast hn
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (n : ℝ) * ((2 * a + 4) * J + r * R) ≤ n * ((2 * a + 5) * J) := by
    apply mul_le_mul_of_nonneg_left _ core_arithmetic_le_lem_1142; linarith
  nlinarith [mul_le_mul_of_nonneg_right hn' matrix_eq_zero_lem_168]

end Arithmetic2.V.SharpForm.MatrixLinearNs798
