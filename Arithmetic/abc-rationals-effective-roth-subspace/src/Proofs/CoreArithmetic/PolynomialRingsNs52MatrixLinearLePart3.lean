import Proofs.CoreArithmetic.PolynomialRingsNs52CoreArithmetic1274Part2

section

namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open PolynomialRingsNs1930.WittSubspaceNs138 PolynomialRingsNs1930.AbelianHeightsNs338

namespace CoreArithmeticNs3886

theorem matrix_linear_le_lem_1692 {B m n : ℕ} (hB : 1 ≤ B) (h : m ≤ n) : B ^ m ≤ B ^ n :=
  Nat.pow_le_pow_right hB h

theorem core_arithmetic_le_lem_2158 {B c : ℕ} (k : ℕ) (hB : 2 ≤ B) (hc : c ≤ 2 ^ k) : c ≤ B ^ k :=
  hc.trans (Nat.pow_le_pow_left hB k)

theorem core_arithmetic_le_lem_46 {B k : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k) : B ≤ B ^ k := by
  simpa using matrix_linear_le_lem_1692 hB hk

theorem polynomial_rings_le_lem_1534 {a B : ℕ} (h : a + 2 ≤ B) : a ^ 3 + 12 * a + 8 ≤ B ^ 3 := by
  have h3 : (a + 2) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left h 3
  have matrix_linear_eq_lem_9940 : (a + 2) ^ 3 = a ^ 3 + 6 * a ^ 2 + 12 * a + 8 := by ring
  omega

theorem core_arithmetic_le_lem_766 {a B : ℕ} (h : a + 2 ≤ B) : 2 * a ^ 3 + 2 * a + 2 ≤ B ^ 4 := by
  have h3 := polynomial_rings_le_lem_1534 h
  have e : B ^ 4 = B * B ^ 3 := by ring
  have h2 : 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem core_arithmetic_le_lem_5106 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    polynomialRingsDef_552 N s' W ≤ B ^ (6 * a + 4) := by
  unfold polynomialRingsDef_552
  have hB1 : 1 ≤ B := by omega
  have h_le_hyp_9880 : 2 * W + 1 ≤ B ^ 4 := by have := core_arithmetic_le_lem_766 hB; omega
  have h1 : (2 * W + 1) ^ N ≤ B ^ (4 * a) :=
    calc (2 * W + 1) ^ N ≤ (B ^ 4) ^ N := Nat.pow_le_pow_left h_le_hyp_9880 N
      _ = B ^ (4 * N) := by rw [← pow_mul]
      _ ≤ B ^ (4 * a) := matrix_linear_le_lem_1692 hB1 (by omega)
  have h2 : (N + 1) ^ (N + s' + 1) ≤ B ^ (2 * a + 1) :=
    calc (N + 1) ^ (N + s' + 1) ≤ B ^ (N + s' + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ B ^ (2 * a + 1) := matrix_linear_le_lem_1692 hB1 (by omega)
  have core_arithmetic_eq_lem_23628 : 6 ≤ B ^ 3 := core_arithmetic_le_lem_2158 3 (by omega) (by norm_num)
  calc 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) ≤ B ^ 3 * B ^ (4 * a) * B ^ (2 * a + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul core_arithmetic_eq_lem_23628 h1) h2
    _ = B ^ (6 * a + 4) := by rw [← pow_add, ← pow_add]; ring_nf

theorem core_arithmetic_le_lem_5832 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    polynomialRingsDef_1138 N s' W ≤ B ^ (6 * a + 10) := by
  unfold polynomialRingsDef_1138
  have hc := core_arithmetic_le_lem_5106 hB hN hs hW
  have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : polynomialRingsDef_552 N s' W + 1 ≤ 2 * B ^ (6 * a + 4) := by
    have := Nat.one_le_pow (6 * a + 4) B (by omega)
    omega
  have h_norm_lt_hyp_22 : 16 ≤ B ^ 4 := core_arithmetic_le_lem_2158 4 (by omega) (by norm_num)
  calc 8 * (N + 1) ^ 2 * (polynomialRingsDef_552 N s' W + 1) ≤ 8 * B ^ 2 * (2 * B ^ (6 * a + 4)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
    _ = 16 * (B ^ 2 * B ^ (6 * a + 4)) := by ring
    _ ≤ B ^ 4 * (B ^ 2 * B ^ (6 * a + 4)) := Nat.mul_le_mul_right _ h_norm_lt_hyp_22
    _ = B ^ (6 * a + 10) := by rw [← pow_add, ← pow_add]; ring_nf

theorem core_arithmetic_le_lem_3176 {a B N W D l' : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : polynomialRingsDef_1238 N W D l' ≤ B ^ 8 := by
  unfold polynomialRingsDef_1238
  have h2 : W + N + 2 ≤ B ^ 3 := by have := polynomial_rings_le_lem_1534 hB; omega
  have h3 : D + l' + 2 ≤ B ^ 4 := by have := core_arithmetic_le_lem_766 hB; omega
  calc (N + 2) * (W + N + 2) * (D + l' + 2) ≤ B * B ^ 3 * B ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h3
    _ = B ^ 8 := by ring

theorem core_arithmetic_le_lem_4266 {a g B N : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) : polynomialRingsDef_74 N g ≤
    B ^ 3 := by
  unfold polynomialRingsDef_74
  calc (N + 1) * (2 * g + N + 2) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * B * B := by ring
    _ ≤ B * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = B ^ 3 := by ring

theorem core_arithmetic_le_lem_264 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : polynomialRingsDef_462 N g W D l' ≤ B ^ 12 := by
  unfold polynomialRingsDef_462
  have hB1 : 1 ≤ B := by omega
  have hcs := core_arithmetic_le_lem_3176 (by omega : a + 2 ≤ B) hN hW hD hl
  have primeSpectrumIdealPrimeDef := core_arithmetic_le_lem_4266 hB hN
  have hNN : N * N ≤ B ^ 2 := by
    calc N * N ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
      _ = B ^ 2 := by ring
  have h_le_hyp_14880 : B ^ 3 ≤ B ^ 8 := matrix_linear_le_lem_1692 hB1 (by norm_num)
  have h_eq_hyp_7938 : B ^ 2 ≤ B ^ 8 := matrix_linear_le_lem_1692 hB1 (by norm_num)
  have h_le_hyp_4810 : 4 ≤ B ^ 8 := core_arithmetic_le_lem_2158 8 (by omega) (by norm_num)
  have h_norm_lt_hyp_22 : 16 ≤ B ^ 4 := core_arithmetic_le_lem_2158 4 (by omega) (by norm_num)
  calc 4 * (polynomialRingsDef_1238 N W D l' + polynomialRingsDef_74 N g + N * N + 4) ≤ 16 * B ^ 8 := by omega
    _ ≤ B ^ 4 * B ^ 8 := Nat.mul_le_mul_right _ h_norm_lt_hyp_22
    _ = B ^ 12 := by ring

theorem core_arithmetic_le_lem_5720 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : polynomialRingsDef_146 N g W D l' ≤ B ^ 23 := by
  unfold polynomialRingsDef_146
  have hB1 : 1 ≤ B := by omega
  have hcs := core_arithmetic_le_lem_3176 (by omega : a + 2 ≤ B) hN hW hD hl
  have primeSpectrumIdealPrimeDef := core_arithmetic_le_lem_4266 hB hN
  have h_le_hyp_14880 : B ^ 3 ≤ B ^ 8 := matrix_linear_le_lem_1692 hB1 (by norm_num)
  have h_le_hyp_4810 : 3 ≤ B ^ 8 := core_arithmetic_le_lem_2158 8 (by omega) (by norm_num)
  have h1 : polynomialRingsDef_1238 N W D l' + polynomialRingsDef_74 N g + 3 ≤ 3 * B ^ 8 := by omega
  have h2 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : polynomialRingsDef_74 N g + g + 2 ≤ 2 * B ^ 3 := by
    have := core_arithmetic_le_lem_46 hB1 (by norm_num : 1 ≤ 3)
    omega
  have h_le_hyp_10710 : 600 ≤ B ^ 10 := core_arithmetic_le_lem_2158 10 (by omega) (by norm_num)
  calc 100 * (polynomialRingsDef_1238 N W D l' + polynomialRingsDef_74 N g + 3) * (N + 1) ^ 2 * (polynomialRingsDef_74 N g + g + 2)
      ≤ 100 * (3 * B ^ 8) * B ^ 2 * (2 * B ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2) h3
    _ = 600 * B ^ 13 := by ring
    _ ≤ B ^ 10 * B ^ 13 := Nat.mul_le_mul_right _ h_le_hyp_10710
    _ = B ^ 23 := by ring

end CoreArithmeticNs3886

open CoreArithmeticNs3886 in
theorem core_arithmetic_exists_lem_522 : CoreArithmeticNs3886 := by
  intro a g N s' W D l' hN hs hW hD hl
  unfold coreArithmeticDef_1274 coreArithmeticDef_1626
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B, a + g + 2 = B := ⟨_, rfl⟩
  rw [h_step_hyp_21066]
  have hB : a + g + 2 ≤ B := h_step_hyp_21066.le
  have h_step_hyp_15194 : a + 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have val_fld_2436 : 2 ≤ B := by omega
  have hvc := core_arithmetic_le_lem_5832 h_step_hyp_15194 hN hs hW
  have hvs := core_arithmetic_le_lem_5720 hB hN hW hD hl
  have h_eq_hyp_5914 := core_arithmetic_le_lem_264 hB hN hW hD hl
  have hcc := core_arithmetic_le_lem_5106 h_step_hyp_15194 hN hs hW
  have hpos : ∀ k, 1 ≤ B ^ k := fun k => Nat.one_le_pow k B (by omega)
  have h_dvd_hyp_98 : 8 ≤ B ^ 3 := core_arithmetic_le_lem_2158 3 val_fld_2436 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : B ^ (6 * a + 10) ≤ B ^ (6 * a + 49) := matrix_linear_le_lem_1692 hB1 (by omega)
    have h2 : 2 * B ^ (6 * a + 49) ≤ B ^ (6 * a + 50) :=
      calc 2 * B ^ (6 * a + 49) ≤ B * B ^ (6 * a + 49) := Nat.mul_le_mul_right _ val_fld_2436
        _ = B ^ (6 * a + 50) := by rw [← pow_succ']
    have h3 : 2 * B ≤ B ^ (6 * a + 49) :=
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ val_fld_2436
        _ = B ^ 2 := by ring
        _ ≤ B ^ (6 * a + 49) := matrix_linear_le_lem_1692 hB1 (by omega)
    omega
  · exact hvs.trans (matrix_linear_le_lem_1692 hB1 (by omega))
  ·
    have h1 : polynomialRingsDef_462 N g W D l' + 1 ≤ 2 * B ^ 12 := by have := hpos 12; omega
    have h2 : polynomialRingsDef_1138 N s' W * polynomialRingsDef_146 N g W D l' + 1 ≤ 2 * (B ^ (6 * a + 10) * B ^ 23) := by
      have h := Nat.mul_le_mul hvc hvs
      have := Nat.mul_le_mul (hpos (6 * a + 10)) (hpos 23)
      omega
    calc 2 * (polynomialRingsDef_462 N g W D l' + 1) * (polynomialRingsDef_1138 N s' W * polynomialRingsDef_146 N g W D l' + 1)
        ≤ 2 * (2 * B ^ 12) * (2 * (B ^ (6 * a + 10) * B ^ 23)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = 8 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := by ring
      _ ≤ B ^ 3 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := Nat.mul_le_mul_right _ h_dvd_hyp_98
      _ = B ^ (6 * a + 48) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := matrix_linear_le_lem_1692 hB1 (by omega)
  ·
    have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : B ^ 2 ≤ B ^ (6 * a + 4) := matrix_linear_le_lem_1692 hB1 (by omega)
    have := hpos 2
    calc polynomialRingsDef_552 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ 8 * B ^ (6 * a + 4) := by omega
      _ ≤ B ^ 3 * B ^ (6 * a + 4) := Nat.mul_le_mul_right _ h_dvd_hyp_98
      _ = B ^ (6 * a + 7) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := matrix_linear_le_lem_1692 hB1 (by omega)
  ·
    have hc := polynomial_rings_le_lem_1534 h_step_hyp_15194
    have ht := core_arithmetic_le_lem_766 h_step_hyp_15194
    have h_le_hyp_12332 : W + 1 ≤ B ^ 3 := by omega
    have h1 : D + l' + N + 2 ≤ B ^ 4 := by omega
    have h4 : 4 ≤ B ^ 2 := core_arithmetic_le_lem_2158 2 val_fld_2436 (by norm_num)
    calc 4 * (W + 1) * (D + l' + N + 2) ≤ B ^ 2 * B ^ 3 * B ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 h_le_hyp_12332) h1
      _ = B ^ 9 := by ring
      _ ≤ B ^ (6 * a + 50) := matrix_linear_le_lem_1692 hB1 (by omega)
  ·
    exact matrix_linear_le_lem_1692 hB1 (by nlinarith)

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
