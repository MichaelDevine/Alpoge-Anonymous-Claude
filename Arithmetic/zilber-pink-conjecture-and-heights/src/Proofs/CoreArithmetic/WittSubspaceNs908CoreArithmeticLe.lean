import Proofs.WittSubspace.WittSubspaceNs908WittMvpolyPoly

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 absDef_50 polynomialRingsDef_592 MatrixLinearNs1910 wittSubspaceDef_510 polynomialRingsDef_600 polynomialRingsDef_1130)

private theorem core_arithmetic_le_lem_6658 (n k : ℕ) : (polynomialRingsDef_772 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold polynomialRingsDef_772
  push_cast
  ring

private theorem core_arithmetic_le_lem_3602 {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(polynomialRingsDef_772 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [core_arithmetic_le_lem_6658]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

private theorem core_arithmetic_le_lem_3168 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : MatrixLinearNs1910 n k γ i ≤ 3 * k ^ 5 := by
  have hc := core_arithmetic_le_lem_3602 (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold MatrixLinearNs1910
  linarith

private theorem core_arithmetic_le_lem_1166 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (h_le_hyp_8336 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : absDef_50 n k * (MatrixLinearNs1910 n k γ i : ℝ) ≤ polynomialRingsDef_592 k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h_step_hyp_14068 : (0 : ℝ) < (polynomialRingsDef_772 n k : ℝ) := by rw [core_arithmetic_le_lem_6658]; positivity
  have hr0 : (0 : ℝ) ≤ (polynomialRingsDef_772 n k : ℝ) * γ i := mul_nonneg h_step_hyp_14068.le h_le_hyp_8336
  have hD1 : (MatrixLinearNs1910 n k γ i : ℝ) ≤ (polynomialRingsDef_772 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold MatrixLinearNs1910
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have val_fld_5152 : (MatrixLinearNs1910 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast core_arithmetic_le_lem_3168 hk hn hγ
  have hA : 1 / (polynomialRingsDef_772 n k : ℝ) * (MatrixLinearNs1910 n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (polynomialRingsDef_772 n k : ℝ) * (MatrixLinearNs1910 n k γ i : ℝ)
        ≤ 1 / (polynomialRingsDef_772 n k : ℝ) * ((polynomialRingsDef_772 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [core_arithmetic_le_lem_6658]
          field_simp
  have hB : polynomialRingsDef_600 k * (MatrixLinearNs1910 n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ polynomialRingsDef_600 k := by unfold polynomialRingsDef_600; positivity
    calc polynomialRingsDef_600 k * (MatrixLinearNs1910 n k γ i : ℝ) ≤ polynomialRingsDef_600 k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left val_fld_5152 hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold polynomialRingsDef_600
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (polynomialRingsDef_772 n k : ℝ) + polynomialRingsDef_600 k) * (MatrixLinearNs1910 n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (polynomialRingsDef_1130 k : ℝ) := by unfold polynomialRingsDef_1130; push_cast; positivity
  unfold absDef_50 polynomialRingsDef_592
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (polynomialRingsDef_1130 k : ℝ) - (1 / (polynomialRingsDef_772 n k : ℝ) + polynomialRingsDef_600 k) / (polynomialRingsDef_1130 k : ℝ) * (MatrixLinearNs1910 n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (polynomialRingsDef_772 n k : ℝ) + polynomialRingsDef_600 k) * (MatrixLinearNs1910 n k γ i : ℝ)) / (polynomialRingsDef_1130 k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem core_arithmetic_le_lem_6582 : WittSubspaceStruct250 := by
  intro ι n s k τ γ g hn hnk hτ h_step_hyp_10646
  have hk : 1 ≤ k := by omega
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have e : wittSubspaceDef_510 n k = 12 * ((n + 1) * k ^ 5) := by unfold wittSubspaceDef_510 polynomialRingsDef_772; ring
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := hτ l
    have hr0 : (0 : ℝ) ≤ (polynomialRingsDef_772 n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨(Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold ackermannBound
    apply Nat.ceil_le.2
    rw [core_arithmetic_le_lem_6658]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨-, h_le_hyp_8336, hγ⟩ := h_step_hyp_10646 i hi
    refine ⟨?_, ?_, core_arithmetic_le_lem_1166 hk hnk h_le_hyp_8336 hγ⟩
    · unfold MatrixLinearNs1910
      push_cast
      linarith [Nat.le_ceil ((polynomialRingsDef_772 n k : ℝ) * γ i)]
    · have hc := core_arithmetic_le_lem_3602 (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right core_arithmetic_exists_lem_758 (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right core_arithmetic_exists_lem_758 (by norm_num)
      rw [e]
      unfold MatrixLinearNs1910
      linarith
  · have mvpoly_poly_eq_lem_1986 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have polynomial_rings_eq_lem_4406 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right core_arithmetic_exists_lem_758 (by norm_num)
    have polynomial_rings_eq_lem_3516 : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right core_arithmetic_exists_lem_758 (by norm_num)
    rw [e]
    unfold polynomialRingsDef_150
    linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
