module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

public section

namespace Corollaries

open WeierstrassCurve

private theorem witt_subspace_dvd_of_prime_coprime_lem_2 {A B a b : ℤ} {p : ℕ} (hp : p.Prime) (prop_fld_1748 : 5 ≤ p)
    (hab : IsCoprime a b) (hU : (p : ℤ) ∣ wittSubspaceDef_58 A B ![a, b] 0)
    (hV : (p : ℤ) ∣ wittSubspaceDef_58 A B ![a, b] 1) :
    ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 ∧
      (p : ℤ) ∣ 3 * a ^ 2 + A * b ^ 2 := by
  have h_step_hyp_57490 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  simp only [wittSubspaceDef_58, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_id] at hU hV
  have hb : ¬ (p : ℤ) ∣ b := by
    intro hb
    have ha4 : (p : ℤ) ∣ a ^ 4 := by
      have : a ^ 4 = (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
          b * (2 * A * a ^ 2 * b + 8 * B * a * b ^ 2 - A ^ 2 * b ^ 3) := by ring
      rw [this]
      exact dvd_add hU (dvd_mul_of_dvd_left hb _)
    exact h_step_hyp_57490.not_isUnit (hab.isUnit_of_dvd' (h_step_hyp_57490.dvd_of_dvd_pow ha4) hb)
  have hF : (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 := by
    rcases h_step_hyp_57490.dvd_or_dvd hV with h_step_hyp_2602 | hF
    · rcases h_step_hyp_57490.dvd_or_dvd h_step_hyp_2602 with h4 | h
      · have : p ∣ 4 := by exact_mod_cast h4
        exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
      · exact absurd h hb
    · exact hF
  refine ⟨hb, hF, h_step_hyp_57490.dvd_of_dvd_pow (n := 2) ?_⟩
  have : (3 * a ^ 2 + A * b ^ 2) ^ 2 =
      (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
        8 * a * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by ring
  rw [this]
  exact dvd_add hU (dvd_mul_of_dvd_right hF _)

private theorem witt_subspace_dvd_of_prime_lem {p : ℕ} [Fact p.Prime] {q : ℚ} {n b : ℤ}
    {k : ℕ} (hb : ¬ (p : ℤ) ∣ b) (h : q * (b : ℚ) ^ k = n) :
    IsPadicValEqZeroPred p q ∧ ((p : ℤ) ∣ n → IsPadicValAbsEqZeroPred p q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨by simp [IsPadicValEqZeroPred], fun _ => Or.inl rfl⟩
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  have h_eq_hyp_9456 : (b : ℚ) ≠ 0 := by exact_mod_cast polynomial_rings_eq_lem_496
  have zmodDef_48 : padicValRat p q = padicValInt p n := by
    rw [← padicValRat.of_int, ← h, padicValRat.mul hq (pow_ne_zero _ h_eq_hyp_9456),
      padicValRat.pow, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hb]
    simp
  refine ⟨by rw [IsPadicValEqZeroPred, zmodDef_48]; exact_mod_cast Nat.zero_le _, fun hn => Or.inr ?_⟩
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    rintro rfl
    simp [hq, h_eq_hyp_9456] at h
  rw [zmodDef_48]
  have := (padicValInt_dvd_iff (p := p) 1 n).mp (by simpa using hn)
  rcases this with h0 | h1
  · exact absurd h0 core_arithmetic_le_lem_1142
  · exact_mod_cast h1

theorem witt_subspace_eq_lem_3424 : IsPrimeCoprimeExistsPred10 := by
  intro A B _ p hp prop_fld_1748 P hP a b hab ⟨t, ht⟩ hdvd
  have := Fact.mk hp
  have hU : (p : ℤ) ∣ wittSubspaceDef_58 A B ![a, b] 0 := hdvd.trans (Int.gcd_dvd_left _ _)
  have hV : (p : ℤ) ∣ wittSubspaceDef_58 A B ![a, b] 1 := hdvd.trans (Int.gcd_dvd_right _ _)
  obtain ⟨hb, hF, hG⟩ := witt_subspace_dvd_of_prime_coprime_lem_2 hp prop_fld_1748 hab hU hV
  have matrix_linear_exists_lem_1318 := congrFun ht 0
  have core_arithmetic_eq_lem_1284 := congrFun ht 1
  cases P with
  | zero =>
    have polynomial_rings_eq_lem_496 : (b : ℚ) = 0 := by simpa [Affine.Point.xRep] using core_arithmetic_eq_lem_1284
    exact hb (by rw [show b = 0 by exact_mod_cast polynomial_rings_eq_lem_496]; exact dvd_zero _)
  | some x y h =>
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, mul_one] at matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284
    have polynomial_rings_eq_lem_496 : (b : ℚ) ≠ 0 := by
      intro h0
      exact hb (by rw [show b = 0 by exact_mod_cast h0]; exact dvd_zero _)
    have hx : x * (b : ℚ) ^ 1 = a := by rw [matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284]; ring
    have hy : y ^ 2 * (b : ℚ) ^ 3 = ((a ^ 3 + A * a * b ^ 2 + B * b ^ 3 : ℤ) : ℚ) := by
      have he := (Affine.equation_iff x y).mp h.1
      simp only [abelianHeightsDef_798] at he
      have hy2 : y ^ 2 = x ^ 3 + A * x + B := by linear_combination he
      rw [hy2]
      push_cast
      rw [← hx]
      ring
    have hg : (3 * x ^ 2 + A) * (b : ℚ) ^ 2 = ((3 * a ^ 2 + A * b ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← hx]
      ring
    refine hP ⟨(witt_subspace_dvd_of_prime_lem hb hx).1, ?_,
      (witt_subspace_dvd_of_prime_lem hb hg).2 hG⟩
    rcases (witt_subspace_dvd_of_prime_lem hb hy).2 hF with h0 | hpos
    · exact Or.inl (pow_eq_zero_iff (by norm_num) |>.mp h0)
    · refine Or.inr ?_
      rw [padicValRat.pow] at hpos
      push_cast at hpos
      omega

end Corollaries

end
