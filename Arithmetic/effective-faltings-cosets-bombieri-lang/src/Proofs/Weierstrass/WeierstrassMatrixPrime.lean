module
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

public section

namespace AuxNs3019

open WeierstrassCurve

private theorem of_prime_lem_167 {A B a b : ℤ} {p : ℕ} (hp : p.Prime) (aux_sym_8215 : 5 ≤ p)
    (hab : IsCoprime a b) (hU : (p : ℤ) ∣ aux_sym_689 A B ![a, b] 0)
    (hV : (p : ℤ) ∣ aux_sym_689 A B ![a, b] 1) :
    ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 ∧
      (p : ℤ) ∣ 3 * a ^ 2 + A * b ^ 2 := by
  have h_step_50881 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  simp only [aux_sym_689, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_id] at hU hV
  have hb : ¬ (p : ℤ) ∣ b := by
    intro hb
    have ha4 : (p : ℤ) ∣ a ^ 4 := by
      have : a ^ 4 = (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
          b * (2 * A * a ^ 2 * b + 8 * B * a * b ^ 2 - A ^ 2 * b ^ 3) := by ring
      rw [this]
      exact dvd_add hU (dvd_mul_of_dvd_left hb _)
    exact h_step_50881.not_isUnit (hab.isUnit_of_dvd' (h_step_50881.dvd_of_dvd_pow ha4) hb)
  have hF : (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 := by
    rcases h_step_50881.dvd_or_dvd hV with h_step_2250 | hF
    · rcases h_step_50881.dvd_or_dvd h_step_2250 with h4 | h
      · have : p ∣ 4 := by exact_mod_cast h4
        exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
      · exact absurd h hb
    · exact hF
  refine ⟨hb, hF, h_step_50881.dvd_of_dvd_pow (n := 2) ?_⟩
  have : (3 * a ^ 2 + A * b ^ 2) ^ 2 =
      (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
        8 * a * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by ring
  rw [this]
  exact dvd_add hU (dvd_mul_of_dvd_right hF _)

private theorem aux_sym_4490 {p : ℕ} [Fact p.Prime] {q : ℚ} {n b : ℤ}
    {k : ℕ} (hb : ¬ (p : ℤ) ∣ b) (h : q * (b : ℚ) ^ k = n) :
    auxDef_7693 p q ∧ ((p : ℤ) ∣ n → auxDef_2529 p q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨by simp [auxDef_7693], fun _ => Or.inl rfl⟩
  have aux_sym_989 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  have h_step_53993 : (b : ℚ) ≠ 0 := by exact_mod_cast aux_sym_989
  have aux_sym_1515 : padicValRat p q = padicValInt p n := by
    rw [← padicValRat.of_int, ← h, padicValRat.mul hq (pow_ne_zero _ h_step_53993),
      padicValRat.pow, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hb]
    simp
  refine ⟨by rw [auxDef_7693, aux_sym_1515]; exact_mod_cast Nat.zero_le _, fun hn => Or.inr ?_⟩
  have aux_sym_1930 : n ≠ 0 := by
    rintro rfl
    simp [hq, h_step_53993] at h
  rw [aux_sym_1515]
  have := (padicValInt_dvd_iff (p := p) 1 n).mp (by simpa using hn)
  rcases this with h0 | h1
  · exact absurd h0 aux_sym_1930
  · exact_mod_cast h1

theorem aux_lem_31900 : primeDef_149 := by
  intro A B _ p hp aux_sym_8215 P hP a b hab ⟨t, ht⟩ hdvd
  have := Fact.mk hp
  have hU : (p : ℤ) ∣ aux_sym_689 A B ![a, b] 0 := hdvd.trans (Int.gcd_dvd_left _ _)
  have hV : (p : ℤ) ∣ aux_sym_689 A B ![a, b] 1 := hdvd.trans (Int.gcd_dvd_right _ _)
  obtain ⟨hb, hF, hG⟩ := of_prime_lem_167 hp aux_sym_8215 hab hU hV
  have aux_sym_9449 := congrFun ht 0
  have aux_sym_799 := congrFun ht 1
  cases P with
  | zero =>
    have aux_sym_989 : (b : ℚ) = 0 := by simpa [Affine.Point.xRep] using aux_sym_799
    exact hb (by rw [show b = 0 by exact_mod_cast aux_sym_989]; exact dvd_zero _)
  | some x y h =>
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, mul_one] at aux_sym_9449 aux_sym_799
    have aux_sym_989 : (b : ℚ) ≠ 0 := by
      intro h0
      exact hb (by rw [show b = 0 by exact_mod_cast h0]; exact dvd_zero _)
    have hx : x * (b : ℚ) ^ 1 = a := by rw [aux_sym_9449, aux_sym_799]; ring
    have hy : y ^ 2 * (b : ℚ) ^ 3 = ((a ^ 3 + A * a * b ^ 2 + B * b ^ 3 : ℤ) : ℚ) := by
      have he := (Affine.equation_iff x y).mp h.1
      simp only [weierstrassDef_71] at he
      have hy2 : y ^ 2 = x ^ 3 + A * x + B := by linear_combination he
      rw [hy2]
      push_cast
      rw [← hx]
      ring
    have hg : (3 * x ^ 2 + A) * (b : ℚ) ^ 2 = ((3 * a ^ 2 + A * b ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← hx]
      ring
    refine hP ⟨(aux_sym_4490 hb hx).1, ?_,
      (aux_sym_4490 hb hg).2 hG⟩
    rcases (aux_sym_4490 hb hy).2 hF with h0 | hpos
    · exact Or.inl (pow_eq_zero_iff (by norm_num) |>.mp h0)
    · refine Or.inr ?_
      rw [padicValRat.pow] at hpos
      push_cast at hpos
      omega

end AuxNs3019

end
