module
public import Proofs.Weierstrass.WeierstrassValuationExp

public section

namespace AuxNs3019

open WithZero

variable {p : ℕ} [Fact p.Prime]

private lemma exp_eq_lem_76 {x : ℚ} (hx : x ≠ 0) :
    Rat.padicValuation p x = exp (-padicValRat p x) := by
  simp [Rat.padicValuation, hx]

private lemma aux_iff_lem_1755 (x : ℚ) :
    Rat.padicValuation p x ≤ 1 ↔ auxDef_7693 p x := by
  unfold auxDef_7693
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [exp_eq_lem_76 hx, ← exp_zero, exp_le_exp]
    omega

private lemma aux_iff_lem_873 (x : ℚ) :
    Rat.padicValuation p x < 1 ↔ auxDef_2529 p x := by
  unfold auxDef_2529
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [exp_eq_lem_76 hx, ← exp_zero, exp_lt_exp]
    simp only [hx, false_or]
    omega

private lemma exp_eq_lem_7 {m : ℤ} (hm : m ≠ 0) :
    Rat.padicValuation p (m : ℚ) = exp (-(padicValInt p m : ℤ)) := by
  rw [exp_eq_lem_76 (by exact_mod_cast hm), padicValRat.of_int]

private lemma exp_iff_lem_8 (m : ℤ) (k : ℕ) :
    Rat.padicValuation p (m : ℚ) ≤ exp (-(k : ℤ)) ↔ (p : ℤ) ^ k ∣ m := by
  rw [padicValInt_dvd_iff]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [exp_eq_lem_7 hm, exp_le_exp]
    simp only [hm, false_or]
    omega

private lemma aux_le_lem_7809 (m : ℤ) : Rat.padicValuation p (m : ℚ) ≤ 1 := by
  rw [Rat.padicValuation_cast]
  exact Int.padicValuation_le_one p m

private lemma aux_iff_lem_1646 (m : ℤ) :
    Rat.padicValuation p (m : ℚ) < 1 ↔ (p : ℤ) ∣ m := by
  rw [Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]

private lemma aux_eq_lem_10298 {m : ℤ} (h : ¬ (p : ℤ) ∣ m) :
    Rat.padicValuation p (m : ℚ) = 1 := by
  rw [Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
  exact h

private lemma aux_eq_lem_3099 (aux_sym_8215 : 5 ≤ p) : Rat.padicValuation p 2 = 1 := by
  have h2 : (2 : ℚ) = ((2 : ℤ) : ℚ) := by norm_num
  rw [h2]
  refine aux_eq_lem_10298 fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma aux_eq_lem_5139 (aux_sym_8215 : 5 ≤ p) : Rat.padicValuation p 3 = 1 := by
  have h3 : (3 : ℚ) = ((3 : ℤ) : ℚ) := by norm_num
  rw [h3]
  refine aux_eq_lem_10298 fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma aux_iff_lem_234 {A B : ℤ} (P : auxDef_2138 A B) :
    auxDef_1959 p P ↔
      valuationDef_20 (Rat.padicValuation p) (A := (A : ℚ)) (B := (B : ℚ)) P := by
  cases P with
  | zero => exact Iff.rfl
  | some x y h =>
    show auxDef_7693 p x ∧ auxDef_2529 p y ∧ auxDef_2529 p (3 * x ^ 2 + A) ↔
      Rat.padicValuation p x ≤ 1 ∧ Rat.padicValuation p y < 1 ∧
        Rat.padicValuation p (3 * x ^ 2 + A) < 1
    rw [aux_iff_lem_1755, aux_iff_lem_873,
      aux_iff_lem_873]

private lemma aux_lem_9063 {A B : ℤ} (aux_sym_8215 : 5 ≤ p) (h_step_5827 : (p : ℤ) ∣ aux_sym_2112 A B)
    (h_step_47421 : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have h_step_50881 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h := dvd_sub h_step_5827 (dvd_mul_of_dvd_right (dvd_pow h_step_47421 three_ne_zero) 4)
  rw [show aux_sym_2112 A B - 4 * A ^ 3 = 3 ^ 3 * B ^ 2 by unfold aux_sym_2112; ring] at h
  rcases h_step_50881.dvd_or_dvd h with h | h
  · have := Int.le_of_dvd (by norm_num) (h_step_50881.dvd_of_dvd_pow h)
    omega
  · exact h_step_50881.dvd_of_dvd_pow h

theorem aux_lem_9740 : auxDef_10252 := by
  intro h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ p hp aux_sym_8215 P Q hP hQ
    have : Fact p.Prime := ⟨hp⟩
    rw [aux_iff_lem_234] at hP hQ ⊢
    exact h0 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (aux_eq_lem_3099 aux_sym_8215)
      (aux_eq_lem_5139 aux_sym_8215) (aux_le_lem_7809 A)
      (aux_le_lem_7809 B) P Q hP hQ
  · intro A B hD p hp aux_sym_8215 _ h_step_47421 P
    have : Fact p.Prime := ⟨hp⟩
    rw [aux_iff_lem_234]
    refine h1 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (aux_eq_lem_3099 aux_sym_8215)
      (aux_eq_lem_5139 aux_sym_8215) (aux_eq_lem_10298 h_step_47421)
      (aux_le_lem_7809 B) (padicValInt p (aux_sym_2112 A B)) ?_ P
    have hcast : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = ((aux_sym_2112 A B : ℤ) : ℚ) := by
      simp [aux_sym_2112]
    rw [hcast, exp_eq_lem_7 hD]
  · intro A B _ p hp aux_sym_8215 h_step_5827 h_step_47421 h_step_23599 P
    have : Fact p.Prime := ⟨hp⟩
    rw [aux_iff_lem_234]
    refine h2 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (aux_eq_lem_3099 aux_sym_8215)
      (aux_eq_lem_5139 aux_sym_8215) ((aux_iff_lem_1646 A).2 h_step_47421)
      ((aux_iff_lem_1646 B).2 (aux_lem_9063 aux_sym_8215 h_step_5827 h_step_47421)) ?_ P
    rintro ⟨aux_sym_9466, h_step_29065⟩
    exact h_step_23599 ⟨(exp_iff_lem_8 A 4).1 aux_sym_9466,
      (exp_iff_lem_8 B 6).1 h_step_29065⟩

end AuxNs3019
