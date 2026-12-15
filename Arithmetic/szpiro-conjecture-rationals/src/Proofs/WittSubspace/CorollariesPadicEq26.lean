module
public import Proofs.AbelianHeights.CorollariesAbsLePred108

public section

namespace Corollaries

open WithZero

variable {p : ℕ} [Fact p.Prime]

private lemma padic_val_eq_lem_26 {x : ℚ} (hx : x ≠ 0) :
    Rat.padicValuation p x = exp (-padicValRat p x) := by
  simp [Rat.padicValuation, hx]

private lemma padic_val_iff_lem_10 (x : ℚ) :
    Rat.padicValuation p x ≤ 1 ↔ IsPadicValEqZeroPred p x := by
  unfold IsPadicValEqZeroPred
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [padic_val_eq_lem_26 hx, ← exp_zero, exp_le_exp]
    omega

private lemma padic_val_iff_lem_2 (x : ℚ) :
    Rat.padicValuation p x < 1 ↔ IsPadicValAbsEqZeroPred p x := by
  unfold IsPadicValAbsEqZeroPred
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [padic_val_eq_lem_26 hx, ← exp_zero, exp_lt_exp]
    simp only [hx, false_or]
    omega

private lemma padic_val_eq_lem_2 {m : ℤ} (hm : m ≠ 0) :
    Rat.padicValuation p (m : ℚ) = exp (-(padicValInt p m : ℤ)) := by
  rw [padic_val_eq_lem_26 (by exact_mod_cast hm), padicValRat.of_int]

private lemma padic_val_iff_lem_4 (m : ℤ) (k : ℕ) :
    Rat.padicValuation p (m : ℚ) ≤ exp (-(k : ℤ)) ↔ (p : ℤ) ^ k ∣ m := by
  rw [padicValInt_dvd_iff]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [padic_val_eq_lem_2 hm, exp_le_exp]
    simp only [hm, false_or]
    omega

private lemma padic_val_iff_lem_6 (m : ℤ) : Rat.padicValuation p (m : ℚ) ≤ 1 := by
  rw [Rat.padicValuation_cast]
  exact Int.padicValuation_le_one p m

private lemma padic_val_iff_lem_8 (m : ℤ) :
    Rat.padicValuation p (m : ℚ) < 1 ↔ (p : ℤ) ∣ m := by
  rw [Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]

private lemma padic_val_eq_lem_22 {m : ℤ} (h : ¬ (p : ℤ) ∣ m) :
    Rat.padicValuation p (m : ℚ) = 1 := by
  rw [Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
  exact h

private lemma padic_val_eq_lem_8 (prop_fld_1748 : 5 ≤ p) : Rat.padicValuation p 2 = 1 := by
  have h2 : (2 : ℚ) = ((2 : ℤ) : ℚ) := by norm_num
  rw [h2]
  refine padic_val_eq_lem_22 fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma padic_val_eq_lem_12 (prop_fld_1748 : 5 ≤ p) : Rat.padicValuation p 3 = 1 := by
  have h3 : (3 : ℚ) = ((3 : ℤ) : ℚ) := by norm_num
  rw [h3]
  refine padic_val_eq_lem_22 fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma padic_val_iff_lem {A B : ℤ} (P : WittSubspaceStruct44 A B) :
    IsAbsPropPred18 p P ↔
      IsAbsPropPred54 (Rat.padicValuation p) (A := (A : ℚ)) (B := (B : ℚ)) P := by
  cases P with
  | zero => exact Iff.rfl
  | some x y h =>
    show IsPadicValEqZeroPred p x ∧ IsPadicValAbsEqZeroPred p y ∧ IsPadicValAbsEqZeroPred p (3 * x ^ 2 + A) ↔
      Rat.padicValuation p x ≤ 1 ∧ Rat.padicValuation p y < 1 ∧
        Rat.padicValuation p (3 * x ^ 2 + A) < 1
    rw [padic_val_iff_lem_10, padic_val_iff_lem_2,
      padic_val_iff_lem_2]

private lemma witt_subspace_dvd_lem_14 {A B : ℤ} (prop_fld_1748 : 5 ≤ p) (h_nat_deg_hyp : (p : ℤ) ∣ wittSubspaceDef_222 A B)
    (h_step_hyp_53576 : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have h_step_hyp_57490 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h := dvd_sub h_nat_deg_hyp (dvd_mul_of_dvd_right (dvd_pow h_step_hyp_53576 three_ne_zero) 4)
  rw [show wittSubspaceDef_222 A B - 4 * A ^ 3 = 3 ^ 3 * B ^ 2 by unfold wittSubspaceDef_222; ring] at h
  rcases h_step_hyp_57490.dvd_or_dvd h with h | h
  · have := Int.le_of_dvd (by norm_num) (h_step_hyp_57490.dvd_of_dvd_pow h)
    omega
  · exact h_step_hyp_57490.dvd_of_dvd_pow h

theorem prime_eq_lem_84 : IsAbelianHeightsEqPred840 := by
  intro h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ p hp prop_fld_1748 P Q hP hQ
    have : Fact p.Prime := ⟨hp⟩
    rw [padic_val_iff_lem] at hP hQ ⊢
    exact h0 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padic_val_eq_lem_8 prop_fld_1748)
      (padic_val_eq_lem_12 prop_fld_1748) (padic_val_iff_lem_6 A)
      (padic_val_iff_lem_6 B) P Q hP hQ
  · intro A B hD p hp prop_fld_1748 _ h_step_hyp_53576 P
    have : Fact p.Prime := ⟨hp⟩
    rw [padic_val_iff_lem]
    refine h1 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padic_val_eq_lem_8 prop_fld_1748)
      (padic_val_eq_lem_12 prop_fld_1748) (padic_val_eq_lem_22 h_step_hyp_53576)
      (padic_val_iff_lem_6 B) (padicValInt p (wittSubspaceDef_222 A B)) ?_ P
    have hcast : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = ((wittSubspaceDef_222 A B : ℤ) : ℚ) := by
      simp [wittSubspaceDef_222]
    rw [hcast, padic_val_eq_lem_2 hD]
  · intro A B _ p hp prop_fld_1748 h_nat_deg_hyp h_step_hyp_53576 h_step_hyp_26672 P
    have : Fact p.Prime := ⟨hp⟩
    rw [padic_val_iff_lem]
    refine h2 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padic_val_eq_lem_8 prop_fld_1748)
      (padic_val_eq_lem_12 prop_fld_1748) ((padic_val_iff_lem_8 A).2 h_step_hyp_53576)
      ((padic_val_iff_lem_8 B).2 (witt_subspace_dvd_lem_14 prop_fld_1748 h_nat_deg_hyp h_step_hyp_53576)) ?_ P
    rintro ⟨val_fld_5760, h_eq_hyp_5020⟩
    exact h_step_hyp_26672 ⟨(padic_val_iff_lem_4 A 4).1 val_fld_5760,
      (padic_val_iff_lem_4 B 6).1 h_eq_hyp_5020⟩

end Corollaries
