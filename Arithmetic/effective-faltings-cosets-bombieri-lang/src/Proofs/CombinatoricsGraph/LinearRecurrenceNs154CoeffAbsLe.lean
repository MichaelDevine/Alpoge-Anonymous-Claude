module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154Abs56

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

private def IsCoeffAbsLePred (g G : ℤ[X]) : Prop := ∀ i, |g.coeff i| ≤ G.coeff i

private def IsCoeffLePred10 (G : ℤ[X]) : Prop := ∀ i, 0 ≤ G.coeff i

private lemma coeff_eq_lem_898 {G H : ℤ[X]} (hG : IsCoeffLePred10 G) (hH : IsCoeffLePred10 H) : IsCoeffLePred10 (G * H) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hG _) (hH _)

private lemma combinatorics_graph_prop_lem_1412 {g h G H : ℤ[X]} (hg : IsCoeffAbsLePred g G) (hh : IsCoeffAbsLePred h H) :
    IsCoeffAbsLePred (g * h) (G * H) := by
  intro k
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hg _) (hh _) (abs_nonneg _) ((abs_nonneg _).trans (hg _))

private lemma combinatorics_graph_prop_lem_1540 {g h G H : ℤ[X]} (hg : IsCoeffAbsLePred g G) (hh : IsCoeffAbsLePred h H) :
    IsCoeffAbsLePred (g + h) (G + H) := by
  intro k
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (hg k) (hh k))

private lemma coeff_abs_eq_lem_12 {g G : ℤ[X]} (c : ℤ) (hg : IsCoeffAbsLePred g G) : IsCoeffAbsLePred (C c * g) (C |c| * G) := by
  intro k
  rw [coeff_C_mul, coeff_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg k) (abs_nonneg c)

private lemma combinatorics_graph_prop_lem_1510 {g G : ℤ[X]} (hg : IsCoeffAbsLePred g G) (hG : IsCoeffLePred10 G) (n : ℕ) :
    IsCoeffAbsLePred (g ^ n) (G ^ n) ∧ IsCoeffLePred10 (G ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun k => ?_, fun k => ?_⟩ <;>
    · simp only [pow_zero, coeff_one]
      split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ⟨combinatorics_graph_prop_lem_1412 ih.1 hg, coeff_eq_lem_898 ih.2 hG⟩

private lemma combinatorics_graph_prop_of_abs_lem_8 {s : ℤ} {W : ℕ} (hs : |s| ≤ W) :
    IsCoeffAbsLePred (X + C s) (X + C (W : ℤ)) ∧ IsCoeffLePred10 (X + C (W : ℤ)) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> simp_all

private def IsCoeffNatDegAbsLePred (f : ℤ[X]) (W : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), C |f.coeff i| * (X + C (W : ℤ)) ^ i

private lemma combinatorics_graph_prop_of_abs_lem_48 {f : ℤ[X]} {s : ℤ} {W : ℕ} (hs : |s| ≤ W) :
    IsCoeffAbsLePred (f.comp (X + C s)) (IsCoeffNatDegAbsLePred f W) ∧ IsCoeffLePred10 (IsCoeffNatDegAbsLePred f W) := by
  obtain ⟨hm, hn⟩ := combinatorics_graph_prop_of_abs_lem_8 hs
  have hf : f.comp (X + C s) = ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * (X + C s) ^ i := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    simp [sum_comp]
  rw [hf, IsCoeffNatDegAbsLePred]
  induction Finset.range (f.natDegree + 1) using Finset.induction_on with
  | empty => exact ⟨fun k => by simp, fun k => by simp⟩
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨hp, hq⟩ := combinatorics_graph_prop_lem_1510 hm hn a
    refine ⟨combinatorics_graph_prop_lem_1540 (coeff_abs_eq_lem_12 _ hp) ih.1, fun k => ?_⟩
    rw [coeff_add, coeff_C_mul]
    exact add_nonneg (mul_nonneg (abs_nonneg _) (hq k)) (ih.2 k)

private lemma card_prop_of_abs_lem {f : ℤ[X]} {S : Finset ℤ} {W : ℕ} (hS : ∀ s ∈ S, |s| ≤ W) :
    IsCoeffAbsLePred (polynomialRingsDef_652 f S) (IsCoeffNatDegAbsLePred f W ^ S.card) := by
  unfold polynomialRingsDef_652
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have h1 := combinatorics_graph_prop_of_abs_lem_48 (f := f) (hS a (Finset.mem_insert_self a t))
    exact combinatorics_graph_prop_lem_1412 h1.1 (ih fun s hs => hS s (Finset.mem_insert_of_mem hs))

private lemma coeff_nat_deg_le_lem_68 {G : ℤ[X]} (hG : IsCoeffLePred10 G) (k : ℕ) : G.coeff k ≤ G.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ G.natDegree
  · exact Finset.single_le_sum (fun i _ => hG i) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
    exact Finset.sum_nonneg fun i _ => hG i

private lemma coeff_nat_deg_abs_le_lem_24 (f : ℤ[X]) (W : ℕ) :
    (IsCoeffNatDegAbsLePred f W).eval 1 ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (1 + (W : ℤ)) ^ f.natDegree := by
  rw [IsCoeffNatDegAbsLePred, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    (abs_nonneg _)

private lemma coeff_nat_deg_le_of_card_lem (f : ℤ[X]) {J : ℕ} {S : Finset ℤ} {W : ℕ} (matrix_eq_zero_lem_168 : S.card ≤ J)
    (hS : ∀ s ∈ S, |s| ≤ W) (k : ℕ) :
    |(polynomialRingsDef_652 f S).coeff k| ≤
      (max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (1 + (W : ℤ)) ^ f.natDegree) ^ J := by
  set H := max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|)
  have hW : (1 : ℤ) ≤ (1 + (W : ℤ)) ^ f.natDegree := one_le_pow₀ (by omega)
  have hB : 1 ≤ H * (1 + (W : ℤ)) ^ f.natDegree := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hW
  have hn := (combinatorics_graph_prop_of_abs_lem_48 (f := f) (s := 0) (W := W) (by simp)).2
  have h0 : 0 ≤ (IsCoeffNatDegAbsLePred f W).eval 1 :=
    (hn 0).trans (coeff_nat_deg_le_lem_68 hn 0)
  refine (card_prop_of_abs_lem hS k).trans ((coeff_nat_deg_le_lem_68 (combinatorics_graph_prop_lem_1510
    (combinatorics_graph_prop_of_abs_lem_48 (f := f) (s := 0) (W := W) (by simp)).1 hn S.card).2 k).trans ?_)
  rw [eval_pow]
  calc (IsCoeffNatDegAbsLePred f W).eval 1 ^ S.card ≤ (H * (1 + (W : ℤ)) ^ f.natDegree) ^ S.card :=
        pow_le_pow_left₀ h0 ((coeff_nat_deg_abs_le_lem_24 f W).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) _
    _ ≤ _ := pow_le_pow_right₀ hB matrix_eq_zero_lem_168

theorem combinatorics_graph_eq_lem_6344 : IsLogCardCoeffExistsPred := by
  intro f J
  set H := max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|)
  refine ⟨J * Real.log H, fun S W matrix_eq_zero_lem_168 hS k => ?_⟩
  have hk := coeff_nat_deg_le_of_card_lem f matrix_eq_zero_lem_168 hS k
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast le_max_left _ _
  have hW : (1 : ℝ) ≤ 1 + W := by simp
  have hB : (1 : ℝ) ≤ ((H : ℝ) * (1 + W) ^ f.natDegree) ^ J :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hW))
  have hle : max 1 |((polynomialRingsDef_652 f S).coeff k : ℝ)| ≤ ((H : ℝ) * (1 + W) ^ f.natDegree) ^ J := by
    refine max_le hB ?_
    rw [← Int.cast_abs]
    exact_mod_cast hk
  calc Real.log (max 1 |((polynomialRingsDef_652 f S).coeff k : ℝ)|)
      ≤ Real.log (((H : ℝ) * (1 + W) ^ f.natDegree) ^ J) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
    _ = J * Real.log H + J * f.natDegree * Real.log (1 + W) := by
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        ring

end Arithmetic2.LinearRecurrenceNs154
