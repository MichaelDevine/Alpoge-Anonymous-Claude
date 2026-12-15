module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2026

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844

namespace CoreArithmeticNs1876

private lemma abs_le_lem_12 {p n n' : ℕ} (hn : 1 ≤ n) (h : IsPrimeLePred102 p n)
    (h' : IsPrimeLePred102 p n') (hle : n ≤ n') : n = n' := by
  by_contra coeff_ne_zero_of_val_lem
  exact h'.2.2.2 n hn (lt_of_le_of_ne hle coeff_ne_zero_of_val_lem) h.2.1

private lemma core_arithmetic_eq_lem_7700 {p n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (h : IsPrimeLePred102 p n) (h' : IsPrimeLePred102 p n') : n = n' := by
  rcases le_total n n' with hle | hle
  · exact abs_le_lem_12 hn h h' hle
  · exact (abs_le_lem_12 hn' h' h hle).symm

private lemma sqrt_le_lem_20 : 1 < (1 + Real.sqrt 5) / 2 ∧ (1 + Real.sqrt 5) / 2 ≤ 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma log_sqrt_le_lem_30 :
    0 < Real.log ((1 + Real.sqrt 5) / 2) ∧ Real.log ((1 + Real.sqrt 5) / 2) ≤ 1 := by
  obtain ⟨h1, h2⟩ := sqrt_le_lem_20
  refine ⟨Real.log_pos h1, ?_⟩
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + Real.sqrt 5) / 2)
  linarith

private lemma prime_ncard_exists_of_sqrt_lem {X N : ℕ}
    (hW : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → IsPrimeLePred102 p n →
      ¬ p ^ 2 ∣ Nat.fib (coreArithmeticDef_1434 p))
    (hG : CoreArithmeticNs1112) (hN : ((1 + Real.sqrt 5) / 2) ^ N ≤ (X : ℝ)) :
    {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsPrimeLePred102 p n}.ncard ≤
      {p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (coreArithmeticDef_1434 p)}.ncard := by
  classical
  let f : ℕ → ℕ := fun n =>
    if h : ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsPrimeLePred102 p n then h.choose else 0
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ ((Set.finite_Iic X).subset fun p hp => hp.1)
  · rintro n ⟨hn1, hnN, hex⟩
    have hf : f n = hex.choose := dite_eq_left hex
    obtain ⟨hp2, prop_fld_1748, hpe⟩ := hex.choose_spec
    rw [hf]
    refine ⟨?_, hpe.1, prop_fld_1748, hW _ _ hp2 prop_fld_1748 hpe⟩
    have hle : hex.choose ≤ Nat.fib n := Nat.le_of_dvd (Nat.fib_pos.mpr hn1) hpe.2.1
    have h_step_hyp_26934 : (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n := (hG n hn1).2
    have deriv_coeff_nat_deg_le_lem_6 : ((1 + Real.sqrt 5) / 2) ^ n ≤ ((1 + Real.sqrt 5) / 2) ^ N :=
      pow_le_pow_right₀ sqrt_le_lem_20.1.le hnN
    have hcast : (hex.choose : ℝ) ≤ Nat.fib n := by exact_mod_cast hle
    exact_mod_cast (show (hex.choose : ℝ) ≤ X by linarith)
  · rintro n ⟨hn1, -, hex⟩ n' ⟨h_le_hyp_3954, -, hex'⟩ heq
    have hf : f n = hex.choose := dite_eq_left hex
    have hf' : f n' = hex'.choose := dite_eq_left hex'
    have hpe := hex.choose_spec.2.2
    have h_eq_hyp_3314 := hex'.choose_spec.2.2
    rw [hf, hf'] at heq
    rw [heq] at hpe
    exact core_arithmetic_eq_lem_7700 hn1 h_le_hyp_3954 hpe h_eq_hyp_3314

end CoreArithmeticNs1876

open CoreArithmeticNs1876 in
theorem core_arithmetic_eq_lem_4854 : CoreArithmeticNs1876 := by
  intro N₀ h_card_hyp_132 hW hG X hX
  obtain ⟨hφ1, hφ2⟩ := sqrt_le_lem_20
  obtain ⟨diff_on_diff_exists_lem_8, h_log_hyp_282⟩ := log_sqrt_le_lem_30
  have h_step_hyp_62182 : (2 : ℝ) ^ (N₀ + 2) ≤ X := by exact_mod_cast hX
  have h_norm_lt_hyp_42 : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) h_step_hyp_62182
  have hX1 : (1 : ℝ) ≤ X := le_trans (one_le_pow₀ (by norm_num)) h_step_hyp_62182
  have h_log_le_hyp_386 : 0 ≤ Real.log X := Real.log_nonneg hX1
  set L := Real.log X / Real.log ((1 + Real.sqrt 5) / 2) with hL
  have h_le_hyp_3908 : ((N₀ + 2 : ℕ) : ℝ) ≤ L := by
    rw [hL, le_div_iff₀ diff_on_diff_exists_lem_8, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    calc ((1 + Real.sqrt 5) / 2) ^ (N₀ + 2) ≤ 2 ^ (N₀ + 2) :=
          pow_le_pow_left₀ (by linarith) hφ2 _
      _ ≤ X := h_step_hyp_62182
  push_cast at h_le_hyp_3908
  have h_log_abs_hyp_6 : Real.log X ≤ L := by
    rw [hL, le_div_iff₀ diff_on_diff_exists_lem_8]
    nlinarith
  have h_ne_zero_hyp_354 : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have h_step_hyp_54414 : L < ⌊L⌋₊ + 1 := Nat.lt_floor_add_one L
  have hN₀ : N₀ ≤ ⌊L⌋₊ := by
    have : (N₀ : ℝ) < ⌊L⌋₊ := by linarith
    exact_mod_cast this.le
  have h_step_hyp_10304 : ((1 + Real.sqrt 5) / 2) ^ ⌊L⌋₊ ≤ (X : ℝ) := by
    have h1 : (⌊L⌋₊ : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) ≤ Real.log X :=
      (le_div_iff₀ diff_on_diff_exists_lem_8).mp h_ne_zero_hyp_354
    rw [← Real.log_pow] at h1
    exact (Real.log_le_log_iff (by positivity) h_norm_lt_hyp_42).mp h1
  have hle : ({n : ℕ | 1 ≤ n ∧ n ≤ ⌊L⌋₊ ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsPrimeLePred102 p n}.ncard : ℝ)
      ≤ ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (coreArithmeticDef_1434 p)}.ncard : ℝ) := by
    exact_mod_cast prime_ncard_exists_of_sqrt_lem hW hG h_step_hyp_10304
  have hc := h_card_hyp_132 _ hN₀
  push_cast
  linarith

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
