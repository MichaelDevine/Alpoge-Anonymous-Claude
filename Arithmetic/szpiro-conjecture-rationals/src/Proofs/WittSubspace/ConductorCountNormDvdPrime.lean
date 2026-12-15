module

public import Proofs.CoreArithmetic.ConductorCountCoprimeEqZero

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private theorem norm_dvd_of_prime_lem {p : ℕ} (prop_fld_1748 : 5 ≤ p) : ¬ (p : ℤ) ∣ 4 := fun h => by
  have h4 : p ∣ 4 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) h4
  omega

private theorem witt_subspace_dvd_of_prime_lem_2 {p : ℕ} (hp : p.Prime) (prop_fld_1748 : 5 ≤ p) : ¬ (p : ℤ) ∣ 27 :=
  fun h => by
    have h_eq_hyp_3496 : p ∣ 3 ^ 3 := by norm_num; exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h_eq_hyp_3496)
    omega

private theorem witt_subspace_dvd_of_prime_lem_8 {p : ℕ} (hp : p.Prime) {c A : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    {a e : ℕ} (ha : (p : ℤ) ^ a ∣ A) (ha' : ¬ (p : ℤ) ^ (a + 1) ∣ A) :
    ¬ (p : ℤ) ^ (e * a + 1) ∣ c * A ^ e := by
  obtain ⟨A', rfl⟩ := ha
  have hA' : ¬ (p : ℤ) ∣ A' := fun h => ha' (by rw [pow_succ]; exact mul_dvd_mul_left _ h)
  have h_step_hyp_57490 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [show c * ((p : ℤ) ^ a * A') ^ e = (p : ℤ) ^ (e * a) * (c * A' ^ e) by
      rw [mul_pow, pow_mul']; ring,
    pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
  intro h
  rcases h_step_hyp_57490.dvd_mul.mp h with h | h
  · exact hc h
  · exact hA' (h_step_hyp_57490.dvd_of_dvd_pow h)

private theorem witt_subspace_iff_lem_54 (q X : ℤ) {lo c : ℕ} (hlo : lo ≤ c) (h : q ^ lo ∣ X) :
    ∃ a, lo ≤ a ∧ a ≤ c ∧ ∀ i ≤ c, (q ^ i ∣ X ↔ i ≤ a) :=
  ⟨Nat.findGreatest (fun i => q ^ i ∣ X) c, Nat.le_findGreatest hlo h, Nat.findGreatest_le c,
    fun _ hi => ⟨fun hi' => Nat.le_findGreatest hi hi',
      fun hia => (pow_dvd_pow q hia).trans (Nat.findGreatest_spec (P := fun i => q ^ i ∣ X) hlo h)⟩⟩

private theorem witt_subspace_eq_zero_lem_256 {p k : ℕ} {A B : ℤ} (hk : 9 ≤ k) :
    absDef_376 p A B k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private theorem witt_subspace_ne_zero_lem_84 {p e : ℕ} {A B : ℤ} (he : 2 ≤ e) :
    (wittSubspaceDef_1056 p e A B : ℝ) = wittSubspaceDef_934 (wittSubspaceDef_222 A B ≠ 0 ∧ IsWittSubspaceLtPred32 p A B ∧
      IsWittSubspaceDvdPred2 p A B ∧ wittSubspaceDef_744 p A B + 2 = e) := by
  simp only [wittSubspaceDef_1056, wittSubspaceDef_934, show e ≠ 0 by omega, show e ≠ 1 by omega, ite_false]
  split_ifs <;> simp

open Classical in
private theorem witt_subspace_eq_lem_3540 (P : Prop) :
    wittSubspaceDef_934 P = ((if P then 1 else 0 : ℤ) : ℝ) := by
  rw [wittSubspaceDef_934]
  split_ifs <;> simp

private theorem witt_subspace_prop_lem_604 {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (val_fld_2980 : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (val_fld_5760 : (p : ℤ) ^ 4 ∣ A ↔ 4 ≤ a) (val_fld_2436 : (p : ℤ) ^ 2 ∣ B ↔ 2 ≤ b)
    (val_fld_5392 : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b) (val_fld_3474 : (p : ℤ) ^ 4 ∣ B ↔ 4 ≤ b)
    (val_fld_2448 : (p : ℤ) ^ 5 ∣ B ↔ 5 ≤ b) (h_eq_hyp_5020 : (p : ℤ) ^ 6 ∣ B ↔ 6 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ wittSubspaceDef_222 A B ↔ wittSubspaceDef_222 A B = 0 ∨ m ≤ padicValDef p A B)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : wittSubspaceDef_222 A B = 0 ∨ min (3 * a) (2 * b) ≤ padicValDef p A B)
    (h_mem_hyp_2836 : a < 4 → 3 * a < 2 * b → wittSubspaceDef_222 A B ≠ 0 ∧ padicValDef p A B ≤ 3 * a)
    (h_le_hyp_2736 : b < 6 → 2 * b < 3 * a → wittSubspaceDef_222 A B ≠ 0 ∧ padicValDef p A B ≤ 2 * b)
    (ha4 : a ≤ 4) (h_step_hyp_34224 : b ≤ 6) {k : ℕ} (hk : 1 ≤ k) (h_le_hyp_2760 : k ≤ 8) :
    wittSubspaceDef_934 (wittSubspaceDef_222 A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ padicValDef p A B ∧ padicValDef p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ padicValDef p A B = k + 2))) =
      wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p (k + 1) A B) - wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p (k + 2) A B) +
      (if 5 ≤ k then
        wittSubspaceDef_934 (IsAbsDvdPred p (k - 4) A B) - wittSubspaceDef_934 (IsAbsDvdPred p (k - 3) A B)
      else 0) + absDef_376 p A B k := by
  interval_cases k <;> interval_cases a <;> interval_cases b <;>
    simp only [absDef_376, IsWittSubspaceDvdPred4, IsAbsDvdPred, IsWittSubspaceDvdPred8, witt_subspace_eq_lem_3540,
      pow_one, hA1, hA2, val_fld_2980, val_fld_5760, val_fld_2436, val_fld_5392, val_fld_3474, val_fld_2448, h_eq_hyp_5020, hD, Nat.reduceLeDiff, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, false_and,
      and_false, not_true_eq_false, not_false_eq_true, false_or, or_false, add_zero, sub_zero,
      ← Int.cast_sub, ← Int.cast_add, Int.cast_inj] <;>
    clear hA1 hA2 val_fld_2980 val_fld_5760 val_fld_2436 val_fld_5392 val_fld_3474 val_fld_2448 h_eq_hyp_5020 hD <;>
    generalize padicValDef p A B = v at * <;>
    generalize wittSubspaceDef_222 A B = D at * <;>
    (try split_ifs) <;> omega

private theorem witt_subspace_prop_lem_112 {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (val_fld_2980 : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (val_fld_5392 : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ wittSubspaceDef_222 A B ↔ wittSubspaceDef_222 A B = 0 ∨ m ≤ padicValDef p A B)
    (h_mem_hyp_2836 : a < 4 → 3 * a < 2 * b → wittSubspaceDef_222 A B ≠ 0 ∧ padicValDef p A B ≤ 3 * a)
    (h_le_hyp_2736 : b < 6 → 2 * b < 3 * a → wittSubspaceDef_222 A B ≠ 0 ∧ padicValDef p A B ≤ 2 * b)
    {k : ℕ} (h_lt_hyp_160 : 9 ≤ k) :
    wittSubspaceDef_934 (wittSubspaceDef_222 A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ padicValDef p A B ∧ padicValDef p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ padicValDef p A B = k + 2))) =
      wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p (k + 1) A B) - wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p (k + 2) A B) +
      (if 5 ≤ k then
        wittSubspaceDef_934 (IsAbsDvdPred p (k - 4) A B) - wittSubspaceDef_934 (IsAbsDvdPred p (k - 3) A B)
      else 0) + absDef_376 p A B k := by
  simp only [witt_subspace_eq_zero_lem_256 h_lt_hyp_160, show 5 ≤ k by omega, ite_true, IsWittSubspaceDvdPred4,
    IsAbsDvdPred, witt_subspace_eq_lem_3540, hA1, hA2, val_fld_2980, val_fld_5392, hD]
  simp only [add_zero, ← Int.cast_sub, ← Int.cast_add, Int.cast_inj]
  generalize padicValDef p A B = v at *
  generalize wittSubspaceDef_222 A B = D at *
  split_ifs <;> omega

theorem witt_subspace_eq_lem_516 : IsPrimeEqZeroPred12 := by
  intro p hp prop_fld_1748 A B
  have := Fact.mk hp
  obtain ⟨a, -, ha4, hA⟩ := witt_subspace_iff_lem_54 (p : ℤ) A (lo := 0) (c := 4) (by norm_num)
    (by simp)
  obtain ⟨b, -, h_step_hyp_34224, hB⟩ := witt_subspace_iff_lem_54 (p : ℤ) B (lo := 0) (c := 6) (by norm_num)
    (by simp)
  have hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a := by simpa using hA 1 (by norm_num)
  have hD : ∀ m, (p : ℤ) ^ m ∣ wittSubspaceDef_222 A B ↔ wittSubspaceDef_222 A B = 0 ∨ m ≤ padicValDef p A B :=
    fun m => padicValInt_dvd_iff m _
  have hD1 : (p : ℤ) ∣ wittSubspaceDef_222 A B ↔ wittSubspaceDef_222 A B = 0 ∨ 1 ≤ padicValDef p A B := by
    simpa using hD 1
  have h_step_hyp_36490 : (p : ℤ) ^ (3 * a) ∣ 4 * A ^ 3 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hA a ha4).mpr le_rfl) 3) 4
  have h_le_hyp_11664 : (p : ℤ) ^ (2 * b) ∣ 27 * B ^ 2 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hB b h_step_hyp_34224).mpr le_rfl) 2) 27
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : wittSubspaceDef_222 A B = 0 ∨ min (3 * a) (2 * b) ≤ padicValDef p A B :=
    (hD _).mp (dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans h_step_hyp_36490)
      ((pow_dvd_pow _ (min_le_right _ _)).trans h_le_hyp_11664))
  have h_mem_hyp_2836 : a < 4 → 3 * a < 2 * b → wittSubspaceDef_222 A B ≠ 0 ∧ padicValDef p A B ≤ 3 * a := by
    intro ha hab
    have h := witt_subspace_dvd_of_prime_lem_8 (e := 3) hp (norm_dvd_of_prime_lem prop_fld_1748) ((hA a ha4).mpr le_rfl)
      (by rw [hA (a + 1) (by omega)]; omega)
    rw [← dvd_add_left ((pow_dvd_pow _ (by omega : 3 * a + 1 ≤ 2 * b)).trans h_le_hyp_11664)] at h
    change ¬ _ ∣ wittSubspaceDef_222 A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have h_le_hyp_2736 : b < 6 → 2 * b < 3 * a → wittSubspaceDef_222 A B ≠ 0 ∧ padicValDef p A B ≤ 2 * b := by
    intro hb hab
    have h := witt_subspace_dvd_of_prime_lem_8 (e := 2) hp (witt_subspace_dvd_of_prime_lem_2 hp prop_fld_1748)
      ((hB b h_step_hyp_34224).mpr le_rfl) (by rw [hB (b + 1) (by omega)]; omega)
    rw [← dvd_add_right ((pow_dvd_pow _ (by omega : 2 * b + 1 ≤ 3 * a)).trans h_step_hyp_36490)] at h
    change ¬ _ ∣ wittSubspaceDef_222 A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have h_lt_hyp_756 : ¬ p < 5 := by omega
  have hA2 := hA 2 (by norm_num)
  have val_fld_2980 := hA 3 (by norm_num)
  have val_fld_5760 := hA 4 le_rfl
  have val_fld_2436 := hB 2 (by norm_num)
  have val_fld_5392 := hB 3 (by norm_num)
  have val_fld_3474 := hB 4 (by norm_num)
  have val_fld_2448 := hB 5 (by norm_num)
  have h_eq_hyp_5020 := hB 6 le_rfl
  have h_iff_hyp_66 : IsWittSubspaceLtPred32 p A B ↔
      (wittSubspaceDef_222 A B = 0 ∨ 2 ≤ padicValDef p A B) ∧ (1 ≤ a → 2 ≤ b) := by
    simp only [IsWittSubspaceLtPred32, h_lt_hyp_756, false_or, hA1, val_fld_2436, hD]
  have h_step_hyp_26672 : IsWittSubspaceDvdPred2 p A B ↔ ¬ (4 ≤ a ∧ 6 ≤ b) := by
    simp only [IsWittSubspaceDvdPred2, val_fld_5760, h_eq_hyp_5020]
  have h_eq_hyp_1204 : IsWittSubspaceLtPred6 p A B =
      if wittSubspaceDef_222 A B = 0 ∨ 1 ≤ padicValDef p A B then if 1 ≤ a then 2 else 1 else 0 := by
    simp only [IsWittSubspaceLtPred6, h_lt_hyp_756, hD1, hA1, ite_false]
  have h_diff_on_diff_eventually_hyp : ∀ e, (wittSubspaceDef_222 A B ≠ 0 ∧ IsWittSubspaceLtPred32 p A B ∧ IsWittSubspaceDvdPred2 p A B ∧
      wittSubspaceDef_744 p A B + 2 = e) ↔ wittSubspaceDef_222 A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ padicValDef p A B ∧ padicValDef p A B + 1 = e) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ padicValDef p A B = e)) := by
    intro e
    rw [h_iff_hyp_66, h_step_hyp_26672, wittSubspaceDef_744, h_eq_hyp_1204]
    generalize padicValDef p A B = v at *
    generalize wittSubspaceDef_222 A B = D at *
    split_ifs <;> omega
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · simp only [witt_subspace_eq_lem_3540, ← Int.cast_add, ← Int.cast_neg, Int.cast_inj]
    simp only [wittSubspaceDef_1056, IsWittSubspaceLtPred32, IsWittSubspaceDvdPred4, IsWittSubspaceDvdPred8, h_lt_hyp_756, false_or, one_ne_zero, ite_false,
      ite_true, pow_one, hA1, val_fld_2436, hD]
    generalize padicValDef p A B = v at *
    generalize wittSubspaceDef_222 A B = D at *
    split_ifs <;> omega
  · apply Int.cast_injective (α := ℝ)
    rw [witt_subspace_ne_zero_lem_84 le_rfl, h_diff_on_diff_eventually_hyp, wittSubspaceDef_934, Int.cast_zero]
    split_ifs with hc
    · revert hc polynomial_rings_le_of_mvpoly_poly_lem_152
      generalize padicValDef p A B = v
      omega
    · rfl
  · rw [witt_subspace_ne_zero_lem_84 (by omega), h_diff_on_diff_eventually_hyp]
    rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with h_le_hyp_2760 | h_lt_hyp_160
    · exact witt_subspace_prop_lem_604 hA1 hA2 val_fld_2980 val_fld_5760 val_fld_2436 val_fld_5392 val_fld_3474 val_fld_2448 h_eq_hyp_5020 hD polynomial_rings_le_of_mvpoly_poly_lem_152 h_mem_hyp_2836 h_le_hyp_2736
        ha4 h_step_hyp_34224 hk h_le_hyp_2760
    · exact witt_subspace_prop_lem_112 hA1 hA2 val_fld_2980 val_fld_5392 hD h_mem_hyp_2836 h_le_hyp_2736 h_lt_hyp_160

end Corollaries.ConductorCount
