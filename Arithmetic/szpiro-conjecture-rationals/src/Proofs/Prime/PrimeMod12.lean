module

public import Proofs.Prime.PrimeCoprimeFinset5

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private theorem aux_lem_10819 {p : ℕ} (aux_sym_8215 : 5 ≤ p) : ¬ (p : ℤ) ∣ 4 := fun h => by
  have h4 : p ∣ 4 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) h4
  omega

private theorem of_prime_lem_84 {p : ℕ} (hp : p.Prime) (aux_sym_8215 : 5 ≤ p) : ¬ (p : ℤ) ∣ 27 :=
  fun h => by
    have h_step_19903 : p ∣ 3 ^ 3 := by norm_num; exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h_step_19903)
    omega

private theorem of_prime_lem_105 {p : ℕ} (hp : p.Prime) {c A : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    {a e : ℕ} (ha : (p : ℤ) ^ a ∣ A) (ha' : ¬ (p : ℤ) ^ (a + 1) ∣ A) :
    ¬ (p : ℤ) ^ (e * a + 1) ∣ c * A ^ e := by
  obtain ⟨A', rfl⟩ := ha
  have hA' : ¬ (p : ℤ) ∣ A' := fun h => ha' (by rw [pow_succ]; exact mul_dvd_mul_left _ h)
  have h_step_50881 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [show c * ((p : ℤ) ^ a * A') ^ e = (p : ℤ) ^ (e * a) * (c * A' ^ e) by
      rw [mul_pow, pow_mul']; ring,
    pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
  intro h
  rcases h_step_50881.dvd_mul.mp h with h | h
  · exact hc h
  · exact hA' (h_step_50881.dvd_of_dvd_pow h)

private theorem aux_iff_lem_781 (q X : ℤ) {lo c : ℕ} (hlo : lo ≤ c) (h : q ^ lo ∣ X) :
    ∃ a, lo ≤ a ∧ a ≤ c ∧ ∀ i ≤ c, (q ^ i ∣ X ↔ i ≤ a) :=
  ⟨Nat.findGreatest (fun i => q ^ i ∣ X) c, Nat.le_findGreatest hlo h, Nat.findGreatest_le c,
    fun _ hi => ⟨fun hi' => Nat.le_findGreatest hi hi',
      fun hia => (pow_dvd_pow q hia).trans (Nat.findGreatest_spec (P := fun i => q ^ i ∣ X) hlo h)⟩⟩

private theorem aux_eq_zero_lem_2086 {p k : ℕ} {A B : ℤ} (hk : 9 ≤ k) :
    auxDef_9207 p A B k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private theorem aux_ne_zero_lem_339 {p e : ℕ} {A B : ℤ} (he : 2 ≤ e) :
    (aux_sym_10987 p e A B : ℝ) = aux_sym_9688 (aux_sym_2112 A B ≠ 0 ∧ auxDef_9249 p A B ∧
      aux_sym_5260 p A B ∧ auxDef_9711 p A B + 2 = e) := by
  simp only [aux_sym_10987, aux_sym_9688, show e ≠ 0 by omega, show e ≠ 1 by omega, ite_false]
  split_ifs <;> simp

open Classical in
private theorem aux_eq_lem_16525 (P : Prop) :
    aux_sym_9688 P = ((if P then 1 else 0 : ℤ) : ℝ) := by
  rw [aux_sym_9688]
  split_ifs <;> simp

private theorem aux_ne_zero_lem_723 {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (aux_sym_5044 : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (aux_sym_9466 : (p : ℤ) ^ 4 ∣ A ↔ 4 ≤ a) (aux_sym_4104 : (p : ℤ) ^ 2 ∣ B ↔ 2 ≤ b)
    (aux_sym_8842 : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b) (aux_sym_5852 : (p : ℤ) ^ 4 ∣ B ↔ 4 ≤ b)
    (aux_sym_4132 : (p : ℤ) ^ 5 ∣ B ↔ 5 ≤ b) (h_step_29065 : (p : ℤ) ^ 6 ∣ B ↔ 6 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ aux_sym_2112 A B ↔ aux_sym_2112 A B = 0 ∨ m ≤ auxDef_13015 p A B)
    (aux_sym_8976 : aux_sym_2112 A B = 0 ∨ min (3 * a) (2 * b) ≤ auxDef_13015 p A B)
    (h_step_36737 : a < 4 → 3 * a < 2 * b → aux_sym_2112 A B ≠ 0 ∧ auxDef_13015 p A B ≤ 3 * a)
    (h_step_10121 : b < 6 → 2 * b < 3 * a → aux_sym_2112 A B ≠ 0 ∧ auxDef_13015 p A B ≤ 2 * b)
    (ha4 : a ≤ 4) (h_step_30172 : b ≤ 6) {k : ℕ} (hk : 1 ≤ k) (h_step_10197 : k ≤ 8) :
    aux_sym_9688 (aux_sym_2112 A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ auxDef_13015 p A B ∧ auxDef_13015 p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ auxDef_13015 p A B = k + 2))) =
      aux_sym_9688 (auxDef_7820 p (k + 1) A B) - aux_sym_9688 (auxDef_7820 p (k + 2) A B) +
      (if 5 ≤ k then
        aux_sym_9688 (auxDef_8618 p (k - 4) A B) - aux_sym_9688 (auxDef_8618 p (k - 3) A B)
      else 0) + auxDef_9207 p A B k := by
  interval_cases k <;> interval_cases a <;> interval_cases b <;>
    simp only [auxDef_9207, auxDef_7820, auxDef_8618, auxDef_14049, aux_eq_lem_16525,
      pow_one, hA1, hA2, aux_sym_5044, aux_sym_9466, aux_sym_4104, aux_sym_8842, aux_sym_5852, aux_sym_4132, h_step_29065, hD, Nat.reduceLeDiff, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, false_and,
      and_false, not_true_eq_false, not_false_eq_true, false_or, or_false, add_zero, sub_zero,
      ← Int.cast_sub, ← Int.cast_add, Int.cast_inj] <;>
    clear hA1 hA2 aux_sym_5044 aux_sym_9466 aux_sym_4104 aux_sym_8842 aux_sym_5852 aux_sym_4132 h_step_29065 hD <;>
    generalize auxDef_13015 p A B = v at * <;>
    generalize aux_sym_2112 A B = D at * <;>
    (try split_ifs) <;> omega

private theorem aux_ne_zero_lem_147 {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (aux_sym_5044 : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (aux_sym_8842 : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ aux_sym_2112 A B ↔ aux_sym_2112 A B = 0 ∨ m ≤ auxDef_13015 p A B)
    (h_step_36737 : a < 4 → 3 * a < 2 * b → aux_sym_2112 A B ≠ 0 ∧ auxDef_13015 p A B ≤ 3 * a)
    (h_step_10121 : b < 6 → 2 * b < 3 * a → aux_sym_2112 A B ≠ 0 ∧ auxDef_13015 p A B ≤ 2 * b)
    {k : ℕ} (h_step_4333 : 9 ≤ k) :
    aux_sym_9688 (aux_sym_2112 A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ auxDef_13015 p A B ∧ auxDef_13015 p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ auxDef_13015 p A B = k + 2))) =
      aux_sym_9688 (auxDef_7820 p (k + 1) A B) - aux_sym_9688 (auxDef_7820 p (k + 2) A B) +
      (if 5 ≤ k then
        aux_sym_9688 (auxDef_8618 p (k - 4) A B) - aux_sym_9688 (auxDef_8618 p (k - 3) A B)
      else 0) + auxDef_9207 p A B k := by
  simp only [aux_eq_zero_lem_2086 h_step_4333, show 5 ≤ k by omega, ite_true, auxDef_7820,
    auxDef_8618, aux_eq_lem_16525, hA1, hA2, aux_sym_5044, aux_sym_8842, hD]
  simp only [add_zero, ← Int.cast_sub, ← Int.cast_add, Int.cast_inj]
  generalize auxDef_13015 p A B = v at *
  generalize aux_sym_2112 A B = D at *
  split_ifs <;> omega

theorem aux_lem_5145 : primeDef_130 := by
  intro p hp aux_sym_8215 A B
  have := Fact.mk hp
  obtain ⟨a, -, ha4, hA⟩ := aux_iff_lem_781 (p : ℤ) A (lo := 0) (c := 4) (by norm_num)
    (by simp)
  obtain ⟨b, -, h_step_30172, hB⟩ := aux_iff_lem_781 (p : ℤ) B (lo := 0) (c := 6) (by norm_num)
    (by simp)
  have hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a := by simpa using hA 1 (by norm_num)
  have hD : ∀ m, (p : ℤ) ^ m ∣ aux_sym_2112 A B ↔ aux_sym_2112 A B = 0 ∨ m ≤ auxDef_13015 p A B :=
    fun m => padicValInt_dvd_iff m _
  have hD1 : (p : ℤ) ∣ aux_sym_2112 A B ↔ aux_sym_2112 A B = 0 ∨ 1 ≤ auxDef_13015 p A B := by
    simpa using hD 1
  have h_step_32201 : (p : ℤ) ^ (3 * a) ∣ 4 * A ^ 3 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hA a ha4).mpr le_rfl) 3) 4
  have h_step_41955 : (p : ℤ) ^ (2 * b) ∣ 27 * B ^ 2 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hB b h_step_30172).mpr le_rfl) 2) 27
  have aux_sym_8976 : aux_sym_2112 A B = 0 ∨ min (3 * a) (2 * b) ≤ auxDef_13015 p A B :=
    (hD _).mp (dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans h_step_32201)
      ((pow_dvd_pow _ (min_le_right _ _)).trans h_step_41955))
  have h_step_36737 : a < 4 → 3 * a < 2 * b → aux_sym_2112 A B ≠ 0 ∧ auxDef_13015 p A B ≤ 3 * a := by
    intro ha hab
    have h := of_prime_lem_105 (e := 3) hp (aux_lem_10819 aux_sym_8215) ((hA a ha4).mpr le_rfl)
      (by rw [hA (a + 1) (by omega)]; omega)
    rw [← dvd_add_left ((pow_dvd_pow _ (by omega : 3 * a + 1 ≤ 2 * b)).trans h_step_41955)] at h
    change ¬ _ ∣ aux_sym_2112 A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have h_step_10121 : b < 6 → 2 * b < 3 * a → aux_sym_2112 A B ≠ 0 ∧ auxDef_13015 p A B ≤ 2 * b := by
    intro hb hab
    have h := of_prime_lem_105 (e := 2) hp (of_prime_lem_84 hp aux_sym_8215)
      ((hB b h_step_30172).mpr le_rfl) (by rw [hB (b + 1) (by omega)]; omega)
    rw [← dvd_add_right ((pow_dvd_pow _ (by omega : 2 * b + 1 ≤ 3 * a)).trans h_step_32201)] at h
    change ¬ _ ∣ aux_sym_2112 A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have h_step_18982 : ¬ p < 5 := by omega
  have hA2 := hA 2 (by norm_num)
  have aux_sym_5044 := hA 3 (by norm_num)
  have aux_sym_9466 := hA 4 le_rfl
  have aux_sym_4104 := hB 2 (by norm_num)
  have aux_sym_8842 := hB 3 (by norm_num)
  have aux_sym_5852 := hB 4 (by norm_num)
  have aux_sym_4132 := hB 5 (by norm_num)
  have h_step_29065 := hB 6 le_rfl
  have h_step_38664 : auxDef_9249 p A B ↔
      (aux_sym_2112 A B = 0 ∨ 2 ≤ auxDef_13015 p A B) ∧ (1 ≤ a → 2 ≤ b) := by
    simp only [auxDef_9249, h_step_18982, false_or, hA1, aux_sym_4104, hD]
  have h_step_23599 : aux_sym_5260 p A B ↔ ¬ (4 ≤ a ∧ 6 ≤ b) := by
    simp only [aux_sym_5260, aux_sym_9466, h_step_29065]
  have h_step_6903 : auxDef_1166 p A B =
      if aux_sym_2112 A B = 0 ∨ 1 ≤ auxDef_13015 p A B then if 1 ≤ a then 2 else 1 else 0 := by
    simp only [auxDef_1166, h_step_18982, hD1, hA1, ite_false]
  have h_step_28198 : ∀ e, (aux_sym_2112 A B ≠ 0 ∧ auxDef_9249 p A B ∧ aux_sym_5260 p A B ∧
      auxDef_9711 p A B + 2 = e) ↔ aux_sym_2112 A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ auxDef_13015 p A B ∧ auxDef_13015 p A B + 1 = e) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ auxDef_13015 p A B = e)) := by
    intro e
    rw [h_step_38664, h_step_23599, auxDef_9711, h_step_6903]
    generalize auxDef_13015 p A B = v at *
    generalize aux_sym_2112 A B = D at *
    split_ifs <;> omega
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · simp only [aux_eq_lem_16525, ← Int.cast_add, ← Int.cast_neg, Int.cast_inj]
    simp only [aux_sym_10987, auxDef_9249, auxDef_7820, auxDef_14049, h_step_18982, false_or, one_ne_zero, ite_false,
      ite_true, pow_one, hA1, aux_sym_4104, hD]
    generalize auxDef_13015 p A B = v at *
    generalize aux_sym_2112 A B = D at *
    split_ifs <;> omega
  · apply Int.cast_injective (α := ℝ)
    rw [aux_ne_zero_lem_339 le_rfl, h_step_28198, aux_sym_9688, Int.cast_zero]
    split_ifs with hc
    · revert hc aux_sym_8976
      generalize auxDef_13015 p A B = v
      omega
    · rfl
  · rw [aux_ne_zero_lem_339 (by omega), h_step_28198]
    rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with h_step_10197 | h_step_4333
    · exact aux_ne_zero_lem_723 hA1 hA2 aux_sym_5044 aux_sym_9466 aux_sym_4104 aux_sym_8842 aux_sym_5852 aux_sym_4132 h_step_29065 hD aux_sym_8976 h_step_36737 h_step_10121
        ha4 h_step_30172 hk h_step_10197
    · exact aux_ne_zero_lem_147 hA1 hA2 aux_sym_5044 aux_sym_8842 hD h_step_36737 h_step_10121 h_step_4333

end AuxNs3019.AuxNs531
