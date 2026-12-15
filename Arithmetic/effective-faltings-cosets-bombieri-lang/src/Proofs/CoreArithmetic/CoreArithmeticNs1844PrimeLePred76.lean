module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844TendstoExistsPred10

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

namespace CoreArithmeticNs2894

def IsPrimeLePred76 (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def IsCoreArithmeticIffPred8 (z g m : ℕ) : Prop :=
  IsPrimeLePred76 z m ∧ IsPrimeLePred76 z (m + g) ∧ ∀ i : ℕ, 1 ≤ i → i < g → ¬ IsPrimeLePred76 z (m + i)

theorem core_arithmetic_iff_lem_258 (z n : ℕ) :
    IsPrimeLePred76 z (n + z.factorial ^ 2) ↔ IsPrimeLePred76 z n := by
  unfold IsPrimeLePred76
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem core_arithmetic_iff_lem_494 (z g m : ℕ) :
    IsCoreArithmeticIffPred8 z g (m + z.factorial ^ 2) ↔ IsCoreArithmeticIffPred8 z g m := by
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [IsCoreArithmeticIffPred8, e, core_arithmetic_iff_lem_258]

theorem prime_iff_lem_26 (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

theorem core_arithmetic_iff_of_prime_lem_12 {z g m : ℕ}
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) (i : ℕ) (hi : i ≤ g) :
    Squarefree (m + i) ↔ IsPrimeLePred76 z (m + i) := by
  rw [prime_iff_lem_26]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp hdvd
    by_cases hpz : p ≤ z
    · exact h p hp hpz hdvd
    · exact H ⟨i, hi, p, hp, by omega, hdvd⟩

theorem core_arithmetic_iff_of_prime_lem_10 (val_fld_2332 : CoreArithmeticNs3524) {z g m : ℕ} (hg : 1 ≤ g)
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) :
    (Squarefree m ∧ IsAbsLePred136 m = g) ↔ IsCoreArithmeticIffPred8 z g m := by
  have e := core_arithmetic_iff_of_prime_lem_12 H
  have e0 : Squarefree m ↔ IsPrimeLePred76 z m := by simpa using e 0 (Nat.zero_le g)
  rw [val_fld_2332 m g hg, IsCoreArithmeticIffPred8, e0, e g le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h2 => by rw [e i h2.le]

theorem card_le_lem_214 {g z M N : ℕ} {η : ℝ} (hη : 0 < η) (hz : 2 * ((g : ℝ) + 1) / η < z)
    (hM : 8 * ((g : ℝ) + 1) ^ 2 / η ^ 2 < M) (hN : M + g ≤ N) :
    ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) ≤ η * N := by
  set c : ℝ := (g : ℝ) + 1 with h_step_hyp_13634
  have hc : 0 < c := by positivity
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hzpos : (0 : ℝ) < z := lt_trans (by positivity) hz
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast (show M ≤ N by omega)
  have h_le_hyp_7400 : (g : ℝ) ≤ N := by exact_mod_cast (show g ≤ N by omega)
  rw [div_lt_iff₀ hη] at hz
  rw [div_lt_iff₀ (by positivity)] at hM
  have h1 : c * ((N : ℝ) / z) ≤ η * N / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hzpos]
    nlinarith [mul_nonneg (sub_nonneg.2 hz.le) val_fld_4070]
  have h3 : 8 * c ^ 2 ≤ η ^ 2 * N := by nlinarith [mul_le_mul_of_nonneg_left hMN (sq_nonneg η)]
  have h4 : c ^ 2 * (N + g) ≤ (η * N / 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h3 val_fld_4070, mul_le_mul_of_nonneg_left h_le_hyp_7400 (sq_nonneg c)]
  have h2 : c * Real.sqrt (N + g) ≤ η * N / 2 := by
    calc c * Real.sqrt (N + g) = Real.sqrt (c ^ 2 * (N + g)) := by
          rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      _ ≤ Real.sqrt ((η * N / 2) ^ 2) := Real.sqrt_le_sqrt h4
      _ = η * N / 2 := Real.sqrt_sq (by positivity)
  rw [mul_add]
  linarith

end CoreArithmeticNs2894

open CoreArithmeticNs2894 in
theorem core_arithmetic_eq_lem_5010 : CoreArithmeticNs2894 := by
  intro val_fld_2332 hper h_step_hyp_1224 h_eq_hyp_6426 g hg
  refine h_step_hyp_1224 (fun m => Squarefree m ∧ IsAbsLePred136 m = g) fun η hη => ?_
  obtain ⟨z, hz⟩ := exists_nat_gt (2 * ((g : ℝ) + 1) / η)
  have matrix_linear_eq_lem_13028 : 1 ≤ z := by
    have h0 : (0 : ℝ) < z := lt_trans (by positivity) hz
    have : 0 < z := by exact_mod_cast h0
    omega
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * ((g : ℝ) + 1) ^ 2 / η ^ 2)
  refine ⟨IsCoreArithmeticIffPred8 z g, _, hper _ _ (by positivity) (core_arithmetic_iff_lem_494 z g), M + g,
    fun N hN => ?_⟩
  calc ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ¬ ((Squarefree m ∧ IsAbsLePred136 m = g) ↔ IsCoreArithmeticIffPred8 z g m)}.ncard : ℝ)
      ≤ ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i}.ncard : ℝ) := by
        refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ((Set.finite_Iic N).subset fun m hm => hm.2.1))
        rintro m ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        by_contra H
        exact h3 (core_arithmetic_iff_of_prime_lem_10 val_fld_2332 hg H)
    _ ≤ (g + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) := h_eq_hyp_6426 z g N matrix_linear_eq_lem_13028
    _ ≤ η * N := card_le_lem_214 hη hz hM hN

end Arithmetic2.CoreArithmeticNs1844
