module
public import Proofs.Topology.PrimeTendstoNhds3

@[expose] public section

namespace aux_sym_5167.AuxNs3164

namespace AuxNs4965

def primeDef_99 (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def auxDef_610 (z g m : ℕ) : Prop :=
  primeDef_99 z m ∧ primeDef_99 z (m + g) ∧ ∀ i : ℕ, 1 ≤ i → i < g → ¬ primeDef_99 z (m + i)

theorem aux_iff_lem_472 (z n : ℕ) :
    primeDef_99 z (n + z.factorial ^ 2) ↔ primeDef_99 z n := by
  unfold primeDef_99
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem aux_iff_lem_932 (z g m : ℕ) :
    auxDef_610 z g (m + z.factorial ^ 2) ↔ auxDef_610 z g m := by
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [auxDef_610, e, aux_iff_lem_472]

theorem prime_iff_lem_8 (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

theorem iff_of_prime_lem_20 {z g m : ℕ}
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) (i : ℕ) (hi : i ≤ g) :
    Squarefree (m + i) ↔ primeDef_99 z (m + i) := by
  rw [prime_iff_lem_8]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp hdvd
    by_cases hpz : p ≤ z
    · exact h p hp hpz hdvd
    · exact H ⟨i, hi, p, hp, by omega, hdvd⟩

theorem iff_of_prime_lem_17 (aux_sym_3898 : AuxNs6030) {z g m : ℕ} (hg : 1 ≤ g)
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) :
    (Squarefree m ∧ auxDef_9466 m = g) ↔ auxDef_610 z g m := by
  have e := iff_of_prime_lem_20 H
  have e0 : Squarefree m ↔ primeDef_99 z m := by simpa using e 0 (Nat.zero_le g)
  rw [aux_sym_3898 m g hg, auxDef_610, e0, e g le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h2 => by rw [e i h2.le]

theorem aux_le_lem_1814 {g z M N : ℕ} {η : ℝ} (hη : 0 < η) (hz : 2 * ((g : ℝ) + 1) / η < z)
    (hM : 8 * ((g : ℝ) + 1) ^ 2 / η ^ 2 < M) (hN : M + g ≤ N) :
    ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) ≤ η * N := by
  set c : ℝ := (g : ℝ) + 1 with h_step_12036
  have hc : 0 < c := by positivity
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hzpos : (0 : ℝ) < z := lt_trans (by positivity) hz
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast (show M ≤ N by omega)
  have h_step_26496 : (g : ℝ) ≤ N := by exact_mod_cast (show g ≤ N by omega)
  rw [div_lt_iff₀ hη] at hz
  rw [div_lt_iff₀ (by positivity)] at hM
  have h1 : c * ((N : ℝ) / z) ≤ η * N / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hzpos]
    nlinarith [mul_nonneg (sub_nonneg.2 hz.le) aux_sym_6804]
  have h3 : 8 * c ^ 2 ≤ η ^ 2 * N := by nlinarith [mul_le_mul_of_nonneg_left hMN (sq_nonneg η)]
  have h4 : c ^ 2 * (N + g) ≤ (η * N / 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h3 aux_sym_6804, mul_le_mul_of_nonneg_left h_step_26496 (sq_nonneg c)]
  have h2 : c * Real.sqrt (N + g) ≤ η * N / 2 := by
    calc c * Real.sqrt (N + g) = Real.sqrt (c ^ 2 * (N + g)) := by
          rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      _ ≤ Real.sqrt ((η * N / 2) ^ 2) := Real.sqrt_le_sqrt h4
      _ = η * N / 2 := Real.sqrt_sq (by positivity)
  rw [mul_add]
  linarith

end AuxNs4965

open AuxNs4965 in
theorem aux_lem_6482 : AuxNs4965 := by
  intro aux_sym_3898 hper h_step_1048 h_step_37040 g hg
  refine h_step_1048 (fun m => Squarefree m ∧ auxDef_9466 m = g) fun η hη => ?_
  obtain ⟨z, hz⟩ := exists_nat_gt (2 * ((g : ℝ) + 1) / η)
  have aux_sym_10234 : 1 ≤ z := by
    have h0 : (0 : ℝ) < z := lt_trans (by positivity) hz
    have : 0 < z := by exact_mod_cast h0
    omega
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * ((g : ℝ) + 1) ^ 2 / η ^ 2)
  refine ⟨auxDef_610 z g, _, hper _ _ (by positivity) (aux_iff_lem_932 z g), M + g,
    fun N hN => ?_⟩
  calc ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ¬ ((Squarefree m ∧ auxDef_9466 m = g) ↔ auxDef_610 z g m)}.ncard : ℝ)
      ≤ ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i}.ncard : ℝ) := by
        refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ((Set.finite_Iic N).subset fun m hm => hm.2.1))
        rintro m ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        by_contra H
        exact h3 (iff_of_prime_lem_17 aux_sym_3898 hg H)
    _ ≤ (g + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) := h_step_37040 z g N aux_sym_10234
    _ ≤ η * N := aux_le_lem_1814 hη hz hM hN

end aux_sym_5167.AuxNs3164
