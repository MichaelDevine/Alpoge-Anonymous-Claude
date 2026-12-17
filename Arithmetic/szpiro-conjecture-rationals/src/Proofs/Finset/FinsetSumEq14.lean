module
public import Proofs.Measure.MeasurePrimeCoprime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open Finset

private lemma aux_eq_lem_4166 (P Q : Prop) :
    aux_sym_9688 (P ∧ Q) = aux_sym_9688 P * aux_sym_9688 Q := by
  unfold aux_sym_9688
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma aux_mem_lem_1101 {p : ℕ} (hp : 1 ≤ p) {i M : ℕ} (h : i ≤ M) :
    {a ∈ range (p ^ M) | p ^ i ∣ a} =
      (range (p ^ (M - i))).map ⟨(p ^ i * ·), mul_right_injective₀ (pow_pos hp i).ne'⟩ := by
  have hpos : 0 < p ^ i := pow_pos hp i
  have hM : p ^ M = p ^ i * p ^ (M - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  ext a
  simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk, hM]
  constructor
  · rintro ⟨ha, c, rfl⟩
    exact ⟨c, (Nat.mul_lt_mul_left hpos).1 ha, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(Nat.mul_lt_mul_left hpos).2 hc, dvd_mul_right _ _⟩

private lemma sum_eq_lem_370 {p : ℕ} (hp : 1 ≤ p) {i M : ℕ} (h : i ≤ M) :
    ∑ a ∈ range (p ^ M), aux_sym_9688 ((p : ℤ) ^ i ∣ (a : ℤ)) = (p : ℝ) ^ (M - i) := by
  classical
  simp only [aux_sym_9688, ← Nat.cast_pow, Int.natCast_dvd_natCast]
  rw [sum_boole, aux_mem_lem_1101 hp h, card_map, card_range, Nat.cast_pow]

theorem aux_lem_28677 : auxDef_8089 := by
  intro p hp i j M hi hj
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [finsetSumDef_74, auxDef_14049, aux_eq_lem_4166]
  rw [← sum_mul_sum, sum_eq_lem_370 hp hi, sum_eq_lem_370 hp hj,
    Nat.cast_pow, div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hp0)) (pow_ne_zero _ hp0), one_mul,
    ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  omega

end AuxNs3019.AuxNs531
