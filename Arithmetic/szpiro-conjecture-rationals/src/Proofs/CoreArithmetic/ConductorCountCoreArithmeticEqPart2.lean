module
public import Proofs.ConvexMeasure.ConductorCountNcardAbsLe

@[expose] public section

namespace Corollaries.ConductorCount

open Finset

private lemma core_arithmetic_eq_lem_6346 (P Q : Prop) :
    wittSubspaceDef_934 (P ∧ Q) = wittSubspaceDef_934 P * wittSubspaceDef_934 Q := by
  unfold wittSubspaceDef_934
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma abs_mem_lem_172 {p : ℕ} (hp : 1 ≤ p) {i M : ℕ} (h : i ≤ M) :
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

private lemma sum_mem_lem_806 {p : ℕ} (hp : 1 ≤ p) {i M : ℕ} (h : i ≤ M) :
    ∑ a ∈ range (p ^ M), wittSubspaceDef_934 ((p : ℤ) ^ i ∣ (a : ℤ)) = (p : ℝ) ^ (M - i) := by
  classical
  simp only [wittSubspaceDef_934, ← Nat.cast_pow, Int.natCast_dvd_natCast]
  rw [sum_boole, abs_mem_lem_172 hp h, card_map, card_range, Nat.cast_pow]

theorem core_arithmetic_ne_zero_lem_676 : IsConvexMeasureLePred82 := by
  intro p hp i j M hi hj
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [sumDef_338, IsWittSubspaceDvdPred8, core_arithmetic_eq_lem_6346]
  rw [← sum_mul_sum, sum_mem_lem_806 hp hi, sum_mem_lem_806 hp hj,
    Nat.cast_pow, div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hp0)) (pow_ne_zero _ hp0), one_mul,
    ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  omega

end Corollaries.ConductorCount
