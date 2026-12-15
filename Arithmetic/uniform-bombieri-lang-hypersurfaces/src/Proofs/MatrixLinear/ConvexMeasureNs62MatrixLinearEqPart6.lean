module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

private lemma matrix_linear_eq_lem_11560 {K : Type*} [Field K] {v u : Fin 2 → K} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ c : K, u = c • v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply core_arithmetic_eq_lem_15176
      funext i
      fin_cases i <;> simp [h0, h1]
    have hu0 : u 0 = 0 := by
      have h' : v 1 * u 0 = 0 := by linear_combination -h + u 1 * h0
      exact (mul_eq_zero.mp h').resolve_left h1
    refine ⟨u 1 / v 1, ?_⟩
    funext i
    fin_cases i
    · simp [h0, hu0]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨u 0 / v 0, ?_⟩
    funext i
    fin_cases i
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination h

private lemma matrix_linear_iff_of_matrix_lem_52 {K : Type*} [CommRing K] (J : Matrix (Fin 2) (Fin 2) K) (a : K)
    (u : Fin 2 → K) :
    J *ᵥ u = a • u ↔
      J 0 0 * u 0 + J 0 1 * u 1 = a * u 0 ∧ J 1 0 * u 0 + J 1 1 * u 1 = a * u 1 := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1

theorem zmod_eq_of_matrix_det_lem_6 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (matrix_linear_mem_lem_1702 : J.trace = 0) (diff_det_eq_of_matrix_lem_6 : J.det ≠ 0) {a : ZMod p} (ha : a ^ 2 + J.det = 0) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g : Matrix (Fin 2) (Fin 2) (ZMod p), g * J = J * g → ∃ c : ZMod p, g *ᵥ v = c • v := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd)
  rw [Matrix.trace_fin_two] at matrix_linear_mem_lem_1702
  rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6 ha
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_lt_hyp_794, h_step_hyp_10702⟩ : ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ J *ᵥ v = a • v ∧
      ∀ u : Fin 2 → ZMod p, J *ᵥ u = a • u → v 0 * u 1 - v 1 * u 0 = 0 := by
    by_cases h1 : (![J 0 0 + a, J 1 0] : Fin 2 → ZMod p) = 0
    · have e0 : J 0 0 + a = 0 := by simpa using congrFun h1 0
      refine ⟨![J 0 1, a - J 0 0], ?_, ?_, ?_⟩
      · intro h3
        have linear_recurrence_eq_lem_96 : J 0 1 = 0 := by simpa using congrFun h3 0
        have f1 : a - J 0 0 = 0 := by simpa using congrFun h3 1
        have ha0 : a = 0 := by
          have h_step_hyp_34306 : (2 : ZMod p) * a = 0 := by linear_combination e0 + f1
          exact (mul_eq_zero.mp h_step_hyp_34306).resolve_left h2
        apply diff_det_eq_of_matrix_lem_6
        have hx : J 0 0 = 0 := by linear_combination e0 - ha0
        rw [hx, linear_recurrence_eq_lem_96]
        ring
      · rw [matrix_linear_iff_of_matrix_lem_52]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        constructor
        · ring
        · linear_combination -ha + a * matrix_linear_mem_lem_1702
      · intro u hu
        rw [matrix_linear_iff_of_matrix_lem_52] at hu
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination hu.1
    · refine ⟨![J 0 0 + a, J 1 0], h1, ?_, ?_⟩
      · rw [matrix_linear_iff_of_matrix_lem_52]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        constructor
        · linear_combination -ha + J 0 0 * matrix_linear_mem_lem_1702
        · linear_combination J 1 0 * matrix_linear_mem_lem_1702
      · intro u hu
        rw [matrix_linear_iff_of_matrix_lem_52] at hu
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination -hu.2 + u 1 * matrix_linear_mem_lem_1702
  refine ⟨v, core_arithmetic_eq_lem_15176, fun g hg => ?_⟩
  have hgu : J *ᵥ (g *ᵥ v) = a • (g *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← hg, ← Matrix.mulVec_mulVec, h_lt_hyp_794, Matrix.mulVec_smul]
  exact matrix_linear_eq_lem_11560 core_arithmetic_eq_lem_15176 (h_step_hyp_10702 _ hgu)

end Corollaries.ConvexMeasureNs62
