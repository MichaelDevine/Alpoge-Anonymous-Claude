import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly88
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe62

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

private theorem aux_le_lem_3333 (x : ℝ) (hx : 0 ≤ x) : 3360 * x ^ 6 ≤ (x + 2) ^ 10 := by
  have h : 0 ≤ x ^ 10 + 20 * x ^ 9 + 180 * x ^ 8 + 960 * x ^ 7 + 8064 * x ^ 5 + 13440 * x ^ 4 +
      15360 * x ^ 3 + 11520 * x ^ 2 + 5120 * x + 1024 := by positivity
  nlinarith [h]

theorem aux_sym_4433 : numberFieldRingHomAlgHomDef_12 := by
  intro K _ _ δ Λ L M i Ω _ _ aux_sym_8690 y A hM hA
  have hδ : 1 ≤ δ := by
    rcases Nat.eq_zero_or_pos δ with h0 | h
    · exfalso
      have hg : M.g = 1 := (Polynomial.Monic.natDegree_eq_zero M.monic).1
          (by have := M.degree; omega)
      have h1 := hM.1
      rw [hg] at h1
      simp [aux_sym_42] at h1
    · exact h
  obtain ⟨hd, hd', hh⟩ := poly_exp_le_lem_2 M hδ A hA.1 fun j => (hA.2 j).1
  refine ⟨listDef_69 M δ (2 * δ ^ 4) A, ?_, ?_⟩
  · have hL : 0 ≤ L := ((hA.2 0).2 0).trans' (Real.log_nonneg (le_max_left _ _))
    have hΛ : 0 ≤ Λ := ((M.sized.1.2 0).2 0).trans' (Real.log_nonneg (le_max_left _ _))
    refine of_poly_exp_lem (by positivity) hd hd' (hh.trans ?_)
    have hx : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    have h_step_42554 := aux_le_lem_3333 (δ : ℝ) (by positivity)
    have h3 : (δ : ℝ) ^ 3 ≤ (δ : ℝ) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
    have h5 : (δ : ℝ) ^ 5 ≤ (δ : ℝ) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
    have aux_sym_10106 : 0 ≤ (δ : ℝ) ^ 6 * Λ := by positivity
    calc Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * coeffSumDef_2 A
        ≤ Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * (((2 * δ ^ 3 : ℕ) + 1) ^ 2 * Real.exp L) :=
          mul_le_mul_of_nonneg_left (exp_le_lem_158 hA) (Real.exp_pos _).le
      _ ≤ Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * (Real.exp
          (2 * δ ^ 3 : ℕ) ^ 2 * Real.exp L) := by
          gcongr
          exact Real.add_one_le_exp _
      _ ≤ Real.exp (L + (δ + 2) ^ 10 * (Λ + 1)) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right h_step_42554 hΛ, mul_le_mul_of_nonneg_right h5 hΛ]
  · have h := alg_hom_of_ring_hom_lem_5 M i aux_sym_8690 y hM δ (2 * δ ^ 4) A
    rwa [show δ * (2 * δ ^ 4) + 1 = 2 * δ ^ 5 + 1 by ring] at h

end aux_sym_4781.AuxNs4211
