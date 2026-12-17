import Proofs.NumberField.NumberFieldMvpolyPoly106
import Proofs.MvPolynomial.MvpolyPolyIdealEq19
import Proofs.MvPolynomial.MvpolyPolyPrimeEq4
import Proofs.NumberField.NumberFieldPlaceMvpolyLe76

namespace aux_sym_4781.AuxNs1710
open aux_sym_5167
open D Polynomial

private theorem poly_eval_ne_zero_lem_2 {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : f ≠ 0) :
    ∃ j ≤ f.natDegree, f.eval (j : F) ≠ 0 := by
  by_contra! H
  apply hf
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (ι := Fin (f.natDegree + 1))
    (f := fun i => ((i : ℕ) : F)) (fun i k hik => Fin.ext (Nat.cast_injective hik))
    (fun i => H i (Nat.lt_succ_iff.mp i.2)) ?_
  simp

theorem aux_lem_6240 : numberFieldMvpolyPolyDef_14 (fun _ m => m + 2) := by
  intro N m a F _ _ hN ha hm f hf hfm
  have aux_sym_706 : f ≠ 0 := hf.ne_zero
  have aux_sym_4153 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at ha
    · exact h
  have hN1 : 1 ≤ N := by omega
  have haN : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have aux_sym_8921 : f.natDegree = a * N ∨ f.natDegree + 1 = a * N := by rw [hfm]; exact hm
  have hle : f.natDegree ≤ a * N := by omega
  obtain ⟨j, hj, h_step_17731⟩ := poly_eval_ne_zero_lem_2 aux_sym_706
  refine ⟨polyDef_111 f (a * N) N, 1, (j : F), 0, ⟨aux_sym_4153, hN, of_poly_lem_43 f hN1,
    MvPolynomial.isHomogeneous_zero _ _ _, mvpoly_alg_hom_of_poly_lem_5 hf hN1 aux_sym_8921 haN,
        fun h h1 h2 => ?_⟩,
    ?_, fun s t hst => ?_⟩
  · rw [mvpoly_eq_zero_of_poly_eval_lem hf hN1 aux_sym_8921 h_step_17731 h1 h2, zero_add]
    have h3 : 3 * N ≤ a * (N - 1) * N := Nat.mul_le_mul_right N ha
    have h4 : a * N * (N - 1) = a * (N - 1) * N := by ring
    omega
  · have hG := le_of_poly_lem_6 (N := N) hle hN1
    have hU : 0 ≤ auxDef_24 f := Finset.sum_nonneg fun _ _ =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have h1 : aux_sym_4157.ht (1 : F) = 0 := by simp [aux_sym_4157.ht, Height.logHeight₁_one]
    have h0 : mvpolyCoeffSumDef (0 : AuxStruct153 F) = 0 := by simp [mvpolyCoeffSumDef]
    have hj' : aux_sym_4157.ht (j : F) ≤ m := by
      have h := AuxNs6255.log_le_lem_37 (0 : F) j
      rw [zero_add, show aux_sym_4157.ht (0 : F) = 0 by
          simp [aux_sym_4157.ht, Height.logHeight₁_zero], zero_add] at h
      have hl : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast hfm ▸ hj
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    push_cast
    rw [h1, h0]
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hU]
  · rw [mvpoly_eval_eq_of_poly_lem_7 hle, hst, sub_self]

end aux_sym_4781.AuxNs1710
