import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem matrix_linear_eq_lem_2990 : IsMatrixLinearEqPred1048 := by
  intro hC h_mem_hyp_3354 h_step_hyp_19088 L K _ _ _ _ X E φ e ζ d s hP
  obtain ⟨-, hp1, hA⟩ := h_step_hyp_19088 L K X
  have hI := hC.val_fld_2362
  have h_eq_hyp_6708 : ∀ n : ℕ, pull X φ ^ n = pull X (φ ^ n) := fun n => ((hA φ φ).2.2.1 n).2.symm
  have mvpoly_poly_coeff_eq_lem_106 : ∀ v ∈ X.R 2 E, pull X φ v ∈ X.R 2 E := by
    intro v core_arithmetic_eq_lem_15176
    unfold Frame.R at core_arithmetic_eq_lem_15176 ⊢
    rw [hI] at core_arithmetic_eq_lem_15176 ⊢
    intro P
    obtain ⟨P0, rfl⟩ := (hA φ φ).2.2.2.1.2 P
    by_cases abs_sum_le_lem_246 : v = 0
    · left; rw [abs_sum_le_lem_246, map_zero]
    have h1 := ((h_mem_hyp_3354 L K K X X φ).2.2 P0 (arithmeticAction φ P0) rfl).1 v abs_sum_le_lem_246
    have h2 := core_arithmetic_eq_lem_15176 P0
    rw [P0.matrix_linear_iff_lem_570 abs_sum_le_lem_246] at h2
    right
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h2 ⊢
    rw [hP.inv P0]
    change _ ≤ (arithmeticAction φ P0).nat_deg_exists_lem (φ v * X.D (φ X.x) ^ 2)
    linarith
  have IsPolyCoeffNatDegLePred6 : ((2 : ℤ) • X.K + E).deg_ne_lem = 2 * (genus L K : ℤ) - 2 + d := by
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, hC.val_fld_2456 L K X, hP.card]
    have := congrArg (Nat.cast : ℕ → ℤ) hP.deg
    push_cast at this
    linarith
  have hst := hP.schemes_curves_eq_lem_248
  have h_le_hyp_1704 := hC.val_fld_3828 L K ((2 : ℤ) • X.K + E) (by rw [IsPolyCoeffNatDegLePred6]; omega)
  rw [IsPolyCoeffNatDegLePred6] at h_le_hyp_1704
  have hfr : (finrank L (X.R 2 E) : ℤ) = 2 * (genus L K : ℤ) - 2 + d + 1 - genus L K := h_le_hyp_1704
  refine ⟨⟨hP.pos, hP.prim, hC.val_fld_3990 L K _, mvpoly_poly_coeff_eq_lem_106, fun v _ => ?_⟩, ?_, ?_, ?_⟩
  · rw [h_eq_hyp_6708, hP.pow, hp1, Module.End.one_apply]
  · have := hP.deg
    omega
  · rw [IsPolyCoeffNatDegLePred6]
    have := hP.deg
    omega
  · intro j hj
    obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ : ∃ v ∈ X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j), v ≠ 0 := by
      apply Submodule.exists_mem_ne_zero_of_ne_bot
      intro hb
      apply hj
      unfold sumDef_10
      rw [hb]
      simp
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : pull X φ v = ζ ^ j • v := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 core_arithmetic_eq_lem_15176).2
    have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, (pull X φ ^ n) v = (ζ ^ j) ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Module.End.mul_apply, matrix_linear_eq_of_mvpoly_poly_lem_12, map_smul, ih, smul_smul, ← pow_succ']
    have h1 := deriv_coeff_nat_deg_le_lem_6 (orderOf φ)
    rw [h_eq_hyp_6708, pow_orderOf_eq_one, hp1, Module.End.one_apply] at h1
    have h3 : (ζ ^ j) ^ orderOf φ = 1 := by
      by_contra coeff_ne_zero_of_val_lem
      apply abs_sum_le_lem_246
      have h4 : ((ζ ^ j) ^ orderOf φ - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 coeff_ne_zero_of_val_lem)
    rw [← pow_mul] at h3
    exact (hP.prim.pow_eq_one_iff_dvd _).1 h3

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
