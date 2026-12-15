module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs338

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4

theorem core_arithmetic_lt_lem_804 : IsAbsExistsPred134 := by
  intro a lam n W hW ha hn
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have han := abs_le.1 ha
  have val_fld_4140 : 0 < lam := by
    by_contra hl
    push_neg at hl
    nlinarith [abs_nonneg a]
  have h1 := Int.floor_le (a / lam)
  have h2 := Int.lt_floor_add_one (a / lam)
  have mvpoly_poly_ideal_exists_lem_42 : a / lam < W := (div_lt_iff₀ val_fld_4140).2 (by linarith [han.2])
  have hlo : -(W : ℝ) < a / lam := (lt_div_iff₀ val_fld_4140).2 (by linarith [han.1])
  refine ⟨⌊a / lam⌋, ?_, ?_, ?_⟩
  · have e1 : (⌊a / lam⌋ : ℝ) < W := lt_of_le_of_lt h1 mvpoly_poly_ideal_exists_lem_42
    have e2 : -(W : ℝ) - 1 < ⌊a / lam⌋ := by linarith
    have h_step_hyp_50370 : ⌊a / lam⌋ < (W : ℤ) := by exact_mod_cast e1
    have h_finrank_eq_hyp_16 : -(W : ℤ) - 1 < ⌊a / lam⌋ := by exact_mod_cast e2
    rw [abs_le]
    constructor <;> omega
  · have := (le_div_iff₀ val_fld_4140).1 h1
    linarith
  · have := (div_lt_iff₀ val_fld_4140).1 h2
    linarith

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
