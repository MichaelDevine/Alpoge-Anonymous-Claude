module
public import Proofs.Galois.GaloisNumberFieldMvpoly6

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs5246

theorem aux_lem_29537 : auxDef_4851 := by
  intro a lam n W hW ha hn
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have han := abs_le.1 ha
  have aux_sym_6910 : 0 < lam := by
    by_contra hl
    push_neg at hl
    nlinarith [abs_nonneg a]
  have h1 := Int.floor_le (a / lam)
  have h2 := Int.lt_floor_add_one (a / lam)
  have aux_sym_10764 : a / lam < W := (div_lt_iff₀ aux_sym_6910).2 (by linarith [han.2])
  have hlo : -(W : ℝ) < a / lam := (lt_div_iff₀ aux_sym_6910).2 (by linarith [han.1])
  refine ⟨⌊a / lam⌋, ?_, ?_, ?_⟩
  · have e1 : (⌊a / lam⌋ : ℝ) < W := lt_of_le_of_lt h1 aux_sym_10764
    have e2 : -(W : ℝ) - 1 < ⌊a / lam⌋ := by linarith
    have h_step_44587 : ⌊a / lam⌋ < (W : ℤ) := by exact_mod_cast e1
    have h_step_21217 : -(W : ℤ) - 1 < ⌊a / lam⌋ := by exact_mod_cast e2
    rw [abs_le]
    constructor <;> omega
  · have := (le_div_iff₀ aux_sym_6910).1 h1
    linarith
  · have := (div_lt_iff₀ aux_sym_6910).1 h2
    linarith

end aux_sym_5167.aux_sym_10678.AuxNs5246
