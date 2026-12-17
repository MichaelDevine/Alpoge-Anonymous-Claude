import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem aux_lem_7193 : auxDef_7599 := by
  intro hC h_step_43722 h_step_16885 L K _ _ _ _ X E φ e ζ d s hP
  obtain ⟨-, hp1, hA⟩ := h_step_16885 L K X
  have hI := hC.aux_sym_3971
  have h_step_38512 : ∀ n : ℕ, pull X φ ^ n = pull X (φ ^ n) := fun n => ((hA φ φ).2.2.1 n).2.symm
  have aux_sym_5060 : ∀ v ∈ X.R 2 E, pull X φ v ∈ X.R 2 E := by
    intro v aux_sym_6589
    unfold Frame.R at aux_sym_6589 ⊢
    rw [hI] at aux_sym_6589 ⊢
    intro P
    obtain ⟨P0, rfl⟩ := (hA φ φ).2.2.2.1.2 P
    by_cases aux_sym_10642 : v = 0
    · left; rw [aux_sym_10642, map_zero]
    have h1 := ((h_step_43722 L K K X X φ).2.2 P0 (aux_sym_47 φ P0) rfl).1 v aux_sym_10642
    have h2 := aux_sym_6589 P0
    rw [P0.aux_iff_lem_967 aux_sym_10642] at h2
    right
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h2 ⊢
    rw [hP.inv P0]
    change _ ≤ (aux_sym_47 φ P0).aux_sym_61 (φ v * X.D (φ X.x) ^ 2)
    linarith
  have aux_sym_8921 : ((2 : ℤ) • X.K + E).aux_sym_377 = 2 * (aux_sym_2928 L K : ℤ) - 2 + d := by
    rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, hC.fld_1093 L K X, hP.card]
    have := congrArg (Nat.cast : ℕ → ℤ) hP.deg
    push_cast at this
    linarith
  have hst := hP.aux_sym_940
  have h_step_6363 := hC.fld_1690 L K ((2 : ℤ) • X.K + E) (by rw [aux_sym_8921]; omega)
  rw [aux_sym_8921] at h_step_6363
  have hfr : (finrank L (X.R 2 E) : ℤ) = 2 * (aux_sym_2928 L K : ℤ) - 2 + d + 1 - aux_sym_2928 L K := h_step_6363
  refine ⟨⟨hP.pos, hP.prim, hC.fld_1753 L K _, aux_sym_5060, fun v _ => ?_⟩, ?_, ?_, ?_⟩
  · rw [h_step_38512, hP.pow, hp1, Module.End.one_apply]
  · have := hP.deg
    omega
  · rw [aux_sym_8921]
    have := hP.deg
    omega
  · intro j hj
    obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ : ∃ v ∈ X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j), v ≠ 0 := by
      apply Submodule.exists_mem_ne_zero_of_ne_bot
      intro hb
      apply hj
      unfold aux_sym_199
      rw [hb]
      simp
    have aux_sym_398 : pull X φ v = ζ ^ j • v := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 aux_sym_6589).2
    have aux_sym_5406 : ∀ n : ℕ, (pull X φ ^ n) v = (ζ ^ j) ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Module.End.mul_apply, aux_sym_398, map_smul, ih, smul_smul, ← pow_succ']
    have h1 := aux_sym_5406 (orderOf φ)
    rw [h_step_38512, pow_orderOf_eq_one, hp1, Module.End.one_apply] at h1
    have h3 : (ζ ^ j) ^ orderOf φ = 1 := by
      by_contra aux_sym_8036
      apply aux_sym_10642
      have h4 : ((ζ ^ j) ^ orderOf φ - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 aux_sym_8036)
    rw [← pow_mul] at h3
    exact (hP.prim.pow_eq_one_iff_dvd _).1 h3

end aux_sym_5167.AuxNs6291.AuxNs3879
