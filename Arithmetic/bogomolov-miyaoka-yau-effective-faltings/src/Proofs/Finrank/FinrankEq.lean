import Proofs.Valuation.ValuationFinrankSubmodule4
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.Height

open Module

namespace FinrankNs

theorem finrank_eq_lem_80 (hL : AuxNs2638) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]
    (X : Frame Ω F) (hg : 2 ≤ aux_sym_2928 Ω F) {c : ℤ} (hc : 2 ≤ c) :
    (finrank Ω (X.R c 0) : ℝ) = (2 * c - 1) * ((aux_sym_2928 Ω F : ℝ) - 1) := by
  have hK := hL.fld_1093 Ω F X
  have aux_sym_8921 : (c • X.K + 0).aux_sym_377 = c * (2 * (aux_sym_2928 Ω F : ℤ) - 2) := by
    rw [add_zero, AuxNs84.aux_lem_9692, hK]
  have hlt : 2 * (aux_sym_2928 Ω F : ℤ) - 2 < (c • X.K + 0).aux_sym_377 := by
    rw [aux_sym_8921]
    have : (2 : ℤ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
    nlinarith
  have h := hL.fld_1690 Ω F (c • X.K + 0) hlt
  rw [aux_sym_8921] at h
  have h' : ((finrank Ω (X.R c 0) : ℤ) : ℝ) =
      ((c * (2 * (aux_sym_2928 Ω F : ℤ) - 2) + 1 - aux_sym_2928 Ω F : ℤ) : ℝ) := by
    rw [← h]; rfl
  push_cast at h'
  rw [h']
  ring

end FinrankNs

theorem aux_lem_1935 : auxDef_8544 := by
  intro hL hA hB hM L Ω F _ _ _ _ _ _ t ht hg C c hc
  have hr := FinrankNs.finrank_eq_lem_80 hL C.X hg hc
  have hpos : (0 : ℝ) < finrank Ω (C.X.R c 0) := by
    rw [hr]
    have : (2 : ℝ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have aux_sym_8036 : C.X.R c 0 ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    simp at hpos
  obtain ⟨aux_sym_1012, -⟩ := hB L Ω F t ht hg C c hc
  obtain ⟨v, aux_sym_6589, aux_sym_10642, aux_sym_4595⟩ := (hA.degree L Ω t ht F F F).small (C.ν c) (C.X.R c 0) 1 aux_sym_1012 aux_sym_8036 one_pos
  refine ⟨v, aux_sym_6589, aux_sym_10642, ?_⟩
  rw [← (hM L Ω F t ht hg C).2.2 c hc, ← hr]
  rw [div_sub_one hpos.ne', div_le_iff₀ hpos] at aux_sym_4595
  linarith

end aux_sym_5167.AuxNs6291.Height
