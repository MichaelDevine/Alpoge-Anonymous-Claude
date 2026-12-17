import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_lem_3579 : auxDef_8288 := by
  intro hB hS hE L Ω K _ _ _ _ _ t x ht hx Y _ _ Λ ν U hI hpos
  obtain ⟨hA, hIn⟩ := hI
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht Y Y Y
  have hr : finrank Ω U ≠ 0 := by
    intro h0
    have aux_sym_6589 : ∀ b : aux_sym_3292 L t, aux_sym_10069 Ω (ν b) (aux_sym_363 U) = 1 := by
      intro b
      have : IsEmpty (Fin (finrank Ω U)) := by rw [h0]; infer_instance
      simp [aux_sym_10069]
    have h1 : aux_sym_2348 ν U = 0 := by
      simp only [aux_sym_2348, aux_sym_6589, aux_sym_1385]
      exact hM.fld_1035.aux_sym_256
    linarith
  have aux_sym_8036 : U ≠ ⊥ := by
    rintro rfl
    exact hr (finrank_bot Ω Y)
  have h_step_54435 : (0 : ℝ) < finrank Ω U := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hq : 0 < aux_sym_2348 ν U / finrank Ω U := div_pos hpos h_step_54435
  obtain ⟨v, hvU, aux_sym_10642, h_step_35170⟩ := hD.small ν U (aux_sym_2348 ν U / finrank Ω U / 2) hA aux_sym_8036 (by linarith)
  obtain ⟨h_step_55321, -⟩ := hD.line ν U v hA hvU aux_sym_10642
  obtain ⟨a, ha0, hab⟩ :=
    hS L Ω t ht (fun b => aux_sym_6360 (ν b v)) h_step_55321 (by unfold aux_sym_6081 at h_step_35170; linarith)
  refine ⟨a • v, smul_ne_zero ha0 aux_sym_10642, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := hE L Ω t ht (V.comap (algebraMap Ω K)) (fun c => hV c)
  refine hIn b V (fun c hc => hb c hc) (a • v) (U.smul_mem a hvU) ?_
  rw [aux_eq_lem_10001 (hA.1 b) a hvU]
  have key : 0 ≤ aux_sym_6360 (b.1 a) + aux_sym_6360 (ν b v) := hab b
  by_cases h0 : ν b v = 0
  · simp [h0]
  have ha' : b.1 a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  rw [← aux_lem_10854 ha' h0] at key
  rw [← not_lt]
  intro hlt
  have : 0 < Real.log ((b.1 a * ν b v : ℝ≥0) : ℝ) := Real.log_pos (by exact_mod_cast hlt)
  simp only [aux_sym_6360] at key
  linarith

end aux_sym_5167.AuxNs6225.AuxNs4727
