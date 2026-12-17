module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasurePolyMatrixDefs6
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFilterDist20

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.NnrealNs5

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

theorem eq_of_nnreal_lem_347 {Γ : Type} [Fintype Γ] (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) {t : ℝ≥0} (ht : 0 < t)
    (R₀ : ℕ) :
    ∃ c : aux_sym_10033.AuxNs66 w.A.M, c.z = aux_sym_10033.aux_decl_664 R₀ (t • aux_sym_9505 w.A.toAuxStruct53 X) ∧
      ∀ y : w.A.M.F, aux_sym_34 X y → ∀ R : ℕ, aux_sym_6440.AuxNs5301 c.z c.z' (aux_sym_10033.aux_decl_664 R (t • y)) := by
  obtain ⟨B, hB⟩ := AuxNs2909.aux_exists_lem_448 hX
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (aux_sym_9505 w.A.toAuxStruct53 X) (B.aux_sym_191 w.A.toAuxStruct53) := by
    have := aux_sym_788.aux_sym_2786 (W := w.A.toAuxStruct53) B
    rwa [hB.top] at this
  have h_step_7440 : (t⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero ht.ne'
  obtain ⟨c, -, hcz, h_step_1592⟩ := aux_sym_10033.aux_lem_32137 h_step_19063 h_step_7440 0 R₀
  refine ⟨c, ?_, ?_⟩
  · rw [hcz, inv_inv, aux_sym_6440.aux_eq_lem_6083]
  · intro y hy R
    have h_step_15471 : aux_sym_6440.AuxNs5301 (aux_sym_9505 w.A.toAuxStruct53 X) (B.aux_sym_191 w.A.toAuxStruct53) y := by
      have := aux_sym_788.aux_lem_21342 (W := w.A.toAuxStruct53) (aux_sym_34.on hy (B := B) hB.ge)
      rwa [hB.top] at this
    have hyc : aux_sym_6440.AuxNs5301 c.z c.z' y := fun a => h_step_1592 _ (h_step_15471 a)
    have h_step_40749 : aux_sym_6440.AuxNs5301 c.z c.z' (t • y) := c.aux_sym_2786.aux_sym_5039 hyc t
    have hst : AuxNs478.AuxNs3912 (aux_sym_10033.aux_decl_664 R (t • y)) (t • y) := by
      intro a
      simp only [aux_sym_10033.aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inr (Or.inl rfl)
    exact hst.aux_sym_10934 c.aux_sym_2786 h_step_40749

end aux_sym_10207.NnrealNs5
