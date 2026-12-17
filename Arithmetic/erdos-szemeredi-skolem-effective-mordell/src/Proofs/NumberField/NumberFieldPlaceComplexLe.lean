module
public import Proofs.NumberField.NumberFieldPlaceMatrix23
public import Proofs.NumberField.NumberFieldPlacePolyLe5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

theorem aux_le_lem_4269 (d : ℕ) : aux_decl_688 d ≤ aux_sym_1329 d := by
  unfold aux_decl_688 aux_sym_1329
  nlinarith

theorem aux_lem_19191 : numberFieldPlaceFinrankDef_50 := by
  intro d F _ _ hd x
  obtain ⟨a, ha, h_step_18966⟩ := aux_lem_24958 d F hd
    (fun w => w.embedding x) (fun w hw => by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im])
  refine ⟨⟨a, ha⟩, fun w => ?_⟩
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have aux_sym_5417 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have := Real.log_nonneg hD
    linarith
  have hC : (aux_decl_688 d : ℝ) ≤ aux_sym_1329 d := by exact_mod_cast aux_le_lem_4269 d
  calc w (x - ((⟨a, ha⟩ : 𝓞 F) : F))
      = ‖w.embedding x - w.embedding a‖ := by
        rw [← InfinitePlace.norm_embedding_eq, map_sub]
    _ ≤ Real.exp (aux_decl_688 d * (1 + Real.log |(discr F : ℝ)|)) := h_step_18966 w
    _ ≤ Real.exp (numberFieldLogDef_27 F d) := by
        rw [Real.exp_le_exp, numberFieldLogDef_27]
        exact mul_le_mul_of_nonneg_right hC aux_sym_5417

end aux_sym_5167.AuxNs191.AuxNs380
