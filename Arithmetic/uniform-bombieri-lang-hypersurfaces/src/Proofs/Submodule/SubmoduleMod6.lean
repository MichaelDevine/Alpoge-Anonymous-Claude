import Proofs.Measure.MeasureMvpolyLinIndep

namespace aux_sym_5167.aux_sym_7962.aux_sym_116

theorem AuxNs4594 : auxDef_1311 := by
  intro aux_sym_8186 aux_sym_1624 _ aux_sym_10674 aux_sym_4093 n X _ U β hU hβ h ε hε
  have hα : U.AuxNs627 U.α :=
    Submodule.subset_span (aux_sym_8186.aux_sym_11016 (n + 1) X U hU.1).2.2.2.2.2.2.1
  have h_step_6520 : (0 : ℝ) < ε / 2 := by positivity
  have hsum : U.AuxNs627 ((ε / 2) • U.α + β) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hα) hβ
  have key : 0 < U.aux_sym_10069 ((ε / 2) • U.α + β) := by
    rcases h with h | h
    · have ht := h (2 / ε) (by positivity)
      have h_step_6903 : U.AuxNs627 (U.α + (2 / ε) • β) :=
        Submodule.add_mem _ hα (Submodule.smul_mem _ _ hβ)
      have aux_sym_3318 := (aux_sym_1624 n X U _ hU h_step_6903).2.1 (ε / 2) h_step_6520
      have heq : (ε / 2) • (U.α + (2 / ε) • β) = (ε / 2) • U.α + β := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [← heq, aux_sym_3318]
      exact mul_pos (pow_pos h_step_6520 _) ht
    · have h_step_6366 := aux_sym_10674 n X U hU
      have hle := (aux_sym_4093 n X Empty U (fun i => i.elim) hU (fun i => i.elim)).2 ((ε / 2) • U.α) β
        (Submodule.smul_mem _ _ hα) hβ h
      rw [(aux_sym_1624 n X U U.α hU hα).2.1 (ε / 2) h_step_6520, h_step_6366.2.1] at hle
      exact lt_of_lt_of_le (mul_pos (pow_pos h_step_6520 _) (Nat.cast_pos.mpr h_step_6366.1)) hle
  have h_step_20461 := (aux_sym_1624 n X U _ hU hsum).2.2.2.2.2.2.1 key (ε / 2) h_step_6520
  convert h_step_20461 using 1
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end aux_sym_5167.aux_sym_7962.aux_sym_116
