import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

theorem aux_lem_7482 : auxDef_6986 := by
  intro hI hM hA hC _ k F _ _ _ _ A B s t u v hs ht hs0 aux_sym_9449 h_step_2752 hu aux_sym_6589 hsum
  have hv' : v = -(s * u) / t := by
    field_simp
    linear_combination hsum
  refine ⟨u / t, ?_, by field_simp, ?_⟩
  · rw [hI k F] at hu aux_sym_6589 ⊢
    intro P
    by_cases hu0 : u = 0
    · left; simp [hu0]
    have hw0 : u / t ≠ 0 := div_ne_zero hu0 aux_sym_9449
    right
    have hsub : (B - A) P = B P - A P := Finsupp.sub_apply B A P
    rw [hsub]
    rcases h_step_2752 P with h | h
    · have aux_sym_10642 : v ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hsum
        exact hu0 ((mul_eq_zero.mp hsum).resolve_left hs0)
      have hw : u / t = -v / s := by
        rw [hv']; field_simp
      rw [hw, P.aux_eq_lem_10546 hM (neg_ne_zero.mpr aux_sym_10642) hs0, P.aux_sym_285 hM]
      have := (aux_sym_6589 P).resolve_left aux_sym_10642
      omega
    · rw [P.aux_eq_lem_10546 hM hu0 aux_sym_9449]
      have := (hu P).resolve_left hu0
      omega
  · rw [hv']; field_simp

end aux_sym_5167.AuxNs6291
