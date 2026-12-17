import Proofs.MvPolynomial.MvpolyMatrixDetDefs4
import Proofs.MvPolynomial.MvpolyMatrixSubgroup21
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)

theorem aux_lem_4104 (mon : aux_sym_2832.aux_sym_5475.mvpolyComplexDef_3) : mvpolySubgroupComplexDef_2 := by
  intro g r d e _ _ h S Γ C hc cn hm hP hC
  have key := mon g r d e h S Γ ⟨hc, cn, hP, hm, fun β hβ => ?_⟩
  · obtain ⟨𝔩, 𝔫, H⟩ := key
    exact ⟨𝔩, fun p hp q hq => ((H.aux_sym_9307 _ ⟨q, hq, rfl⟩).2.1 ⟨p, hp, rfl⟩).2, H.span⟩
  obtain ⟨C', hC'⟩ := hβ.aux_sym_939
  refine ⟨|C| * (1 + |C'|), fun u hu i j => ?_⟩
  have hy : 0 < u.im := hu
  have a0 := abs_nonneg C'
  have a1 : C' * Real.exp (C' * u.im) ≤ Real.exp ((1 + |C'|) * (1 + u.im)) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show |C'| + |C'| * u.im ≤ _ by nlinarith))
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [le_abs_self C', Real.add_one_le_exp |C'|])
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) hy.le)) (Real.exp_pos _).le (Real.exp_pos _).le
  have a2 : 0 < ‖eval (β u).1 h‖ := norm_pos_iff.2 (hc.mem _ (hβ.mem u hu)).1
  refine (hC _ (hβ.mem u hu) _ (by nlinarith) ((hC' u hu).1.trans a1) ?_ i j).trans ?_
  · rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ a2 ((hC' u hu).2.trans a1)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

end aux_sym_2832.aux_sym_7288
