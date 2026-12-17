import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : AuxStruct54} {y b : aux_sym_3583 D.n ℝ} {w : aux_sym_3583 D.n ℂ}

theorem aux_lem_24183 : N.auxDef_768 := fun D ι _ e t y h o' aux_sym_6886 => by
  have p := aux_sym_10142 h
  have o : aux_sym_9333 D.L y e := ⟨o'.aux_sym_1126, o'.aux_sym_5108, o'.sl2⟩
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 p) ((aux_lem_14953 (e := e) p fun i => Real.log (t i)).sym p)
  have a := o.aux_sym_387 p _ c Real.exp
  have q := aux_eq_lem_1828 (aux_lem_22542 p (aux_lem_14953 p _) (aux_lem_14953 p fun i => -(t i - 1)) (o.aux_sym_260 p (fun i => Real.log (t i)) _))
  have m := exp_mem_lem_9 (aux_sym_4240 D.L y e fun i => Real.log (t i)) h
  simp only [← (aux_eq_lem_10596 c).1, Real.exp_neg, Real.exp_log (aux_sym_6886 _), Real.exp_zero, one_smul] at a
  have a' : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • N.aux_sym_5344 D y *ᵥ e i) = exp (ad D.L ℝ (aux_sym_4240 D.L y e fun i => Real.log (t i))) *ᵥ y := by
    rw [a, aux_sym_3129, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.aux_sym_5344 D y = aux_sym_2332 D.L y from rfl]; module)
  have n1 : ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ y = -aux_sym_4240 D.L y e fun i => -(t i - 1) := by
    rw [sum_eq_of_finset_lem_161, sum_mulVec, aux_sym_4240, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := o.aux_sym_5108 i
    rw [aux_eq_lem_10312, mulVec_sub, mulVec_sum, sum_eq_single i (fun j _ d => by rw [mulVec_add, (o.aux_sym_1126 i j).1, (o.aux_sym_1126 i j).2 d.symm, add_zero])
      (by simp), mulVec_add, (o.aux_sym_1126 i i).1, zero_add, neg_eq_zero, sub_eq_zero] at this
    rw [aux_sym_8511, smul_mulVec, this, aux_decl_24]; module
  have aux_sym_6544 := congrArg (linearMapComplexDef_12 _) (show exp (ad D.L ℝ (aux_sym_4240 D.L y e fun i => Real.log (t i))) *ᵥ y - y + (2 : ℝ)⁻¹ •
      ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ -(aux_sym_4240 D.L y e fun i => -(t i - 1)) =
      ad D.L ℝ (exp (ad D.L ℝ (aux_sym_4240 D.L y e fun i => Real.log (t i))) *ᵥ y) *ᵥ aux_sym_4240 D.L y e fun i => -(t i - 1) by
    nth_rw 1 [← a']
    rw [mulVec_neg, ← aux_eq_lem_10312, aux_eq_lem_10312 (exp _ *ᵥ y), a, add_sub_cancel_left]
    simp only [mulVec_add, mulVec_sum, mulVec_smul, o.aux_lem_311, o.aux_sym_106 p, o.aux_sym_284 p, zero_smul, zero_add, smul_sum, ← sum_add_distrib,
      ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show N.aux_sym_5344 D y = aux_sym_2332 D.L y from rfl]
    linear_combination (norm := module) mul_inv_cancel₀ (aux_sym_6886 i).ne' • aux_sym_2332 D.L y *ᵥ e i)
  rw [a']
  refine ⟨m, ?_⟩
  convert (aux_lem_21281 q).2 <;>
  · rw [AuxStruct54.e2, aux_sym_8511, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_pow, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec,
      one_mulVec, ← AuxStruct54.aux_sym_905, aux_eq_lem_7300, aux_eq_lem_7300, n1, I_sq]
    simp only [aux_lem_28124, ← aux_sym_6544, map_add, map_sub, map_smul, map_neg, ← Complex.coe_smul]
    push_cast
    module

end aux_sym_6671.L
