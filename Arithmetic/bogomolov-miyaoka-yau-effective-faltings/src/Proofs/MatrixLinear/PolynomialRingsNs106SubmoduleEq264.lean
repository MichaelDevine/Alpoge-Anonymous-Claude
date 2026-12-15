import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem
import Proofs.MatrixLinear.PolynomialRingsNs106SumExists320

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem submodule_eq_lem_264 : IsMatrixLinearEqPred632 := by
  intro k V V' _ _ _ _ _ b ν ν' r r' e e' h h'
  refine ⟨fun a => IsLeast.csInf_eq ⟨⟨_, a, _, fun p => ⟨_, ⟨Submodule.subset_span ⟨_, rfl⟩, (sum_le_lem_1328 h _).le⟩, _,
    ⟨Submodule.subset_span ⟨_, rfl⟩, (sum_le_lem_1328 h' _).le⟩, rfl⟩,
    fun p => Finset.le_sup (f := fun p => b (a p)) (Finset.mem_univ p), rfl⟩, ?_⟩, ?_⟩
  · rintro s ⟨n, c, q, hq, hc, core_arithmetic_eq_lem_15176⟩
    obtain ⟨g, g1, g2⟩ := sum_eq_of_lin_indep_lem_8 (lin_indep_eq_lem_92 h)
    obtain ⟨g', matrix_linear_exists_lem_712, h_eq_hyp_9582⟩ := sum_eq_of_lin_indep_lem_8 (lin_indep_eq_lem_92 h')
    refine Finset.sup_le fun p _ => ?_
    have := congrArg (LinearMap.mul' k k ∘ₗ map (g (finProdFinEquiv.symm p).1) (g' (finProdFinEquiv.symm p).2)) core_arithmetic_eq_lem_15176
    rw [map_sum, map_sum, Finset.sum_eq_single p (fun p' _ hp => by
      simp only [map_smul, LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply, g2, h_eq_hyp_9582, ite_zero_mul_ite_zero]
      rw [if_neg fun hh => hp (finProdFinEquiv.symm.injective (Prod.ext hh.1 hh.2)).symm, smul_zero]) (by simp)] at this
    simp only [map_smul, LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply, g2, h_eq_hyp_9582, if_true, smul_eq_mul,
      mul_one] at this
    rw [this]
    refine b.map_sum_le fun i _ => ?_
    obtain ⟨v, ⟨v1, v2⟩, v', ⟨v1', v2'⟩, hi⟩ := hq i
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 v1
    obtain ⟨x', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 v1'
    rw [← hi, map_tmul, LinearMap.mul'_apply, g1, matrix_linear_exists_lem_712, map_mul, map_mul]
    exact (mul_le_of_le_one_right' (mul_le_one' ((sum_le_lem_1456 h x _).trans v2) ((sum_le_lem_1456 h' x' _).trans v2'))).trans (hc i)
  · rw [box, Submodule.map₂_span_span]
    congr 1
    ext s
    refine ⟨?_, ?_⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨finProdFinEquiv (i, j), by simp only [Equiv.symm_apply_apply]; rfl⟩

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
