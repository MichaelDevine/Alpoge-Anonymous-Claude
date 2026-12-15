import Proofs.CoreArithmetic.HMatrixExistsPred92
import Proofs.MatrixLinear.MatrixLinearNs1442AbsMemSubmodule

set_option autoImplicit false
namespace MixedShimuraBounds.MatrixLinearNs1442
open Matrix PureShimura PureShimura.L PureShimura.Lie PureShimura.LT PureShimura.LT.A

theorem abs_sum_le_lem_164 : H.IsMatrixExistsPred92 := fun D U y h => by
  obtain ⟨m, L', φ, ψ, hm, -, mU, polynomial_rings_eq_lem_7434, norm_abs_exists_lem_14, polynomial_rings_eq_lem_4440, -⟩ := matrix_iff_lem_178 (E := ⊥) (submodule_eq_lem_98 (submodule_exists_lem_98 h).2.1)
  have inj : Function.Injective (coreArithmeticDef_2886 φ).mulVec := Function.LeftInverse.injective polynomial_rings_eq_lem_7434
  have q : submoduleMatrixMatrixDef_2 (φ.map (Int.cast : ℤ → ℚ)) = matrixMatrixDef_34 φ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ir : Function.Injective (matrixMatrixDef_34 φ).mulVec := fun x y e => inj_ne_zero_lem_10 (inj ((matrix_linear_eq_lem_2534 φ x).symm.trans ((congrArg mvpoly_poly_eq_lem_10 e).trans (matrix_linear_eq_lem_2534 φ y))))
  have hr : ∀ x, matrixMatrixDef_34 φ * ad L' ℝ x = ad D.L ℝ (matrixMatrixDef_34 φ *ᵥ x) * matrixMatrixDef_34 φ := fun x => ext_iff_mulVec.2 fun y => inj_ne_zero_lem_10 (by
    simp only [← mulVec_mulVec, inj_eq_lem_266, matrix_linear_eq_lem_2534, hm])
  have finrank_exists_lem_34 : ∀ x, x ∈ matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem U) ↔ ∃ u, matrixMatrixDef_34 φ *ᵥ u = x := fun x => ⟨fun a => (log_le_lem ((polynomial_rings_eq_lem_4440 val_lt_lem_128 _).trans (congrArg ψ (artin_galois_eq_lem_4612 x)))).imp fun y e =>
    inj_ne_zero_lem_10 (by rw [matrix_linear_eq_lem_2534, e, norm_abs_exists_lem_14 _ (artin_galois_iff_lem_40.2 a)]), fun ⟨y, e⟩ => artin_galois_iff_lem_40.1 (by rw [← e, matrix_linear_eq_lem_2534]; exact mU _)⟩
  have l := matrix_linear_iff_lem_238.2 (schemes_curves_le_lem_428 h)
  obtain ⟨b, i, j⟩ := matrix_linear_exists_lem_1352 h h.2.2
  obtain ⟨J', rfl⟩ := (finrank_exists_lem_34 b).1 i
  obtain ⟨p, e⟩ := abs_mem_of_submodule_matrix_lem_2 (J' := J') h.1 ir hr (ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, matrix_eq_lem_1910, matrix_linear_iff_lem_1038.1 (submodule_eq_lem_226.le j).2 _ (l ((finrank_exists_lem_34 _).2 ⟨v, rfl⟩)), neg_zero, zero_mulVec])
    (fun x a => ir ((matrix_linear_eq_zero_lem_294 h ((finrank_exists_lem_34 _).2 ⟨x, rfl⟩) fun w c => by
      obtain ⟨w, rfl⟩ := (finrank_exists_lem_34 w).1 c
      rw [mulVec_mulVec, ← hr, a, Matrix.mul_zero, zero_mulVec]).trans (mulVec_zero _).symm)) finrank_exists_lem_34 l h.2.2 submodule_mem_lem_176
  have t : matrixLinearDef_666 (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) = matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem U) := by
    rw [← Submodule.map_top, submodule_mem_lem_98, q]
    exact Submodule.ext fun x => ⟨fun ⟨u, _, e⟩ => (finrank_exists_lem_34 x).2 ⟨u, e⟩, fun a => ((finrank_exists_lem_34 x).1 a).imp fun u e => ⟨matrix_linear_mem_lem_2534, e⟩⟩
  refine ⟨⟨m, L', J', p⟩, φ.map Int.cast, (LinearMap.finrank_range_of_inj (f := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) fun x y e => convex_measure_eq_lem_6694 (inj
    ((matrix_eq_lem_2252 φ x).symm.trans ((congrArg coeff_deg_sum_mem_lem e).trans (matrix_eq_lem_2252 φ y))))).trans (Module.finrank_fin_fun ℚ), fun x => ext_iff_mulVec.2 fun y =>
      convex_measure_eq_lem_6694 (by simp only [← mulVec_mulVec, matrix_eq_lem_2240, matrix_eq_lem_2252 φ, hm]), le_antisymm (matrix_linear_iff_lem_238.1 t.le) (matrix_linear_iff_lem_238.1 t.ge), ?_, ?_⟩ <;> rw [q]
  exacts [j, e]
end MixedShimuraBounds.MatrixLinearNs1442
