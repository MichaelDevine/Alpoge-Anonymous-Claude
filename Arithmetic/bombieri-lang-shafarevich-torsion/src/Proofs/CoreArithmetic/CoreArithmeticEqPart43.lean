import Proofs.ArtinGalois.UniformPoints2ArtinGaloisNs2372
import Proofs.ArtinGalois.MatrixLinearNs976CoreArithmeticEq
set_option autoImplicit false

theorem UniformPoints2.MatrixLinearNs786.core_arithmetic_eq_lem_1354 (coreArithmeticDef_926 : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) : UniformPoints2.IsArtinGaloisEqPred862 := fun cmp threeSiteGhzOrWittVar μ val_fld_852 => by
  obtain ⟨G, cG, h⟩ := UniformPoints2.MatrixLinearNs976.sum_eq_lem_2390 coreArithmeticDef_926 cmp threeSiteGhzOrWittVar val_fld_852
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X mvpoly_poly_coeff_le_lem_128 => ?_⟩
  obtain ⟨𝒵, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := h k σ N l t ht K hK X mvpoly_poly_coeff_le_lem_128
  exact ⟨𝒵, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, fun Z m => ⟨(matrix_linear_mem_lem_616 Z m).1, (matrix_linear_mem_lem_616 Z m).2.imp fun _ q => ⟨q.2.1, q.1, q.2.2⟩⟩⟩
