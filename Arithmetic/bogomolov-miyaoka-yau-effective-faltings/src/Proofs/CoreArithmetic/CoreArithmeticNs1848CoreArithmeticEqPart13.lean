import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
import Proofs.CoreArithmetic.MatrixLinearNs768WittSubspaceNs958
import Proofs.CoreArithmetic.VojtaEffectiveVojtaConst

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

theorem core_arithmetic_eq_lem_8748 : IsCoreArithmeticEqPred2878 := by
  intro G h₀ hc
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  let core_arithmetic_eq_lem_14920 := V.core_arithmetic_eq_lem_17390
  let lattice := V.prime_eq_lem_178
  let finrank_lt_lem_48 := WittSubspaceNs60.finrank_lt_lem_48 WittSubspaceNs60.finrank_lt_lem_84 WittSubspaceNs60.witt_subspace_eq_lem_3122
  let denominator := WittSubspaceNs60.witt_subspace_eq_lem_226 WittSubspaceNs60.finrank_lt_lem_84
  have wi := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => PolynomialRingsNs52.witt_subspace_eq_lem_1614 _ _ h hc
  have core_arithmetic_eq_lem_10620 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => PolynomialRingsNs52.sum_exists_lem_204 _ _ h
  have al := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => PolynomialRingsNs52.artin_galois_eq_lem_8966 core_arithmetic_eq_lem_14920 _ _ h (core_arithmetic_eq_lem_10620.at h₀ 1)
  have sp := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => PolynomialRingsNs52.exp_tot_deg_le_lem _ _ h
  have sh := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => (PolynomialRingsNs52.matrix_linear_eq_lem_722 lattice _ _ h).2
  have st := h₁.core_arithmetic_eq_lem_1572 fun _ h => PolynomialRingsNs52.combinatorics_graph_eq_lem_338 finrank_lt_lem_48 _ _ h ((wi.next h₀).at h₁ 0)
    ((al.next h₀).at h₁ 0) ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.core_arithmetic_eq_lem_1572 fun _ h => PolynomialRingsNs52.witt_subspace_le_lem_640 _ _ h
  have ws := h₁.core_arithmetic_eq_lem_1572 fun _ h => PolynomialRingsNs52.polynomial_rings_eq_lem_2742 _ _ h
  have he := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => finrank_lt_lem_22 _ _ h
  have re := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => (PolynomialRingsNs52.matrix_linear_eq_lem_722 lattice _ _ h).1
  have matrix_linear_eq_lem_7212 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => PolynomialRingsNs52.witt_subspace_eq_lem_2878 core_arithmetic_eq_lem_14920 _ _ h
  have matrix_eq_lem_2602 := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => PolynomialRingsNs52.tot_deg_le_lem_214 _ _ h (matrix_linear_eq_lem_7212.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have polynomial_rings_mem_lem_312 := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => PolynomialRingsNs52.witt_subspace_eq_lem_392 finrank_lt_lem_48 denominator _ _ h (re.at h₂ 1)
  have IsMatrixSumEqPred2 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => PolynomialRingsNs52.polynomial_rings_eq_lem_1408 _ _ h
  have tensorLiouvilleDef_126 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => PolynomialRingsNs52.witt_subspace_eq_lem_3364 core_arithmetic_eq_lem_14920 _ _ h (sp.at h₂ 0)
  have mvpoly_poly_tot_deg_exists_lem_18 := h₂.core_arithmetic_eq_lem_22326 2 fun _ h => PolynomialRingsNs52.polynomial_rings_eq_lem_3074 denominator _ _ h (matrix_eq_lem_2602.at h₂ 2) (polynomial_rings_mem_lem_312.at h₂ 2) (IsMatrixSumEqPred2.at h₂ 2)
    (tensorLiouvilleDef_126.at h₂ 2) (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => PolynomialRingsNs52.witt_subspace_eq_lem_3542 _ _ h (rj.at h₂ 0)
  have poly_prop_of_coeff_lem_4 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => PolynomialRingsNs52.combinatorics_graph_eq_lem_5748 _ _ h
  have fd := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => PolynomialRingsNs52.witt_subspace_eq_lem_1046 CombinatoricsGraphNs30.mvpolyPolyDef_30 _ _ h (tr.at h₂ 1)
  have pf := h₂.core_arithmetic_eq_lem_22326 3 fun _ h => PolynomialRingsNs52.polynomial_rings_eq_lem_988 PolynomialRingsNs52.abelian_heights_eq_lem_2852 _ _ h (ws.at h₂ 3) (poly_prop_of_coeff_lem_4.at h₂ 3)
    (fd.at h₂ 3) (mvpoly_poly_tot_deg_exists_lem_18.at h₂ 3)
  have top : CoreArithmeticNs3494 (jump^[3] G) fun G' => PolynomialRingsNs52.IsMvpolyPolyIdealExistsPred100 G' fun _ => True := pf.next h₂
  simpa only [← Function.iterate_add_apply] using core_arithmetic_eq_lem_15268 (h₀.abs_le_lem_2052 3) top 5

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
