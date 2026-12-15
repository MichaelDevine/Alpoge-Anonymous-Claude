module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2898ComputableEq18
public import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq

@[expose] public section
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticTripleNs
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ} {x y z : ConvexMeasureNs1340 W n}

private def det_eq_lem_342 (x y z : ConvexMeasureNs1340 W n) (A D Z : towerBound → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hz : Eqv z) {A D Z : towerBound → ZMod (p ^ n)} (h : CoreArithmeticNs3634.WittSubspaceNs64 A D Z) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
include hx hy hz h IsConvexMeasureExistsPred82

private theorem core_arithmetic_eq_lem_18048 : det_eq_lem_342 x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (convex_measure_eq_lem_3186 h.indA (hx.coreArithmeticDef_824 A h.val_fld_2576) (hx.eqv.polynomial_rings_exists_lem h.val_fld_2576) ((hy.eqv.polynomial_rings_exists_lem h.val_fld_6418).mono (CoreArithmeticNs3634.convex_measure_eq_lem_7102 D Z))
    ((hz.polynomial_rings_exists_lem IsConvexMeasureExistsPred82).mono (CoreArithmeticNs3634.inj_eq_lem_156 D Z))).2

private theorem zmod_eq_lem_1044 : det_eq_lem_342 x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [core_arithmetic_eq_lem_18048 hx hy hz h IsConvexMeasureExistsPred82, convex_measure_eq_lem_5090 (x A)]
  exact (convex_measure_eq_lem_3186 h.core_arithmetic_eq_lem_16774 (hy.coreArithmeticDef_824 D h.val_fld_6418) (hy.eqv.polynomial_rings_exists_lem h.val_fld_6418)
    ((hx.eqv.polynomial_rings_exists_lem h.val_fld_2576).mono (CoreArithmeticNs3634.convex_measure_eq_lem_7102 A Z)) ((hz.polynomial_rings_exists_lem IsConvexMeasureExistsPred82).mono (CoreArithmeticNs3634.inj_eq_lem_156 A Z))).2.symm

private theorem core_arithmetic_eq_of_zmod_lem_42 {κ : ZMod (p ^ n)} (s : CoreArithmeticNs2898.PolynomialRingsNs1658 κ x y) :
    det_eq_lem_342 x y z (fun ω => A ω + κ * D ω) D Z = det_eq_lem_342 x y z A D Z := by
  rw [core_arithmetic_eq_lem_18048 hx hy hz h IsConvexMeasureExistsPred82, core_arithmetic_eq_lem_18048 hx hy hz (h.left fun c => κ * c.1) IsConvexMeasureExistsPred82, s A D h.deriv_norm_eventually_lem]

omit [W.IsDense] hx hy hz in
private theorem core_arithmetic_eq_of_zmod_lem_6 {κ : ZMod (p ^ n)} (s : CoreArithmeticNs2898.PolynomialRingsNs1658 κ y z) (A' : towerBound → ZMod (p ^ n)) :
    det_eq_lem_342 x y z A' (fun ω => D ω + κ * Z ω) Z = det_eq_lem_342 x y z A' D Z := by
  rw [det_eq_lem_342, det_eq_lem_342, s D Z (convex_measure_iff_lem_102.2 ⟨h.val_fld_6418, IsConvexMeasureExistsPred82, h.matrix_linear_eq_zero_of_sum_prod_lem⟩)]

private theorem core_arithmetic_eq_of_zmod_lem_202 {κ κ' : ZMod (p ^ n)} (s : CoreArithmeticNs2898.PolynomialRingsNs1658 κ x y) (s' : CoreArithmeticNs2898.PolynomialRingsNs1658 κ' y z) :
    det_eq_lem_342 x y z (fun ω => A ω + κ * κ' * Z ω) D Z = det_eq_lem_342 x y z A D Z := by
  have back := h.left fun c => κ * -1 * c.1
  have e : (fun ω => A ω + κ * κ' * Z ω) = fun ω => (A ω + κ * -1 * D ω) + κ * (D ω + κ' * Z ω) :=
    funext fun ω => by ring
  have free : CoreArithmeticNs3634.WittSubspaceNs64 (fun ω => A ω + κ * -1 * D ω) (fun ω => D ω + κ' * Z ω) Z := back.right fun c => κ' * c
  rw [← core_arithmetic_eq_of_zmod_lem_6 h IsConvexMeasureExistsPred82 s', e, core_arithmetic_eq_of_zmod_lem_42 hx hy hz free IsConvexMeasureExistsPred82 s, core_arithmetic_eq_of_zmod_lem_6 h IsConvexMeasureExistsPred82 s',
    core_arithmetic_eq_of_zmod_lem_42 hx hy hz h IsConvexMeasureExistsPred82 (s.mul (-1))]
end Triple

theorem core_arithmetic_prop_of_zmod_lem_2 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)} (s : CoreArithmeticNs2898.PolynomialRingsNs1658 κ x y)
    (s' : CoreArithmeticNs2898.PolynomialRingsNs1658 κ' y z) : CoreArithmeticNs2898.PolynomialRingsNs1658 (κ * κ') x z := fun A Z h_card_le_hyp_46 => by
  obtain ⟨hA, IsConvexMeasureExistsPred82, ind⟩ := convex_measure_iff_lem_102.1 h_card_le_hyp_46
  obtain ⟨D, h⟩ := CoreArithmeticNs3634.mvpoly_poly_eq_zero_lem_158 hA ind
  have h' := h.left fun c => κ * κ' * c.2
  have comm := core_arithmetic_eq_of_zmod_lem_202 hx hy hz h IsConvexMeasureExistsPred82 s s'
  rw [zmod_eq_lem_1044 hx hy hz h IsConvexMeasureExistsPred82, zmod_eq_lem_1044 hx hy hz h' IsConvexMeasureExistsPred82] at comm
  have cone := (closed_abs_eq_lem_2 (X := W.M.F) (mvpoly_poly_eq_lem_28 A Z)).1
  have h_step_hyp_58300 := (hz.polynomial_rings_exists_lem IsConvexMeasureExistsPred82).mono (CoreArithmeticNs3634.inj_eq_lem_156 A Z)
  have cancel := (convex_measure_eq_lem_3186 h.core_arithmetic_eq_lem_16774 (hy.coreArithmeticDef_824 D h.val_fld_6418) (hy.eqv.polynomial_rings_exists_lem h.val_fld_6418)
    (cone.box _ ((hx.eqv.polynomial_rings_exists_lem h'.val_fld_2576).mono (CoreArithmeticNs3634.convex_measure_exists_lem_434 (fun c => c.1 + κ * κ' * c.2) (mvpoly_poly_eq_lem_28 A Z))) _ h_step_hyp_58300)
    (cone.box _ ((hx.eqv.polynomial_rings_exists_lem hA).mono (CoreArithmeticNs3634.convex_measure_eq_lem_7102 A Z)) _ h_step_hyp_58300)).1
  rw [comm, dist_self] at cancel
  exact dist_eq_zero.1 cancel.symm

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticTripleNs
