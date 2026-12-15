module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ComputableEq18
public import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticTripleNs
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ} {x y z : ConvexMeasureNs1340 W n}

private def det_eq_lem_342 (x y z : ConvexMeasureNs1340 W n) (A D Z : towerBound → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hz : Eqv z) {A D Z : towerBound → ZMod (p ^ n)}
  (h : CoreArithmeticNs3634.WittSubspaceNs64 A D Z) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
include hx hy hz h IsConvexMeasureExistsPred82

private theorem core_arithmetic_eq_lem_18048 : det_eq_lem_342 x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (convex_measure_eq_lem_3186 h.indA (hx.coreArithmeticDef_824 A h.val_fld_2576) (hx.eqv.polynomial_rings_exists_lem h.val_fld_2576)
    ((hy.eqv.polynomial_rings_exists_lem h.val_fld_6418).mono (CoreArithmeticNs3634.convex_measure_eq_lem_7102 D Z))
    ((hz.polynomial_rings_exists_lem IsConvexMeasureExistsPred82).mono (CoreArithmeticNs3634.inj_eq_lem_156 D Z))).2

private theorem zmod_eq_lem_1044 : det_eq_lem_342 x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [core_arithmetic_eq_lem_18048 hx hy hz h IsConvexMeasureExistsPred82, convex_measure_eq_lem_5090 (x A)]
  exact (convex_measure_eq_lem_3186 h.core_arithmetic_eq_lem_16774 (hy.coreArithmeticDef_824 D h.val_fld_6418) (hy.eqv.polynomial_rings_exists_lem h.val_fld_6418)
    ((hx.eqv.polynomial_rings_exists_lem h.val_fld_2576).mono (CoreArithmeticNs3634.convex_measure_eq_lem_7102 A Z))
    ((hz.polynomial_rings_exists_lem IsConvexMeasureExistsPred82).mono (CoreArithmeticNs3634.inj_eq_lem_156 A Z))).2.symm

private theorem core_arithmetic_eq_of_zmod_lem_42 {κ : ZMod (p ^ n)} (s : CoreArithmeticNs2898.PolynomialRingsNs1658 κ x y) :
    det_eq_lem_342 x y z (fun ω => A ω + κ * D ω) D Z = det_eq_lem_342 x y z A D Z := by
  rw [core_arithmetic_eq_lem_18048 hx hy hz (h.left fun q => κ * q.1) IsConvexMeasureExistsPred82, core_arithmetic_eq_lem_18048 hx hy hz h IsConvexMeasureExistsPred82, s A D h.deriv_norm_eventually_lem]

omit [W.IsDense] hx hy hz in
private theorem core_arithmetic_eq_of_zmod_lem_6 {κ : ZMod (p ^ n)} (s : CoreArithmeticNs2898.PolynomialRingsNs1658 κ y z)
    (A' : towerBound → ZMod (p ^ n)) :
    det_eq_lem_342 x y z A' (fun ω => D ω + κ * Z ω) Z = det_eq_lem_342 x y z A' D Z := by
  rw [det_eq_lem_342, det_eq_lem_342, s D Z (convex_measure_iff_lem_102.2 ⟨h.val_fld_6418, IsConvexMeasureExistsPred82, h.matrix_linear_eq_zero_of_sum_prod_lem⟩)]

private theorem core_arithmetic_eq_of_zmod_lem_202 {κ κ' : ZMod (p ^ n)} (s : CoreArithmeticNs2898.PolynomialRingsNs1658 κ x y)
    (s' : CoreArithmeticNs2898.PolynomialRingsNs1658 κ' y z) :
    det_eq_lem_342 x y z (fun ω => A ω + κ * κ' * Z ω) D Z = det_eq_lem_342 x y z A D Z := by
  have h₁ : CoreArithmeticNs3634.WittSubspaceNs64 (fun ω => A ω + -κ * D ω) D Z := h.left fun q => -κ * q.1
  rw [show (fun ω => A ω + κ * κ' * Z ω) = fun ω => A ω + -κ * D ω + κ * (D ω + κ' * Z ω) from
    funext fun ω => by ring, ← core_arithmetic_eq_of_zmod_lem_6 h IsConvexMeasureExistsPred82 s',
    core_arithmetic_eq_of_zmod_lem_42 hx hy hz (h₁.right (κ' * ·)) IsConvexMeasureExistsPred82 s, core_arithmetic_eq_of_zmod_lem_6 h IsConvexMeasureExistsPred82 s',
    ← core_arithmetic_eq_of_zmod_lem_42 hx hy hz h₁ IsConvexMeasureExistsPred82 s]
  congr 1; funext ω; ring

end Triple

theorem core_arithmetic_prop_of_zmod_lem_2 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)}
    (s : CoreArithmeticNs2898.PolynomialRingsNs1658 κ x y) (s' : CoreArithmeticNs2898.PolynomialRingsNs1658 κ' y z) : CoreArithmeticNs2898.PolynomialRingsNs1658 (κ * κ') x z :=
  fun E E' hE => by
  obtain ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 hE
  obtain ⟨D, hD⟩ := CoreArithmeticNs3634.mvpoly_poly_eq_zero_lem_158 u ind
  have key := core_arithmetic_eq_of_zmod_lem_202 hx hy hz hD u' s s'
  rw [zmod_eq_lem_1044 hx hy hz (hD.left fun q => κ * κ' * q.2) u', zmod_eq_lem_1044 hx hy hz hD u'] at key
  have fix : ∀ F, MatrixLinearNs1134 F → IsConvexMeasureEqPred184 F (mvpoly_poly_eq_lem_28 E E') → ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E E') (x F ⊞₂ z E') := fun F hF hFE =>
    (closed_abs_eq_lem_2 _).1.box _ ((hx.eqv.polynomial_rings_exists_lem hF).mono hFE) _ ((hz.polynomial_rings_exists_lem u').mono (CoreArithmeticNs3634.inj_eq_lem_156 E E'))
  have c := (convex_measure_eq_lem_3186 hD.core_arithmetic_eq_lem_16774 (hy.coreArithmeticDef_824 D hD.val_fld_6418) (hy.eqv.polynomial_rings_exists_lem hD.val_fld_6418)
    (fix _ (convex_measure_iff_lem_102.1 (CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE (κ * κ'))).1
      fun ω ω' e => by simp_all [Prod.ext_iff]) (fix E u (CoreArithmeticNs3634.convex_measure_eq_lem_7102 E E'))).1
  simpa [key] using c

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticTripleNs
