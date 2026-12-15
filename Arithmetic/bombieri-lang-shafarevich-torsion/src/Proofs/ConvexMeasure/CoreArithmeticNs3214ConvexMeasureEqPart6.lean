import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
import Proofs.ConvexMeasure.ConvexMeasureNs2192MatrixLinearEq

open MvPolynomial MeasureTheory Filter Topology

namespace ProjectiveVarieties.CoreArithmeticNs3214
open ConvexMeasureNs2192

theorem convex_measure_eq_lem_416 : ConvexMeasureStruct46 → IsConvexMeasureEqPred88 fun _ J _ _ _ D => ConvexMeasureGenNs.mass_2 J D.ϑ := fun o σ J J' _ _ D ok p U G G' P IsNormLePred22 ne => by
  obtain ⟨Q, β, A, h1, h2⟩ := o.ArtinGaloisNs188 σ J J' p U G G' P IsNormLePred22 ne
  refine ⟨fun i => matrix_linear_eq_lem_2540 p finProdFinEquiv ⁻¹' A i, fun i => Q i ∘ matrix_linear_eq_lem_2540 p finProdFinEquiv, β,
    fun i => ⟨(matrix_linear_eq_lem_2540 p finProdFinEquiv).continuous.measurable (h1 i).1, fun z hz => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, ⟨Ω, D, O, l, L, g, s, s'⟩, h⟩ := h1 i
    refine ⟨s (s' hz).2, (g.matrix_linear_eq_lem_6810 _ (s' hz)).comp ((matrix_linear_eq_lem_2540 p finProdFinEquiv).analyticAt z), (h _ hz).1, ?_, fun i' z' hz' t e e' => ?_⟩
    · filter_upwards [(matrix_linear_eq_lem_2540 p finProdFinEquiv).continuous.continuousAt.preimage_mem_nhds ((g.val_fld_1310.2.1.prod g.val_fld_1310.2.2).mem_nhds (s' hz))] with q hq
      exact (g.mem _ hq.1 _ hq.2).1.1
    · exact ((h _ hz).2 i' _ hz' t e e').imp_right fun a => diff_deriv_inj_eq_lem _ a
  obtain ⟨pj, -, submoduleDef_184⟩ := ok (G' y) (o.PolynomialRingsNs1896 _ _ _ _ _ _ J' U G' IsNormLePred22.top y hy)
  obtain ⟨submoduleDef_184, -⟩ := submoduleDef_184 (G y) (P y) (IsNormLePred22.patch y hy)
  have coreArithmeticDef_2210 : ∀ i, MeasurableSet {w | (w, y) ∈ A i} := fun i => measurable_prodMk_right (h1 i).1
  rw [(o.ArtinGaloisNs990 σ J J' D ok p U G G' P IsNormLePred22 y hy).2]
  refine ((o.ConvexMeasureNs2168 _ _ D.𝒢 _ (D.K (G' y)) _ submoduleDef_184.1).2 (fun i => {x | ∃ w ∈ {w | (w, y) ∈ A i}, D.ε (G' y) x = matrix_linear_iff_of_submodule_lem_24 (Q i (w, y))}) (fun i => {w | (w, y) ∈ A i})
    (fun i w => (P y).sum_eq_lem_32 (RingHom.id ℂ) (β i) (Q i (w, y)) (matrixLinearDef_1116 (fun w => Q i (w, y)) w)) (fun x => ?_) fun i => ⟨coreArithmeticDef_2210 i, fun ⟨x, w, hw, _⟩ => ?_⟩).trans
    (le_of_eq (tsum_congr fun i => ?_))
  · obtain ⟨z, hz, e⟩ : D.ε (G' y) x ∈ matrix_linear_iff_of_submodule_lem_24 '' cone_2 (G' y) := pj.lines.2 ▸ Set.mem_range_self x
    obtain ⟨i, w, a, m, rfl⟩ := h2 y hy z hz
    exact ⟨i, w, m, e.symm.trans ((o.MatrixLinearNs1394 _ _ (G' y) _).2.2.1 a (left_ne_zero_of_smul hz.1))⟩
  · obtain ⟨-, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938⟩ := artin_galois_eq_lem_7100 o.PolynomialRingsNs1130 g pj (B := {w | (w, y) ∈ A i}) (fun w hw => s' hw) ⟨w, hw⟩
    refine ⟨c, c1, c2, fun x hx => ?_⟩
    have hx := c2.le hx
    have t := submoduleDef_184.2 c (fun w => Q i (w, y)) x (β i) c1 (matrix_linear_eq_lem_12938 x hx.1) (h (c x, y) hx.2).1
    exact t
  · obtain ⟨m, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    rw [measurable_abs_integral_mem_lem finProdFinEquiv]
    refine setLIntegral_congr_fun (measurable_prodMk_left ((matrix_linear_eq_lem_2540 p finProdFinEquiv).continuous.measurable m)) fun z hz => ?_
    have e := funext (deriv_eq_of_diff_lem_38 finProdFinEquiv (Q i) y z (g.matrix_linear_eq_lem_6810 _ (s' hz)).differentiableAt)
    exact congrArg (fun w => ‖(P y).sum_eq_lem_32 (RingHom.id ℂ) (β i) (Q i (z ∘ finProdFinEquiv.symm, y)) w‖ₑ ^ 2) e.symm

end ProjectiveVarieties.CoreArithmeticNs3214
