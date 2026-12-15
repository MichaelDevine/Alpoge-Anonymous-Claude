import Proofs.MatrixLinear.MatrixLinearNs1428CoeffMvpolyPoly
import Proofs.MatrixLinear.MatrixLinearNs1428SumEqMatrix
import Proofs.MatrixLinear.QPolynomialRingsEq
import Proofs.ConvexMeasure.QContNormEq

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.Q
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428

theorem diff_det_deriv_eq_lem : DiffOnDiffAnalyticStruct := fun _ _ f D ho hf => analytic_prop_of_diff_on_diff_lem_6 f D ho hf

theorem core_arithmetic_eq_lem_18510 : IsComplexAnalyticEqPred54 := by
  intro d ι _ K P hP
  obtain ⟨Q, h, h0, h1, h2⟩ := mvpoly_poly_deriv_exists_lem_40 (K := K) P hP
  exact ⟨⟨Q, h, h0, fun j => (h2 j).1, fun j => let ⟨u, v, _, _, e⟩ := (h2 j).2.2.2; ⟨u, v, e⟩⟩, h1,
    fun j => (h2 j).2⟩

theorem matrix_eq_lem_630 : IsMatrixLinearEqPred876 := fun _ _ _ _ K a ha =>
  ⟨IsSqrtPrimeLePred K a, fun _ => Iff.rfl, fun _ h => val_iff_lem_142 h, mvpoly_poly_mem_lem_116, fun _ h =>
    ⟨deriv_mem_lem_40 ha h, core_arithmetic_mem_lem_1158 h, val_iff_lem_474 ha h, deriv_eq_lem_148 ha h⟩⟩

theorem polynomial_rings_eq_lem_5770 : IsMatrixLinearEqPred682 := fun _ _ _ _ _ _ _ ω ha h => lin_indep_sum_eventually_lem ha ω h

theorem complex_analytic_iff_lem_18 {d : Type} [Fintype d] {a : d → ℂ} {ψ : (d → ℂ) → ℂ} :
    ψ ∈ IsSqrtPrimeLePred ⊤ a ↔ AnalyticAt ℂ ψ a ∧ ∃ D ∈ 𝓝 a, IsMatrixLinearEqPred582 D ψ :=
  and_congr_right fun _ => ⟨fun ⟨P, h0, _, h⟩ => ⟨_, h, P, h0, fun _ k => k⟩,
    fun ⟨_, hD, P, h0, h⟩ => ⟨P, h0, fun _ _ => trivial, mem_of_superset hD h⟩⟩

theorem deriv_dvd_lem : IsMatrixLinearEqPred722 := fun _ _ _ _ _ _ _ ha hξ hC _ h1 h2 h3 => matrix_linear_eventually_of_deriv_lem ha hξ hC (complex_analytic_iff_lem_18.2 ⟨h1, h2⟩) h3

theorem matrix_eq_zero_lem_46 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (c : (d → ℂ) → Matrix n n ℂ)
    {w : d → ℂ} (h : (c w).det ≠ 0) (z : d → ℂ) : ∑ i, z i • artinGaloisDef_26 c i w = 0 ↔ convexMeasureDef_96 ℂ c w z = 0 := by
  have e : ∑ i, z i • artinGaloisDef_26 c i w = convexMeasureDef_96 ℂ c w z * (c w)⁻¹ := by
    simp only [artinGaloisDef_26, ← Matrix.smul_mul, ← Finset.sum_mul]
    congr 1
    ext p q
    rw [Matrix.sum_apply]
    exact (matrix_deriv_sum_le_lem (fderiv ℂ (fun y => c y p q) w) z).symm
  rw [e]
  refine ⟨fun k => ?_, fun k => by rw [k, Matrix.zero_mul]⟩
  rw [← nonsing_inv_mul_cancel_right (c w) (convexMeasureDef_96 ℂ c w z) h.isUnit, k, Matrix.zero_mul]

theorem schemes_curves_eq_lem_1218 : IsConvexMeasureEqPred192 := by
  intro u1 _ _ d n ι _ _ _ _ K a c D s μ ha hK hc h0 hr hμ hD ψ h1 h2 h3
  refine matrix_linear_subset_of_closed_lem_2 ha D hK (artinGaloisDef_26 c) s μ hr hμ (fun j => (matrix_eq_zero_lem_46 c h0 _).2 (hD j)) (complex_analytic_iff_lem_18.2 ⟨h1, h2⟩) ?_
  filter_upwards [h3, (((u1 ℂ _ {a}).2.2 n c hc).1 a rfl).continuousAt.eventually_ne h0] with w linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 z hz
  exact linear_recurrence_eq_lem_486 z ((matrix_eq_zero_lem_46 c linear_recurrence_eq_lem_500 z).1 hz)

theorem complex_analytic_eq_lem_526 : IsMatrixLinearEqPred1864 := by
  intro _ _ _ val_fld_70 d n _ _ _ _ c D a s μ ho hc ha matrix_linear_eq_lem_6810 h0 hN hr hμ hD
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := val_fld_70 d n c D ho matrix_linear_eq_lem_6810 h0
  have mem : ∀ w ∈ D, ∀ j, artinGaloisDef_26 c j w ∈ Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a) := by
    intro w hw j
    refine matrix_linear_mem_of_submodule_lem_138 _ _ fun ν hν => ?_
    have := matrix_linear_prop_of_diff_lin_indep_lem_2 (artinGaloisDef_26 c) s μ (fun l i => by
      simp only [sum_eq_of_matrix_lem_176 l (artinGaloisDef_26 c i _)]
      exact sum_mem_lem_462 _ fun p => sum_mem_lem_462 _ fun q => norm_exists_lem_66 (complex_analytic_iff_lem_18.2 ⟨mvpoly_poly_eq_lem_1986 i p q a ha, hN i p q⟩) (val_iff_lem_142 trivial))
      (mem_of_superset (ho.mem_nhds ha) fun y hy l i => ⟨(matrix_linear_eq_of_matrix_lem_1420 l fun p q => mvpoly_poly_eq_lem_1986 i p q y hy).differentiableAt,
        fun k => by
          rw [deriv_eq_of_diff_matrix_lem l fun p q => (mvpoly_poly_eq_lem_1986 k p q y hy).differentiableAt,
            deriv_eq_of_diff_matrix_lem l fun p q => (mvpoly_poly_eq_lem_1986 i p q y hy).differentiableAt, ← map_sub, polynomial_rings_eq_lem_4406 y hy]⟩) hr hμ
      (fun ψ h1 h2 => hD ψ (complex_analytic_iff_lem_18.1 h1).1 (complex_analytic_iff_lem_18.1 h1).2 (by
        filter_upwards [h2, ho.mem_nhds ha] with y linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 z hz
        exact linear_recurrence_eq_lem_486 z ((matrix_eq_zero_lem_46 c (h0 y linear_recurrence_eq_lem_500) z).2 hz))) ν fun i => hν _ (Submodule.subset_span ⟨i, rfl⟩)
    exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun y => ν (artinGaloisDef_26 c j y))
      (fun y hy => matrix_linear_eq_of_matrix_lem_1420 ν fun p q => mvpoly_poly_eq_lem_1986 j p q y hy) hc ha (this.mono fun y k => k j) hw
  refine ⟨?_, mem⟩
  have matrixLinearDef_510 : ∀ j z, convexMeasureDef_96 ℂ (artinGaloisDef_26 c j) a z ∈ Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a) := fun j z =>
    matrix_linear_mem_of_diff_submodule_lem _ (fun p q => (mvpoly_poly_eq_lem_1986 j p q a ha).differentiableAt) 0
      (mem_of_superset (ho.mem_nhds ha) fun y hy => by simpa using mem y hy j) z
  have k : ∀ x : Matrix n n ℂ, (∀ j, x * artinGaloisDef_26 c j a - artinGaloisDef_26 c j a * x ∈ Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a)) →
      ∀ y ∈ Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a),
        x * y - y * x ∈ Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a) := fun x h =>
    show Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a) ≤ Submodule.comap
        (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) (Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a)) from
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h j)
  refine fun x hx => k x fun j => ?_
  have := neg_mem (k (artinGaloisDef_26 c j a) (fun i => polynomial_rings_eq_lem_4406 a ha j i ▸ sub_mem (matrixLinearDef_510 _ _) (matrixLinearDef_510 _ _)) x hx)
  rwa [neg_sub] at this

end OptimalSubvarieties.MatrixLinearNs1428.Q
