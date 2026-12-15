import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem polynomial_rings_eq_lem_4488 : ConvexMeasureStruct46 → IsConvexMeasureEqPred88 fun _ J _ _ _ D => ConvexMeasureGenNs.const J D.ν ∧ ConvexMeasureGenNs.matrix_linear_ne_zero_of_matrix_lem_2 J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy => ?_, fun p U G G' P hc y hy z => ?_⟩
  · have h := fun t ht => (hD (G' t) (o.PolynomialRingsNs1896 _ _ _ _ 0 0 J' U G' hc.top t ht)).2.2 (G t) (P t) (hc.patch t ht)
    obtain ⟨O, polynomial_rings_eq_lem_7340, h_mem_hyp_836, Φ, μ', mt, -, tr⟩ := o.CoreArithmeticNs2932 σ J J' D hD p U G G' P hc y hy
    obtain ⟨k, O', θ', x, h_step_hyp_53696, hi, rk⟩ := o.ArtinGaloisNs1022 σ J J' D hD p U G G' P hc y hy
    filter_upwards [tr, mt.isOpen.mem_nhds polynomial_rings_eq_lem_7340, hi.isOpen.mem_nhds h_step_hyp_53696] with t a b c
    have polynomial_rings_prop_lem_664 := (o.PolynomialRingsNs1990 _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨t, b⟩).1
    rw [Data2.ν, Data2.ν, (rk t c).1, (rk y h_step_hyp_53696).1, o.MatrixLinearNs1064 _ _ D.𝒢 _ (D.K (G' t)) _ (D.K (G' y)) (Φ ⟨t, b⟩) polynomial_rings_prop_lem_664 (mt.cls _) σ.r
      (D.γ (G' y) (P y)) (D.γ (G' t) (P t)) fun i => ⟨o.CoreArithmeticNs2148 _ _ _ _ _ _ _ _ _ ((h y hy).2.2 i) ((h t (h_mem_hyp_836 b)).2.2 i) polynomial_rings_prop_lem_664 (a b i),
        fun x => (((h y hy).2.2 i).1 x).1, fun x => (((h t (h_mem_hyp_836 b)).2.2 i).1 x).1⟩]
  · obtain ⟨pj, -, h⟩ := hD (G' y) (o.PolynomialRingsNs1896 _ _ _ _ 0 0 J' U G' hc.top y hy)
    obtain ⟨matrix_linear_le_lem_368, e⟩ := o.ArtinGaloisNs990 σ J J' D hD p U G G' P hc y hy
    have v₀ := (D.K (G' y)).convex_measure_eq_lem_7024.1
    have v₁ := (D.K (G' y)).convex_measure_eq_lem_7024.2.1
    have core_arithmetic_eq_lem_16174 := fun x => ((o.MatrixLinearNs1222 _).2.1 _ ((D.Z (G' y)).pos x)).1
    rw [z, norm_zero, zero_pow two_ne_zero] at e
    have e1 := (integral_eq_zero_iff_of_nonneg (fun x => div_nonneg (sq_nonneg _) (core_arithmetic_eq_lem_16174 x).le)
      (matrix_linear_le_lem_368.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 e.symm
    have e2 := (matrix_linear_le_lem_368.ae_eq_iff_eq _ continuous_zero).1 e1
    have matrix_linear_eq_lem_9940 : D.Ω (G' y) (P y) = 0 := funext fun x =>
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((div_eq_zero_iff.1 (congrFun e2 x)).resolve_right (core_arithmetic_eq_lem_16174 x).ne'))
    have t := (h (G y) (P y) (hc.patch y hy)).1
    rw [matrix_linear_eq_lem_9940] at t
    exact (o.MatrixLinearSysNs σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) pj).2.1 t

end ProjectiveVarieties.CoreArithmeticNs3214
