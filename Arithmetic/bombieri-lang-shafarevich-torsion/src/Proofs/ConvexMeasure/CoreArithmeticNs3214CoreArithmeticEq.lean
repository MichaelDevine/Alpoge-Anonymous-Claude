import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.CoreArithmetic.ConvexMeasureNs388MatrixLinearExists

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem ConvexMeasureNs388.core_arithmetic_eq_lem_1146 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V) (L : IsDetNormNeZeroPred) (a : ℂ)
    (X Y : E n →L[ℝ] E n) : G.sumDef_80 (a • X + Y) = a • G.sumDef_80 X + G.sumDef_80 Y := by
  unfold ConvexMeasureNs1070.sumDef_80
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem (a • X + Y) = a • (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X) + mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem Y := by
    rw [((L n).2.2 a X Y).1]
    exact ConvexMeasureNs388.matrix_linear_iff_of_submodule_lem_24 j a _ _
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem ConvexMeasureNs388.convex_measure_prop_lem_1268 (h : PolynomialRingsNs32) {n : ℕ} (Z : MatrixLinearNs2890 n) {μ μ' : Z.M → E n →L[ℝ] E n} (h1 : IsConvexMeasureExistsPred108 μ) (h2 : IsConvexMeasureExistsPred108 μ') (a : ℂ) :
    IsConvexMeasureExistsPred108 (a • μ + μ') := fun x => by
  obtain ⟨c, W, hW⟩ := h1 x
  obtain ⟨c', W', hW'⟩ := h2 x
  obtain ⟨U, l⟩ : ∃ U, ConvexMeasureNs16 μ' c U x := ⟨_, (h.MatrixLinearNs1558 n Z c' c x hW'.1 hW.1 hW'.2.1 hW.2.1).1 μ' W' hW'⟩
  refine ⟨c, a • W + U, hW.1, hW.2.1, ?_⟩
  filter_upwards [hW.2.2, l.2.2, c.open_target.mem_nhds (c.map_source hW.2.1)] with y p q t
  have e1 : convexMeasureDef_224 (a • μ + μ') c y = a • convexMeasureDef_224 μ c y + convexMeasureDef_224 μ' c y :=
    ConvexMeasureNs388.core_arithmetic_eq_of_matrix_lem_232 ((h.MatrixLinearNs1222 n).1 _ (((h.D1 n Z).1 c hW.1).2 y t).2).2.1 a (μ (c.symm y)) (μ' (c.symm y)) (toP c y)
  refine ⟨(ConvexMeasureNs388.polynomial_rings_mem_lem_2 p.1 q.1 a).1, ?_⟩
  rw [e1, (ConvexMeasureNs388.polynomial_rings_mem_lem_2 p.1 q.1 a).2, ((h.MatrixLinearNs1222 n).2.2 a (convexMeasureDef_224 μ c y) _).1, ((h.MatrixLinearNs1222 n).2.2 a (fderiv ℝ W y) _).1, p.2, q.2]

theorem convex_measure_eq_lem_5812 : CoreArithmeticNs2628 → IsNormLePred := fun h n V _ _ _ G Z K r b hb μ μ' h1 h2 => by
  have act : ∀ ν : Z.M → E n →L[ℝ] E n, IsConvexMeasureExistsPred108 ν → ∀ s x, K.ι (K.sumDef_80 ν s) x = G.sumDef_80 (ν x) (K.ι s x) :=
    fun ν k => (h.K1 n V G Z K ν k).1
  have lin : ∀ ν ν' : Z.M → E n →L[ℝ] E n, IsConvexMeasureExistsPred108 ν → IsConvexMeasureExistsPred108 ν' → ∀ a : ℂ, K.sumDef_80 (a • ν + ν') = a • K.sumDef_80 ν + K.sumDef_80 ν' :=
    fun ν ν' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 a => (h.CoreArithmeticNs2762 n V G Z K).2.1 _ _ fun s x => by
      have e : G.sumDef_80 (a • ν x + ν' x) (K.ι s x) = a • G.sumDef_80 (ν x) (K.ι s x) + G.sumDef_80 (ν' x) (K.ι s x) :=
        congrArg (fun T : V →L[ℂ] V => T (K.ι s x)) (ConvexMeasureNs388.core_arithmetic_eq_lem_1146 G h.MatrixLinearNs1222 a (ν x) (ν' x))
      show K.ι (a • K.sumDef_80 ν s + K.sumDef_80 ν' s) x = G.sumDef_80 (a • ν x + ν' x) (K.ι s x)
      rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, act ν linear_recurrence_eq_lem_486, act ν' linear_recurrence_eq_lem_500]
  obtain ⟨-, -, -, -, -, -, -, -, coreArithmeticDef_306, h_eq_hyp_9614, -⟩ := h.MatrixLinearNs1214 K.S K.P ((h.IsMvpolyPolyIdealExistsPred44 n V G Z).2 K).1 r b hb
  refine ⟨fun a => ⟨ConvexMeasureNs388.convex_measure_prop_lem_1268 h.toPolynomialRingsNs32 Z h1 h2 a, lin μ μ' h1 h2 a⟩, fun IsCoreArithmeticLtPred24 => ?_, fun c c0 hc => ?_⟩
  · rw [ConvexMeasureNs388.abelian_heights_lt_lem_46] at IsCoreArithmeticLtPred24
    have := (h_eq_hyp_9614 K.P.IsPolynomialRingsExistsPred102 (by simp)).2.1 _ ((h.K1 n V G Z K _ (ConvexMeasureNs388.convex_measure_prop_lem_1268 h.toPolynomialRingsNs32 Z h2 h1 (-1))).2.2.2.2.2 IsCoreArithmeticLtPred24)
    rw [lin μ' μ h2 h1, map_add, map_smul, neg_one_smul, neg_add_eq_zero] at this
    exact this.symm
  · have n0 : (0 : ℝ) ≤ n * c := mul_nonneg (Nat.cast_nonneg n) c0
    have matrix_eq_lem_630 : ‖K.sumDef_80 μ‖ ≤ n * c := ContinuousLinearMap.opNorm_le_bound _ n0 fun s =>
      (h.ConvexMeasureNs358 n V G Z K).2.1 s _ _ n0 fun x => by
        obtain ⟨d0, de, -⟩ := (h.MatrixLinearNs1222 n).2.1 _ (Z.pos x)
        unfold norm_integral_eq_of_measurable_lem
        rw [act μ h1]
        exact ConvexMeasureNs388.matrix_linear_exists_of_poly_lem d0 de n0 (h.MatrixLinearNs628 n V G (Z.g x) (μ x) c (Z.pos x) (hc x) (K.ι s x))
    have e := ((h.M0 r).2 (matrixLinearDef_1188 b (K.sumDef_80 μ)) 1).2.2.2.1
    rw [Matrix.mul_one] at e
    rw [e]
    refine (Finset.sum_le_sum (g := fun _ => ((n : ℝ) * c) ^ 2) fun j _ => (coreArithmeticDef_306 _ _).trans ?_).trans (by simp)
    have e1 : matrixNormSumDef (fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j) = 1 := ConvexMeasureNs388.suppSumDef j
    rw [e1, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) matrix_eq_lem_630 2

end ProjectiveVarieties.CoreArithmeticNs3214
