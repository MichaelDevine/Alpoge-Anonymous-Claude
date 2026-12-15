import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.ConvexMeasure.CoreArithmeticNs3214Mul

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem convex_measure_eq_lem_1994 : PolynomialRingsNs32 → IsConvexMeasureEqPred74 → IsConvexMeasureEqPred146 := by
  intro C St n V _ _ _ G Z K
  obtain ⟨matrix_linear_le_lem_2040, -, -, -, -, h_eq_hyp_8022, h_step_hyp_18344, -⟩ := C.CoreArithmeticNs2762 n V G Z K
  obtain ⟨-, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, -⟩ := C.MatrixLinearNs238 n V G Z
  obtain ⟨r1, -, matrix_linear_le_lem_238, -⟩ := C.D2 n V G Z
  have hN : K.IsCoreArithmeticPropPred12 K.P.N fun _ => G.N := matrix_linear_le_lem_2040 _ (matrix_linear_lt_lem_352 _ (by simp))
  have hh : K.IsCoreArithmeticPropPred12 K.P.h fun _ => G.h := matrix_linear_le_lem_2040 _ (matrix_linear_lt_lem_352 _ (by simp))
  have hL : K.IsCoreArithmeticPropPred12 K.P.L fun x => G.L (Z.g x) := matrix_linear_le_lem_2040 _ (matrix_linear_lt_lem_352 _ (by simp))
  have hΛ : K.IsCoreArithmeticPropPred12 K.P.Λ fun x => G.Λ (Z.g x) := matrix_linear_le_lem_2040 _ (matrix_linear_lt_lem_352 _ (by simp))
  refine ConvexMeasureNs532.matrix_linear_prop_of_matrix_lem C.ArtinGaloisNs2546 C.ArtinGaloisNs678 C.CoreArithmeticNs2394 C.CoreArithmeticNs3744 hN hh hL hΛ
    (ConvexMeasureNs532.matrix_linear_eq_of_mvpoly_poly_lem_8 (h_step_hyp_18344 _ _ _ h_eq_hyp_8022) ConvexMeasureNs532.mvpoly_poly_eq_lem_20 fun x => (C.CoreArithmeticNs2394 n V G _ (Z.pos x)).1) (St n V G Z K) fun x => ?_
  obtain ⟨c, θ, hc, hx, hp⟩ := Z.tensorLiouvilleDef_76 x
  have hs := ((C.D1 n Z).1 c hc).1
  refine ⟨c, fun s s' e => ?_, ?_, fun f hf => ((((C.E8 n V G).1 _ θ _ hp).self_of_nhds).2 f hf).2⟩
  · exact ((r1 (K.ι s) x).2 c hs hx).1.trans ((congrArg _ e).trans ((r1 (K.ι s') x).2 c hs hx).1.symm)
  · filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy s
    have a1 := (matrix_linear_le_lem_238 _ ((K.range _).1 ⟨s, rfl⟩)).2 c hs y hy
    have a2 : ∀ X a, K.IsCoreArithmeticPropPred12 X a → G.rep (K.ι (X s)) c y = G.convexMeasureDef_672 a c y (G.rep (K.ι s) c y) := fun X a h => by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
      exact ((t2 c hs y hy).1 a).2.1 _
    refine ⟨a1.1, by rw [K.d_eq]; exact a1.2, ?_, ?_, ?_⟩
    · rw [a2 _ _ hN, (matrix_linear_le_lem_2088 c hc y hy).2.2.1]
    · rw [a2 _ _ hh, (t2 c hs y hy).2.2.1]
    · rw [a2 _ _ hL, (matrix_linear_le_lem_2088 c hc y hy).2.2.2.1]

end ProjectiveVarieties.CoreArithmeticNs3214
