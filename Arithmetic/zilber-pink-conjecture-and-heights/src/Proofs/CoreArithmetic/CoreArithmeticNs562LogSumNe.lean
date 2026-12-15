module
public import Proofs.CoreArithmetic.CoreArithmeticNs562Lam

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.CoreArithmeticNs562
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem log_sum_ne_zero_lem {j : ℕ} (hj : j < G.N) : ∃ g : convexMeasureDef_312,
    (∀ k < G.n, convex_measure_eq_lem_1760 g (G.X k) = fun ω => coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω))) ∧ convex_measure_eq_lem_1760 g G.Z = G.MatrixLinearNs332 j := by
  classical
  let MatrixLinearNs312 : towerBound → ((k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) := fun ω k => G.X k ω
  let W : towerBound → convexMeasureDef_696 D G.PolynomialRingsNs134 × convexMeasureDef_696 D G.B₀ := fun ω => (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω)
  obtain ⟨h_step_hyp_11428, h_log_hyp_24, hI⟩ := convex_measure_iff_lem_102.mp G.deriv_norm_eventually_lem
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_12580, -⟩ := convex_measure_iff_lem_102.mp h_log_hyp_24
  obtain ⟨-, hCs, -⟩ := convex_measure_iff_lem_102.mp h_step_hyp_12580
  have hW : MatrixLinearNs1134 W :=
    ((convex_measure_iff_lem_316 (E := fun i : Fin G.N => fun ω => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω))).mp hCs).1 ⟨j, hj⟩
  have hXZ : Indep MatrixLinearNs312 G.Z :=
    hI.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) fun ω ω' h => congrArg Prod.fst h
  have h_le_hyp_4652 : Indep MatrixLinearNs312 W :=
    hI.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) fun ω ω' h => congrArg (fun p => p.2.2 ⟨j, hj⟩) h
  have hV : MatrixLinearNs1134 fun ω => (MatrixLinearNs312 ω, G.Z ω) := convex_measure_iff_lem_102.mpr ⟨h_step_hyp_11428, IsConvexMeasureExistsPred82, hXZ⟩
  obtain ⟨hS, hSI⟩ := Indep.wittSubspaceDef_454 h_step_hyp_11428 h_le_hyp_4652 fun w : convexMeasureDef_696 D G.PolynomialRingsNs134 × convexMeasureDef_696 D G.B₀ =>
    Equiv.addRight (fun k : Fin G.n => zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b w.1))
  have hZc : MatrixLinearNs1134 (G.MatrixLinearNs332 j) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hW
  have h_le_hyp_5150 := hSI.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
    (show IsConvexMeasureEqPred184 (G.MatrixLinearNs332 j) W from fun ω ω' h => congrArg Prod.snd h)
  have hV' := convex_measure_iff_lem_102.mpr ⟨hS, hZc, h_le_hyp_5150⟩
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

end AnalyticZeroFree.Field.CoreArithmeticNs562
