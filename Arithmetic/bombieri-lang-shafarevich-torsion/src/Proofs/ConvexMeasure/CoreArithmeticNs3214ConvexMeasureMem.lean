import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.ConvexMeasure.ConvexMeasureNs1752DiffDerivEq

namespace ProjectiveVarieties.CoreArithmeticNs3214
open Filter Topology Complex MeasureTheory
open scoped ContDiff

theorem convex_measure_mem_lem_188 : PolynomialRingsNs32 → IsDetNormIntegralEqZeroPred := by
  intro C n V _ _ _ G Z K Ω h_step_hyp_61992
  have ev : ∀ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → ∀ y ∈ c.target, G.rep (fun x => Ω x • G.top) c =ᶠ[𝓝 y] fun z => detDef_4 Ω c z • G.top :=
    fun c h y m => (c.open_target.eventually_mem m).mono fun z q => ((C.MatrixLinearNs238 n V G Z).2.2.1 c h z q).2.2.2.2.2.2.2.2 Ω
  have matrix_linear_le_lem_2338 : IsConvexMeasureEventuallyPred26 (G.rep fun x => Ω x • G.top) := (C.D2 n V G Z).2.1 _ fun x => by
    obtain ⟨c, h, m, a⟩ := h_step_hyp_61992 x
    obtain ⟨O, hO, h_step_hyp_61580, h_mem_hyp_4180⟩ := eventually_nhds_iff.1 a
    exact ⟨c, ((C.D1 n Z).1 c h).1, m, ConvexMeasureNs1752.diff_deriv_eq_lem ((C.PolynomialRingsNs498 _ _ _ O h_step_hyp_61580 fun z q => (hO z q).differentiableWithinAt).contDiffAt (h_step_hyp_61580.mem_nhds h_mem_hyp_4180))
      (ev c h _ (c.map_source m))⟩
  have op := C.CoreArithmeticNs2762 n V G Z K
  have e1 : K.ι (K.top Ω) = fun x => Ω x • G.top := op.2.2.1 _ matrix_linear_le_lem_2338
  have loc : ∀ x : Z.M, G.sumDef_238 (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 ∧
      G.matrixLinearDef_544 (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 := fun x => by
    have h := ((C.MatrixLinearNs1558 n Z _ _ x (Z.artin_galois_prop_lem_1672 x) (Z.artin_galois_prop_lem_1672 x) (mem_chart_source _ x) (mem_chart_source _ x)).2.2.1 Ω h_step_hyp_61992).self_of_nhds
    have e := ev _ (Z.artin_galois_prop_lem_1672 x) _ (mem_chart_target _ x)
    refine ⟨Finset.sum_eq_zero fun j _ => ?_, Finset.sum_eq_zero fun j _ => ?_⟩
    · rw [core_arithmetic_eq_zero_lem_70, ConvexMeasureNs1752.deriv_eq_lem_6 h e, ConvexMeasureNs1752.deriv_eq_lem_6 h e, smul_smul, ← sub_smul, smul_smul, map_smul, ((C.ArtinGaloisNs2546 n V G).2.2.2.2.2.2.2.2.2.2.1 j).1, smul_zero]
    · rw [polynomialRingsDef_2, ConvexMeasureNs1752.sumDef h e, smul_zero, map_zero]
  have coreArithmeticDef_1746 := fun x => (C.ArtinGaloisNs678 n V G _ (Z.pos x)).2.2.2.2.2.2.1
  refine ⟨e1, K.inj ?_, K.inj ?_, K.inj (funext fun x => ?_), ConvexMeasureNs1752.norm_integral_eq_of_measurable_lem ((K.inner _ _).trans (integral_congr_ae (.of_forall fun x => ?_)))⟩
  · rw [K.d_eq, e1, map_zero]
    exact funext fun x => (congrArg₂ (· + ·) (loc x).1 (loc x).2).trans (add_zero _)
  · rw [map_zero]
    refine funext fun x => ((C.D2 n V G Z).1 _ x).1.symm.trans ((op.2.2.2.2.2.2.2.2 _ _ (Z.artin_galois_prop_lem_1672 x) _ (mem_chart_target _ x)).1.trans ?_)
    rw [e1]
    exact (loc x).2
  · refine (op.2.2.2.2.2.1 _ x).trans ?_
    rw [map_smul K.ι, e1]
    exact (map_smul _ _ _).trans ((congrArg (Ω x • ·) (coreArithmeticDef_1746 x)).trans (smul_comm _ _ _))
  · obtain ⟨ρ, hρ⟩ := ConvexMeasureNs1752.rho V
    have s := ((C.A1 _ n (G.T (Z.g x))).2.2.2 V ρ 0 G.top (Nat.zero_le _) (by rw [hρ, coreArithmeticDef_1746 x]; simp [coreArithmeticDef_22])).2
    rw [hρ, pow_zero, one_smul] at s
    have s' : G.σ (Z.g x) (Ω x • G.top) = Ω x • G.top := (map_smul _ _ _).trans (congrArg (Ω x • ·) s)
    rw [e1]
    exact (congrArg₂ (fun a b => G.q (Ω x • G.top) a / b) s' ((C.MatrixLinearNs1222 n).2.1 _ (Z.pos x)).2.1).trans (ConvexMeasureNs1752.cont_measurable_norm_eq_lem G.q G.convex_measure_eq_lem_2000 _ _)

end ProjectiveVarieties.CoreArithmeticNs3214
