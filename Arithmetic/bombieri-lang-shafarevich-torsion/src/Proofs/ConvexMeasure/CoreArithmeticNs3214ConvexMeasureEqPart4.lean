import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.CoreArithmetic.CoreArithmeticNs124CoreArithmeticEq

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem convex_measure_eq_lem_6496 : PolynomialRingsNs32 → IsConvexMeasureEqPred228 := by
  intro C n V _ _ _ G Z K μ hμ
  obtain ⟨matrix_linear_le_lem_2040, -, -, -, -, -, -, convex_measure_prop_of_zmod_lem_244, IsNormAbsLtPred⟩ := C.CoreArithmeticNs2762 n V G Z K
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, -⟩ := C.MatrixLinearNs238 n V G Z
  obtain ⟨r1, -, matrix_linear_le_lem_238, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, coreArithmeticDef_2204⟩ := C.ArtinGaloisNs2546 n V G
  have matrix_linear_le_lem_2338 : ∀ {c : ComplexAnalyticNs64 n Z.M}, IsDiffMemPred c → IsDetLtPred c := fun h => ((C.D1 n Z).1 _ h).1
  have tg : ∀ {c : ComplexAnalyticNs64 n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} h => c.open_target.mem_nhds (c.map_source h)
  have ev : ∀ {c W x}, ConvexMeasureNs16 μ c W x → ∀ᶠ y in 𝓝 (c x), G.convexMeasureDef_672 (fun x => G.sumDef_80 (μ x)) c y = G.sumDef_80 (fderiv ℝ W y) ∧ G.convexMeasureDef_672 (fun x => G.sumDef_116 (μ x)) c y = G.sumDef_116 (fderiv ℝ W y) :=
    fun {c _ _} h => ((tg h.2.1).and h.2.2).mono fun y q => ⟨((matrix_linear_le_lem_2088 c h.1 y q.1).2.2.2.2.2.2.1 μ).1.trans (CoreArithmeticNs124.core_arithmetic_eq_lem_9230 G q.2.2).1,
      ((matrix_linear_le_lem_2088 c h.1 y q.1).2.2.2.2.2.2.1 μ).2.trans (CoreArithmeticNs124.core_arithmetic_eq_lem_9230 G q.2.2).2⟩
  have a1 : ∀ s x, K.ι (K.sumDef_80 μ s) x = G.sumDef_80 (μ x) (K.ι s x) := matrix_linear_le_lem_2040 _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, matrix_linear_le_lem_2338 h.1, h.2.1, ((CoreArithmeticNs124.core_arithmetic_eq_lem_3490 G).contDiffAt.comp _ (CoreArithmeticNs124.deriv_eq_lem_6 h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.1)⟩)
  have a2 : ∀ s x, K.ι (K.sumDef_116 μ s) x = G.sumDef_116 (μ x) (K.ι s x) := matrix_linear_le_lem_2040 _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, matrix_linear_le_lem_2338 h.1, h.2.1, ((CoreArithmeticNs124.core_arithmetic_eq_lem_25632 G).contDiffAt.comp _ (CoreArithmeticNs124.deriv_eq_lem_6 h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.2)⟩)
  have coreArithmeticDef_1432 : ∀ s x, K.ι (K.P.N s) x = G.N (K.ι s x) := matrix_linear_le_lem_2040 _ (matrix_linear_lt_lem_352 _ List.mem_cons_self)
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (matrix_linear_le_lem_2338 hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (matrix_linear_le_lem_2338 hc) hx).1.symm))
  have act : ∀ {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V}, (∀ s x, K.ι (X s) x = a x (K.ι s x)) → ∀ s (c : ComplexAnalyticNs64 n Z.M), IsDiffMemPred c → ∀ y ∈ c.target,
      G.rep (K.ι (X s)) c y = G.convexMeasureDef_672 a c y (G.rep (K.ι s) c y) := fun {X a} h s c hc y hy => by
    rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
    exact ((t2 c (matrix_linear_le_lem_2338 hc) y hy).1 a).2.1 _
  have e1 := fun s (c : ComplexAnalyticNs64 n Z.M) (hc : IsDiffMemPred c) y (hy : y ∈ c.target) =>
    (C.CoreArithmeticNs3744 n V G _ y ((matrix_linear_le_lem_238 _ ((K.range _).1 ⟨s, rfl⟩)).2 c (matrix_linear_le_lem_2338 hc) y hy).1).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨a1, a2, LinearMap.ext fun s => ext _ _ fun x => ?_, ContinuousLinearMap.ext fun s => K.inj (funext fun x => ?_), fun u v => ?_, ?_⟩
  · obtain ⟨c, W, h⟩ := hμ x
    have m := c.map_source h.2.1
    refine ⟨c, h.1, h.2.1, ?_⟩
    show G.rep (K.ι (K.sumDef_80 μ (K.P.IsPolynomialRingsExistsPred102 s))) c (c x) = G.rep (K.ι (K.P.IsPolynomialRingsExistsPred102 (K.sumDef_80 μ s))) c (c x)
    rw [act (a := fun x => G.sumDef_80 (μ x)) a1 _ c h.1 _ m, (IsNormAbsLtPred c _ h.1 _ m).1, (IsNormAbsLtPred c _ h.1 _ m).1, (ev h).self_of_nhds.1, ← (e1 s c h.1 _ m W h.2.2.self_of_nhds.1).2]
    exact CoreArithmeticNs124.deriv_eq_lem_580 G (((tg h.2.1).and (ev h)).mono fun y q => by rw [act (a := fun x => G.sumDef_80 (μ x)) a1 s c h.1 y q.1, q.2.1])
  · show K.ι (K.P.N (K.sumDef_80 μ s) - K.sumDef_80 μ (K.P.N s)) x = K.ι ((-2 : ℂ) • K.sumDef_80 μ s) x
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, coreArithmeticDef_1432, a1, a1, coreArithmeticDef_1432]
    exact DFunLike.congr_fun (coreArithmeticDef_2204 (μ x)).1 (K.ι s x)
  · rw [convex_measure_prop_of_zmod_lem_244, convex_measure_prop_of_zmod_lem_244]
    exact congrArg (integral K.μ) (funext fun x => by rw [a1, a2, (coreArithmeticDef_2204 (μ x)).2.1 _ _])
  rintro ⟨w, hw⟩
  have core_arithmetic_iff_lem_206 := fun (c : ComplexAnalyticNs64 n Z.M) (hc : IsDiffMemPred c) y (hy : y ∈ c.target) => (matrix_linear_le_lem_2088 c hc y hy).2.2.2.2.2.2.2.1 w
  have a3 : ∀ s x, K.ι (K.polynomial_rings_le_of_nat_deg_lem (fun x => G.core_arithmetic_iff_lem_206 (w x)) s) x = G.core_arithmetic_iff_lem_206 (w x) (K.ι s x) := matrix_linear_le_lem_2040 _ (t1 _ fun x => by
    obtain ⟨c, h⟩ := hw x
    exact ⟨c, matrix_linear_le_lem_2338 h.1, h.2.1, ((CoreArithmeticNs124.deriv_eq_lem_28 G).contDiffAt.comp _ h.2.2.self_of_nhds.1).congr_of_eventuallyEq ((tg h.2.1).mono (core_arithmetic_iff_lem_206 c h.1))⟩)
  refine ⟨K.polynomial_rings_le_of_nat_deg_lem fun x => G.core_arithmetic_iff_lem_206 (w x), LinearMap.ext fun s => ext _ _ fun x => ?_⟩
  generalize K.polynomial_rings_le_of_nat_deg_lem (fun x => G.core_arithmetic_iff_lem_206 (w x)) = Y at a3 ⊢
  obtain ⟨c, h⟩ := hw x
  have m := c.map_source h.2.1
  refine ⟨c, h.1, h.2.1, ?_⟩
  show G.rep (K.ι (K.sumDef_80 μ s)) c (c x) = G.rep (K.ι (K.P.IsPolynomialRingsExistsPred102 (Y s) + Y (K.P.IsPolynomialRingsExistsPred102 s))) c (c x)
  have ad : ∀ u v : Z.M → V, G.rep (u + v) c (c x) = G.rep u c (c x) + G.rep v c (c x) := fun u v => map_add _ _ _
  rw [map_add, ad, act (a := fun x => G.sumDef_80 (μ x)) a1 _ c h.1 _ m, act (a := fun x => G.core_arithmetic_iff_lem_206 (w x)) a3 _ c h.1 _ m, (IsNormAbsLtPred c _ h.1 _ m).1, (IsNormAbsLtPred c _ h.1 _ m).1, (ev h).self_of_nhds.1,
    core_arithmetic_iff_lem_206 c h.1 _ m, ← (e1 s c h.1 _ m _ h.2.2.self_of_nhds.1).1]
  exact congrArg (· + _) (CoreArithmeticNs124.deriv_eq_lem_580 G ((tg h.2.1).mono fun y q => by rw [act (a := fun x => G.core_arithmetic_iff_lem_206 (w x)) a3 s c h.1 y q, core_arithmetic_iff_lem_206 c h.1 y q]))
end ProjectiveVarieties.CoreArithmeticNs3214
