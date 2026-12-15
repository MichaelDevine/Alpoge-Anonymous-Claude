import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.CoreArithmetic.CoreArithmeticNs2762CoreArithmeticEq

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_16240 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureExistsPred98 → IsConvexMeasureExistsPred86 → IsCompactExistsPred2 → IsSumIffPred8 → IsContCompactNormExistsPred → IsPolyExistsPred8 := by
  intro L D1 D2 MatrixLinearNs238 _ CoreArithmeticNs3264 ConvexMeasureNs358 n V _ _ _ G Z K
  obtain ⟨-, r2, matrix_linear_le_lem_238, -⟩ := D2 n V G Z
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, -⟩ := MatrixLinearNs238 n V G Z
  have hs : ∀ x : Z.M, IsDetLtPred (chartAt (E n) x) := fun x => ((D1 n Z).1 _ (Z.artin_galois_prop_lem_1672 x)).1
  have matrix_linear_le_lem_2338 : ∀ s, IsConvexMeasureEventuallyPred26 (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have matrix_linear_le_lem_2040 : ∀ a, IsConvexMeasureEventuallyPred26 (G.convexMeasureDef_672 a) → K.IsCoreArithmeticPropPred12 (K.polynomial_rings_le_of_nat_deg_lem a) a := fun a h => by
    obtain ⟨ε, e0, b⟩ := CoreArithmeticNs2762.matrix_linear_exists_lem_198 (f := fun u : Z.M → V => norm_integral_eq_of_measurable_lem G Z fun x => a x (u x)) (g := norm_integral_eq_of_measurable_lem G Z) (fun _ _ => Real.sqrt_nonneg _) fun x₀ => by
      obtain ⟨A, m, s, k⟩ := local_compact_nhds (chart_target_mem_nhds (E n) x₀)
      obtain ⟨C, C0, hC⟩ := (CoreArithmeticNs3264 n V G Z).2 _ A (hs x₀) k s
      obtain ⟨B, hB⟩ := k.exists_bound_of_continuousOn (f := G.convexMeasureDef_672 a (chartAt (E n) x₀)) fun y w =>
        (((t2 _ (hs x₀) y (s w)).1 a).1 h).continuousAt.continuousWithinAt
      refine ⟨C * (B * C), ?_⟩
      filter_upwards [chart_source_mem_nhds (E n) x₀, ((chartAt (E n) x₀).continuousAt (mem_chart_source _ x₀)).preimage_mem_nhds m] with x w v u
      have h1 := ((hC _ v).1 fun x => a x (u x)).2
      have h2 := ((hC _ v).1 u).1
      rw [(chartAt (E n) x₀).left_inv w] at h1 h2
      rw [((t2 _ (hs x₀) _ (s v)).1 a).2.1 u] at h1
      rw [mul_assoc, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hB _ v) h2) C0.le)
    exact CoreArithmeticNs2762.core_arithmetic_eq_lem_24988 (CoreArithmeticNs2762.mk (fun s => r2 _ (CoreArithmeticNs2762.ev (fun c y => G.convexMeasureDef_672 a c y (G.rep (K.ι s) c y)) hs fun c w y m =>
      ⟨CoreArithmeticNs2762.matrix_linear_exists_lem_20 (((t2 c w y m).1 a).1 h) ((matrix_linear_le_lem_238 _ (matrix_linear_le_lem_2338 s)).2 c w y m).1, ((t2 c w y m).1 a).2.1 _⟩)) fun s s' e => (ConvexMeasureNs358 n V G Z K).2.1 s s' ε e0 fun x => by rw [e]; exact b _ x)
  have convexMeasureDef_132 := matrix_linear_lt_lem_352 (fun _ => G.N) (by simp)
  have polynomialRingsDef_94 := matrix_linear_lt_lem_352 (fun x => G.L (Z.g x)) (by simp)
  have h_eq_hyp_970 := matrix_linear_lt_lem_352 (fun x => G.Λ (Z.g x)) (by simp)
  have coreArithmeticDef_1432 : K.IsCoreArithmeticPropPred12 K.P.N fun _ => G.N := matrix_linear_le_lem_2040 _ convexMeasureDef_132
  have sum_mem_lem_1264 : K.IsCoreArithmeticPropPred12 K.P.T fun x => G.T (Z.g x) := CoreArithmeticNs2762.add coreArithmeticDef_1432 (CoreArithmeticNs2762.smul I (CoreArithmeticNs2762.core_arithmetic_prop_lem_12 (matrix_linear_le_lem_2040 _ polynomialRingsDef_94) (matrix_linear_le_lem_2040 _ h_eq_hyp_970)))
  have h_eq_hyp_8204 : K.IsCoreArithmeticPropPred12 K.P.σ fun x => G.σ (Z.g x) := CoreArithmeticNs2762.IsAbsPropPred6 sum_mem_lem_1264
  refine ⟨matrix_linear_le_lem_2040, fun X a h => CoreArithmeticNs2762.matrix_linear_eq_of_mvpoly_poly_lem_8 (CoreArithmeticNs2762.core_arithmetic_eq_lem_24988 ⟨X, h⟩) h, fun u h => ?_, fun y m => ?_, h_eq_hyp_8204, sum_mem_lem_1264, fun X a f => CoreArithmeticNs2762.mvpoly_poly_supp_le_lem_98 f, fun s s' => ?_, fun c s w y m => ?_⟩
  · rw [ArtinGaloisNs80.sum_eq_lem_32, dif_pos ((K.range u).2 h)]
    exact ((K.range u).2 h).choose_spec
  · induction m using Algebra.adjoin_induction with
    | mem y m =>
      rcases m with rfl | rfl | rfl
      exacts [⟨_, convexMeasureDef_132, coreArithmeticDef_1432⟩, ⟨_, polynomialRingsDef_94, matrix_linear_le_lem_2040 _ polynomialRingsDef_94⟩, ⟨_, h_eq_hyp_970, matrix_linear_le_lem_2040 _ h_eq_hyp_970⟩]
    | algebraMap r => exact ⟨_, t1 _ (CoreArithmeticNs2762.ev (fun _ _ => r • 1) hs fun c w y m => ⟨contDiffAt_const, by rw [CoreArithmeticNs2762.diff_eq_lem_124, (t2 c w y m).2.1]⟩), CoreArithmeticNs2762.IsAbelianHeightsLePred24 r⟩
    | add x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := v
      exact ⟨_, t1 _ (CoreArithmeticNs2762.ev (fun c y => G.convexMeasureDef_672 a c y + G.convexMeasureDef_672 b c y) hs fun c w y m => ⟨(((t2 c w y m).1 a).1 a1).add (((t2 c w y m).1 b).1 mvpoly_poly_eq_lem_1986), CoreArithmeticNs2762.core_arithmetic_eq_lem_13084 c y⟩), CoreArithmeticNs2762.add a2 polynomial_rings_eq_lem_4406⟩
    | mul x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := v
      exact ⟨_, t1 _ (CoreArithmeticNs2762.ev (fun c y => G.convexMeasureDef_672 a c y * G.convexMeasureDef_672 b c y) hs fun c w y m =>
        ⟨CoreArithmeticNs2762.matrix_det_eq_zero_lem_2 (((t2 c w y m).1 a).1 a1) (((t2 c w y m).1 b).1 mvpoly_poly_eq_lem_1986), ((t2 c w y m).1 a).2.2 b⟩), CoreArithmeticNs2762.mul a2 polynomial_rings_eq_lem_4406⟩
  · refine (K.inner s _).trans (congrArg _ (funext fun x => ?_))
    rw [h_eq_hyp_8204 s' x]
    exact congrArg (fun v => G.q (K.ι s x) v / _) (DFunLike.congr_fun ((L.A1 _ n (G.T (Z.g x))).2.2.1 (L.CoreArithmeticNs2394 n V G _ (Z.pos x)).1).2.2.2.2.1 (K.ι s' x))
  · have w' := ((D1 n Z).1 c w).1
    have d : ∀ t, G.rep (K.ι (K.d t)) c y = G.IsConvexMeasureEqPred148 (G.rep (K.ι t) c) y := fun t => by rw [K.d_eq, ((matrix_linear_le_lem_238 _ (matrix_linear_le_lem_2338 t)).2 c w' y m).2]
    have e : ∀ t, ∀ z ∈ c.target, G.rep (K.ι (K.P.N t)) c z = G.N (G.rep (K.ι t) c z) := fun t z k => by
      rw [funext (coreArithmeticDef_1432 t), ((t2 c w' z k).1 fun _ => G.N).2.1, (matrix_linear_le_lem_2088 c w z k).2.2.1]
    refine CoreArithmeticNs2762.det_eq_lem_278 c s y (d s) ?_
    rw [e _ y m, d, d]
    exact CoreArithmeticNs2762.polynomial_rings_dvd_of_mvpoly_poly_lem (fun j => ((L.ArtinGaloisNs2546 n V G).2.2.2.2.2.2.1 j).imp id And.left) (((matrix_linear_le_lem_238 _ (matrix_linear_le_lem_2338 s)).2 c w' y m).1.differentiableAt (by simp))
      (mem_of_superset (c.open_target.mem_nhds m) (e s))

end ProjectiveVarieties.CoreArithmeticNs3214
