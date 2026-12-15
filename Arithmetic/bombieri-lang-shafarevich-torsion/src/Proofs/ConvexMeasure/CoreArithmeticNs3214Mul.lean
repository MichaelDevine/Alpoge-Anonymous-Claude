import Proofs.ConvexMeasure.CoreArithmeticNs3214ComplexAnalyticNs64

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace ConvexMeasureNs532
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ConvexMeasureNs1070 n V} {Z : MatrixLinearNs2890 n} {K : ArtinGaloisNs80 G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem mul (h : K.IsCoreArithmeticPropPred12 X a) (h' : K.IsCoreArithmeticPropPred12 Y b) : K.IsCoreArithmeticPropPred12 (X * Y) fun x => a x * b x := fun s x =>
  (h _ x).trans (congrArg (a x) (h' s x))
theorem core_arithmetic_prop_lem_12 (h : K.IsCoreArithmeticPropPred12 X a) (h' : K.IsCoreArithmeticPropPred12 Y b) : K.IsCoreArithmeticPropPred12 (X - Y) fun x => a x - b x := fun s x => by
  rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, h, h']; rfl
theorem smul (c : ℂ) (h : K.IsCoreArithmeticPropPred12 X a) : K.IsCoreArithmeticPropPred12 (c • X) fun x => c • a x := fun s x => by
  rw [ContinuousLinearMap.smul_apply, map_smul, Pi.smul_apply, h]; rfl
theorem mvpoly_poly_eq_lem_20 : K.IsCoreArithmeticPropPred12 0 fun _ => 0 := fun s x => by simp
theorem pow (h : K.IsCoreArithmeticPropPred12 X a) (m : ℕ) : K.IsCoreArithmeticPropPred12 (X ^ m) fun x => a x ^ m := by
  induction m with
  | zero => exact fun s x => by simp
  | succ m ih => simpa only [pow_succ] using mul ih h
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (h : K.IsCoreArithmeticPropPred12 X a) (h' : K.IsCoreArithmeticPropPred12 Y b) (e : ∀ x, a x = b x) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => by rw [h, h', e])
theorem witt_subspace_exists_lem_2 [FiniteDimensional ℂ V] {T : V →L[ℂ] V} (h : IsNilpotent T) : T ^ Module.finrank ℂ V = 0 := by
  obtain ⟨m, hm⟩ := h
  ext v
  have h1 : ∀ k : ℕ, ((T : Module.End ℂ V) ^ k) v = (T ^ k) v := fun k => by
    rw [Module.End.pow_apply, ContinuousLinearMap.coe_pow']; rfl
  have := Module.End.ker_pow_le_ker_pow_finrank (T : Module.End ℂ V) m (show v ∈ _ by rw [LinearMap.mem_ker, h1, hm]; rfl)
  rwa [LinearMap.mem_ker, h1] at this
theorem deriv_eq_lem_776 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.sumDef_238 f y = G.sumDef_238 f' y := by
  simp only [ConvexMeasureNs1070.sumDef_238, core_arithmetic_eq_zero_lem_70, h.fderiv_eq]
theorem deriv_eq_lem_580 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.matrixLinearDef_544 f y = G.matrixLinearDef_544 f' y := by
  simp only [ConvexMeasureNs1070.matrixLinearDef_544, polynomialRingsDef_2, h.fderiv_eq]
theorem deriv_exists_lem_14 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.IsConvexMeasureEqPred148 f y = G.IsConvexMeasureEqPred148 f' y := by
  rw [ConvexMeasureNs1070.IsConvexMeasureEqPred148, deriv_eq_lem_776 h, deriv_eq_lem_580 h]; rfl
theorem convex_measure_eq_lem_1202 (s s' : K.S) (c : ComplexAnalyticNs64 n Z.M) (y : E n) : G.rep (K.ι (s - s')) c y = G.rep (K.ι s) c y - G.rep (K.ι s') c y := by
  simp only [ConvexMeasureNs1070.rep, map_sub, Pi.sub_apply]

theorem matrix_linear_prop_of_matrix_lem [FiniteDimensional ℂ V] (ArtinGaloisNs2546 : IsSumEqZeroPred20) (ArtinGaloisNs678 : IsDetNeZeroPred2) (CoreArithmeticNs2394 : IsConvexMeasureNeZeroPred8) (CoreArithmeticNs3744 : IsConvexMeasureEqZeroPred2)
    (hN : K.IsCoreArithmeticPropPred12 K.P.N fun _ => G.N) (hh : K.IsCoreArithmeticPropPred12 K.P.h fun _ => G.h) (hL : K.IsCoreArithmeticPropPred12 K.P.L fun x => G.L (Z.g x))
    (hΛ : K.IsCoreArithmeticPropPred12 K.P.Λ fun x => G.Λ (Z.g x)) (hgr : IsTensorLiouvilleEqZeroPred2 K.P.n K.P.T) (hst : ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v))
    (hloc : ∀ x, ∃ c : ComplexAnalyticNs64 n Z.M, (∀ s s', G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x) → K.ι s x = K.ι s' x) ∧
      (∀ᶠ y in 𝓝 (c x), ∀ s, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.IsConvexMeasureEqPred148 (G.rep (K.ι s) c) y ∧
        G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) ∧ G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) ∧
        G.rep (K.ι (K.P.L s)) c y = G.L (convexMeasureDef_610 Z.g c y) (G.rep (K.ι s) c y)) ∧
      ∀ f : E n → V, ContDiffAt ℝ ∞ f (c x) →
        G.IsConvexMeasureEqPred148 (fun z => G.L (convexMeasureDef_610 Z.g c z) (f z)) (c x) = G.L (convexMeasureDef_610 Z.g c (c x)) (G.IsConvexMeasureEqPred148 f (c x))) : K.P.SchemesCurvesNs918 := by
  have core_arithmetic_le_lem_2090 := fun x => ArtinGaloisNs678 n V G (Z.g x) (Z.pos x)
  have core_arithmetic_le_lem_6338 := fun x => CoreArithmeticNs2394 n V G (Z.g x) (Z.pos x)
  have h_step_hyp_17726 : G.IsConvexMeasureEqPred38 G.N G.N := (ArtinGaloisNs2546 n V G).2.2.2.2.2.2.2.1
  refine ⟨⟨matrix_linear_eq_of_mvpoly_poly_lem_8 (core_arithmetic_prop_lem_12 (mul hL hΛ) (mul hΛ hL)) hh fun x => (core_arithmetic_le_lem_2090 x).1.prop_fld_2216,
      matrix_linear_eq_of_mvpoly_poly_lem_8 (core_arithmetic_prop_lem_12 (mul hh hL) (mul hL hh)) (smul _ hL) fun x => (core_arithmetic_le_lem_2090 x).1.hL,
      matrix_linear_eq_of_mvpoly_poly_lem_8 (core_arithmetic_prop_lem_12 (mul hh hΛ) (mul hΛ hh)) (smul _ hΛ) fun x => (core_arithmetic_le_lem_2090 x).1.hΛ,
      _, matrix_linear_eq_of_mvpoly_poly_lem_8 (pow hΛ _) mvpoly_poly_eq_lem_20 fun x => witt_subspace_exists_lem_2 (core_arithmetic_le_lem_2090 x).1.nil⟩,
    matrix_linear_eq_of_mvpoly_poly_lem_8 (mul hN hL) (mul hL hN) fun x => (core_arithmetic_le_lem_2090 x).2.1, matrix_linear_eq_of_mvpoly_poly_lem_8 (mul hN hΛ) (mul hΛ hN) fun x => (core_arithmetic_le_lem_2090 x).2.2.1, hgr,
    fun u v => ?_, fun u v => ?_, ?_, ?_, ?_, ?_, hst⟩
  · change ⟪K.P.N u, v⟫_ℂ = ⟪u, K.P.N v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hN, hN, h_step_hyp_17726]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (core_arithmetic_le_lem_6338 x).2.2.2.2.eq _)
  · change ⟪K.P.L u, v⟫_ℂ = ⟪u, K.P.Λ v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hL, hΛ, (core_arithmetic_le_lem_2090 x).2.2.2.2.1]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (core_arithmetic_le_lem_6338 x).2.2.2.1 _).symm
  all_goals
    refine LinearMap.ext fun s => K.inj (funext fun x => ?_)
    obtain ⟨c, h1, h2, h3⟩ := hloc x
    have h0 := h2.self_of_nhds
    have e1 := CoreArithmeticNs3744 n V G _ _ (h0 s).1
    refine h1 _ _ ?_
  · change G.rep (K.ι (K.d (K.d s))) c (c x) = G.rep (K.ι 0) c (c x)
    rw [(h0 _).2.1, deriv_exists_lem_14 (h2.mono fun y hy => (hy s).2.1), e1.2.2.1]
    simp [ConvexMeasureNs1070.rep]
  · change G.rep (K.ι (K.P.L (K.d s))) c (c x) = G.rep (K.ι (K.d (K.P.L s))) c (c x)
    rw [(h0 _).2.2.2.2, (h0 _).2.1, (h0 _).2.1, deriv_exists_lem_14 (h2.mono fun y hy => (hy s).2.2.2.2), h3 _ (h0 s).1]
  · change G.rep (K.ι (K.P.h (K.d s) - K.d (K.P.h s))) c (c x) = G.rep (K.ι ((1 : ℂ) • K.d s)) c (c x)
    rw [one_smul, convex_measure_eq_lem_1202, (h0 _).2.2.2.1, (h0 _).2.1, (h0 _).2.1, deriv_exists_lem_14 (h2.mono fun y hy => (hy s).2.2.2.1)]
    exact e1.2.2.2.2.2.2.2.1
  · have hc : ∀ r, G.rep (K.ι (K.P.supp_coeff_eq_lem_16 r)) c (c x) = G.sumDef_238 (G.rep (K.ι r) c) (c x) - G.matrixLinearDef_544 (G.rep (K.ι r) c) (c x) := fun r => by
      change G.rep (K.ι (K.P.N (K.d r) - K.d (K.P.N r))) c (c x) = _
      rw [convex_measure_eq_lem_1202, (h0 _).2.2.1, (h0 _).2.1, (h0 _).2.1, deriv_exists_lem_14 (h2.mono fun y hy => (hy r).2.2.1)]
      exact (CoreArithmeticNs3744 n V G _ _ (h0 r).1).2.2.2.2.1
    change G.rep (K.ι (K.P.N (K.P.supp_coeff_eq_lem_16 s) - K.P.supp_coeff_eq_lem_16 (K.P.N s))) c (c x) = G.rep (K.ι (K.d s)) c (c x)
    have hn := h2.mono fun y hy => (hy s).2.2.1
    rw [convex_measure_eq_lem_1202, (h0 _).2.2.1, hc, hc, deriv_eq_lem_776 hn, deriv_eq_lem_580 hn, (h0 _).2.1, map_sub, sub_sub_sub_comm, e1.2.2.2.2.2.1,
      e1.2.2.2.2.2.2.1, sub_neg_eq_add]
    rfl
end ConvexMeasureNs532
end ProjectiveVarieties.CoreArithmeticNs3214
