import Proofs.ConvexMeasure.ConvexMeasureNs174ConvexMeasureEq
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214
open ConvexMeasureNs174

theorem matrix_linear_prop_lem_1628 (H : CoreArithmeticNs2628) (MatrixLinearNs352 : IsConvexMeasureEventuallyPred18) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {G : ConvexMeasureNs1070 n V} {Z : MatrixLinearNs2890 n} (K : ArtinGaloisNs80 G Z) {r : ℕ} {b : Fin r → Completion K.S}
    (hb : K.P.IsFrame b) {μ : Z.M → E n →L[ℝ] E n} {Ω : Z.M → ℂ} (h_step_hyp_61992 : CoreArithmeticNs54 (n := n) Ω) (h0 : ∀ x, Ω x ≠ 0)
    (hm : matrixLinearDef_1188 b (K.sumDef_80 μ) *ᵥ co b (K.top Ω) = 0)
    (loc : ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, ConvexMeasureNs16 μ c W x ∧ IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, polynomialRingsDef_2 k φ y = ∑ j, W y j * convexMeasureDef_610 Z.g c y j k) :
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, IsDiffMemPred c → x ∈ c.source → ConvexMeasureNs16 μ c (convexMeasureDef_910 w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, polynomialRingsDef_2 k (f ∘ c.symm) (c x) = ∑ j, convexMeasureDef_910 w c (c x) j * convexMeasureDef_610 Z.g c (c x) j k := by
  have sumDef_80 : IsConvexMeasureExistsPred108 μ := fun x => let ⟨c, W, _, _, l, _⟩ := loc x; ⟨c, W, l⟩
  obtain ⟨ac, -, cm, -⟩ := H.K1 n V G Z K μ sumDef_80
  obtain ⟨h_step_hyp_20492, -, mvpolyPolyDef_504, -⟩ := H.ConvexMeasureNs1752 n V G Z K Ω h_step_hyp_61992
  obtain ⟨-, -, polynomial_rings_le_lem_1280, -, -, -, -, coreArithmeticDef_2596, -, mvpolyPolyProdDef_8, -⟩ := H.MatrixLinearNs1214 K.S K.P ((H.IsMvpolyPolyIdealExistsPred44 n V G Z).2 K).1 r b hb
  obtain ⟨matrix_linear_le_lem_378, -, -, -, -, -, -, -, -, -, polyPrimeDef_4, lin, -⟩ := H.ArtinGaloisNs2546 n V G
  obtain ⟨-, -, -, h_ne_zero_hyp_1878, h_step_hyp_26522, h_step_hyp_56566, h_step_hyp_9358, -⟩ := H.CombinatoricsGraphNs1000 n V G
  have core_arithmetic_iff_lem_206 := fun w => (matrix_linear_le_lem_378 0 w).2.2.2
  generalize K.top Ω = t at h_step_hyp_20492 mvpolyPolyDef_504 hm
  have h_step_hyp_56096 : ∀ x, K.ι t x = Ω x • G.top := congrFun h_step_hyp_20492
  have nb : ∀ {c : ComplexAnalyticNs64 n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} hx =>
    c.open_target.mem_nhds (c.map_source hx)
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ {c : ComplexAnalyticNs64 n Z.M}, IsDiffMemPred c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι (K.sumDef_80 μ t)) c y = G.sumDef_80 (convexMeasureDef_224 μ c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [convex_measure_eq_lem_1226 K H hc hy _ (ac t), (((H.MatrixLinearNs238 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.1 μ).1]
  have ty1 : ∀ x, card_abs_prod_le_lem n 1 (G.N - G.h) (K.ι (K.sumDef_80 μ t) x) = K.ι (K.sumDef_80 μ t) x ∧
      card_abs_prod_le_lem n 1 (G.N + G.h) (K.ι (K.sumDef_80 μ t) x) = K.ι (K.sumDef_80 μ t) x := fun x => by
    have : K.ι (K.sumDef_80 μ t) x = Ω x • G.sumDef_80 (μ x) G.top := (ac t x).trans (by rw [h_step_hyp_56096]; exact map_smul _ _ _)
    rw [this, map_smul, map_smul, (h_step_hyp_9358 _).1, (h_step_hyp_9358 _).2.1]
    exact ⟨rfl, rfl⟩
  have artin_galois_mem_of_mvpoly_poly_lem_12 : ∀ x, ∃ (c : ComplexAnalyticNs64 n Z.M) (f : E n → V), IsDiffMemPred c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.matrixLinearDef_544 f y = G.rep (K.ι (K.sumDef_80 μ t)) c y := fun x => by
    obtain ⟨c, W, hc, hx, ev⟩ := sumDef_80 x
    refine ⟨c, fun z => G.core_arithmetic_iff_lem_206 (W z) (G.rep (K.ι t) c z), hc, hx, ?_⟩
    filter_upwards [ev, nb hx] with y ⟨core_arithmetic_mem_lem_1062, convexMeasureDef_756⟩ hy
    refine ⟨convex_measure_eq_of_sum_lem_12 G core_arithmetic_iff_lem_206 core_arithmetic_mem_lem_1062 (matrix_linear_le_lem_2338 K H hc hy t), fun j => ?_, ?_⟩
    · rw [CombinatoricsGraphNs938 K H hc hy h_step_hyp_20492, map_smul, map_smul, (h_step_hyp_56566 _ j).2, smul_zero]
    · rw [deriv_eq_lem_574 K H hc hy mvpolyPolyDef_504 core_arithmetic_mem_lem_1062, mvpoly_poly_tot_deg_exists_lem_18 hc hy, core_arithmetic_eq_lem_9230 G convexMeasureDef_756]
  obtain ⟨s, zmodZmodDef_122, bs, ty⟩ := MatrixLinearNs352 n V G Z K 1 (K.sumDef_80 μ t)
    ((coreArithmeticDef_2596 _).2.2.1 (((mvpolyPolyProdDef_8 _ (.tail _ (.tail _ (.head _)))).2.2 _ t cm mvpolyPolyDef_504).trans hm)) ty1 artin_galois_mem_of_mvpoly_poly_lem_12
  have ex : ∀ x, ∃ w : E n, K.ι s x = G.core_arithmetic_iff_lem_206 w (K.ι t x) := fun x => by
    refine ⟨(Ω x)⁻¹ • fun j => G.q G.top (G.a j (K.ι s x)), (h_step_hyp_26522 _ (ty x).1 (ty x).2).trans ?_⟩
    rw [h_step_hyp_56096, map_smul, convex_measure_eq_of_sum_lem_28 G core_arithmetic_iff_lem_206]
    exact (smul_inv_smul₀ (h0 x) _).symm
  choose w hw using ex
  have matrixLinearDef_666 : ∀ {c : ComplexAnalyticNs64 n Z.M}, IsDiffMemPred c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι s) c y = G.core_arithmetic_iff_lem_206 (convexMeasureDef_910 w c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [convex_measure_eq_lem_1226 K H hc hy (fun x => G.core_arithmetic_iff_lem_206 (w x)) hw, ((H.MatrixLinearNs238 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.1 w]
  have matrix_linear_eq_lem_2540 : ∀ {c : ComplexAnalyticNs64 n Z.M}, IsDiffMemPred c → ∀ {y}, y ∈ c.target → ContDiffAt ℝ ∞ (convexMeasureDef_910 w c) y := fun {c} hc {y} hy =>
    contDiffAt_pi.2 fun j => mvpoly_poly_tot_deg_exists_lem K H hc hy h_step_hyp_20492 h0 (G.a j) s fun z hz => by
      rw [matrixLinearDef_666 hc hz, CombinatoricsGraphNs938 K H hc hz h_step_hyp_20492, map_smul, map_smul, (h_step_hyp_56566 _ j).1, smul_comm]
  have matrix_linear_iff_lem_906 : ∀ {c : ComplexAnalyticNs64 n Z.M}, IsDiffMemPred c → ∀ {y}, y ∈ c.target →
      norm_sum_le_lem (convexMeasureDef_224 μ c y) = norm_sum_le_lem (fderiv ℝ (convexMeasureDef_910 w c) y) := fun {c} hc {y} hy => by
    have e : G.sumDef_80 (convexMeasureDef_224 μ c y) (G.rep (K.ι t) c y) = G.sumDef_80 (fderiv ℝ (convexMeasureDef_910 w c) y) (G.rep (K.ι t) c y) := by
      rw [← deriv_eq_lem_574 K H hc hy mvpolyPolyDef_504 (matrix_linear_eq_lem_2540 hc hy), ← mvpoly_poly_tot_deg_exists_lem_18 hc hy, ← bs, ← convex_measure_eq_lem_7648 K H hc hy]
      exact deriv_eq_lem_580 G (Filter.mem_of_superset (c.open_target.mem_nhds hy) fun z hz => matrixLinearDef_666 hc hz)
    rw [CombinatoricsGraphNs938 K H hc hy h_step_hyp_20492, map_smul, map_smul] at e
    have e' := (Ne.isUnit (convex_measure_ne_zero_lem_174 H hc hy h0)).smul_left_cancel.1 e
    have := (h_step_hyp_9358 (convexMeasureDef_224 μ c y - fderiv ℝ (convexMeasureDef_910 w c) y)).2.2 (by rw [cont_eq_lem_326]; exact sub_eq_zero.2 e')
    rwa [cont_eq_lem_324, sub_eq_zero] at this
  have galoisPrimeDef_2 : K.IsCoreArithmeticPropPred12 K.P.L fun x => G.L (Z.g x) :=
    (H.CoreArithmeticNs2762 n V G Z K).1 _ ((H.MatrixLinearNs238 n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  have ι2 : ∀ x, K.ι (I • K.P.L s) x = ∑ k, (∑ j, w x j * Z.g x j k) • G.b k (Ω x • G.top) := fun x => by
    rw [map_smul, ← sum_eq_lem_420 G H.CombinatoricsGraphNs1000, ← h_step_hyp_56096, ← hw]
    exact congrArg (I • ·) (galoisPrimeDef_2 s x)
  have r2 : ∀ {c : ComplexAnalyticNs64 n Z.M}, IsDiffMemPred c → ∀ {y}, y ∈ c.target → G.rep (K.ι (I • K.P.L s)) c y =
      ∑ k, (∑ j, convexMeasureDef_910 w c y j * convexMeasureDef_610 Z.g c y j k) • G.b k (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    have e : G.rep (K.ι (I • K.P.L s)) c y = I • G.rep (K.ι (K.P.L s)) c y := by
      rw [map_smul]
      exact map_smul (G.Γ _) I _
    rw [e, convex_measure_eq_lem_1226 K H hc hy _ (galoisPrimeDef_2 s), ((H.MatrixLinearNs238 n V G Z).2.2.1 c hc y hy).2.2.2.1, matrixLinearDef_666 hc hy, CombinatoricsGraphNs938 K H hc hy h_step_hyp_20492, sum_eq_lem_420 G H.CombinatoricsGraphNs1000]
  have H2 : ((I • K.P.L s : K.S) : Completion K.S) ∈ K.P.ConvexMeasureNs1628ᗮ := by
    rw [Completion.coe_smul]
    refine Submodule.smul_mem _ _ ((coreArithmeticDef_2596 _).2.2.1 ?_)
    have := (polynomial_rings_le_lem_1280 K.P.L (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))).2 s
    rw [(coreArithmeticDef_2596 _).2.2.2 zmodZmodDef_122, mulVec_zero] at this
    simpa using this
  have matrix_linear_prop_of_matrix_det_lem_96 : ∀ x, ∃ (c : ComplexAnalyticNs64 n Z.M) (f : E n → V), IsDiffMemPred c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.matrixLinearDef_544 f y = G.rep (K.ι (I • K.P.L s)) c y := fun x => by
    obtain ⟨c, W, θ, φ, ⟨hc, hx, ev⟩, pt, h_step_hyp_38766⟩ := loc x
    unfold IsConvexMeasureEventuallyPred24 at pt
    refine ⟨c, fun z => (φ z - ∑ j, θ z j * (W z - convexMeasureDef_910 w c z) j) • G.rep (K.ι t) c z, hc, hx, ?_⟩
    filter_upwards [ev, nb hx, pt, h_step_hyp_38766] with y ⟨core_arithmetic_mem_lem_1062, convexMeasureDef_756⟩ hy ⟨h_step_hyp_5946, h_step_hyp_25348⟩ ⟨h_mem_hyp_3732, h_eq_hyp_5824⟩
    have mvpoly_poly_ideal_mem_lem_34 : ContDiffAt ℝ ∞ (fun z => W z - convexMeasureDef_910 w c z) y := core_arithmetic_mem_lem_1062.sub (matrix_linear_eq_lem_2540 hc hy)
    have du : DifferentiableAt ℂ (fun z => W z - convexMeasureDef_910 w c z) y := by
      refine ((H.E8 n V G).2.2 _ y (mvpoly_poly_ideal_mem_lem_34.differentiableAt (by simp))).1.2 ?_
      have : fderiv ℝ (fun z => W z - convexMeasureDef_910 w c z) y = fderiv ℝ W y - fderiv ℝ (convexMeasureDef_910 w c) y :=
        ((core_arithmetic_mem_lem_1062.differentiableAt (by simp)).hasFDerivAt.sub ((matrix_linear_eq_lem_2540 hc hy).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [this, cont_eq_lem_324, ← convexMeasureDef_756, ← matrix_linear_iff_lem_906 hc hy, sub_self]
    have h_step_hyp_9598 : ContDiffAt ℝ ∞ (fun z => φ z - ∑ j, θ z j * (W z - convexMeasureDef_910 w c z) j) y :=
      h_mem_hyp_3732.sub (ContDiffAt.sum fun j _ => (contDiffAt_pi.1 h_step_hyp_5946 j).mul (contDiffAt_pi.1 mvpoly_poly_ideal_mem_lem_34 j))
    refine ⟨h_step_hyp_9598.smul (matrix_linear_le_lem_2338 K H hc hy t), fun j => ?_, (sum_eq_lem_1706 K H hc hy mvpolyPolyDef_504 h_step_hyp_9598).trans ?_⟩
    · rw [CombinatoricsGraphNs938 K H hc hy h_step_hyp_20492, map_smul, map_smul, (polyPrimeDef_4 j).2, smul_zero, smul_zero]
    rw [r2 hc hy]
    refine Finset.sum_congr rfl fun k _ => congrArg (· • _) ?_
    refine (sum_eq_of_diff_lem_2 (h_mem_hyp_3732.differentiableAt (by simp)) (h_step_hyp_5946.differentiableAt (by simp)) du k).trans ?_
    rw [h_eq_hyp_5824, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(h_step_hyp_25348 j k).1, Pi.sub_apply]
    ring
  obtain ⟨s₂, -, bs₂, ty₂⟩ := MatrixLinearNs352 n V G Z K 0 _ H2 (fun x => by rw [ι2]; exact sum_eq_lem_1212 G H.A1 H.ArtinGaloisNs2546 H.CombinatoricsGraphNs1000 _ _) matrix_linear_prop_of_matrix_det_lem_96
  have ex : ∀ x, ∃ a : ℂ, K.ι s₂ x = a • K.ι t x := fun x => by
    obtain ⟨a, ha⟩ := lin _ fun j => ⟨(h_ne_zero_hyp_1878 _).1 (ty₂ x).2 j, (ty₂ x).1 j⟩
    exact ⟨a * (Ω x)⁻¹, by rw [ha, h_step_hyp_56096, mul_smul, inv_smul_smul₀ (h0 x)]⟩
  choose f hf using ex
  have norm_le_lem_972 : ∀ c : ComplexAnalyticNs64 n Z.M, G.rep (K.ι s₂) c = fun z => (f ∘ c.symm) z • G.rep (K.ι t) c z := fun c => funext fun z => by
    unfold ConvexMeasureNs1070.rep
    rw [hf, map_smul]
    rfl
  refine ⟨w, f, fun c x hc hx => ?_⟩
  have hy := c.map_source hx
  have sf : ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) := mvpoly_poly_tot_deg_exists_lem K H hc hy h_step_hyp_20492 h0 1 s₂ fun z _ => congrFun (norm_le_lem_972 c) z
  refine ⟨⟨hc, hx, (nb hx).mono fun y hy => ⟨matrix_linear_eq_lem_2540 hc hy, matrix_linear_iff_lem_906 hc hy⟩⟩, sf, fun k => ?_⟩
  have e := convex_measure_eq_lem_7648 K H hc hy s₂
  rw [norm_le_lem_972, sum_eq_lem_1706 K H hc hy mvpolyPolyDef_504 sf, bs₂, r2 hc hy, CombinatoricsGraphNs938 K H hc hy h_step_hyp_20492] at e
  exact propIndicator G H.ArtinGaloisNs2546 (u := fun k => polynomialRingsDef_2 k (f ∘ c.symm) (c x)) (v := fun k => ∑ j, convexMeasureDef_910 w c (c x) j * convexMeasureDef_610 Z.g c (c x) j k)
    (convex_measure_ne_zero_lem_174 H hc hy h0) e k

theorem matrix_linear_eq_lem_4418 : CoreArithmeticNs2628 → IsConvexMeasureEventuallyPred18 → IsConvexMeasureEqPred44 := fun H MatrixLinearNs352 _ _ _ _ _ _ _ K _ _ hb _ _ h_step_hyp_61992 h0 hm loc =>
  matrix_linear_prop_lem_1628 H MatrixLinearNs352 K hb h_step_hyp_61992 h0 (by rw [hm, zero_mulVec]) loc

end ProjectiveVarieties.CoreArithmeticNs3214
