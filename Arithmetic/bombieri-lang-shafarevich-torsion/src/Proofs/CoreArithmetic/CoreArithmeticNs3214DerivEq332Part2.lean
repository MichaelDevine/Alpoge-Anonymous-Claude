import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace CoreArithmeticNs1156
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V) {y : E n}

theorem deriv_eq_lem_332 {f f' : E n → V} (h : f =ᶠ[𝓝 y] f') : G.IsConvexMeasureEqPred148 f y = G.IsConvexMeasureEqPred148 f' y := by
  simp only [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, core_arithmetic_eq_zero_lem_70, polynomialRingsDef_2, h.fderiv_eq]

theorem core_arithmetic_eq_lem_17080 {f₁ f₂ f₃ : E n → V} (h₁ : ContDiffAt ℝ ∞ f₁ y) (h₂ : ContDiffAt ℝ ∞ f₂ y) (h₃ : ContDiffAt ℝ ∞ f₃ y) :
    G.IsConvexMeasureEqPred148 (fun z => f₁ z - f₂ z + f₃ z) y = G.IsConvexMeasureEqPred148 f₁ y - G.IsConvexMeasureEqPred148 f₂ y + G.IsConvexMeasureEqPred148 f₃ y := by
  have h : fderiv ℝ (fun z => f₁ z - f₂ z + f₃ z) y = fderiv ℝ f₁ y - fderiv ℝ f₂ y + fderiv ℝ f₃ y :=
    (((h₁.differentiableAt (by simp)).hasFDerivAt.sub (h₂.differentiableAt (by simp)).hasFDerivAt).add
      (h₃.differentiableAt (by simp)).hasFDerivAt).fderiv
  have a : ∀ j, core_arithmetic_eq_zero_lem_70 j (fun z => f₁ z - f₂ z + f₃ z) y = core_arithmetic_eq_zero_lem_70 j f₁ y - core_arithmetic_eq_zero_lem_70 j f₂ y + core_arithmetic_eq_zero_lem_70 j f₃ y := fun j => by
    simp only [core_arithmetic_eq_zero_lem_70, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  have b : ∀ j, polynomialRingsDef_2 j (fun z => f₁ z - f₂ z + f₃ z) y = polynomialRingsDef_2 j f₁ y - polynomialRingsDef_2 j f₂ y + polynomialRingsDef_2 j f₃ y := fun j => by
    simp only [polynomialRingsDef_2, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  simp only [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, a, b, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

theorem core_arithmetic_eq_lem_24820 {ξ : E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ ξ y) : ContDiffAt ℝ ∞ (fun z => G.e (ξ z)) y :=
  (G.e.contDiff.restrict_scalars ℝ).contDiffAt.comp y h

theorem core_arithmetic_eq_lem_18264 {ξ : E n → E n →L[ℝ] ℂ} {f : E n → V} (h : ContDiffAt ℝ ∞ ξ y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.e (ξ z) (f z)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y ((core_arithmetic_eq_lem_24820 G h).prodMk hf)

theorem sum_eq_lem_1244 {θ : E n → Fin n → ℂ} {ζ : Fin n → E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ θ y) (h' : ∀ j, ContDiffAt ℝ ∞ (ζ j) y) :
    ContDiffAt ℝ ∞ (fun z => ∑ j, θ z j • ζ j z) y := ContDiffAt.sum fun j _ => (contDiffAt_pi.1 h j).smul (h' j)

theorem deriv_sum_eq_lem_78 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : E n → F} (h : ContDiffAt ℝ ∞ τ y) : ContDiffAt ℝ ∞ (fderiv ℝ τ) y :=
  h.fderiv_right (by simp)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 (A : E n →L[ℝ] E n) (θ : Fin n → ℂ) (v : V) : G.e (∑ j, θ j • (mvpoly_poly_tot_deg_le_lem_236 j ∘L A)) (G.Γ A v) = G.Γ A (G.e (∑ j, θ j • mvpoly_poly_tot_deg_le_lem_236 j) v) := by
  rw [show ∑ j, θ j • (mvpoly_poly_tot_deg_le_lem_236 j ∘L A) = (∑ j, θ j • mvpoly_poly_tot_deg_le_lem_236 j) ∘L A by ext; simp]
  exact (congrArg (· v) (G.prop_fld_206 A _)).symm

theorem matrix_linear_prop_of_matrix_lem [FiniteDimensional ℂ V] (e1 : IsConvexMeasureEqZeroPred2) (e2 : IsDerivEqPred10) (witt_subspace_eq_lem_2668 : IsDiffSumEventuallyPred) {τ : E n → E n} {f f' : E n → V} {g g₀ : E n → CoreArithmeticNs1920 n}
    {θ val_fld_6330 : E n → Fin n → ℂ} {ψ : E n → ℂ} {ξ : E n → E n →L[ℝ] ℂ} (hτ : ContDiffAt ℝ ∞ τ y) (hf' : ContDiffAt ℝ ∞ f' (τ y))
    (hf : ∀ᶠ z in 𝓝 y, f z = G.Γ (fderiv ℝ τ z) (f' (τ z))) (p : IsConvexMeasureEventuallyPred24 g θ (τ y)) (p₀ : IsConvexMeasureEventuallyPred24 g₀ val_fld_6330 y) (hψ : ContDiffAt ℝ ∞ ψ y)
    (hξ : ∀ᶠ z in 𝓝 y, ξ z = ∑ j, θ (τ z) j • (mvpoly_poly_tot_deg_le_lem_236 j ∘L fderiv ℝ τ z) - ∑ j, val_fld_6330 z j • mvpoly_poly_tot_deg_le_lem_236 j + fderiv ℝ ψ z) :
    G.IsConvexMeasureEqPred148 (fun z => G.e (ξ z) (f z)) y + G.e (ξ y) (G.IsConvexMeasureEqPred148 f y) =
      I • (G.Γ (fderiv ℝ τ y) (G.L (g (τ y)) (f' (τ y))) - G.L (g₀ y) (f y)) := by
  obtain ⟨s1, d1⟩ := e2 n V G f' τ y hτ hf'
  have sf : ContDiffAt ℝ ∞ f y := s1.congr_of_eventuallyEq hf
  obtain ⟨s2, d2⟩ := e2 n V G _ τ y hτ (core_arithmetic_eq_lem_18264 G (sum_eq_lem_1244 p.self_of_nhds.1 fun j => contDiffAt_const (c := mvpoly_poly_tot_deg_le_lem_236 j)) hf')
  have a := ((((witt_subspace_eq_lem_2668 n V G).1 g θ _ p).self_of_nhds).2 f' hf').1
  have a₀ := ((((witt_subspace_eq_lem_2668 n V G).1 g₀ val_fld_6330 _ p₀).self_of_nhds).2 f sf).1
  have b := ((e1 n V G f y sf).2.2.2.2.2.2.2.2.2.1 ψ hψ).2
  have l := core_arithmetic_eq_lem_17080 G s2 (core_arithmetic_eq_lem_18264 G (sum_eq_lem_1244 p₀.self_of_nhds.1 fun j => contDiffAt_const (c := mvpoly_poly_tot_deg_le_lem_236 j)) sf) (core_arithmetic_eq_lem_18264 G (deriv_sum_eq_lem_78 hψ) sf)
  have c : G.e (∑ j, θ (τ y) j • (mvpoly_poly_tot_deg_le_lem_236 j ∘L fderiv ℝ τ y)) (G.IsConvexMeasureEqPred148 f y) = _ := (congrArg _ ((deriv_eq_lem_332 G hf).trans d1)).trans (polynomial_rings_eq_of_mvpoly_poly_lem_4 G _ _ _)
  rw [deriv_eq_lem_332 G ((hf.and hξ).mono fun z h => ?_), l, d2, b, hξ.self_of_nhds, smul_sub, ← map_smul, ← a, ← a₀, map_add, map_add, map_sub,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, c]
  · abel
  · beta_reduce
    rw [h.2, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ← polynomial_rings_eq_of_mvpoly_poly_lem_4, ← h.1]

end CoreArithmeticNs1156
open CoreArithmeticNs1156

theorem core_arithmetic_eq_lem_8610 : PolynomialRingsNs32 → IsConvexMeasureMemPred4 → IsConvexMeasureEqPred132 := by
  intro C iso n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he matrix_linear_eq_zero_lem_1192 ⟨η, hη⟩
  have IsMvpolyPolyCoeffNeZeroPred := (iso n V G Z K Z₀ K₀ Φ hΦ e e' he matrix_linear_eq_zero_lem_1192).1.right
  have tau : ∀ {c₀ : ComplexAnalyticNs64 n Z₀.M} {c : ComplexAnalyticNs64 n Z.M} {x}, IsDiffMemPred c₀ → IsDiffMemPred c → x ∈ c₀.source → Φ x ∈ c.source →
      ContDiffAt ℝ ∞ (abs_le_of_sum_lem Φ c ∘ c₀.symm) (c₀ x) ∧ (abs_le_of_sum_lem Φ c ∘ c₀.symm) (c₀ x) = c (Φ x) := fun {c₀ c x} h₀ h m₀ m =>
    ⟨((C.D1 n Z₀).2.2.2.1 c₀ _ ((C.D1 n Z₀).1 c₀ h₀).1 (((C.PolynomialRingsNs244 n Z₀ Z Φ).1 hΦ).2 c ((C.D1 n Z).1 c h).1) x ⟨m₀, trivial, m⟩).1,
      congrArg (fun z => c (Φ z)) (c₀.left_inv m₀)⟩
  have artin_galois_le_lem_820 : IsConvexMeasureEventuallyPred26 (G.convexMeasureDef_672 fun x => G.e (η x)) := (C.MatrixLinearNs238 n V G Z₀).1 _ fun x => by
    obtain ⟨c₀, c, val_fld_6330, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    refine ⟨c₀, s₀, m₀, (core_arithmetic_eq_lem_24820 G (((sum_eq_lem_1244 (ContDiffAt.comp (c₀ x) (t2 ▸ p.self_of_nhds.1) t1) fun j => (contDiffAt_const (c := mvpoly_poly_tot_deg_le_lem_236 j)).clm_comp (deriv_sum_eq_lem_78 t1)).sub
      (sum_eq_lem_1244 p₀.self_of_nhds.1 fun j => contDiffAt_const (c := mvpoly_poly_tot_deg_le_lem_236 j))).add (deriv_sum_eq_lem_78 q.self_of_nhds.1))).congr_of_eventuallyEq ?_⟩
    filter_upwards [q, c₀.open_target.mem_nhds (c₀.map_source m₀)] with z a b
    rw [((C.MatrixLinearNs238 n V G Z₀).2.1 c₀ s₀ z b).2.2.2, a.2]
    rfl
  have act : ∀ {Z : MatrixLinearNs2890 n} (K : ArtinGaloisNs80 G Z) a, IsConvexMeasureEventuallyPred26 (G.convexMeasureDef_672 a) → ∀ s c, IsDetLtPred c → ∀ z ∈ c.target,
      G.rep (K.ι (K.polynomial_rings_le_of_nat_deg_lem a s)) c z = G.convexMeasureDef_672 a c z (G.rep (K.ι s) c z) := fun {Z} K a l s c h z m => by
    rw [show K.ι (K.polynomial_rings_le_of_nat_deg_lem a s) = _ from funext ((C.CoreArithmeticNs2762 n V G Z K).1 a l s)]
    exact (((C.MatrixLinearNs238 n V G Z).2.1 c h z m).1 a).2.1 _
  have h_step_hyp_7890 : ∀ {Z : MatrixLinearNs2890 n} (K : ArtinGaloisNs80 G Z) s c, IsDiffMemPred c → ∀ z ∈ c.target,
      G.rep (K.ι (K.P.L s)) c z = G.L (convexMeasureDef_610 Z.g c z) (G.rep (K.ι s) c z) := fun {Z} K s c h z m => by
    rw [← ((C.MatrixLinearNs238 n V G Z).2.2.1 c h z m).2.2.2.1]
    exact act K _ ((C.MatrixLinearNs238 n V G Z).2.2.2.1 _ (by simp)) s c ((C.D1 n Z).1 c h).1 z m
  have matrix_linear_le_lem_2338 : ∀ {Z : MatrixLinearNs2890 n} (K : ArtinGaloisNs80 G Z) s c, IsDetLtPred c → ∀ z ∈ c.target, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) z ∧
      G.rep (K.ι (K.d s)) c z = G.IsConvexMeasureEqPred148 (G.rep (K.ι s) c) z := fun {Z} K s c h z m => by
    rw [K.d_eq]
    exact ((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c h z m
  obtain ⟨W, hW⟩ : ∃ W, W = K₀.polynomial_rings_le_of_nat_deg_lem fun x => G.e (η x) := ⟨_, rfl⟩
  have key : ∀ s, K₀.d (W s) + W (K₀.d s) = I • (e (K.P.L (e' s)) - K₀.P.L s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c₀, c, val_fld_6330, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    have s₁ := ((C.D1 n Z).1 c h).1
    have y₀ := c₀.map_source m₀
    have y₁ : (abs_le_of_sum_lem Φ c ∘ c₀.symm) (c₀ x) ∈ c.target := t2 ▸ c.map_source m
    have pl : ∀ t, ∀ᶠ z in 𝓝 (c₀ x), G.rep (K₀.ι (e t)) c₀ z =
        G.Γ (fderiv ℝ (abs_le_of_sum_lem Φ c ∘ c₀.symm) z) (G.rep (K.ι t) c ((abs_le_of_sum_lem Φ c ∘ c₀.symm) z)) := fun t => by
      have o : (abs_le_of_sum_lem Φ c).source ∈ 𝓝 (c₀.symm (c₀ x)) := by
        rw [c₀.left_inv m₀]
        exact (abs_le_of_sum_lem Φ c).open_source.mem_nhds ⟨trivial, m⟩
      filter_upwards [c₀.open_target.mem_nhds y₀, (c₀.continuousAt_symm y₀).preimage_mem_nhds o] with z a b
      have := (((C.D2 n V G Z₀).1 (K₀.ι (e t)) (c₀.symm z)).2 c₀ s₀ (c₀.map_target a)).2 _ (((C.PolynomialRingsNs244 n Z₀ Z Φ).1 hΦ).2 c s₁) b
      rw [c₀.right_inv a] at this
      exact this.trans (congrArg _ (he c s₁ t _ (c.map_source b.2)))
    have w : ∀ t, ∀ z ∈ c₀.target, G.rep (K₀.ι (W t)) c₀ z = G.e (convexMeasureDef_870 η c₀ z) (G.rep (K₀.ι t) c₀ z) := fun t z a => by
      rw [hW, act K₀ _ artin_galois_le_lem_820 t c₀ s₀ z a, ((C.MatrixLinearNs238 n V G Z₀).2.1 c₀ s₀ z a).2.2.2]
    have w' : G.rep (K₀.ι (W s)) c₀ =ᶠ[𝓝 (c₀ x)] fun z => G.e (convexMeasureDef_870 η c₀ z) (G.rep (K₀.ι s) c₀ z) := by
      filter_upwards [c₀.open_target.mem_nhds y₀] using w s
    have p' : IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 Z.g c) θ ((abs_le_of_sum_lem Φ c ∘ c₀.symm) (c₀ x)) := by rw [t2]; exact p
    have k := matrix_linear_prop_of_matrix_lem G C.CoreArithmeticNs3744 C.E2 C.E8 (ξ := convexMeasureDef_870 η c₀) (f := G.rep (K₀.ι (e (e' s))) c₀) t1 (matrix_linear_le_lem_2338 K (e' s) c s₁ _ y₁).1 (pl (e' s)) p' p₀
      q.self_of_nhds.1 (q.mono fun z a => a.2)
    rw [← h_step_hyp_7890 K _ c h _ y₁, ← (pl _).self_of_nhds, IsMvpolyPolyCoeffNeZeroPred, ← h_step_hyp_7890 K₀ s c₀ h₀ _ y₀, ← (matrix_linear_le_lem_2338 K₀ s c₀ s₀ _ y₀).2, ← w _ _ y₀,
      ← deriv_eq_lem_332 G w', ← (matrix_linear_le_lem_2338 K₀ _ c₀ s₀ _ y₀).2] at k
    have r := fun u => (((C.D2 n V G Z₀).1 (K₀.ι u) x).2 c₀ s₀ m₀).1
    refine (r _).trans ((congrArg _ ?_).trans (r _).symm)
    simpa only [ConvexMeasureNs1070.rep, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] using k)
  refine ⟨-I • W, LinearMap.ext fun s => ?_⟩
  change e (K.P.L (e' s)) - K₀.P.L s = K₀.d (-I • W s) + -I • W (K₀.d s)
  rw [map_smul, ← smul_add, key, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

end ProjectiveVarieties.CoreArithmeticNs3214
