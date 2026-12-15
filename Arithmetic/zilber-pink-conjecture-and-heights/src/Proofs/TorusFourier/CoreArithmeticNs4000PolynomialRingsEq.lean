import Proofs.ComplexAnalytic.CoreArithmeticNs4000ArtinGaloisEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex Filter Topology MeasureTheory UnitAddTorus
variable {d : Type} [Fintype d]

abbrev polynomial_rings_eq_lem_5404 (d : Type) [Fintype d] : Measure (UnitAddTorus d) := Measure.pi fun _ => AddCircle.haarAddCircle
def card_abs_prod_le_lem (t : d → ℝ) : UnitAddTorus d := fun i => (t i : UnitAddCircle)
theorem torus_eq_lem_8 : IsOpenQuotientMap (card_abs_prod_le_lem (d := d)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
def mvpoly_poly_le_of_submodule_lem (x : UnitAddTorus d) : d → ℝ := Function.surjInv torus_eq_lem_8.surjective x
theorem torus_fourier_eq_lem_46 (t : d → ℝ) : ∃ m : d → ℤ, sumDef (mvpoly_poly_le_of_submodule_lem (card_abs_prod_le_lem t)) = sumDef t + submoduleDef_248 m := by
  have h : card_abs_prod_le_lem (mvpoly_poly_le_of_submodule_lem (card_abs_prod_le_lem t)) = card_abs_prod_le_lem t := Function.surjInv_eq _ _
  have : ∀ i, ∃ n : ℤ, mvpoly_poly_le_of_submodule_lem (card_abs_prod_le_lem t) i = t i + n := fun i => by
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq.1 (congrFun h i).symm)
    exact ⟨n, by simp at hn; linarith⟩
  choose m hm using this
  exact ⟨m, by ext i; simp [sumDef, hm, complex_analytic_eq_lem_268]⟩
theorem fourier_cont_eq_lem (n : d → ℤ) (t : d → ℝ) : mFourier n (card_abs_prod_le_lem t) = ex (submoduleDef_248 n ⬝ᵥ sumDef t) := by
  simp only [mFourier, card_abs_prod_le_lem, ContinuousMap.coe_mk, fourier_coe_apply, ex, dotProduct, Finset.mul_sum, exp_sum]
  congr 1; ext i; congr 1; simp [complex_analytic_eq_lem_268, sumDef, mul_assoc]

def ConvexMeasureNs2114 (G : (d → ℂ) → ℂ) : Prop := ∀ z m, G (z + submoduleDef_248 m) = G z
def hat (G : (d → ℂ) → ℂ) (w : d → ℂ) (x : UnitAddTorus d) : ℂ := G (w + sumDef (mvpoly_poly_le_of_submodule_lem x))
def card_le_lem_14 (G : (d → ℂ) → ℂ) (w : d → ℂ) : ℂ := ∫ x, hat G w x ∂polynomial_rings_eq_lem_5404 d
variable {G : (d → ℂ) → ℂ}
theorem torus_fourier_eq_lem_38 (hp : ConvexMeasureNs2114 G) (w : d → ℂ) (t : d → ℝ) : hat G w (card_abs_prod_le_lem t) = G (w + sumDef t) := by
  obtain ⟨m, hm⟩ := torus_fourier_eq_lem_46 t
  rw [hat, hm, ← add_assoc, hp]
theorem torus_cont_integrable_eq_lem_2 (hc : Continuous G) (hp : ConvexMeasureNs2114 G) : Continuous fun p : (d → ℂ) × UnitAddTorus d => hat G p.1 p.2 := by
  rw [← (IsOpenQuotientMap.id.prodMap torus_eq_lem_8).continuous_comp_iff]
  simp only [Function.comp_def, Prod.map, id, torus_fourier_eq_lem_38 hp]
  unfold sumDef; fun_prop
theorem cont_integrable_eq_lem_6 (hc : Continuous G) (hp : ConvexMeasureNs2114 G) (w : d → ℂ) : Integrable (hat G w) (polynomial_rings_eq_lem_5404 d) :=
  ((torus_cont_integrable_eq_lem_2 hc hp).comp (Continuous.prodMk_right w)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem torus_fourier_eq_lem_14 (hp : ConvexMeasureNs2114 G) {w : d → ℂ} (hw : PolynomialRingsNs1248 w) : card_le_lem_14 G w = card_le_lem_14 G 0 := by
  rw [card_le_lem_14, card_le_lem_14, ← integral_add_right_eq_self (hat G 0) (card_abs_prod_le_lem fun i => (w i).re)]
  congr 1; ext x
  obtain ⟨t, rfl⟩ := torus_eq_lem_8.surjective x
  have : card_abs_prod_le_lem t + (card_abs_prod_le_lem fun i => (w i).re) = card_abs_prod_le_lem (t + fun i => (w i).re) := by ext i; simp [card_abs_prod_le_lem]
  rw [this, torus_fourier_eq_lem_38 hp, torus_fourier_eq_lem_38 hp]; congr 1
  ext i; apply Complex.ext <;> simp [sumDef, hw i, add_comm]
theorem torus_eq_of_diff_lem (he : ComplexAnalyticNs196 G) (hp : ConvexMeasureNs2114 G) (p q : d → ℂ) : Differentiable ℂ fun ζ : ℂ => card_le_lem_14 G (p + ζ • q) := by
  intro h_step_hyp_11688
  let F : UnitAddTorus d → ℂ → ℂ := fun x ζ => hat G (p + ζ • q) x
  have hF : Continuous F.uncurry :=
    (torus_cont_integrable_eq_lem_2 he.1 hp).comp (f := fun z : UnitAddTorus d × ℂ => (p + z.2 • q, z.1)) (by fun_prop)
  have hd : ∀ x, Differentiable ℂ (F x) := fun x => by
    simpa only [F, hat, add_right_comm p] using he.2 (p + sumDef (mvpoly_poly_le_of_submodule_lem x)) q
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall h_step_hyp_11688 2)).exists_bound_of_continuousOn hF.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := polynomial_rings_eq_lem_5404 d) (F := fun ζ x => F x ζ)
    (F' := fun ζ x => deriv (F x) ζ) (bound := fun _ => C / 1) (Metric.ball_mem_nhds h_step_hyp_11688 one_pos)
    (Eventually.of_forall fun ζ => (cont_integrable_eq_lem_6 he.1 hp _).1) (cont_integrable_eq_lem_6 he.1 hp _)
    ((measurable_deriv_with_param hF).comp (measurable_prodMk_right)).aestronglyMeasurable
    (Eventually.of_forall fun x ζ hζ => ?_) (integrable_const _)
    (Eventually.of_forall fun x ζ _ => (hd x ζ).hasDerivAt)).2.differentiableAt
  refine norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hd x).diffContOnCl fun z hz => hC (x, z) ⟨trivial, ?_⟩
  have := dist_triangle z ζ h_step_hyp_11688
  rw [Metric.mem_sphere] at hz
  rw [Metric.mem_ball] at hζ
  rw [Metric.mem_closedBall]; linarith
theorem torus_fourier_eq_lem_10 (he : ComplexAnalyticNs196 G) (hp : ConvexMeasureNs2114 G) (w : d → ℂ) : card_le_lem_14 G w = card_le_lem_14 G 0 := by
  have := complex_analytic_eq_zero_of_diff_lem ((torus_eq_of_diff_lem he hp (sumDef fun i => (w i).re) (sumDef fun i => (w i).im)).sub_const (card_le_lem_14 G 0))
    (fun x => sub_eq_zero.2 (torus_fourier_eq_lem_14 hp fun i => by simp [sumDef])) I
  convert sub_eq_zero.1 this using 2
  ext i; apply Complex.ext <;> simp [sumDef]
theorem torus_fourier_eq_zero_lem_4 (he : ComplexAnalyticNs196 G) (hp : ConvexMeasureNs2114 G)
    (H : ∀ n : d → ℤ, ∃ (c : ℂ) (w : d → ℂ), ∀ z, ex (submoduleDef_248 n ⬝ᵥ z) * G z = c * G (w + z)) (h0 : card_le_lem_14 G 0 = 0) (z : d → ℂ) :
    G z = 0 := by
  refine he.complex_analytic_eq_zero_lem_64 (fun y hy => ?_) z
  let f : C(UnitAddTorus d, ℂ) := ⟨hat G 0, (torus_cont_integrable_eq_lem_2 he.1 hp).comp (Continuous.prodMk_right 0)⟩
  have hc : mFourierCoeff f = 0 := by
    ext n
    obtain ⟨c, w, h⟩ := H (-n)
    have : mFourierCoeff f n = ∫ x, c * hat G w x ∂polynomial_rings_eq_lem_5404 d := by
      change ∫ x, mFourier (-n) x • hat G 0 x ∂polynomial_rings_eq_lem_5404 d = _
      congr 1; ext x
      obtain ⟨t, rfl⟩ := torus_eq_lem_8.surjective x
      rw [fourier_cont_eq_lem, torus_fourier_eq_lem_38 hp, torus_fourier_eq_lem_38 hp, zero_add, smul_eq_mul, h]
    rw [this, integral_const_mul]
    change c * card_le_lem_14 G w = 0
    rw [torus_fourier_eq_lem_10 he hp, h0, mul_zero]
  have hs := hasSum_mFourier_series_of_summable (f := f) (by rw [hc]; exact summable_zero)
  simp only [hc, Pi.zero_apply, zero_smul] at hs
  have : hat G 0 (card_abs_prod_le_lem fun i => (y i).re) = 0 := DFunLike.congr_fun (hs.unique hasSum_zero) _
  rwa [torus_fourier_eq_lem_38 hp, zero_add, ← hy.eq] at this
theorem has_sum_eq_of_norm_sum_lem {Ξ : Type} [DecidableEq d] {b : Ξ → ℂ} (hb : Summable fun ξ => ‖b ξ‖) (n : Ξ → d → ℤ)
    (h : ∀ t : d → ℝ, ∑' ξ, b ξ * ex (submoduleDef_248 (n ξ) ⬝ᵥ sumDef t) = 0) (n₀ : d → ℤ) :
    HasSum (fun ξ => if n₀ = n ξ then b ξ else 0) 0 := by
  have h1 : Summable fun ξ => b ξ • mFourier (n ξ) :=
    Summable.of_norm (by simpa only [norm_smul, mFourier_norm, mul_one] using hb)
  have h2 : ∑' ξ, b ξ • mFourier (n ξ) = 0 := by
    ext x
    obtain ⟨t, rfl⟩ := torus_eq_lem_8.surjective x
    rw [← ContinuousMap.tsum_apply h1]
    simpa [fourier_cont_eq_lem] using h t
  have h3 := (h2 ▸ h1.hasSum).mapL ((innerSL ℂ (ContinuousMap.toLp (E := ℂ) 2 (polynomial_rings_eq_lem_5404 d) ℂ (mFourier n₀))).comp
    (ContinuousMap.toLp (E := ℂ) 2 (polynomial_rings_eq_lem_5404 d) ℂ))
  rw [map_zero] at h3
  refine (funext fun ξ => ?_ : (fun ξ => if n₀ = n ξ then b ξ else 0) = _) ▸ h3
  have := orthonormal_iff_ite.1 (orthonormal_mFourier (d := d)) n₀ (n ξ)
  rw [map_smul, smul_eq_mul]
  change _ = b ξ * inner ℂ (mFourierLp 2 n₀) (mFourierLp 2 (n ξ))
  rw [this]; simp

end MatrixLinearNs2372.CoreArithmeticNs4000
