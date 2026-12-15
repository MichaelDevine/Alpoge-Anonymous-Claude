import Proofs.MatrixLinear.MCardStruct150
import Proofs.MatrixLinear.MatrixLinearNs1944MatrixLinearEq
import Proofs.PolynomialRings.HZmodLePred10
import Proofs.MatrixLinear.ComplexAnalyticNs6AnalyticMatrixStruct
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.TorusFourierNs12
open Filter Topology Complex Set
section
open MeasureTheory UnitAddTorus
variable {d : Type} [Fintype d]

theorem torus_fourier_closed_eq_zero_lem (k : d → ℤ) (x y : UnitAddTorus d) : mFourier k (x + y) = mFourier k x * mFourier k y := by
  simp [mFourier, fourier_apply, AddCircle.toCircle_add, Finset.prod_mul_distrib]
theorem IsMatrixMatrixLePred2 (H : AddSubgroup (UnitAddTorus d)) (c : IsClosed (H : Set (UnitAddTorus d)))
    (h : ∀ k : d → ℤ, (∀ x ∈ H, mFourier k x = 1) → k = 0) (a : UnitAddTorus d) : a ∈ H := by_contra fun n => by
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  borelize (↥H)
  let μ : Measure H := Measure.addHaarMeasure ⊤
  have μ1 : μ univ = 1 := Measure.addHaarMeasure_self
  have : IsProbabilityMeasure μ := ⟨μ1⟩
  have it : ∀ (b : UnitAddTorus d) (g : C(UnitAddTorus d, ℂ)), Integrable (fun x : H => g (b + x)) μ := fun b g =>
    (show Continuous fun x : H => g (b + x) by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Λ : UnitAddTorus d → C(UnitAddTorus d, ℂ) →L[ℂ] ℂ := fun b => LinearMap.mkContinuous
    ⟨⟨fun g => ∫ x : H, g (b + x) ∂μ, fun g g' => integral_add (it b g) (it b g')⟩, fun s g => integral_const_mul s _⟩ 1 fun g => by
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun x : H => g.norm_coe_le_norm (b + x))
  have l1 : ∀ b k, Λ b (mFourier k) = mFourier k b * Λ 0 (mFourier k) := fun b k =>
    (integral_congr_ae (.of_forall fun x => by simp only [torus_fourier_closed_eq_zero_lem k b, zero_add])).trans (integral_const_mul _ _)
  have e : Λ a = Λ 0 := ContinuousLinearMap.ext_on (s := range (mFourier (d := d)))
    (Submodule.dense_iff_topologicalClosure_eq_top.2 span_mFourier_closure_eq_top) (by
      rintro _ ⟨k, rfl⟩
      by_cases z : k = 0
      · rw [l1, z, mFourier_zero, ContinuousMap.one_apply, one_mul]
      · obtain ⟨x, m⟩ := not_forall.1 (mt (h k) z)
        obtain ⟨m, q⟩ := Classical.not_imp.1 m
        have : Λ x (mFourier k) = Λ 0 (mFourier k) := (integral_add_left_eq_self (fun y : H => mFourier k y) ⟨x, m⟩).trans
          (integral_congr_ae (.of_forall fun y => by simp only [zero_add]))
        rw [l1] at this
        rw [l1, by_contra fun w => q ((mul_eq_right₀ w).1 this), mul_zero])
  obtain ⟨g, matrixLinearDef_936, g1, -⟩ := exists_continuous_zero_one_of_isClosed c (c.preimage (continuous_sub_right a))
    (disjoint_left.2 fun x m m' => n (by simpa using H.sub_mem m m'))
  have := congrArg (· ⟨fun x => (g x : ℂ), by fun_prop⟩) e
  have a1 : ∀ x : H, g (a + x) = 1 := fun x => g1 (by simp)
  have a0 : ∀ x : H, g x = 0 := fun x => matrixLinearDef_936 x.2
  simp [Λ, a1, a0] at this

def E (a : UnitAddTorus d) : d → ℂ := fun j => fourier 1 (a j)
omit [Fintype d] in
theorem polynomial_rings_eq_lem_1836 (a b : UnitAddTorus d) : E (a + b) = E a * E b := funext fun j => by
  simp [E, AddCircle.toCircle_add]
theorem fourier_prod_eq_of_torus_lem (k : d → ℤ) (a : UnitAddTorus d) : mFourier k a = ∏ j, E a j ^ k j := by
  simp [mFourier, E, fourier_apply, AddCircle.toCircle_zsmul]
omit [Fintype d] in
theorem torus_fourier_eq_lem_26 (t : d → ℝ) : E (fun j => ((t j / (2 * Real.pi) : ℝ) : UnitAddCircle)) = fun j => exp (t j * I) := funext fun j => by
  have := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [E, fourier_coe_apply]; congr 1; push_cast; field_simp

theorem matrix_linear_le_lem_42 {Ω : Set (d → ℂ)} (IsMvpolyPolyCardExistsPred10 : Bornology.IsBounded Ω) {l u : d → ℂ} (m : MapsTo (l * ·) Ω Ω) (h : u ∈ Ω) {j : d} (n : u j ≠ 0) :
    ‖l j‖ ≤ 1 := le_of_not_gt fun q => by
  obtain ⟨C, hC⟩ := IsMvpolyPolyCardExistsPred10.exists_norm_le
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖u j‖) q
  have : l ^ k * u ∈ Ω := by
    clear hk
    induction k with
    | zero => simpa using h
    | succ k i => rw [pow_succ', mul_assoc]; exact m i
  have := (norm_le_pi_norm _ j).trans (hC _ this)
  rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow] at this
  exact this.not_gt ((div_lt_iff₀ (norm_pos_iff.2 n)).1 hk)

theorem matrix_linear_prop_of_matrix_lem {Ω Z : Set (d → ℂ)} {F : (d → ℂ) → ℂ} (l : d → d → ℂ) (o : IsOpen Ω) (artinGaloisDef_132 : Convex ℝ Ω) (IsMvpolyPolyCardExistsPred10 : Bornology.IsBounded Ω)
    (z : 0 ∈ Ω) (matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ F Ω) (m : ∀ σ, (l σ * ·) '' Ω = Ω) (ind : ∀ k : d → ℤ, (∀ σ, ∏ j, l σ j ^ k j = 1) → k = 0)
    (IsConvexMeasureExistsPred82 : ∀ σ, MapsTo (l σ * ·) Z Z) (linear_recurrence_eq_lem_96 : ∀ x ∈ Z, F x = 0) {u : d → ℂ} (h_step_hyp_19230 : u ∈ Z) (h : u ∈ Ω) (n : ∀ j, u j ≠ 0) :
    ∀ x ∈ Ω, F x = 0 := by
  have m1 : ∀ σ, MapsTo (l σ * ·) Ω Ω := fun σ x k => (m σ).le ⟨x, k, rfl⟩
  have convexMeasureDef_642 : ∀ σ j, l σ j ≠ 0 := fun σ j => let ⟨x, _, e⟩ := (m σ).ge h; left_ne_zero_of_mul ((congrFun e j).trans_ne (n j))
  have l1 : ∀ σ j, ‖l σ j‖ = 1 := fun σ j => (matrix_linear_le_lem_42 IsMvpolyPolyCardExistsPred10 (m1 σ) h (n j)).antisymm (by
    have := matrix_linear_le_lem_42 IsMvpolyPolyCardExistsPred10 (l := (l σ)⁻¹) (fun x k => by
      obtain ⟨y, p, rfl⟩ := (m σ).ge k
      exact mem_of_eq_of_mem (funext fun j => inv_mul_cancel_left₀ (convexMeasureDef_642 σ j) _) p) h (n j)
    rwa [Pi.inv_apply, norm_inv, inv_le_one₀ (norm_pos_iff.2 (convexMeasureDef_642 σ j))] at this)
  obtain ⟨a, ha⟩ : ∃ a : d → UnitAddTorus d, ∀ σ, E (a σ) = l σ := ⟨_, fun σ => (torus_fourier_eq_lem_26 fun j => arg (l σ j)).trans (funext fun j => by
    simpa [l1] using norm_mul_exp_arg_mul_I (l σ j))⟩
  have deriv_norm_integral_le_lem_2 : Dense (AddSubmonoid.closure (range a) : Set (UnitAddTorus d)) := dense_addSubmonoidClosure_iff_addSubgroupClosure.2
    (IsMatrixMatrixLePred2 (AddSubgroup.closure (range a)).topologicalClosure isClosed_closure fun k q => ind k fun σ =>
      ha σ ▸ (fourier_prod_eq_of_torus_lem k _).symm.trans (q _ (subset_closure (AddSubgroup.subset_closure ⟨σ, rfl⟩))))
  have st : ∀ S : Set (d → ℂ), (∀ σ, MapsTo (l σ * ·) S S) → ∀ b ∈ AddSubmonoid.closure (range a), MapsTo (E b * ·) S S := fun S q b k => by
    induction k using AddSubmonoid.closure_induction with
    | mem _ k => obtain ⟨σ, rfl⟩ := k; exact ha σ ▸ q σ
    | zero => exact fun x k => mem_of_eq_of_mem (funext fun j => by simp [E]) k
    | add b b' _ _ i i' => exact fun x k => by simpa only [polynomial_rings_eq_lem_1836, mul_assoc] using i (i' k)
  have matrix_linear_le_lem_368 : ∀ x : d → ℂ, Continuous fun b => E b * x := fun x => Continuous.mul (continuous_pi fun j => by unfold E; fun_prop) continuous_const
  have h_step_hyp_10038 : ∀ b, E b * u ∈ Ω := fun b => by
    obtain ⟨s, s1, s2⟩ := ((eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)).and (eventually_nhdsWithin_of_eventually_nhds
      ((Continuous.tendsto' (f := fun s : ℝ => s • u) (by fun_prop) 1 u (one_smul _ _)).eventually (o.eventually_mem h)))).exists
    have s0 : 0 < s := one_pos.trans s1
    have := artinGaloisDef_132.combo_interior_closure_mem_interior (o.interior_eq.symm ▸ z) (map_mem_closure (matrix_linear_le_lem_368 (s • u)) (deriv_norm_integral_le_lem_2 b) fun b k => st Ω m1 b k s2)
      (sub_pos.2 (inv_lt_one_of_one_lt₀ s1)) (inv_pos.2 s0).le (sub_add_cancel 1 s⁻¹)
    rw [smul_zero, zero_add, mul_smul_comm, inv_smul_smul₀ s0.ne'] at this
    exact interior_subset this
  have artinGaloisDef_74 : ∀ b, F (E b * u) = 0 := congrFun (Continuous.ext_on deriv_norm_integral_le_lem_2 (matrix_linear_eq_lem_6810.continuousOn.comp_continuous (matrix_linear_le_lem_368 u) h_step_hyp_10038) continuous_const
    fun b k => linear_recurrence_eq_lem_96 _ (st Z IsConvexMeasureExistsPred82 b k h_step_hyp_19230))
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((Continuous.tendsto' (f := fun w : d → ℂ => fun j => exp (w j) * u j)
    (by fun_prop) 0 u (by simp)).eventually (o.eventually_mem h))
  have matrixLinearDef_900 : Tendsto (fun w : d → ℂ => fun j => log (w j / u j)) (𝓝 u) (𝓝 0) := tendsto_pi_nhds.2 fun j => by
    have : ContinuousAt (fun w : d → ℂ => log (w j / u j)) u := 
      ContinuousAt.clog ((continuous_apply j).continuousAt.div_const _) (by simp [n j])
    simpa [n j] using this.tendsto
  refine matrix_linear_eq_lem_6810.eqOn_zero_of_preconnected_of_eventuallyEq_zero artinGaloisDef_132.isPreconnected h
    (((matrixLinearDef_900.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 3 by positivity))).and
      (eventually_all.2 fun j => ((continuous_apply j).tendsto u).eventually_ne (n j))).mono fun w k => ?_)
  obtain ⟨L, hL⟩ : ∃ L : d → ℂ, ∀ j, log (w j / u j) = L j := ⟨_, fun _ => rfl⟩
  have linear_recurrence_eq_lem_486 : ‖L‖ < ε / 3 := by simpa only [hL, dist_zero_right] using Metric.mem_ball.1 k.1
  have aG : AnalyticOnNhd ℂ (fun s : ℂ => F fun j => exp (((L j).im + s * (L j).re) * I) * u j) (Metric.ball 0 2) := fun s q =>
    (matrix_linear_eq_lem_6810 _ (hε _ (mem_ball_zero_iff.2 ((pi_norm_lt_iff ε0).2 fun j => by
      have := mem_ball_zero_iff.1 q
      have := norm_le_pi_norm L j
      have := abs_im_le_norm (L j)
      have := abs_re_le_norm (L j)
      rw [norm_mul, norm_I, mul_one]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg (L j).re, norm_nonneg s])))).comp (f := fun s : ℂ => fun j => exp (((L j).im + s * (L j).re) * I) * u j)
      (analyticAt_pi_iff.2 fun j => by fun_prop)
  have tr : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t q => ofReal_ne_zero.2 q⟩
  have := aG.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected (Metric.mem_ball_self two_pos)
    (tr.frequently (.of_forall fun t => by
      have := artinGaloisDef_74 fun j => ((((L j).im + t * (L j).re) / (2 * Real.pi) : ℝ) : UnitAddCircle)
      rw [torus_fourier_eq_lem_26] at this
      push_cast at this
      exact this)) (x := -I) (by simp)
  refine (congrArg F (funext fun j => ?_)).trans this
  rw [show ((L j).im + -I * (L j).re) * I = L j by linear_combination re_add_im (L j) - (L j).re * I_mul_I, ← hL,
    exp_log (div_ne_zero (k.2 j) (n j)), div_mul_cancel₀ _ (n j)]
end

open PureShimura PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.MatrixLinearNs1944 PureShimura.L PureShimura.ArtinGaloisNs2422 Matrix
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4)
theorem polynomial_rings_exists_lem_206 (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (sum_le_lem_864 : H.IsMvpolyPolyExistsPred248) (matrix_linear_le_lem_368 : AbelianHeightsNs16.IsDiffExistsPred10) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (ch : ComplexAnalyticNs6.IsDiffExistsPred10) : IsPrimeEqZeroPred := by
  intro D 𝔱 ρ M r w δ f _ M0 LinearRecurrenceNs110 IsMvpolyPolyCoeffEventuallyPred h_tendsto_hyp_100 hf h0
  obtain ⟨-, IsMvpolyPolyCardExistsPred10, -, ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩, ψ, -, p⟩ := matrix_linear_le_lem_368 D
  obtain ⟨K, -⟩ := ch D
  obtain ⟨φ, a, b⟩ := ((ho D).2.1 f hf).2.1
  obtain ⟨_, θ, 𝒯, B⟩ := poly_prop_of_coeff_lem_4 D M M0 LinearRecurrenceNs110
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨ι, h_step_hyp_23788⟩ : ∃ ι : (Fin (matrixLinearDef_510 D.L D.y₀) → ℂ) →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ, ∀ u, ι u = ∑ j, u j • ρ.e (ρ.J j, 0) :=
    ⟨Fintype.linearCombination ℂ fun j => ρ.e (ρ.J j, 0), fun u => Fintype.linearCombination_apply _ _ _⟩
  have cd : ∀ u j, ρ.e.coord (ρ.J j, 0) (ι u) = u j := fun u j => by simp [h_step_hyp_23788, Finsupp.single_apply]
  have combinatorics_graph_eq_lem_5482 : ∀ j, D.pm D.y₀ *ᵥ ρ.e (ρ.J j, 0) = ρ.e (ρ.J j, 0) := fun j => matrix_linear_eq_lem_3492 (by simpa [det_sum_prod_eq_lem] using sum_eq_lem_1844 ρ (ρ.J j, 0))
  have h_eq_hyp_3574 : ∀ u, D.pm D.y₀ *ᵥ ι u = ι u := fun u => by simp only [h_step_hyp_23788, mulVec_sum, mulVec_smul, combinatorics_graph_eq_lem_5482]
  have polynomial_rings_eq_lem_3886 : ∀ y ∈ D.X, ∃ u, ι u = D.co D.y₀ y := fun y m => by
    obtain ⟨v, e⟩ := (polynomial_rings_le_lem_1078.le ⟨y, m, rfl⟩).2
    rw [← LinearMap.mem_range, ← e, ← ρ.e.sum_repr v, map_sum]
    refine sum_mem fun ⟨σ, c⟩ _ => ?_
    rw [map_smul, mulVecLin_apply]
    refine Submodule.smul_mem _ _ ?_
    by_cases z : σ ∈ range ρ.J
    · obtain ⟨j, rfl⟩ := z
      by_cases c0 : c = 0
      · exact ⟨Pi.single j 1, by simp [c0, combinatorics_graph_eq_lem_5482, h_step_hyp_23788, Pi.single_apply]⟩
      · rw [(sum_eq_lem_1844 ρ _).pm (by rw [det_sum_prod_eq_lem]; fin_cases c <;> simp at c0 ⊢; norm_num)]; exact zero_mem _
    · rw [(sum_eq_lem_1844 ρ _).pm (by rw [Finset.sum_eq_zero fun j _ => LinearRecurrenceNs94.abs_eq_lem_1320 fun r => z ⟨j, r⟩]; simp)]; exact zero_mem _
  have cg : ∀ (α : CoreArithmeticNs1920 D.n ℚ) y, coeff_deg_sum_mem_lem α *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (mvpoly_poly_eq_lem_4 α y) := fun α y => ((matrix_linear_eq_of_matrix_lem_1158 _ y).trans (congrArg (· *ᵥ mvpoly_poly_eq_lem_10 y)
    (Matrix.ext fun i j => ofReal_ratCast _))).symm
  have tm : ∀ (α β : CoreArithmeticNs1920 D.n ℚ) y, mvpoly_poly_eq_lem_4 (D := D) (D' := D) (α * β) y = mvpoly_poly_eq_lem_4 α (mvpoly_poly_eq_lem_4 β y) := fun α β y =>
    (congrArg (· *ᵥ y) (matrix_eq_lem_2850 α β)).trans (mulVec_mulVec _ _ _).symm
  choose k hk using fun σ => (h_tendsto_hyp_100 σ).1
  choose β mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 _ using fun σ => (hk σ).2.2
  have g : ∀ σ, L.MatrixLinearNs2814 D.L (coeff_deg_sum_mem_lem (δ σ)) := fun σ => Top.U.MatrixLinearNs2806.matrix_det_eq_lem_2 ℂ (hk σ).2.1.1
  have fx : ∀ σ τ, coeff_deg_sum_mem_lem (δ σ) *ᵥ ρ.e (τ, 1) = ρ.e (τ, 1) := fun σ τ => Submodule.span_le
    (p := LinearMap.eqLocus (coeff_deg_sum_mem_lem (δ σ)).mulVecLin .id).2 (image_subset_iff.2 fun a m =>
      (Top.U.matrix_linear_eq_of_matrix_lem_294 (R := ℂ) _ a).trans (congrArg _ ((h_tendsto_hyp_100 σ).2.1 a m))) (ρ.tor τ)
  choose l hl using fun σ => LinearRecurrenceNs94.core_arithmetic_eq_lem_7054 ρ.wt (g σ) (fx σ)
  have mv : ∀ σ y u, ι u = D.co D.y₀ y → ι ((fun j => l σ (ρ.J j, 0)) * u) = D.co D.y₀ (mvpoly_poly_eq_lem_4 (δ σ) y) := fun σ y u e => by
    rw [matrix_norm_eq_lem_10 (g σ) (G' := coeff_deg_sum_mem_lem (β σ)) ((Top.U.matrix_eq_lem_2100 _ _).symm.trans (by rw [polynomial_rings_eq_lem_3516]; exact Top.U.matrix_eq_lem_1778))
      (smul_right_injective _ I_ne_zero (by simp only [← mulVec_smul, ρ.matrix_linear_eq_lem_1488, mulVec_sum, fx])) (cg _ y), ← e]
    simp only [h_step_hyp_23788, mulVec_sum, mulVec_smul, hl, smul_smul, Pi.mul_apply, mul_comm]
  obtain ⟨γ, g1, g2⟩ : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∏ j, ρ.e.coord (ρ.J j, 0) (D.co D.y₀ (arithmeticAction γ D.y₀)) ≠ 0 := by
    by_contra! q
    have ev : ∀ ξ : IsPolynomialRingsEqPred490 D.n ℂ, MvPolynomial.eval ξ (∏ j, ∑ i, .X i * .C (ρ.e.coord (ρ.J j, 0) fun s => if i = s then 1 else 0)) =
        ∏ j, ρ.e.coord (ρ.J j, 0) ξ := fun ξ => by
      simp only [map_prod, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      exact Finset.prod_congr rfl fun j _ => (LinearMap.pi_apply_eq_sum_univ _ ξ).symm
    obtain ⟨s, s0, s1, s2⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)).and
      (eventually_nhdsWithin_of_eventually_nhds (sum_ne_zero_of_abs_lem matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 p (h_eq_hyp_3574 1)))).exists
    have := (sum_le_lem_864 D M _ θ 𝒯 M0 LinearRecurrenceNs110 B).1 _ sumDef_200 _ (fun γ m => (ev _).trans (q γ m)) _ s1
    rw [ev, s2, ← map_smul] at this
    exact Finset.prod_ne_zero_iff.2 (fun j _ => by rw [cd]; simpa using s0) this
  have x0 : arithmeticAction γ D.y₀ ∈ D.X := (((card_abs_eq_lem_4 D M).1 γ).1 g1).1.2.le ⟨_, sumDef_200, rfl⟩
  obtain ⟨u, hu⟩ := polynomial_rings_eq_lem_3886 _ x0
  have core_arithmetic_eq_lem_12256 := (LinearMap.toContinuousLinearMap ι).analyticAt
  have := matrix_linear_prop_of_matrix_lem (Ω := ι ⁻¹' (D.co D.y₀ '' D.X)) (F := φ ∘ ι) (u := u) (Z := {u | ∃ t ∈ Submonoid.closure (range δ),
      mvpoly_poly_eq_lem_4 t (arithmeticAction γ D.y₀) ∈ D.X ∧ ι u = D.co D.y₀ (mvpoly_poly_eq_lem_4 t (arithmeticAction γ D.y₀))}) (fun σ j => l (ρ.J σ) (ρ.J j, 0))
    ((Set.ext fun u => ⟨fun m => polynomial_rings_le_lem_1078.ge ⟨m, ι u, h_eq_hyp_3574 u⟩, fun m => (polynomial_rings_le_lem_1078.le m).1⟩ : ι ⁻¹' O = ι ⁻¹' (D.co D.y₀ '' D.X)) ▸
      matrix_linear_le_lem_2040.preimage ι.continuous_of_finiteDimensional)
    (by
      rw [show D.co D.y₀ '' D.X = K.B.mulVecLin.restrictScalars ℝ '' K.Ω from Set.ext fun ξ => ⟨fun ⟨y, m, e⟩ =>
        ⟨_, (K.bij.2 y m).1, (K.bij.2 y m).2.2.trans e⟩, fun ⟨v, m, e⟩ => ⟨_, (K.bij.1 v m).1,
          ((K.bij.2 _ (K.bij.1 v m).1).2.2.symm.trans (congrArg _ (K.bij.1 v m).2)).trans e⟩⟩]
      exact (K.op.2.1.linear_image _).linear_preimage (ι.restrictScalars ℝ))
    (((LinearMap.toContinuousLinearMap (LinearMap.pi fun j => ρ.e.coord (ρ.J j, 0))).lipschitz.isBounded_image IsMvpolyPolyCardExistsPred10).subset
      fun u m => ⟨_, m, funext (cd u)⟩)
    ⟨_, sumDef_200, mvpoly_poly_supp_eq_zero_lem_18.trans (map_zero ι).symm⟩ (fun u m => (a _ m).comp (core_arithmetic_eq_lem_12256 u))
    (fun σ => Set.ext fun v => ⟨by rintro ⟨u, ⟨y, m, e⟩, rfl⟩; exact ⟨_, (hk _).2.1.2 y m, (mv _ y u e.symm).symm⟩, fun ⟨y, m, e⟩ => by
      obtain ⟨u, q⟩ := polynomial_rings_eq_lem_3886 _ ((mvpoly_poly_eq_lem_1986 (ρ.J σ)).2 y m)
      have := mv (ρ.J σ) (mvpoly_poly_eq_lem_4 (β (ρ.J σ)) y) u q
      rw [← tm, polynomial_rings_eq_lem_3516, MatrixLinearNs1944.matrix_linear_ne_zero_lem_240, e] at this
      exact ⟨u, ⟨_, (mvpoly_poly_eq_lem_1986 _).2 y m, q.symm⟩, funext fun j => (cd _ j).symm.trans ((congrArg _ this).trans (cd v j))⟩⟩)
    (fun k q => funext fun σ => by
      have lv : ∀ i, w.V.valuation (l (ρ.J σ) (ρ.J i, 0)) = if i = σ then w.V.valuation r else 1 := fun i => by
        have := (h_tendsto_hyp_100 (ρ.J σ)).2.2.2 _ (if i = σ then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by rw [ρ.wt]; simp [eq_comm]) (hl _ _)
        split_ifs at this ⊢ <;> simpa using this
      have := congrArg w.V.valuation (q σ)
      simp only [map_prod, map_zpow₀, lv, map_one, ite_pow, _root_.one_zpow, Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
      exact (zpow_eq_one_iff_right₀ zero_le' w.lt.ne).1 this)
    (fun σ u ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ => ⟨δ (ρ.J σ) * t, mul_mem (Submonoid.subset_closure ⟨_, rfl⟩) t1, by
      rw [tm]; exact ⟨(hk _).2.1.2 _ t2, mv _ _ u matrix_linear_le_lem_2088⟩⟩)
    (fun u ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ => ((congrArg φ matrix_linear_le_lem_2088).trans (b _ t2).symm).trans (h0 t t1 γ g1))
    ⟨1, one_mem _, by rw [MatrixLinearNs1944.matrix_linear_ne_zero_lem_240]; exact ⟨x0, hu⟩⟩ ⟨_, x0, hu.symm⟩
    fun j => (cd u j).symm.trans_ne (hu ▸ Finset.prod_ne_zero_iff.1 g2 j (Finset.mem_univ _))
  intro y m
  obtain ⟨v, e⟩ := polynomial_rings_eq_lem_3886 y m
  exact ((b y m).trans (congrArg φ e.symm)).trans (this v ⟨y, m, e.symm⟩)

end PureShimuraBounds.M.TorusFourierNs12
