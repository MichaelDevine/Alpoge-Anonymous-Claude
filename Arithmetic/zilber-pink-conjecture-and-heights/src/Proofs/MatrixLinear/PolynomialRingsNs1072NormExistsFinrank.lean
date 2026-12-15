import Proofs.CombinatoricsGraph.PolynomialRingsNs1072ConvexMeasureNs1988
import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix Complex Metric Filter Topology PureShimura.L PureShimura.Z.PolynomialRingsNs1000
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {D : PolynomialRingsNs280}

theorem norm_exists_of_finrank_submodule_lem {M κ : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [Fintype κ] (S : Submodule ℂ M) {e : ℕ}
    (h : Module.finrank ℂ S = e) (Λ : M →ₗ[ℂ] κ → ℂ) (inj : ∀ ξ ∈ S, Λ ξ = 0 → ξ = 0) :
    ∃ I : Fin e → κ, ∀ τ, ∃ ξ ∈ S, Λ ξ ∘ I = τ ∧ ‖Λ ξ‖ ≤ e * ‖τ‖ := by
  let b := (Module.finBasisOfFinrankEq ℂ S h).equivFun.symm
  have k : ∀ v, LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap) *ᵥ v = Λ (b v) := fun v => LinearMap.toMatrix'_mulVec _ v
  obtain ⟨I, hI⟩ := polynomial_rings_eq_lem_4394 (LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap)) fun v z =>
    b.map_eq_zero_iff.1 (Subtype.ext (inj _ (b v).2 ((k v).symm.trans z)))
  refine ⟨I, fun τ => ?_⟩
  obtain ⟨v, a⟩ := hI τ
  rw [k] at a
  exact ⟨_, (b v).2, a⟩

theorem polynomial_rings_exists_lem_350 (c : ComplexAnalyticNs30 D) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ) (ε K : ℝ), 0 < ε ∧ 0 < K ∧
    DifferentiableOn ℂ Φ (ball (polynomial_rings_eq_lem_74 1) ε) ∧ (∀ h ∈ ball (polynomial_rings_eq_lem_74 1) ε, ‖Φ h - c.cd D.y₀‖ ≤ K * ‖h - polynomial_rings_eq_lem_74 1‖) ∧
    (∀ Z, fderiv ℂ Φ (polynomial_rings_eq_lem_74 1) (polynomial_rings_eq_lem_74 (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, CoreArithmeticNs1730 D h → polynomial_rings_eq_lem_74 (h.map ofReal) ∈ ball (polynomial_rings_eq_lem_74 1) ε → c.pt (Φ (polynomial_rings_eq_lem_74 (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (D := D)
  obtain ⟨F, PolynomialRingsNs1186, MatrixLinearNs1124⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c
  obtain ⟨Φ, core_arithmetic_mem_of_det_lem, det_deriv_ne_zero_lem, k⟩ := IsNormAbsLtPred D _ m0 _ m0
  replace core_arithmetic_mem_of_det_lem : AnalyticAt ℂ Φ (polynomial_rings_eq_lem_74 1) := core_arithmetic_mem_of_det_lem
  have linear_recurrence_eq_lem_486 : ∀ᶠ g in 𝓝 (polynomial_rings_eq_lem_74 (1 : CoreArithmeticNs1920 D.n ℂ)), N.MatrixLinearNs34 D g → ∃ y ∈ Set.univ, N.IsTensorLiouvilleMemPred2 D g D.y₀ y ∧ D.co D.y₀ y = Φ g := k _ univ_mem
  have linear_recurrence_eq_lem_500 : ∀ᶠ g in 𝓝 (polynomial_rings_eq_lem_74 (1 : CoreArithmeticNs1920 D.n ℂ)), ∀ h, CoreArithmeticNs1730 D h → polynomial_rings_eq_lem_74 (h.map ofReal) = g → F (Φ g) = c.cd (h *ᵥ D.y₀) := linear_recurrence_eq_lem_486.mono fun g a h r e => by
    subst e
    obtain ⟨y, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := a (det_eq_lem_268 r.1)
    rw [← polynomial_rings_eq_lem_4406, CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_lem_2154 mvpoly_poly_eq_lem_1986]
    exact MatrixLinearNs1124 _ (r.2 _ m0)
  have a2 : AnalyticAt ℂ (fun g => F (Φ g)) (polynomial_rings_eq_lem_74 1) := (ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 F _).comp core_arithmetic_mem_of_det_lem
  have e1 : F (Φ (polynomial_rings_eq_lem_74 1)) = c.cd D.y₀ := (linear_recurrence_eq_lem_500.self_of_nhds 1 ⟨N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_90, fun y hy => by rwa [one_mulVec]⟩
    (congrArg polynomial_rings_eq_lem_74 (Matrix.map_one _ ofReal_zero ofReal_one))).trans (by rw [one_mulVec])
  obtain ⟨K, K0, hK⟩ := Asymptotics.isBigO_iff'.1 a2.differentiableAt.isBigO_sub
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (a2.eventually_analyticAt.and (hK.and linear_recurrence_eq_lem_500))
  refine ⟨fun g => F (Φ g), F ∘ₗ (D.pm D.y₀).mulVecLin, ε, K, ε0, K0, fun g hg => (hε g hg).1.differentiableAt.differentiableWithinAt,
    fun g hg => e1 ▸ (hε g hg).2.1, fun Z => ⟨?_, ?_⟩, fun h r hg => ?_⟩
  · have := ((LinearMap.toContinuousLinearMap F).hasFDerivAt.comp (polynomial_rings_eq_lem_74 1) core_arithmetic_mem_of_det_lem.differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (· (polynomial_rings_eq_lem_74 (ad D.L ℂ Z))) this).trans (congrArg F (det_deriv_ne_zero_lem Z rfl))
  · obtain ⟨w, hw⟩ := ComplexAnalyticNs6.ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem c matrix_linear_eq_lem_10916 submodule_eq_lem_448 Z
    show c.B *ᵥ F (D.pm D.y₀ *ᵥ Z) = _
    rw [← hw, PolynomialRingsNs1186]
  · exact (congrArg c.pt ((hε _ hg).2.2 h r rfl)).trans (c.bij.2 _ (r.2 _ m0)).2.1

theorem val_mem_lem {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {n : ℕ} {δ K L ε r W : ℝ} {H A : E → CoreArithmeticNs1920 n ℂ} (h : ConvexMeasureNs1988 δ K H 1 A) (δ0 : 0 < δ) {Φ : (Fin n → Fin n → ℂ) → F} {v : F}
    (ε0 : 0 < ε) (h_eq_hyp_7516 : 0 < L) (d : DifferentiableOn ℂ Φ (ball (polynomial_rings_eq_lem_74 1) ε)) (l : ∀ g ∈ ball (polynomial_rings_eq_lem_74 1) ε, ‖Φ g - v‖ ≤ L * ‖g - polynomial_rings_eq_lem_74 1‖)
    {U : F → G} (abelianHeightsDef_526 : 0 < r) (u : DifferentiableOn ℂ U (ball v r)) (CoreArithmeticNs2152 : 0 < W) (abelianHeightsDef_260 : δ⁻¹ ≤ W) (complexAnalyticDef_38 : 2 * K / δ * ε⁻¹ ≤ W)
    (complexAnalyticDef_128 : L * (2 * K / δ) * r⁻¹ ≤ W) : (∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ polynomial_rings_eq_lem_74 (H z) ∈ ball (polynomial_rings_eq_lem_74 1) ε ∧ Φ (polynomial_rings_eq_lem_74 (H z)) ∈ ball v r) ∧
      DifferentiableOn ℂ (fun z => U (Φ (polynomial_rings_eq_lem_74 (H z)))) (ball 0 W⁻¹) ∧
        ∀ w, fderiv ℂ (fun z => U (Φ (polynomial_rings_eq_lem_74 (H z)))) 0 w = fderiv ℂ U v (fderiv ℂ Φ (polynomial_rings_eq_lem_74 1) (polynomial_rings_eq_lem_74 (A w))) := by
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := h.deriv_eq_lem_6 δ0
  have s : ∀ {z : E} {k e : ℝ}, z ∈ ball (0 : E) W⁻¹ → 0 < e → k * e⁻¹ ≤ W → k * ‖z‖ < e := fun {z k e} hz e0 a => by
    rw [mul_inv_le_iff₀ e0] at a
    rw [mem_ball_zero_iff, ← mul_one W⁻¹, lt_inv_mul_iff₀ CoreArithmeticNs2152] at hz
    exact (mul_le_mul_of_nonneg_right a (norm_nonneg z)).trans_lt (by rw [mul_right_comm]; exact mul_lt_of_lt_one_left e0 hz)
  have m : ∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ polynomial_rings_eq_lem_74 (H z) ∈ ball (polynomial_rings_eq_lem_74 1) ε ∧ Φ (polynomial_rings_eq_lem_74 (H z)) ∈ ball v r := fun z hz => by
    have a1 : ‖z‖ < δ := (one_mul _).symm.trans_lt (s hz δ0 (by rwa [one_mul]))
    have a2 := f2 z (mem_ball_zero_iff.2 a1)
    have a3 := mem_ball_iff_norm.2 (a2.trans_lt (s hz ε0 complexAnalyticDef_38))
    exact ⟨a1, a3, mem_ball_iff_norm.2 (((l _ a3).trans (mul_le_mul_of_nonneg_left a2 h_eq_hyp_7516.le)).trans_lt
      ((mul_assoc _ _ _).symm.trans_lt (s hz abelianHeightsDef_526 complexAnalyticDef_128)))⟩
  refine ⟨m, u.comp (d.comp (f1.mono fun z hz => mem_ball_zero_iff.2 (m z hz).1) fun z hz => (m z hz).2.1) fun z hz => (m z hz).2.2,
    fun w => ?_⟩
  have e1 : polynomial_rings_eq_lem_74 1 = polynomial_rings_eq_lem_74 (H 0) := by rw [h.zero]
  have e2 : v = Φ (polynomial_rings_eq_lem_74 (H 0)) := by
    have := l _ (mem_ball_self ε0)
    rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
    rw [← e1, this]
  have d1 := (f1.differentiableAt (ball_mem_nhds _ δ0)).hasFDerivAt
  have d2 := (d.differentiableAt (ball_mem_nhds _ ε0)).hasFDerivAt
  have d3 := (u.differentiableAt (ball_mem_nhds _ abelianHeightsDef_526)).hasFDerivAt
  rw [← linear_recurrence_eq_lem_228]
  generalize fderiv ℂ U v = U' at d3 ⊢
  generalize fderiv ℂ Φ (polynomial_rings_eq_lem_74 1) = Φ' at d2 ⊢
  rw [e1] at d2
  rw [e2] at d3
  exact congrArg (· w) (HasFDerivAt.comp (f := fun z => Φ (polynomial_rings_eq_lem_74 (H z))) 0 d3 (HasFDerivAt.comp (f := fun z => polynomial_rings_eq_lem_74 (H z)) 0 d2 d1)).fderiv

theorem deriv_norm_le_of_diff_on_diff_lem_10 {N : ℕ} {U : (Fin N → ℂ) → Fin N → ℂ} {v : Fin N → ℂ} {E : ℝ} (CoreArithmeticNs3744 : 1 ≤ E) (u : DifferentiableOn ℂ U (ball v E⁻¹))
    (b : ∀ z ∈ ball v E⁻¹, ‖U z‖ ≤ 3) (d : E⁻¹ ≤ ‖(fderiv ℂ U v).det‖) (w : Fin N → ℂ) :
    ‖w‖ ≤ E * (N * (N.factorial * (6 * E) ^ N) * ‖fderiv ℂ U v w‖) := by
  have PolynomialRingsNs1206 : 0 < E := one_pos.trans_le CoreArithmeticNs3744
  have s := deriv_norm_le_lem_2 (inv_pos.2 PolynomialRingsNs1206) u b
  have k := matrix_abs_le_of_sum_lem (M := LinearMap.toMatrix' (fderiv ℂ U v).toLinearMap) (x := 6 * E) (by linarith) (fun i j =>
    (norm_le_pi_norm (fderiv ℂ U v (Pi.single j 1)) i).trans (((fderiv ℂ U v).le_opNorm _).trans (by
      rw [Pi.norm_single, norm_one, mul_one]; exact s.trans_eq (by rw [div_inv_eq_mul]; norm_num)))) w
  rw [LinearMap.det_toMatrix', LinearMap.toMatrix'_mulVec, Fintype.card_fin] at k
  rw [← inv_mul_le_iff₀ PolynomialRingsNs1206]
  exact (mul_le_mul_of_nonneg_right d (norm_nonneg w)).trans k

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
