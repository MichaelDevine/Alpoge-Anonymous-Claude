import Proofs.MatrixLinear.MatrixLinearRingNs4PolyCoeffMem
import Proofs.ComplexAnalytic.ComplexAnalyticNs70MvpolyPolyIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.TensorLiouvilleNs194.MatrixLinearRingNs4
open PureShimura MvPolynomial PureShimuraBounds.K Metric Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open ComplexAnalyticNs70 (artin_galois_eq_of_mvpoly_poly_lem_38 complex_analytic_eq_lem_754)
variable {B κ μ : Type} {k : ℕ} {a : μ → MvPolynomial κ ℂ}

theorem val_lt_lem_92 {X : Set B} (θ : B → κ → ℂ) {y} (m : y ∈ X) : θ y ∈ ArtinGaloisNs2926 X θ := ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
theorem diff_on_diff_eq_lem {D : PolynomialRingsNs280} (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (p : IsPolynomialRingsEqPred490 D.n ℝ → μ → ℂ) : ArtinGaloisNs2926 D.X p = ArtinGaloisNs2926 c.Ω fun v => p (c.pt v) := Set.ext fun _ =>
  ⟨fun ⟨y, m, h⟩ => ⟨c.cd y, (c.bij.2 y m).1, by simpa only [(c.bij.2 y m).2.1] using h⟩, fun ⟨v, m, h⟩ => ⟨_, (c.bij.1 v m).1, h⟩⟩

section
variable [Fintype κ] [Fintype μ] [DecidableEq κ] {N : ℕ} {Ω : Set (Fin N → ℂ)} {θ : (Fin N → ℂ) → κ → ℂ} {γ : ℂ → μ × CoreArithmeticNs2062 κ k → ℂ}
theorem abelian_heights_lt_lem_46 (matrix_linear_eq_lem_6810 : DifferentiableOn ℂ θ Ω) (d : DifferentiableOn ℂ γ (ball 0 1)) :
    DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem (γ p.1)) (θ p.2)) (ball 0 1 ×ˢ Ω) := differentiableOn_pi.2 fun m => by
  have e : ∀ (w : CoreArithmeticNs2062 κ k) (x : κ → ℂ), ∏ i, x i ^ (w i).1 = eval x (∏ i, X i ^ (w i).1) := fun w x => by simp
  simp only [MatrixLinearNs98, poly_coeff_mem_of_mvpoly_lem, coeff_sum_prod_eq_lem_2]
  refine .fun_sum fun w _ => .mul ((differentiableOn_pi.1 d (m, w)).comp differentiableOn_fst fun _ h => h.1) ?_
  exact ((AnalyticOnNhd.eval_mvPolynomial _).differentiableOn.comp (matrix_linear_eq_lem_6810.comp differentiableOn_snd fun _ h => h.2)
    fun _ _ => Set.mem_univ _).congr fun p _ => e w _
theorem matrix_linear_prop_of_matrix_lem (convexMeasureDef_662 : IsSchemesCurvesExistsPred116) (polynomial_rings_eq_lem_3886 : IsMvpolyPolyMemPred14) (o : IsOpen Ω) (IsMvpolyPolyCardExistsPred10 : Bornology.IsBounded Ω) (matrix_linear_eq_lem_6810 : DifferentiableOn ℂ θ Ω) (IsHasSumEqPred : IsAnalyticExistsPred Ω θ) (linear_recurrence_eq_lem_476 : 0 < k)
    {Y' : Set (μ → ℂ)} (z : 0 ∉ Y') (d : DifferentiableOn ℂ γ (ball 0 1)) (g : ∀ t ∈ ball (0 : ℂ) 1, CoreArithmeticNs3170 (ArtinGaloisNs2926 Ω θ) Y' k (poly_coeff_mem_of_mvpoly_lem (γ t)))
    (L : sum_eq_lem_420 Ω fun v => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem (γ 0)) (θ v)) {x} (m : x ∈ ArtinGaloisNs2926 Ω θ) :
    ∃ e : ℂ, HasDerivAt (fun t => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem (γ t)) x) (e • MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem (γ 0)) x) 0 := by
  obtain ⟨v, m, s, s0, rfl⟩ := m
  have matrixLinearDef_936 := g 0 (mem_ball_self one_pos)
  have E := (complex_analytic_eq_lem_754 matrixLinearDef_936.hom linear_recurrence_eq_lem_476 Ω θ).symm.trans matrixLinearDef_936.im
  have im : ∀ t ∈ ball (0 : ℂ) 1, ∀ v ∈ Ω, MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem (γ t)) (θ v) ∈ Y' := fun t u v m => (g t u).im.le ⟨_, val_lt_lem_92 θ m, rfl⟩
  have polynomial_rings_prop_lem_664 := abelian_heights_lt_lem_46 matrix_linear_eq_lem_6810 d
  have h_step_hyp_19030 : IsAnalyticExistsPred Ω fun v => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem (γ 0)) (θ v) := fun v m v' m' p => by
    obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := IsHasSumEqPred v m v' m' (matrixLinearDef_936.inj _ (val_lt_lem_92 θ m) _ (val_lt_lem_92 θ m') p)
    exact ⟨f, f1, f2, fun w o => ⟨(linear_recurrence_eq_lem_228 w o).1, ComplexAnalyticNs70.polynomial_rings_eq_lem_6634 matrixLinearDef_936.hom (linear_recurrence_eq_lem_228 w o).2⟩⟩
  have nz : ∀ v ∈ Ω, MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem (γ 0)) (θ v) ≠ 0 := fun v m q => z (by rw [← q]; exact im 0 (mem_ball_self one_pos) v m)
  obtain ⟨ε, h'⟩ := polynomial_rings_eq_lem_3886 N μ Ω _ o IsMvpolyPolyCardExistsPred10 polynomial_rings_prop_lem_664 (convexMeasureDef_662 N μ Ω _ o L h_step_hyp_19030) (fun v m => ⟨nz v m, fun t u => E.ge (im t u v m)⟩) v m
  have d0 : DifferentiableAt ℂ (fun t => MatrixLinearNs98 (poly_coeff_mem_of_mvpoly_lem (γ t)) (θ v)) 0 :=
    (polynomial_rings_prop_lem_664.comp (f := fun t : ℂ => (t, v)) (differentiableOn_id.prodMk (differentiableOn_const v)) fun _ u => ⟨u, m⟩).differentiableAt
      (ball_mem_nhds 0 one_pos)
  refine ⟨ε, ?_⟩
  rw [artin_galois_eq_of_mvpoly_poly_lem_38 matrixLinearDef_936.hom, smul_comm]
  exact ((d0.hasDerivAt.congr_deriv h').const_smul (s ^ k)).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => artin_galois_eq_of_mvpoly_poly_lem_38 (g t u).hom s _)
end

theorem ExpStruct28 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (convexMeasureDef_642 : IsAnalyticEqPred2) (l1 : MvpolyPolyAnalyticStruct6) (convexMeasureDef_662 : IsSchemesCurvesExistsPred116) (polynomial_rings_eq_lem_3886 : IsMvpolyPolyMemPred14) (abs_ne_zero_of_mvpoly_poly_lem_22 : MvpolyPolyStruct144) (core_arithmetic_eq_lem_9302 : IsExpNormExistsPred6) : IsCardExistsPred134 := by
  intro D M κ _ θ 𝒯 M0 LinearRecurrenceNs110 B μ _ k a₀ linear_recurrence_eq_lem_476 h core_arithmetic_iff_lem_206 R b n n' l y y'
  classical
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨matrix_linear_eq_lem_6810, li, IsHasSumEqPred⟩ := convexMeasureDef_642 D M κ θ 𝒯 M0 LinearRecurrenceNs110 B c
  have convexMeasureDef_82 : MatrixLinearNs92 c.Ω (fun v => θ (c.pt v)) fun v => MatrixLinearNs98 a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_iff_lem_206 _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => core_arithmetic_ne_zero_lem_70 _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := l1 _ κ μ c.Ω _ k a₀ c.op.1 matrix_linear_eq_lem_6810 li linear_recurrence_eq_lem_476 h convexMeasureDef_82
  rw [diff_on_diff_eq_lem c θ] at y
  rw [diff_on_diff_eq_lem c fun y => MatrixLinearNs98 a₀ (θ y)] at y'
  have z : 0 ∉ ArtinGaloisNs2926 c.Ω fun v => MatrixLinearNs98 a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (convexMeasureDef_82 v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small abs_ne_zero_of_mvpoly_poly_lem_22 core_arithmetic_eq_lem_9302 b n n' l y y' z g₀ fun γ d g x m =>
    matrix_linear_prop_of_matrix_lem convexMeasureDef_662 polynomial_rings_eq_lem_3886 c.op.1 c.op.2.2.1 matrix_linear_eq_lem_6810.differentiableOn IsHasSumEqPred linear_recurrence_eq_lem_476 z d g (L _ (g 0 (mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((diff_on_diff_eq_lem c θ).le (val_lt_lem_92 θ m))⟩

end PureShimuraBounds.TensorLiouvilleNs194.MatrixLinearRingNs4
