import Proofs.ComplexAnalytic.ZLinearRecurrenceNs138
import Proofs.TensorLiouville.MatrixLinearNs2724SchemesCurvesIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z
open MvPolynomial Filter Topology
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2)
variable {κ κ' : Type} {η y : κ → ℂ} {s : ℕ}

lemma mvpoly_poly_eq_zero_lem_256 : y ∈ IsArtinGaloisLtPred22 η ↔ ∀ Q : MvPolynomial κ AlgebraicNumbers, aeval η Q = 0 → aeval y Q = 0 := by
  rw [IsArtinGaloisLtPred22, IsMvpolyPolyIdealEqZeroPred2, zeroLocus_span]
  refine ⟨fun h Q e => ?_, fun h P ⟨a, e⟩ => ?_⟩
  · rw [← aeval_map_algebraMap ℂ] at e ⊢
    exact h _ ⟨OptimalSubvarieties.MatrixLinearNs2724.schemes_curves_iff_lem.2 ⟨Q, rfl⟩, e⟩
  · obtain ⟨Q, rfl⟩ := OptimalSubvarieties.MatrixLinearNs2724.schemes_curves_iff_lem.1 a
    rw [aeval_map_algebraMap]
    exact h Q ((aeval_map_algebraMap ℂ η Q).symm.trans e)
lemma artin_galois_eq_lem_7946 : η ∈ IsArtinGaloisLtPred22 η := mvpoly_poly_eq_zero_lem_256.2 fun _ => id
lemma mvpoly_poly_eq_zero_lem_24 (π : κ' → κ) (h : y ∈ IsArtinGaloisLtPred22 η) : y ∘ π ∈ IsArtinGaloisLtPred22 (η ∘ π) := mvpoly_poly_eq_zero_lem_256.2 fun Q e => by
  rw [← aeval_rename] at e ⊢
  exact mvpoly_poly_eq_zero_lem_256.1 h _ e
lemma mvpoly_poly_ne_zero_lem_190 (h : y ∈ IsArtinGaloisLtPred22 η) (Q : MvPolynomial κ ℚ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap AlgebraicNumbers] at e ⊢
  exact mvpoly_poly_eq_zero_lem_256.1 h _ e
lemma matrix_linear_eventually_of_mvpoly_poly_lem_4 {P : MvPolynomial κ ℂ} (h : y ∈ IsArtinGaloisLtPred22 η) (e : eval y P ≠ 0) : P ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η := fun m => e (h P m)
variable [Fintype κ] [Fintype κ'] {I : Fin s → κ} {β β' : LinearRecurrenceNs138 s → κ → ℂ} {w : LinearRecurrenceNs138 s}
lemma CoreArithmeticStepNs2.ev (h : CoreArithmeticStepNs2 η I β w) : ∀ᶠ w' in 𝓝 w, CoreArithmeticStepNs2 η I β w' := h.1.eventually_analyticAt.and h.2.eventually_nhds
lemma CoreArithmeticStepNs2.matrix_linear_eq_of_mvpoly_poly_lem_8 (h : CoreArithmeticStepNs2 η I β w) (u : ∀ᶠ y' in 𝓝 (β w), y' ∈ IsArtinGaloisLtPred22 η → y' = β' (y' ∘ I)) : β =ᶠ[𝓝 w] β' := by
  filter_upwards [h.2, h.1.continuousAt.eventually u] with z a b
  rw [b a.1, a.2]
lemma CoreArithmeticStepNs2.comp (π : κ' → κ) {I' : Fin s → κ'} (h : CoreArithmeticStepNs2 η (π ∘ I') β w) : CoreArithmeticStepNs2 (η ∘ π) I' (fun z => β z ∘ π) w :=
  ⟨analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h.1 (π j), h.2.mono fun _ a => ⟨mvpoly_poly_eq_zero_lem_24 π a.1, a.2⟩⟩
lemma CoreArithmeticStepNs2.congr (h : CoreArithmeticStepNs2 η I β w) (e : β =ᶠ[𝓝 w] β') : CoreArithmeticStepNs2 η I β' w :=
  ⟨h.1.congr e, (h.2.and e).mono fun _ a => a.2 ▸ a.1⟩
variable {A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s} {f f' : LinearRecurrenceNs138 s → ℂ}
lemma matrix_linear_prop_of_deriv_abs_lem (e : f =ᶠ[𝓝 w] f') : ∀ l, abs_lt_lem_58 A l f =ᶠ[𝓝 w] abs_lt_lem_58 A l f'
  | [] => e
  | a :: l => (matrix_linear_prop_of_deriv_abs_lem e l).fderiv.mono fun p h => congrArg (fun T : LinearRecurrenceNs138 s →L[ℂ] ℂ => T (A p a)) h
lemma MatrixLinearNs84.congr {i : ℕ} {x : ℝ} (h : MatrixLinearNs84 A i f w x) (e : f =ᶠ[𝓝 w] f') : MatrixLinearNs84 A i f' w x := fun l hl =>
  (matrix_linear_prop_of_deriv_abs_lem e l).self_of_nhds ▸ h l hl
lemma det_eq_lem_24 {i : ℕ} {g g' : MatrixLinearNs36 s i → LinearRecurrenceNs138 s → ℂ} (e : ∀ μ, g μ =ᶠ[𝓝 w] g' μ) : deriv_dvd_lem A g w = deriv_dvd_lem A g' w :=
  congrArg Matrix.det (Matrix.ext fun _ μ => (matrix_linear_prop_of_deriv_abs_lem (e μ) _).self_of_nhds)
lemma matrix_linear_prop_of_cont_deriv_lem (a : AnalyticAt ℂ A w) (h : AnalyticAt ℂ f w) : ∀ l, AnalyticAt ℂ (abs_lt_lem_58 A l f) w
  | [] => h
  | b :: l => ((ContinuousLinearMap.id ℂ (LinearRecurrenceNs138 s →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ (matrix_linear_prop_of_cont_deriv_lem a h l).fderiv
      (analyticAt_pi_iff.1 a b)
lemma matrix_det_eq_lem_192 {i : ℕ} {g : MatrixLinearNs36 s i → LinearRecurrenceNs138 s → ℂ} (a : AnalyticAt ℂ A w) (h : ∀ μ, AnalyticAt ℂ (g μ) w) : AnalyticAt ℂ (deriv_dvd_lem A g) w := by
  unfold deriv_dvd_lem
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun _ _ => matrix_linear_prop_of_cont_deriv_lem a (h _) _)

end PureShimura.Z
