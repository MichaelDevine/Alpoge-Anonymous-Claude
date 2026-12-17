import Proofs.NumberField.NumberFieldMvpolyPoly134
import Proofs.MvPolynomial.MvpolySubmoduleIdealIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z
open MvPolynomial Filter Topology
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
variable {κ κ' : Type} {η y : κ → ℂ} {s : ℕ}

lemma mvpoly_aeval_iff_lem_12 : y ∈ aux_sym_3093 η ↔ ∀ Q : MvPolynomial κ aux_sym_4014, aeval η Q = 0 → aeval y Q = 0 := by
  rw [aux_sym_3093, mvpolyIdealComplexDef_8, zeroLocus_span]
  refine ⟨fun h Q e => ?_, fun h P ⟨a, e⟩ => ?_⟩
  · rw [← aeval_map_algebraMap ℂ] at e ⊢
    exact h _ ⟨aux_sym_2832.aux_sym_10200.aux_iff_lem_10.2 ⟨Q, rfl⟩, e⟩
  · obtain ⟨Q, rfl⟩ := aux_sym_2832.aux_sym_10200.aux_iff_lem_10.1 a
    rw [aeval_map_algebraMap]
    exact h Q ((aeval_map_algebraMap ℂ η Q).symm.trans e)
lemma aux_lem_25322 : η ∈ aux_sym_3093 η := mvpoly_aeval_iff_lem_12.2 fun _ => id
lemma aux_mem_lem_166 (π : κ' → κ) (h : y ∈ aux_sym_3093 η) : y ∘ π ∈ aux_sym_3093 (η ∘ π) := mvpoly_aeval_iff_lem_12.2 fun Q e => by
  rw [← aeval_rename] at e ⊢
  exact mvpoly_aeval_iff_lem_12.1 h _ e
lemma aeval_eq_zero_of_mvpoly_lem_35 (h : y ∈ aux_sym_3093 η) (Q : MvPolynomial κ ℚ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap aux_sym_4014] at e ⊢
  exact mvpoly_aeval_iff_lem_12.1 h _ e
lemma of_mvpoly_complex_lem_61 {P : MvPolynomial κ ℂ} (h : y ∈ aux_sym_3093 η) (e : eval y P ≠ 0) : P ∉ mvpolyIdealComplexDef_8 aux_sym_4014 η := fun m => e (h P m)
variable [Fintype κ] [Fintype κ'] {I : Fin s → κ} {β β' : aux_sym_8737 s → κ → ℂ} {w : aux_sym_8737 s}
lemma aux_sym_4509.ev (h : aux_sym_4509 η I β w) : ∀ᶠ w' in 𝓝 w, aux_sym_4509 η I β w' := h.1.eventually_analyticAt.and h.2.eventually_nhds
lemma aux_sym_4509.aux_lem_361 (h : aux_sym_4509 η I β w) (u : ∀ᶠ y' in 𝓝 (β w), y' ∈ aux_sym_3093 η → y' = β' (y' ∘ I)) : β =ᶠ[𝓝 w] β' := by
  filter_upwards [h.2, h.1.continuousAt.eventually u] with z a b
  rw [b a.1, a.2]
lemma aux_sym_4509.comp (π : κ' → κ) {I' : Fin s → κ'} (h : aux_sym_4509 η (π ∘ I') β w) : aux_sym_4509 (η ∘ π) I' (fun z => β z ∘ π) w :=
  ⟨analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h.1 (π j), h.2.mono fun _ a => ⟨aux_mem_lem_166 π a.1, a.2⟩⟩
lemma aux_sym_4509.congr (h : aux_sym_4509 η I β w) (e : β =ᶠ[𝓝 w] β') : aux_sym_4509 η I β' w :=
  ⟨h.1.congr e, (h.2.and e).mono fun _ a => a.2 ▸ a.1⟩
variable {A : aux_sym_8737 s → Fin s → aux_sym_8737 s} {f f' : aux_sym_8737 s → ℂ}
lemma complex_deriv_lem_181 (e : f =ᶠ[𝓝 w] f') : ∀ l, aux_sym_1254 A l f =ᶠ[𝓝 w] aux_sym_1254 A l f'
  | [] => e
  | a :: l => (complex_deriv_lem_181 e l).fderiv.mono fun p h => congrArg (fun T : aux_sym_8737 s →L[ℂ] ℂ => T (A p a)) h
lemma AuxNs251.congr {i : ℕ} {x : ℝ} (h : AuxNs251 A i f w x) (e : f =ᶠ[𝓝 w] f') : AuxNs251 A i f' w x := fun l hl =>
  (complex_deriv_lem_181 e l).self_of_nhds ▸ h l hl
lemma aux_eq_lem_1532 {i : ℕ} {g g' : AuxNs133 s i → aux_sym_8737 s → ℂ} (e : ∀ μ, g μ =ᶠ[𝓝 w] g' μ) : aux_decl_357 A g w = aux_decl_357 A g' w :=
  congrArg Matrix.det (Matrix.ext fun _ μ => (complex_deriv_lem_181 (e μ) _).self_of_nhds)
lemma complex_analytic_lem_41 (a : AnalyticAt ℂ A w) (h : AnalyticAt ℂ f w) : ∀ l, AnalyticAt ℂ (aux_sym_1254 A l f) w
  | [] => h
  | b :: l => ((ContinuousLinearMap.id ℂ (aux_sym_8737 s →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ (complex_analytic_lem_41 a h l).fderiv
      (analyticAt_pi_iff.1 a b)
lemma complex_analytic_lem_82 {i : ℕ} {g : AuxNs133 s i → aux_sym_8737 s → ℂ} (a : AnalyticAt ℂ A w) (h : ∀ μ, AnalyticAt ℂ (g μ) w) : AnalyticAt ℂ (aux_decl_357 A g) w := by
  unfold aux_decl_357
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun _ _ => complex_analytic_lem_41 a (h _) _)

end aux_sym_6671.Z
