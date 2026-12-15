import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma matrix_linear_eq_zero_of_submodule_lem_4 {W : MatrixLinearNs626 X n} {A : Set (X → ℂ)} (hA : ∀ f ∈ A, W.ComplexAnalyticNs154 f ∧ ∀ x ∉ W.Ω, f x = 0)
    {f : X → ℂ} (hf : f ∈ Submodule.span ℂ A) : W.ComplexAnalyticNs154 f ∧ ∀ x ∉ W.Ω, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hA g hg
  | zero => exact ⟨fun O σ _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩
  | add g g' _ _ hg hg' =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx, hg'.2 x hx]⟩
    exact (hg.1 O σ hσ).add (hg'.1 O σ hσ)
  | smul c g _ hg =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx]⟩
    exact (hg.1 O σ hσ).const_smul c

private lemma matrix_linear_mem_lem_460 {W : MatrixLinearNs626 X n} {φ β ψ : X → ℝ} {h f : X → ℂ} (k : ℕ)
    (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.core_arithmetic_eq_lem_244 β) (hf : f ∈ W.matrix_linear_eventually_lem_2 φ) :
    (fun x => h x ^ k) * f ∈ W.matrix_linear_eventually_lem_2 ψ := by
  obtain ⟨h_step_hyp_59684, witt_subspace_eq_zero_lem_174, C, hC⟩ := hh
  obtain ⟨h_step_hyp_3604, h_step_hyp_24586, h_eq_hyp_316⟩ := hf
  refine ⟨fun O σ hσ => ?_, fun x hx => by simp [h_step_hyp_24586 x hx], ?_⟩
  · exact ((h_step_hyp_59684 O σ hσ).pow k).mul (h_step_hyp_3604 O σ hσ)
  set C₀ := max C 0
  have key : ∀ x ∈ W.Ω, ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) ≤
      ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
    intro x hx
    have hb : ‖h x‖ ^ 2 ≤ C₀ * Real.exp (β x) :=
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    simp only [Pi.mul_apply, hψ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hC₀ _)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k = Real.exp (-φ x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have deriv_coeff_nat_deg_le_lem_6 : (‖h x‖ ^ 2) ^ k ≤ (C₀ * Real.exp (β x)) ^ k := pow_le_pow_left₀ (sq_nonneg _) hb k
    calc ‖h x ^ k * f x‖ ^ 2 * Real.exp (-(φ x + k * β x))
        = (‖h x‖ ^ 2) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) := by
          rw [norm_mul, norm_pow]; ring
      _ ≤ (C₀ * Real.exp (β x)) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) :=
          mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 (by positivity)
      _ = C₀ ^ k * (‖f x‖ ^ 2 * (Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k)) := by ring
      _ = C₀ ^ k * (‖f x‖ ^ 2 * Real.exp (-φ x)) := by rw [e1]
  calc W.mass_2 (fun x => ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)))
      ≤ W.mass_2 (fun x => ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))) := by
        refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => key x x.2.1
    _ = ENNReal.ofReal (C₀ ^ k) * W.mass_2 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
        simp only [MatrixLinearNs626.mass_2, ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_eq_hyp_316

private lemma matrix_linear_le_of_submodule_abs_lem_2 (deriv_sum_eq_of_analytic_lem : IsMvpolyPolyDerivNeZeroPred) {W : MatrixLinearNs626 X n} (hW : W.IsMvpolyPolyAbsNeZeroPred2) {φ β ψ : X → ℝ}
    {h : X → ℂ} (k : ℕ) (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.core_arithmetic_eq_lem_244 β)
    (h_cont_eq_hyp : W.Ω ⊆ closure {x ∈ W.Ω | h x ≠ 0}) (hfin : Module.Finite ℂ (Submodule.span ℂ (W.matrix_linear_eventually_lem_2 ψ))) :
    dim (W.matrix_linear_eventually_lem_2 φ) ≤ dim (W.matrix_linear_eventually_lem_2 ψ) := by
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := deriv_sum_eq_of_analytic_lem n X W hW
  set M : (X → ℂ) →ₗ[ℂ] (X → ℂ) := LinearMap.mulLeft ℂ (fun x => h x ^ k)
  have mvpoly_poly_coeff_eq_lem_106 : (Submodule.span ℂ (W.matrix_linear_eventually_lem_2 φ)).map M ≤ Submodule.span ℂ (W.matrix_linear_eventually_lem_2 ψ) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, hf, rfl⟩
    exact matrix_linear_mem_lem_460 k hψ hh hf
  let L : Submodule.span ℂ (W.matrix_linear_eventually_lem_2 φ) →ₗ[ℂ] Submodule.span ℂ (W.matrix_linear_eventually_lem_2 ψ) :=
    (M.comp (Submodule.span ℂ (W.matrix_linear_eventually_lem_2 φ)).subtype).codRestrict _ fun f => mvpoly_poly_coeff_eq_lem_106 (Submodule.mem_map_of_mem f.2)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h_step_hyp_39566
    have hMf : ∀ x, h x ^ k * f x = 0 := fun x => congrFun (congrArg Subtype.val h_step_hyp_39566) x
    obtain ⟨h_step_hyp_3604, h_step_hyp_24586⟩ := matrix_linear_eq_zero_of_submodule_lem_4 (fun g hg => ⟨hg.1, hg.2.1⟩) hf
    have hcont := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.2.1 f h_step_hyp_3604
    have heq : EqOn f 0 W.Ω := by
      refine EqOn.of_subset_closure (s := {x ∈ W.Ω | h x ≠ 0}) ?_ hcont continuousOn_const
        (fun x hx => hx.1) h_cont_eq_hyp
      intro x hx
      simpa [hx.2] using hMf x
    ext x
    by_cases hx : x ∈ W.Ω
    · exact heq hx
    · exact h_step_hyp_24586 x hx
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma matrix_linear_subset_lem {X' : Type} [TopologicalSpace X'] {π : X' → X} {s D : Set X}
    (hπ : IsCoveringMapOn π s) (hD : s ⊆ closure D) : π ⁻¹' s ⊆ closure (π ⁻¹' D) := by
  intro z hz
  obtain ⟨e, h_step_hyp_40174, rfl⟩ := hπ.isLocalHomeomorphOn z hz
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨_, ⟨z', h_step_hyp_54856, rfl⟩, h_step_hyp_19936⟩ := mem_closure_iff_nhds.mp (hD hz) _ (e.image_mem_nhds h_step_hyp_40174 ht)
  exact ⟨z', h_step_hyp_54856, h_step_hyp_19936⟩

theorem matrix_linear_eq_lem_13002 : IsMatrixLinearEqPred1984 := by
  intro l n X X' _ _ U π d φ β h k hU hcov hφ hβ hh h0
  have mvpoly_poly_submodule_exists_lem_6 : U.IsMvpolyPolyAbsNeZeroPred2 := hU.1
  have cover := l.cover n X X' U π d mvpoly_poly_submodule_exists_lem_6 hcov
  have h_eq_hyp_1204 : U.ConvexMeasureAlgebraNs (φ + (k : ℝ) • β) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)
  obtain ⟨x₀, hx₀⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.mp h0
  have h_mem_hyp_560 : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ (hh.2.1 x₀ hx)
  have h_cont_eq_hyp : U.Ω ⊆ closure {x ∈ U.Ω | h x ≠ 0} :=
    ((l.deriv_sum_eq_of_analytic_lem n X U mvpoly_poly_submodule_exists_lem_6).2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, h_mem_hyp_560, hx₀⟩).1
  refine ⟨matrix_linear_le_of_submodule_abs_lem_2 l.deriv_sum_eq_of_analytic_lem mvpoly_poly_submodule_exists_lem_6 k (fun _ => rfl) hh h_cont_eq_hyp
    (l.val_fld_2340 n X U mvpoly_poly_submodule_exists_lem_6 |>.2 _ h_eq_hyp_1204).1, ?_⟩
  have h_mem_hyp_3752 : h ∘ π ∈ (U.pull π).core_arithmetic_eq_lem_244 (β ∘ π) := by
    obtain ⟨h_step_hyp_59684, witt_subspace_eq_zero_lem_174, C, hC⟩ := hh
    exact ⟨cover.2.2.1 h h_step_hyp_59684, fun z hz => witt_subspace_eq_zero_lem_174 (π z) hz, C, fun z hz => hC (π z) hz⟩
  have h_abs_ne_zero_hyp_8 : (U.pull π).Ω ⊆ closure {z ∈ (U.pull π).Ω | (h ∘ π) z ≠ 0} := by
    exact matrix_linear_subset_lem hcov.1 h_cont_eq_hyp
  exact matrix_linear_le_of_submodule_abs_lem_2 l.deriv_sum_eq_of_analytic_lem cover.1 k (fun _ => rfl) h_mem_hyp_3752 h_abs_ne_zero_hyp_8
    (l.val_fld_2340 n X' (U.pull π) cover.1 |>.2 _ (cover.2.2.2.2.2.1 _ h_eq_hyp_1204)).1

end Arithmetic2.MilnorWood.CoreArithmeticNs56
