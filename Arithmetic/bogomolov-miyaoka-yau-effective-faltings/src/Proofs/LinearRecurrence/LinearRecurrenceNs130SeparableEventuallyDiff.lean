import Proofs.LinearRecurrence.LinearRecurrenceNs130LinearRecurrenceNs156

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {g k d : ℕ}

theorem separable_eventually_of_diff_on_diff_lem (pf : LinearRecurrenceNs78) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {C : ℂ → CoreArithmeticNs2430 ℂ g} {r : ℝ} (hr : 0 < r) (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).card_le_of_prime_lem_16 = (C 0).card_le_of_prime_lem_16 ∧ (C s).CoreArithmeticModelNs) (a : Fin k → ℂ) :
    ∃ u : ℂ → Plane k d, AnalyticAt ℂ u 0 ∧ (∀ s ∈ ball (0 : ℂ) r, LinearRecurrenceNs156 (C s) a 0 (u s)) ∧
      ∀ s₀ ∈ ball (0 : ℂ) r, (coeff_le_lem_2 (u s₀).2).Separable → ∀ᶠ s in 𝓝[≠] (0 : ℂ), (coeff_le_lem_2 (u s).2).Separable := by
  let S : Subalgebra ℂ (ℂ → ℂ) :=
    { carrier := {F | DifferentiableOn ℂ F (ball 0 r)}
      mul_mem' := fun h h' => DifferentiableOn.mul h h'
      add_mem' := fun h h' => DifferentiableOn.add h h'
      algebraMap_mem' := fun c => differentiableOn_const c }
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf.convex_measure_exists_lem_58 (O := ball (0 : ℂ) r) ⟨0, mem_ball_self hr⟩ S
    (fun F hF F' h => DifferentiableOn.congr hF fun s hs => (h hs).symm) (G := (C 0).card_le_of_prime_lem_16) (C := C)
    (a := fun _ => a) (a' := fun _ => 0) hk hg hd (fun s hs => (hC s hs).symm) hc
    (fun j => differentiableOn_const (a j)) fun _ => differentiableOn_const 0
  have han : ∀ F ∈ S, AnalyticOnNhd ℂ F (ball 0 r) := fun F hF => DifferentiableOn.analyticOnNhd hF isOpen_ball
  refine ⟨u, ?_, h₄, fun s₀ hs₀ hsep => ?_⟩
  · exact AnalyticAt.prod (f := fun s => (u s).1) (g := fun s => (u s).2)
      (analyticAt_pi_iff.2 fun i => han _ (h₁ i) 0 (mem_ball_self hr))
      (analyticAt_pi_iff.2 fun i => han _ (h₂ i) 0 (mem_ball_self hr))
  · by_contra hno
    have hfr : ∃ᶠ s in 𝓝[≠] (0 : ℂ), (coeff_le_lem_2 (u s).2).discr = 0 :=
      (not_eventually.1 hno).mono fun s hs => by simpa [discr_separable_abs_iff_lem] using hs
    exact (discr_separable_abs_iff_lem _).1 hsep ((han _ h₃).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 r).isPreconnected (mem_ball_self hr) hfr hs₀)

theorem linear_recurrence_prop_of_diff_on_diff_lem (cl : LinearRecurrenceNs64) (convexMeasureDef_662 : IsSubmoduleCoeffIffPred2) (pf : LinearRecurrenceNs78) (sp : SchemesCurvesNs322) (matrix_linear_eq_lem_2250 : MatrixLinearNs1498)
    (hg : 2 * g + 2 ≤ k) (hd : d + 1 = 2 * g + k) {C : ℂ → CoreArithmeticNs2430 ℂ g} {r : ℝ} (hr : 0 < r)
    (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).card_le_of_prime_lem_16 = (C 0).card_le_of_prime_lem_16 ∧ (C s).CoreArithmeticModelNs) (hb : ¬ (C 0).ArtinGaloisNs2700) {s₀ : ℂ}
    (hs₀ : s₀ ∈ ball (0 : ℂ) r) {α : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : Plane k d} (core_arithmetic_eq_lem_15176 : LinearRecurrenceNs156 (C s₀) α α' v)
    (hsep : (coeff_le_lem_2 v.2).Separable) : ∃ (a : Fin k → ℂ) (u : ℂ → Plane k d), AnalyticAt ℂ u 0 ∧ ¬ Plane.IsLinearRecurrenceEqPred132 u ∧
      (∀ s ∈ ball (0 : ℂ) r, LinearRecurrenceNs156 (C s) a 0 (u s)) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), (coeff_le_lem_2 (u s).2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have h₀ := (hC 0 (mem_ball_self hr)).2
  obtain ⟨B, -, hB, -⟩ := (convexMeasureDef_662.2 _ g (convexMeasureDef_662.1 g _ h₀)).2.2.2
  obtain ⟨Q₂, hQ₂, hinj⟩ := sp g k (C 0) B h₀ hB hg
  obtain ⟨Q₁, hQ₁⟩ := mvpoly_poly_separable_iff_lem cl pf (hC s₀ hs₀).2 hk hg' hd
  have coeff_ne_zero_of_val_lem : Q₁ ≠ 0 := by
    rintro rfl
    exact (hQ₁ α α' v core_arithmetic_eq_lem_15176).1 hsep (map_zero _)
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a (Q₁ * Q₂) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero coeff_ne_zero_of_val_lem hQ₂ (MvPolynomial.funext fun a => by rw [h a, map_zero])
  rw [map_mul, mul_ne_zero_iff] at ha
  obtain ⟨u, hu, matrix_linear_eq_lem_8968, hs⟩ := separable_eventually_of_diff_on_diff_lem pf hk hg' hd hr hc hC a
  refine ⟨a, u, hu, fun hcusp => hb ?_, matrix_linear_eq_lem_8968, hs s₀ hs₀ ((hQ₁ a 0 _ (matrix_linear_eq_lem_8968 s₀ hs₀)).2 ha.1)⟩
  refine matrix_linear_eq_lem_2250 g k d C a u B hk hg' hd ⟨r, hr, hc, fun s hs => ⟨(hC s hs).1, (hC s hs).2, fun φ f hφ hf => ?_⟩⟩ hB
    (fun φ hφ => hinj a φ ha.2 hφ) hcusp
  exact matrix_linear_eq_lem_8968 s hs φ f hφ (hf.trans (convex_measure_eq_lem_4136 _ _).symm)

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
