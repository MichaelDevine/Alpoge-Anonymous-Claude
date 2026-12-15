import Proofs.MatrixLinear.LinearRecurrenceNs130MatrixLinearExists

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem sum_mem_lem_1314 (cl : LinearRecurrenceNs64) (norm_le_lem_972 : IsSeparableExistsPred8) (fa : AbelianHeightsStateNs) {g k : ℕ} (d : ℕ) {C : ℂ → CoreArithmeticNs2430 ℂ g} {r : ℝ}
    (hr : (0 : ℂ) ∈ ball 0 r) (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (core_arithmetic_eq_lem_15176 : ∀ s ∈ ball (0 : ℂ) r, (C s).card_le_of_prime_lem_16 = (C 0).card_le_of_prime_lem_16 ∧ (C s).CoreArithmeticModelNs) (hk₀ : 0 < k) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (χ E : ℂ × ℂ → ℂ) (P : Fin k → Fin k → ℂ × ℂ → ℂ) (H : ℂ → Fin k → ℂ⸨X⸩),
      (∀ z : ℂ × ℂ, z.1 ∈ ball (0 : ℂ) r → AnalyticAt ℂ χ z ∧ AnalyticAt ℂ E z ∧ ∀ i j, AnalyticAt ℂ (P i j) z) ∧
      (∀ i, H 0 i = (h i).1) ∧ ∀ s ∈ ball (0 : ℂ) r, (∀ i, H s i ∈ (C s).ring) ∧
        ∀ (φ f : (C s).ring) (h' : Fin k → (C s).ring) (u : Plane k d), φ.1 = shift (C s) k a →
          f.1 = (C s).f (k + 1) → (∀ i, (h' i).1 = H s i) → MatrixLinearNs1476 φ f u → ∀ T, (u.F T).Separable →
            matrixMatrixDef_4 φ h' T = (coeff_le_lem_2 u.2).eval T * χ (s, T) ^ 2 ∧ E (s, T) ≠ 0 ∧
              ∀ x ∈ matrix_linear_nonempty_lem_12 φ T, ∀ i, E (s, T) * x (h' i) = ∑ j, P i j (s, T) * x f ^ (j : ℕ) := by
  classical
  obtain ⟨C₀, φ₀, f₀, h₀, hC₀, hφ, hf, h_eq_hyp_932, hmf, hh, mvpoly_poly_coeff_eq_lem_106, witt_subspace_eq_zero_lem_174⟩ := convex_measure_prop_lem_20 cl fa hr hd core_arithmetic_eq_lem_15176 hk a h
  obtain ⟨c, -, hc⟩ := norm_le_lem_972 g k d hk₀
  obtain ⟨I, E, P, hI⟩ := hc _ C₀ φ₀ f₀ h₀ hC₀ hφ hf h_eq_hyp_932 hmf hh
  obtain ⟨IsAbsExistsPred234, h_mem_hyp_2910, h_step_hyp_38018⟩ := core_arithmetic_mem_lem_534 I
  obtain ⟨coreArithmeticDef_2078, hGE, h_step_hyp_33652⟩ := core_arithmetic_mem_lem_534 E
  choose GP h_eq_hyp_2758 h_ideal_mem_hyp_34 using fun i j => core_arithmetic_mem_lem_534 (P i j)
  refine ⟨fun z => c * IsAbsExistsPred234 z, coreArithmeticDef_2078, GP,
    fun s i => if hs : s ∈ ball (0 : ℂ) r then (h₀ i).map (mvpolyPolyDef_778 ⟨s, hs⟩) else 0,
    fun z hz => ⟨analyticAt_const.mul (h_mem_hyp_2910 z hz), hGE z hz, fun i j => h_eq_hyp_2758 i j z hz⟩,
    fun i => (dite_eq_left hr).trans (witt_subspace_eq_zero_lem_174 i), fun s hs => ?_⟩
  obtain ⟨hC, h_surj_hyp_32, matrix_eq_lem_1888⟩ := mvpoly_poly_coeff_eq_lem_106 ⟨s, hs⟩
  have hIs := hI (mvpolyPolyDef_778 ⟨s, hs⟩)
  have hmem := ((cl g _ C₀ hC₀).2.2.2.2 ℂ (mvpolyPolyDef_778 ⟨s, hs⟩)).2
  rw [hC] at hIs hmem
  simp only [dite_eq_left hs]
  refine ⟨fun i => hmem _ (hh i), fun φ f h' u e₁ e₂ e₃ hu T hT => ?_⟩
  simp only [h_step_hyp_38018 ⟨s, hs⟩, h_step_hyp_33652 ⟨s, hs⟩, fun i j => h_ideal_mem_hyp_34 i j ⟨s, hs⟩]
  exact hIs φ f h' u (e₁.trans h_surj_hyp_32.symm) (e₂.trans matrix_eq_lem_1888.symm) e₃ hu T hT

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
