import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_864 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}
    {O O' : Set (Space2 n)} {σ : Space2 n → X} (h : U.IsDiffOnDiffMemPred O σ) (h_eq_hyp_4800 : IsOpen O') (hsub : O' ⊆ O) :
    U.IsDiffOnDiffMemPred O' σ :=
  ⟨h_eq_hyp_4800, h.2.1.mono hsub, fun ξ hξ => h.2.2 ξ (hsub hξ)⟩

theorem ArtinGaloisFiniteNs : IsCoreArithmeticEqPred184 := by
  classical
  intro hL hF n X Z G _ _ _ _ U π s hU hπ hs hz
  obtain ⟨z₀, h_step_hyp_15834, hz₀⟩ := hz
  obtain ⟨S1, -, -, PolynomialRingsNs136, -⟩ := hL.deriv_sum_eq_of_analytic_lem n X U hU.1
  obtain ⟨PolynomialRingsNs1186, MatrixLinearNs1124, PolynomialRingsNs2176, MatrixLinearNs1284⟩ := hF n X Z G U π hU.1 hπ
  have ident : ∀ (B : Set (Space2 n)) (σ : Space2 n → Z) (g : G), IsPreconnected B → (U.pull π).IsDiffOnDiffMemPred B σ →
      ∀ ξ ∈ B, (∀ᶠ ζ in 𝓝 ξ, s (g • σ ζ) = 0) → ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B σ g hB hσ ξ hξ matrix_linear_eq_of_mvpoly_poly_lem_12 ζ hζ
    have hd : DifferentiableOn ℂ (s ∘ fun ξ => g • σ ξ) B := hs B _ ((MatrixLinearNs1124 B σ hσ).2.1 g)
    have han := ((hL.core_arithmetic_eq_lem_13762.coreArithmeticDef_1122 n B hσ.1).1 _ hd).1
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hB hξ matrix_linear_eq_of_mvpoly_poly_lem_12 hζ
  have transfer : ∀ (B B' : Set (Space2 n)) (σ σ' : Space2 n → Z) (ξ : Space2 n), IsPreconnected B →
      (U.pull π).IsDiffOnDiffMemPred B σ → (U.pull π).IsDiffOnDiffMemPred B' σ' → ξ ∈ B → ξ ∈ B' → π (σ' ξ) = π (σ ξ) →
      (∀ g : G, ∀ ζ ∈ B', s (g • σ' ζ) = 0) → ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B B' σ σ' ξ hB hσ hσ' hξ h_step_hyp_30254 heq witt_subspace_eq_zero_lem_174 g
    obtain ⟨h, hh⟩ := MatrixLinearNs1284 B σ B' σ' ξ hσ hσ' hξ h_step_hyp_30254 heq
    refine ident B σ g hB hσ ξ hξ ?_
    filter_upwards [hh, hσ'.1.mem_nhds h_step_hyp_30254] with ζ hζ h_step_hyp_39986
    have h0 := witt_subspace_eq_zero_lem_174 (g * h⁻¹) ζ h_step_hyp_39986
    rwa [hζ, smul_smul, inv_mul_cancel_right] at h0
  have artin_galois_eq_lem_7100 : ∀ x ∈ U.Ω, ∃ (B : Set (Space2 n)) (σ : Space2 n → Z), Convex ℝ B ∧ (U.pull π).IsDiffOnDiffMemPred B σ ∧
      U.p x ∈ B ∧ π (σ (U.p x)) = x := by
    intro x hx
    obtain ⟨z, rfl⟩ := hπ.surj x hx
    obtain ⟨O, τ, hτ, hO, h_eq_hyp_4402⟩ := PolynomialRingsNs2176 z hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hτ.1 _ hO
    exact ⟨Metric.ball (U.p (π z)) r, τ, convex_ball _ _, polynomial_rings_prop_of_mvpoly_poly_lem_864 hτ Metric.isOpen_ball hball,
      Metric.mem_ball_self hr, by rw [h_eq_hyp_4402]⟩
  have sum_ne_zero_of_abs_lem : ∀ (B : Set (Space2 n)) (σ : Space2 n → Z) (x : X), x ∈ U.Ω → (U.pull π).IsDiffOnDiffMemPred B σ → U.p x ∈ B →
      π (σ (U.p x)) = x → ∀ᶠ x' in 𝓝[U.Ω] x, U.p x' ∈ B ∧ π (σ (U.p x')) = x' := by
    intro B σ x hx hσ hB h_step_hyp_32424
    have h1 := PolynomialRingsNs136 B (π ∘ σ) (MatrixLinearNs1124 B σ hσ).1 (U.p x) hB
    simp only [Function.comp_apply, h_step_hyp_32424] at h1
    filter_upwards [(S1 x hx).tendsto.eventually_mem (hσ.1.mem_nhds hB), h1] with x' h2 h3
    exact ⟨h2, h3⟩
  let IsCoreArithmeticEqZeroPred40 : X → Prop := fun x => ∃ (B : Set (Space2 n)) (σ : Space2 n → Z), Convex ℝ B ∧
    (U.pull π).IsDiffOnDiffMemPred B σ ∧ U.p x ∈ B ∧ π (σ (U.p x)) = x ∧ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0
  have h_step_hyp_28818 : ∀ (x : X) (B : Set (Space2 n)) (σ : Space2 n → Z), Convex ℝ B → (U.pull π).IsDiffOnDiffMemPred B σ →
      U.p x ∈ B → π (σ (U.p x)) = x → (IsCoreArithmeticEqZeroPred40 x ↔ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0) := by
    intro x B σ hBc hσ hB h_step_hyp_32424
    constructor
    · rintro ⟨B', σ', -, hσ', hB', h_step_hyp_53308, witt_subspace_eq_zero_lem_174⟩
      exact transfer B B' σ σ' (U.p x) hBc.isPreconnected hσ hσ' hB hB' (h_step_hyp_53308.trans h_step_hyp_32424.symm) witt_subspace_eq_zero_lem_174
    · exact fun h => ⟨B, σ, hBc, hσ, hB, h_step_hyp_32424, h⟩
  have locally : ∀ x ∈ U.Ω, ∀ᶠ x' in 𝓝[U.Ω] x, (IsCoreArithmeticEqZeroPred40 x' ↔ IsCoreArithmeticEqZeroPred40 x) := by
    intro x hx
    obtain ⟨B, σ, hBc, hσ, hB, h_step_hyp_32424⟩ := artin_galois_eq_lem_7100 x hx
    filter_upwards [sum_ne_zero_of_abs_lem B σ x hx hσ hB h_step_hyp_32424] with x' hx'
    rw [h_step_hyp_28818 x' B σ hBc hσ hx'.1 hx'.2, h_step_hyp_28818 x B σ hBc hσ hB h_step_hyp_32424]
  have alive : ∀ x ∈ U.Ω, ¬IsCoreArithmeticEqZeroPred40 x := by
    have hcont : ContinuousOn (fun x => decide (IsCoreArithmeticEqZeroPred40 x)) U.Ω := by
      intro x hx
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      filter_upwards [locally x hx] with x' hx'
      simp only [hx']
    have h_not_hyp_94 : ¬IsCoreArithmeticEqZeroPred40 (π z₀) := by
      rintro ⟨B, σ, -, hσ, hB, h_step_hyp_32424, witt_subspace_eq_zero_lem_174⟩
      obtain ⟨g, hg⟩ := (hπ.trans (σ (U.p (π z₀))) z₀ (hσ.2.2 _ hB).1 h_step_hyp_32424.symm).exists
      have h0 := witt_subspace_eq_zero_lem_174 g _ hB
      rw [hg] at h0
      exact hz₀ h0
    intro x hx hd
    have h := hU.2.isPreconnected.constant hcont hx h_step_hyp_15834
    simp [hd, h_not_hyp_94] at h
  obtain ⟨h_poly_hyp_58, h_step_hyp_19986⟩ : ∃ h_poly_hyp_58 : Space2 n, MvPolynomial.eval h_poly_hyp_58 U.Δ ≠ 0 := by
    by_contra h
    push Not at h
    exact hU.1.1 (MvPolynomial.funext fun ξ => by simp [h ξ])
  obtain ⟨B, h_step_hyp_1302, hBc, h_step_hyp_934, h_dvd_hyp_20⟩ : ∃ B : Set (Space2 n), IsOpen B ∧ Convex ℝ B ∧ h_poly_hyp_58 ∈ B ∧
      ∀ ξ ∈ B, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) h_poly_hyp_58 h_step_hyp_19986
    exact ⟨Metric.ball h_poly_hyp_58 r, Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self hr, fun ξ hξ => hball hξ⟩
  obtain ⟨τ, hτ, hbij⟩ := PolynomialRingsNs1186 B h_step_hyp_1302 hBc h_dvd_hyp_20
  have h_step_hyp_49644 : ∀ i, ∃ g : G, ∃ ζ ∈ B, s (g • τ i ζ) ≠ 0 := by
    intro i
    have hmem := (hτ i).2.2 h_poly_hyp_58 h_step_hyp_934
    have hp : U.p (π (τ i h_poly_hyp_58)) = h_poly_hyp_58 := hmem.2
    by_contra h
    push Not at h
    exact alive _ hmem.1 ⟨B, τ i, hBc, hτ i, by rw [hp]; exact h_step_hyp_934, by rw [hp], h⟩
  choose g hg using h_step_hyp_49644
  have hcont : ∀ i, ContinuousOn (fun ξ => s (g i • τ i ξ)) B := fun i =>
    (hs B _ ((MatrixLinearNs1124 B (τ i) (hτ i)).2.1 (g i))).continuousOn
  have step : ∀ i (V : Set (Space2 n)), IsOpen V → V ⊆ B → V.Nonempty → ∃ ξ ∈ V, s (g i • τ i ξ) ≠ 0 := by
    intro i V hV h_step_hyp_14024 ⟨ξ, hξ⟩
    by_contra h
    push Not at h
    obtain ⟨ζ, hζ, coeff_ne_zero_of_val_lem⟩ := hg i
    exact coeff_ne_zero_of_val_lem (ident B (τ i) (g i) hBc.isPreconnected (hτ i) ξ (h_step_hyp_14024 hξ)
      (Filter.eventually_of_mem (hV.mem_nhds hξ) h) ζ hζ)
  have dense : ∀ (S : Finset (Fin U.deg_ne_lem)) (V : Set (Space2 n)), IsOpen V → V ⊆ B → V.Nonempty →
      ∃ ξ ∈ V, ∀ i ∈ S, s (g i • τ i ξ) ≠ 0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · exact fun V _ _ ⟨ξ, hξ⟩ => ⟨ξ, hξ, by simp⟩
    · intro a S _ ih V hV h_step_hyp_14024 h_nonempty_hyp_18
      have hV' : IsOpen (V ∩ (fun ξ => s (g a • τ a ξ)) ⁻¹' {0}ᶜ) :=
        ((hcont a).mono h_step_hyp_14024).isOpen_inter_preimage hV isOpen_compl_singleton
      obtain ⟨ξ₁, h_step_hyp_23840, h_step_hyp_42484⟩ := step a V hV h_step_hyp_14024 h_nonempty_hyp_18
      obtain ⟨ξ, ⟨h_mem_hyp_2106, h_step_hyp_28326⟩, h_step_hyp_8448⟩ := ih _ hV' (inter_subset_left.trans h_step_hyp_14024) ⟨ξ₁, h_step_hyp_23840, h_step_hyp_42484⟩
      refine ⟨ξ, h_mem_hyp_2106, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h_step_hyp_28326
      · exact h_step_hyp_8448 i hi
  refine ⟨{ξ ∈ B | ∀ i, s (g i • τ i ξ) ≠ 0}, ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro ξ ⟨h_step_hyp_35580, hξ⟩
    have hB := h_step_hyp_1302.mem_nhds h_step_hyp_35580
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ i, ∀ᶠ ζ in 𝓝 ξ, s (g i • τ i ζ) ≠ 0 := fun i =>
      ((hcont i).continuousAt hB).eventually_ne (hξ i)
    filter_upwards [hB, Filter.eventually_all.2 matrix_linear_eq_of_mvpoly_poly_lem_12] with ζ h1 h2 using ⟨h1, h2⟩
  · obtain ⟨ξ, hξ, h⟩ := dense Finset.univ B h_step_hyp_1302 subset_rfl ⟨h_poly_hyp_58, h_step_hyp_934⟩
    exact ⟨ξ, hξ, fun i => h i (Finset.mem_univ i)⟩
  · rintro ξ ⟨h_step_hyp_35580, hξ⟩
    refine ⟨h_dvd_hyp_20 ξ h_step_hyp_35580, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := (hbij ξ h_step_hyp_35580).surjOn hx
    exact ⟨g i • τ i ξ, hπ.inv _ _, hξ i⟩

end Arithmetic2.MilnorWood.Order
