import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
set_option autoImplicit false
namespace MatrixLinearNs2372.MatrixLinearNs1428

open Module Topology

variable {g : ℕ}

private theorem abs_eq_lem_972 (z : complexAnalyticDef_90 g) : (sym z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sym, Matrix.of_apply]
  by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
  · obtain rfl := le_antisymm h2 h1
    rfl
  · simp only [h1, h2, dite_true, dite_false]
  · simp only [h1, h2, dite_true, dite_false]
  · exact absurd (le_total i j) (by tauto)

private theorem matrix_lt_lem_18 (v z : complexAnalyticDef_90 g) (t : ℂ) : sym v + t • sym z = sym (v + t • z) := by
  ext i j
  simp only [sym, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> rfl

private theorem matrix_linear_exists_lem_630 (z : complexAnalyticDef_90 g) (p : complexAnalyticDef_106 g) : sym z p.1.1 p.1.2 = z p := by
  simp [sym, p.2]

private theorem matrix_linear_eq_zero_lem_1490 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (φ : ι → Dual ℂ (κ → ℂ)) (h : ∀ z : κ → ℂ, (∀ i, φ i z = 0) → z = 0) :
    ∃ f : κ → ι, ∀ z : κ → ℂ, (∀ p, φ (f p) z = 0) → z = 0 := by
  let T : (κ → ℂ) →ₗ[ℂ] ι → ℂ := LinearMap.pi φ
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => h z fun i => congrFun hz i
  have h_mem_hyp_2074 : Submodule.span ℂ (Set.range φ) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun ψ => ?_
    obtain ⟨χ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hT ψ
    have hχ : T.dualMap χ = ∑ i, χ (fun j => if i = j then 1 else 0) • φ i := by
      refine LinearMap.ext fun z => ?_
      simp [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ χ (T z), T, mul_comm]
    rw [hχ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨μ, a, -, hs, hli⟩ := exists_linearIndependent' ℂ φ
  let B : Basis μ ℂ (Dual ℂ (κ → ℂ)) := Basis.mk hli (by rw [hs, h_mem_hyp_2074])
  let e : μ ≃ κ := B.indexEquiv (Pi.basisFun ℂ κ).dualBasis
  refine ⟨fun p => a (e.symm p), fun z hz => ?_⟩
  have hB : ∀ k, Dual.eval ℂ (κ → ℂ) z (B k) = 0 := fun k => by
    simpa [B] using hz (e k)
  have h0 : Dual.eval ℂ (κ → ℂ) z = 0 := B.ext fun k => by simpa using hB k
  exact (forall_dual_apply_eq_zero_iff ℂ z).mp fun ψ => by
    simpa using LinearMap.congr_fun h0 ψ

theorem matrix_linear_eq_lem_1354 : IsComplexAnalyticEqPred324 := by
  intro _ val_fld_196 g M 𝒯 hL c₀ v core_arithmetic_eq_lem_15176 h0
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  let N : MatrixLinearNs1568 g M → complexAnalyticDef_90 g → ℂ := fun c y => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym y) c
  have hA : ∀ c, AnalyticAt ℂ (N c) v := fun c => (val_fld_196 g fun i => ((c i : ℕ) : ℚ) / M).1.1 v core_arithmetic_eq_lem_15176
  have hR : ∀ c, DifferentiableAt ℂ (fun y => artin_galois_eq_lem_56 M c₀ (sym y) c) v := fun c => by
    simp only [artin_galois_eq_lem_56, div_eq_mul_inv]
    exact (hA c).differentiableAt.mul ((hA c₀).differentiableAt.inv h0)
  have det_exists_lem_30 : ∀ z : complexAnalyticDef_90 g, (∀ c, fderiv ℂ (fun y => artin_galois_eq_lem_56 M c₀ (sym y) c) v z = 0) → z = 0 := by
    intro z hz
    let ℓ : ℂ → complexAnalyticDef_90 g := fun t => v + t • z
    have hℓ : HasDerivAt ℓ z 0 := by
      simpa [ℓ] using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add v
    have h_step_hyp_7750 : ℓ 0 = v := by simp [ℓ]
    have val_fld_4070 : HasDerivAt (fun t => N c₀ (ℓ t)) (fderiv ℂ (N c₀) v z) 0 :=
      (hA c₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ h_step_hyp_7750.symm
    have hsym : sym z = 0 := by
      refine hB.core_arithmetic_eq_lem_19028 (sym v) core_arithmetic_eq_lem_15176 (sym z) (fderiv ℂ (N c₀) v z / N c₀ v) (abs_eq_lem_972 z) fun c => ?_
      have h_has_deriv_hyp : HasDerivAt (fun t => artin_galois_eq_lem_56 M c₀ (sym (ℓ t)) c) 0 0 := by
        have := (hR c).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ h_step_hyp_7750.symm
        rw [hz c] at this
        exact this
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun t => N c (ℓ t)) =ᶠ[𝓝 0] fun t => artin_galois_eq_lem_56 M c₀ (sym (ℓ t)) c * N c₀ (ℓ t) :=
        (val_fld_4070.continuousAt.eventually_ne (by simpa [h_step_hyp_7750, N] using h0)).mono fun t ht =>
          (div_mul_cancel₀ _ ht).symm
      have h_le_hyp_4490 := (h_has_deriv_hyp.mul val_fld_4070).congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12
      have h_eq_hyp_9734 : (fun t : ℂ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v + t • sym z) c) = fun t => N c (ℓ t) := by
        funext t
        simp only [N, ℓ, matrix_lt_lem_18]
      rw [h_eq_hyp_9734, h_le_hyp_4490.deriv, h_step_hyp_7750]
      simp only [N, artin_galois_eq_lem_56]
      field_simp
      ring
    funext p
    rw [← matrix_linear_exists_lem_630 z p, hsym]
    rfl
  obtain ⟨f, hf⟩ := matrix_linear_eq_zero_lem_1490
    (fun c => (fderiv ℂ (fun y => artin_galois_eq_lem_56 M c₀ (sym y) c) v : complexAnalyticDef_90 g →ₗ[ℂ] ℂ)) det_exists_lem_30
  refine ⟨f, ?_⟩
  rw [fderiv_pi fun p => hR (f p)]
  refine (injective_iff_map_eq_zero _).mpr fun z hz => hf z fun p => ?_
  simpa using congrFun hz p

end MatrixLinearNs2372.MatrixLinearNs1428
