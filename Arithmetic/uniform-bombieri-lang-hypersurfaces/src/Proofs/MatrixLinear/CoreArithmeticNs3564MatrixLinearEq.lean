module
public import Proofs.ComplexAnalytic.CoreArithmeticNs3564CoreArithmeticHom
public import Proofs.CoreArithmetic.CoreArithmeticNs3318NormProdLt

@[expose] public section

noncomputable section

namespace Corollaries.CoreArithmeticNs3564
open Complex Real CoreArithmeticNs3318

theorem matrix_linear_eq_lem_8904 : IsTensorLiouvilleExistsPred62 := by
  intro Λ
  have hind := LinearIndependent.pair_iff.mp Λ.indep
  have h1 : Λ.ω₁ ≠ 0 := by
    intro h
    have := hind 1 0 (by simp [h])
    norm_num at this
  have core_arithmetic_eq_of_has_deriv_lem : (Λ.ω₂ / Λ.ω₁).im ≠ 0 := by
    intro h
    have hr : (((Λ.ω₂ / Λ.ω₁).re : ℝ) : ℂ) = Λ.ω₂ / Λ.ω₁ := Complex.ext (by simp) (by simp [h])
    have := hind (Λ.ω₂ / Λ.ω₁).re (-1) (by
      rw [Complex.real_smul, hr, neg_one_smul, div_mul_cancel₀ _ h1, add_neg_cancel])
    norm_num at this
  obtain ⟨ε, hε, hτ⟩ : ∃ ε : ℤ, (ε : ℂ) * ε = 1 ∧ 0 < ((ε : ℂ) * (Λ.ω₂ / Λ.ω₁)).im := by
    rcases lt_or_gt_of_ne core_arithmetic_eq_of_has_deriv_lem with h | h
    · exact ⟨-1, by norm_num, by simpa using h⟩
    · exact ⟨1, by norm_num, by simpa using h⟩
  set τ := (ε : ℂ) * (Λ.ω₂ / Λ.ω₁) with h_step_hyp_22742
  have h_step_hyp_46074 : ∀ m n : ℤ, Λ.basis.coord 1 (m * Λ.ω₁ + n * Λ.ω₂) = n := by
    intro m n
    rw [show (m : ℂ) * Λ.ω₁ + n * Λ.ω₂ = (m : ℝ) • Λ.basis 0 + (n : ℝ) • Λ.basis 1 by
      simp [Complex.real_smul], map_add, map_smul, map_smul, Module.Basis.coord_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Module.Basis.repr_self]
    simp
  have h_step_hyp_41374 : ∀ n : ℤ, ((ε * n : ℤ) : ℂ) * τ = n * (Λ.ω₂ / Λ.ω₁) := by
    intro n
    rw [h_step_hyp_22742]
    push_cast
    linear_combination ((n : ℂ) * (Λ.ω₂ / Λ.ω₁)) * hε
  have log_height_le_lem_26 : ∀ m n : ℤ, ((m : ℂ) * Λ.ω₁ + n * Λ.ω₂) / Λ.ω₁ = m + ((ε * n : ℤ) : ℂ) * τ := by
    intro m n
    rw [h_step_hyp_41374]
    field_simp
  let η : ℂ →ₗ[ℝ] ℂ := (Λ.basis.coord 1).smulRight (-2 * π * I * ε / Λ.ω₁)
  have hη : ∀ m n : ℤ, η (m * Λ.ω₁ + n * Λ.ω₂) = -2 * π * I * ε * n / Λ.ω₁ := by
    intro m n
    simp only [η, LinearMap.smulRight_apply, h_step_hyp_46074, Complex.real_smul]
    push_cast
    ring
  let θ : ℂ → ℂ := fun z => IsNormLtPred4 τ (z / Λ.ω₁)
  have h_step_hyp_28838 : ∀ ω ∈ Λ.lattice, ∃ s : ℤˣ, ∀ z, θ (z + ω) = (s : ℤ) * cexp (η ω * (z + ω / 2)) * θ z := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine ⟨(m + ε * n + m * (ε * n)).negOnePow, fun z => ?_⟩
    simp only [θ]
    rw [add_div, log_height_le_lem_26, core_arithmetic_eq_lem_6444 hτ, hη]
    congr 2
    rw [h_step_hyp_41374]
    push_cast
    field_simp
  have witt_subspace_eq_zero_lem_174 : ∀ z, θ z = 0 ↔ z ∈ Λ.lattice := by
    intro z
    simp only [θ]
    rw [core_arithmetic_eq_lem_5918 hτ, PeriodPair.mem_lattice]
    constructor
    · rintro ⟨m, k, hk⟩
      refine ⟨m, ε * k, ?_⟩
      rw [div_eq_iff h1] at hk
      rw [hk, h_step_hyp_22742]
      push_cast
      field_simp
    · rintro ⟨m, n, rfl⟩
      exact ⟨m, ε * n, log_height_le_lem_26 m n⟩
  have hdiff : Differentiable ℂ θ := (diff_eq_lem_94 hτ).comp (by fun_prop)
  have core_arithmetic_exists_lem_828 : deriv θ 0 ≠ 0 := by
    have core_arithmetic_prop_lem_2620 : HasDerivAt (fun z : ℂ => z / Λ.ω₁) (1 / Λ.ω₁) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).div_const Λ.ω₁
    have hout : HasDerivAt (IsNormLtPred4 τ) (deriv (IsNormLtPred4 τ) 0) (0 / Λ.ω₁) := by
      rw [zero_div]
      exact (diff_eq_lem_94 hτ 0).hasDerivAt
    show deriv (IsNormLtPred4 τ ∘ fun z => z / Λ.ω₁) 0 ≠ 0
    rw [(hout.comp 0 core_arithmetic_prop_lem_2620).deriv]
    exact mul_ne_zero (deriv_ne_zero_lem hτ) (one_div_ne_zero h1)
  refine ⟨η, θ, hdiff, witt_subspace_eq_zero_lem_174, fun z hz => ?_, h_step_hyp_28838⟩
  obtain ⟨s, hs⟩ := h_step_hyp_28838 z hz
  have h_ne_zero_hyp_2022 : θ 0 = 0 := (witt_subspace_eq_zero_lem_174 0).mpr (zero_mem _)
  have hR : HasDerivAt (fun w => ((s : ℤ) : ℂ) * cexp (η z * (w + z / 2)) * θ w)
      (((s : ℤ) : ℂ) * (cexp (η z * (0 + z / 2)) * (η z * 1)) * θ 0 +
        ((s : ℤ) : ℂ) * cexp (η z * (0 + z / 2)) * deriv θ 0) 0 := by
    have he : HasDerivAt (fun w => η z * (w + z / 2)) (η z * 1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).add_const (z / 2)).const_mul (η z)
    exact (he.cexp.const_mul ((s : ℤ) : ℂ)).fun_mul (hdiff 0).hasDerivAt
  have hL : deriv (fun w => θ (w + z)) 0 = deriv θ z := by
    rw [deriv_comp_add_const, zero_add]
  rw [← hL, show (fun w => θ (w + z)) = fun w => ((s : ℤ) : ℂ) * cexp (η z * (w + z / 2)) * θ w from funext hs,
    hR.deriv, h_ne_zero_hyp_2022, mul_zero, zero_add]
  refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) core_arithmetic_exists_lem_828
  norm_cast
  exact s.ne_zero

end Corollaries.CoreArithmeticNs3564
