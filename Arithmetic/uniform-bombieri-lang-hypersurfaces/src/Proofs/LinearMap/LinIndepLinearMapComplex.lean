module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule45
public import Proofs.Calculus.ComplexDerivNorm6

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs6114
open Complex Real ComplexDerivNs17

theorem aux_lem_20966 : auxDef_11973 := by
  intro Λ
  have hind := LinearIndependent.pair_iff.mp Λ.indep
  have h1 : Λ.ω₁ ≠ 0 := by
    intro h
    have := hind 1 0 (by simp [h])
    norm_num at this
  have aux_sym_6739 : (Λ.ω₂ / Λ.ω₁).im ≠ 0 := by
    intro h
    have hr : (((Λ.ω₂ / Λ.ω₁).re : ℝ) : ℂ) = Λ.ω₂ / Λ.ω₁ := Complex.ext (by simp) (by simp [h])
    have := hind (Λ.ω₂ / Λ.ω₁).re (-1) (by
      rw [Complex.real_smul, hr, neg_one_smul, div_mul_cancel₀ _ h1, add_neg_cancel])
    norm_num at this
  obtain ⟨ε, hε, hτ⟩ : ∃ ε : ℤ, (ε : ℂ) * ε = 1 ∧ 0 < ((ε : ℂ) * (Λ.ω₂ / Λ.ω₁)).im := by
    rcases lt_or_gt_of_ne aux_sym_6739 with h | h
    · exact ⟨-1, by norm_num, by simpa using h⟩
    · exact ⟨1, by norm_num, by simpa using h⟩
  set τ := (ε : ℂ) * (Λ.ω₂ / Λ.ω₁) with h_step_20118
  have h_step_40667 : ∀ m n : ℤ, Λ.basis.coord 1 (m * Λ.ω₁ + n * Λ.ω₂) = n := by
    intro m n
    rw [show (m : ℂ) * Λ.ω₁ + n * Λ.ω₂ = (m : ℝ) • Λ.basis 0 + (n : ℝ) • Λ.basis 1 by
      simp [Complex.real_smul], map_add, map_smul, map_smul, Module.Basis.coord_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Module.Basis.repr_self]
    simp
  have h_step_36527 : ∀ n : ℤ, ((ε * n : ℤ) : ℂ) * τ = n * (Λ.ω₂ / Λ.ω₁) := by
    intro n
    rw [h_step_20118]
    push_cast
    linear_combination ((n : ℂ) * (Λ.ω₂ / Λ.ω₁)) * hε
  have aux_sym_2075 : ∀ m n : ℤ, ((m : ℂ) * Λ.ω₁ + n * Λ.ω₂) / Λ.ω₁ = m + ((ε * n : ℤ) : ℂ) * τ := by
    intro m n
    rw [h_step_36527]
    field_simp
  let η : ℂ →ₗ[ℝ] ℂ := (Λ.basis.coord 1).smulRight (-2 * π * I * ε / Λ.ω₁)
  have hη : ∀ m n : ℤ, η (m * Λ.ω₁ + n * Λ.ω₂) = -2 * π * I * ε * n / Λ.ω₁ := by
    intro m n
    simp only [η, LinearMap.smulRight_apply, h_step_40667, Complex.real_smul]
    push_cast
    ring
  let θ : ℂ → ℂ := fun z => auxDef_7852 τ (z / Λ.ω₁)
  have h_step_25479 : ∀ ω ∈ Λ.lattice, ∃ s : ℤˣ, ∀ z, θ (z + ω) = (s : ℤ) * cexp (η ω * (z + ω / 2)) * θ z := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine ⟨(m + ε * n + m * (ε * n)).negOnePow, fun z => ?_⟩
    simp only [θ]
    rw [add_div, aux_sym_2075, complex_lem_102 hτ, hη]
    congr 2
    rw [h_step_36527]
    push_cast
    field_simp
  have aux_sym_6647 : ∀ z, θ z = 0 ↔ z ∈ Λ.lattice := by
    intro z
    simp only [θ]
    rw [iff_of_complex_lem_25 hτ, PeriodPair.mem_lattice]
    constructor
    · rintro ⟨m, k, hk⟩
      refine ⟨m, ε * k, ?_⟩
      rw [div_eq_iff h1] at hk
      rw [hk, h_step_20118]
      push_cast
      field_simp
    · rintro ⟨m, n, rfl⟩
      exact ⟨m, ε * n, aux_sym_2075 m n⟩
  have hdiff : Differentiable ℂ θ := (complex_deriv_lem_158 hτ).comp (by fun_prop)
  have aux_sym_6653 : deriv θ 0 ≠ 0 := by
    have aux_sym_7472 : HasDerivAt (fun z : ℂ => z / Λ.ω₁) (1 / Λ.ω₁) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).div_const Λ.ω₁
    have hout : HasDerivAt (auxDef_7852 τ) (deriv (auxDef_7852 τ) 0) (0 / Λ.ω₁) := by
      rw [zero_div]
      exact (complex_deriv_lem_158 hτ 0).hasDerivAt
    show deriv (auxDef_7852 τ ∘ fun z => z / Λ.ω₁) 0 ≠ 0
    rw [(hout.comp 0 aux_sym_7472).deriv]
    exact mul_ne_zero (deriv_ne_zero_lem hτ) (one_div_ne_zero h1)
  refine ⟨η, θ, hdiff, aux_sym_6647, fun z hz => ?_, h_step_25479⟩
  obtain ⟨s, hs⟩ := h_step_25479 z hz
  have h_step_54337 : θ 0 = 0 := (aux_sym_6647 0).mpr (zero_mem _)
  have hR : HasDerivAt (fun w => ((s : ℤ) : ℂ) * cexp (η z * (w + z / 2)) * θ w)
      (((s : ℤ) : ℂ) * (cexp (η z * (0 + z / 2)) * (η z * 1)) * θ 0 +
        ((s : ℤ) : ℂ) * cexp (η z * (0 + z / 2)) * deriv θ 0) 0 := by
    have he : HasDerivAt (fun w => η z * (w + z / 2)) (η z * 1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).add_const (z / 2)).const_mul (η z)
    exact (he.cexp.const_mul ((s : ℤ) : ℂ)).fun_mul (hdiff 0).hasDerivAt
  have hL : deriv (fun w => θ (w + z)) 0 = deriv θ z := by
    rw [deriv_comp_add_const, zero_add]
  rw [← hL, show (fun w => θ (w + z)) = fun w => ((s : ℤ) : ℂ) * cexp (η z * (w + z / 2)) * θ w from funext hs,
    hR.deriv, h_step_54337, mul_zero, zero_add]
  refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) aux_sym_6653
  norm_cast
  exact s.ne_zero

end AuxNs3019.AuxNs6114
