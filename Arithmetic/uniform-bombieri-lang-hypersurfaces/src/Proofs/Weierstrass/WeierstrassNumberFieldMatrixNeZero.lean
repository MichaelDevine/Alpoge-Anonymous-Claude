module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma aux_ne_zero_lem_698 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

theorem of_weierstrass_matrix_lem_3 {W₁ W₂ : WeierstrassCurve ℂ}
    (h : ∀ L₁ L₂ : PeriodPair, weierstrassComplexDef_10 W₁ L₁ → weierstrassComplexDef_10 W₂ L₂ → ∀ α : ℂ,
      (∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice) → α = 0)
    (Λ₁ Λ₂ : PeriodPair) (h₁ : weierstrassComplexDef_10 W₁ Λ₁) (h₂ : weierstrassComplexDef_10 W₂ Λ₂) (τ₁ τ₂ : ℍ)
    (hτ₁ : (τ₁ : ℂ) = Λ₁.ω₁ / Λ₁.ω₂) (hτ₂ : (τ₂ : ℂ) = Λ₂.ω₁ / Λ₂.ω₂)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ¬ aux_sym_9908 X τ₁ τ₂ := by
  rintro ⟨aux_sym_6395, hX⟩
  have hw₁ := aux_ne_zero_lem_698 Λ₁
  have hw₂ := aux_ne_zero_lem_698 Λ₂
  have hμ : (X 0 0 : ℂ) - X 1 0 * τ₂ ≠ 0 := by
    intro h0
    have aux_sym_6739 := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul,
      add_zero, zero_sub, Complex.zero_im, neg_eq_zero, mul_eq_zero, Int.cast_eq_zero] at aux_sym_6739
    have hc : X 1 0 = 0 := aux_sym_6739.resolve_right (UpperHalfPlane.im_pos τ₂).ne'
    have ha : X 0 0 = 0 := by
      simpa [hc] using h0
    rw [Matrix.det_fin_two, ha, hc] at aux_sym_6395
    simp at aux_sym_6395
  refine div_ne_zero (mul_ne_zero hμ hw₂) hw₁
    (h Λ₁ Λ₂ h₁ h₂ (((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ / Λ₁.ω₂) ?_)
  intro ω hω
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  refine PeriodPair.mem_lattice.mpr ⟨m * X 1 1 - n * X 1 0, n * X 0 0 - m * X 0 1, ?_⟩
  have e₁ : Λ₁.ω₁ = τ₁ * Λ₁.ω₂ := by rw [hτ₁]; field_simp
  have e₂ : Λ₂.ω₁ = τ₂ * Λ₂.ω₂ := by rw [hτ₂]; field_simp
  have key : ((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ / Λ₁.ω₂ * (m * (τ₁ * Λ₁.ω₂) + n * Λ₁.ω₂) =
      ((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ * (m * τ₁ + n) := by
    field_simp
  rw [e₁, e₂, key]
  push_cast
  linear_combination (-(m : ℂ) * Λ₂.ω₂) * hX

end AuxNs3019
