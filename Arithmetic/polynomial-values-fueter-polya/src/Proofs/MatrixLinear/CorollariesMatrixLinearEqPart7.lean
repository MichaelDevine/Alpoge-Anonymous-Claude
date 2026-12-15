module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma matrix_linear_eq_lem_2496 (τ : ℍ) : (abelianHeightsDef_192 τ).ω₁ = 1 := rfl

private lemma matrix_linear_mem_lem_1674 (τ : ℍ) : (abelianHeightsDef_192 τ).ω₂ = τ := rfl

private lemma matrix_linear_mem_lem_1768 {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {ω : ℂ} (hω : ω ∈ L.lattice) : α * ω ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  have e : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ m h₁) (Submodule.smul_mem _ n h₂)

private lemma matrix_linear_eq_lem_5030 {L : PeriodPair} {α β : ℂ} (hαβ : α * β = 1)
    (hα : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice) (hβ : ∀ ω ∈ L.lattice, β * ω ∈ L.lattice)
    (n : ℕ) : L.G n = (α ^ n)⁻¹ * L.G n := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l
        rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l
        rw [← mul_assoc, hαβ, one_mul]) }
  calc L.G n = ∑' l : L.lattice, (((e l : L.lattice) : ℂ) ^ n)⁻¹ :=
        (e.tsum_eq fun l : L.lattice => ((l : ℂ) ^ n)⁻¹).symm
    _ = ∑' l : L.lattice, (α ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹ := by
        refine tsum_congr fun l => ?_
        change ((α * l) ^ n)⁻¹ = _
        rw [mul_pow, mul_inv]
    _ = (α ^ n)⁻¹ * L.G n := tsum_mul_left

private noncomputable def IsSqrtLtPred : ℍ :=
  ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, by
    change 0 < Real.sqrt 3 / 2
    positivity⟩

private lemma sqrt_eq_lem_26 : (IsSqrtLtPred : ℂ) = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := rfl

private lemma sqrt_eq_lem_18 : (IsSqrtLtPred : ℂ) ^ 2 = -1 - IsSqrtLtPred := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [sqrt_eq_lem_26, pow_two]
    linear_combination (-1 / 4 : ℝ) * h3
  · simp [sqrt_eq_lem_26, pow_two]
    ring

private lemma matrix_linear_mem_lem_838 :
    ∀ ω ∈ (abelianHeightsDef_192 IsSqrtLtPred).lattice,
      (IsSqrtLtPred : ℂ) * ω ∈ (abelianHeightsDef_192 IsSqrtLtPred).lattice := fun _ hω =>
  matrix_linear_mem_lem_1768
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [matrix_linear_eq_lem_2496, matrix_linear_mem_lem_1674]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, -1, by
      rw [matrix_linear_eq_lem_2496, matrix_linear_mem_lem_1674]; push_cast
      linear_combination (-1 : ℂ) * sqrt_eq_lem_18⟩) hω

private lemma matrix_linear_eq_zero_lem_932 : (abelianHeightsDef_192 IsSqrtLtPred).G 4 = 0 := by
  set ρ : ℂ := (IsSqrtLtPred : ℂ) with h_step_hyp_49854
  have hρ : ρ ^ 2 = -1 - ρ := sqrt_eq_lem_18
  have hβ : ∀ ω ∈ (abelianHeightsDef_192 IsSqrtLtPred).lattice,
      (-1 - ρ) * ω ∈ (abelianHeightsDef_192 IsSqrtLtPred).lattice := fun _ hω =>
    matrix_linear_mem_lem_1768
      (PeriodPair.mem_lattice.2 ⟨-1, -1, by rw [matrix_linear_eq_lem_2496, matrix_linear_mem_lem_1674]; push_cast; ring⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by
        rw [matrix_linear_eq_lem_2496, matrix_linear_mem_lem_1674]; push_cast
        linear_combination hρ⟩) hω
  have h := matrix_linear_eq_lem_5030 (α := ρ) (by linear_combination (-1 : ℂ) * hρ)
    matrix_linear_mem_lem_838 hβ 4
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ IsSqrtLtPred.ne_zero)] at h
  have h1 : ρ - 1 ≠ 0 := by
    intro h0
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h0
    simp [h_step_hyp_49854, sqrt_eq_lem_26] at core_arithmetic_eq_of_has_deriv_lem
  have h2 : (ρ - 1) * (abelianHeightsDef_192 IsSqrtLtPred).G 4 = 0 := by
    linear_combination h - (ρ ^ 2 - ρ) * (abelianHeightsDef_192 IsSqrtLtPred).G 4 * hρ
  exact (mul_eq_zero.1 h2).resolve_left h1

private lemma matrix_linear_mem_lem_980 :
    ∀ ω ∈ (abelianHeightsDef_192 UpperHalfPlane.I).lattice,
      Complex.I * ω ∈ (abelianHeightsDef_192 UpperHalfPlane.I).lattice := fun _ hω =>
  matrix_linear_mem_lem_1768
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [matrix_linear_eq_lem_2496, matrix_linear_mem_lem_1674]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, 0, by simp [matrix_linear_eq_lem_2496, matrix_linear_mem_lem_1674]⟩) hω

private lemma matrix_linear_eq_zero_lem_368 : (abelianHeightsDef_192 UpperHalfPlane.I).G 6 = 0 := by
  have hβ : ∀ ω ∈ (abelianHeightsDef_192 UpperHalfPlane.I).lattice,
      (-Complex.I) * ω ∈ (abelianHeightsDef_192 UpperHalfPlane.I).lattice := fun _ hω =>
    matrix_linear_mem_lem_1768
      (PeriodPair.mem_lattice.2 ⟨0, -1, by simp [matrix_linear_eq_lem_2496, matrix_linear_mem_lem_1674]⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by simp [matrix_linear_eq_lem_2496, matrix_linear_mem_lem_1674]⟩) hω
  have h := matrix_linear_eq_lem_5030 (α := Complex.I) (by simp) matrix_linear_mem_lem_980 hβ 6
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ Complex.I_ne_zero)] at h
  linear_combination (-1 / 2 : ℂ) * h + (1 / 2 : ℂ) * (abelianHeightsDef_192 UpperHalfPlane.I).G 6 *
    (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq

private lemma matrix_linear_ne_zero_lem_94 (g : SL(2, ℤ)) (τ : ℍ) : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
  have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  intro h0
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h0
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h0
  simp [τ.im_ne_zero] at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
  simp [core_arithmetic_eq_of_has_deriv_lem] at core_arithmetic_eq_of_has_deriv_lem_2
  rw [core_arithmetic_eq_of_has_deriv_lem, core_arithmetic_eq_of_has_deriv_lem_2] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

private lemma matrix_linear_eq_lem_4334 (g : SL(2, ℤ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private lemma matrix_linear_iff_lem_456 (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (abelianHeightsDef_192 (g • τ)).lattice ↔
      ((g 1 0 : ℂ) * τ + g 1 1) * x ∈ (abelianHeightsDef_192 τ).lattice := by
  have diff_det_eq_of_matrix_lem_6 : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.det_coe
    exact_mod_cast h
  have hμ := matrix_linear_ne_zero_lem_94 g τ
  have h_mem_hyp_3232 := matrix_linear_eq_lem_4334 g τ
  simp only [PeriodPair.mem_lattice, matrix_linear_eq_lem_2496, matrix_linear_mem_lem_1674, h_mem_hyp_3232]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    push_cast
    field_simp
    ring
  · rintro ⟨m, n, h⟩
    refine ⟨m * g 0 0 - n * g 0 1, n * g 1 1 - m * g 1 0, ?_⟩
    have hx : x = (m * 1 + n * (τ : ℂ)) / ((g 1 0 : ℂ) * τ + g 1 1) := by
      rw [h]; field_simp
    rw [hx]
    push_cast
    field_simp
    linear_combination (m + n * (τ : ℂ)) * diff_det_eq_of_matrix_lem_6

private lemma matrix_linear_ne_lem_78 (g : SL(2, ℤ)) : g • IsSqrtLtPred ≠ UpperHalfPlane.I := by
  intro hg
  have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have h := congrArg (fun z : ℍ => (z : ℂ)) hg
  simp only [matrix_linear_eq_lem_4334, UpperHalfPlane.coe_I] at h
  rw [div_eq_iff (matrix_linear_ne_zero_lem_94 g IsSqrtLtPred)] at h
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
  simp [sqrt_eq_lem_26] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  have hirr := (irrational_iff_ne_rational _).1 (by simpa using Nat.prime_three.irrational_sqrt)
  have hc : g 1 0 = 0 := by
    by_contra hc
    apply hirr (g 0 0 - 2 * g 0 1) (g 1 0) hc
    field_simp
    push_cast
    linarith
  have ha : g 0 0 = 0 := by
    by_contra ha
    apply hirr (2 * g 1 1 - g 1 0) (g 0 0) ha
    field_simp
    push_cast
    linarith
  rw [ha, hc] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

private lemma matrix_linear_eq_zero_lem_156 (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) : discrMatrixDef IsSqrtLtPred = 0 := by
  rw [← matrix_eq_zero_lem_168, zmodDef_170, abelianHeightsDef_246, PeriodPair.g₂, matrix_linear_eq_zero_lem_932]
  simp

private lemma matrix_linear_eq_lem_4524 (hF : IsAbelianHeightsIffPred10) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) : discrMatrixDef UpperHalfPlane.I = 1728 := by
  have h_ne_zero_hyp_1800 : abelianHeightsDef_328 UpperHalfPlane.I = 0 := by
    rw [abelianHeightsDef_328, PeriodPair.g₃, matrix_linear_eq_zero_lem_368]
    simp
  by_cases hc₄ : abelianHeightsDef_246 UpperHalfPlane.I = 0
  · exfalso
    have h0 : discrMatrixDef IsSqrtLtPred = discrMatrixDef UpperHalfPlane.I := by
      rw [matrix_linear_eq_zero_lem_156 matrix_eq_zero_lem_168, ← matrix_eq_zero_lem_168, zmodDef_170, hc₄]
      simp
    obtain ⟨g, hg⟩ := (hF.2 IsSqrtLtPred UpperHalfPlane.I).1 h0
    exact matrix_linear_ne_lem_78 g hg
  · rw [← matrix_eq_zero_lem_168, zmodDef_170, abelianHeightsDef_74, h_ne_zero_hyp_1800]
    field_simp
    ring

theorem matrix_linear_ne_lem_134 (hF : IsAbelianHeightsIffPred10) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (τ : ℍ)
    (hj : discrMatrixDef τ = 0 ∨ discrMatrixDef τ = 1728) :
    ∃ α : ℂ, (∀ ω ∈ (abelianHeightsDef_192 τ).lattice, α * ω ∈ (abelianHeightsDef_192 τ).lattice) ∧ ∀ n : ℤ, α ≠ n := by
  obtain ⟨τ₀, α, h_step_hyp_15398, hα, h_le_hyp_7408⟩ : ∃ τ₀ : ℍ, ∃ α : ℂ, discrMatrixDef τ₀ = discrMatrixDef τ ∧
      (∀ ω ∈ (abelianHeightsDef_192 τ₀).lattice, α * ω ∈ (abelianHeightsDef_192 τ₀).lattice) ∧ ∀ n : ℤ, α ≠ n := by
    rcases hj with h | h
    · refine ⟨IsSqrtLtPred, IsSqrtLtPred, by rw [matrix_linear_eq_zero_lem_156 matrix_eq_zero_lem_168, h],
        matrix_linear_mem_lem_838, fun n hn => ?_⟩
      have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im hn
      simp [sqrt_eq_lem_26] at core_arithmetic_eq_of_has_deriv_lem
    · refine ⟨UpperHalfPlane.I, Complex.I, by rw [matrix_linear_eq_lem_4524 hF matrix_eq_zero_lem_168, h], matrix_linear_mem_lem_980, fun n hn => ?_⟩
      simpa using congrArg Complex.im hn
  obtain ⟨g, rfl⟩ := (hF.2 τ₀ τ).1 h_step_hyp_15398
  refine ⟨α, fun ω hω => ?_, h_le_hyp_7408⟩
  rw [matrix_linear_iff_lem_456] at hω ⊢
  rw [mul_left_comm]
  exact hα _ hω

end Corollaries
