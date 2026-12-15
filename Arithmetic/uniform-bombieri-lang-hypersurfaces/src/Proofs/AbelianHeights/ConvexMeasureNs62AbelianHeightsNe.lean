module
public import Proofs.CoreArithmetic.ConvexMeasureNs62DetMatrix4
public import Proofs.AbelianHeights.CorollariesAbelianHeights346
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart33
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart30

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma abelian_heights_ne_zero_lem_346 {x₁ y₁ x₂ y₂ : ℂ} (h₁ : x₁ ^ 3 - y₁ ^ 2 ≠ 0)
    (h₂ : x₂ ^ 3 - y₂ ^ 2 ≠ 0) (key : x₁ ^ 3 * y₂ ^ 2 = x₂ ^ 3 * y₁ ^ 2) :
    ∃ μ : ℂ, μ ≠ 0 ∧ x₂ = μ ^ 4 * x₁ ∧ y₂ = μ ^ 6 * y₁ := by
  by_cases hx₁ : x₁ = 0
  · subst hx₁
    have hy₁ : y₁ ≠ 0 := by rintro rfl; simp at h₁
    have hx₂ : x₂ = 0 := by
      have h0 : x₂ ^ 3 * y₁ ^ 2 = 0 := by rw [← key]; ring
      simpa [hy₁] using h0
    subst hx₂
    have hy₂ : y₂ ≠ 0 := by rintro rfl; simp at h₂
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (y₂ / y₁) (by norm_num : 0 < 6)
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact hy₂ (by simpa [hy₁, eq_comm] using hμ)
    exact ⟨μ, hμ0, by ring, by rw [hμ]; field_simp⟩
  by_cases hy₁ : y₁ = 0
  · subst hy₁
    have hy₂ : y₂ = 0 := by
      have h0 : x₁ ^ 3 * y₂ ^ 2 = 0 := by rw [key]; ring
      simpa [hx₁] using h0
    subst hy₂
    have hx₂ : x₂ ≠ 0 := by rintro rfl; simp at h₂
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (x₂ / x₁) (by norm_num : 0 < 4)
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact hx₂ (by simpa [hx₁, eq_comm] using hμ)
    exact ⟨μ, hμ0, by rw [hμ]; field_simp, by ring⟩
  have hy₂ : y₂ ≠ 0 := by
    rintro rfl
    have hx₂ : x₂ = 0 := by
      have h0 : x₂ ^ 3 * y₁ ^ 2 = 0 := by rw [← key]; ring
      simpa [hy₁] using h0
    subst hx₂
    simp at h₂
  have hx₂ : x₂ ≠ 0 := by
    rintro rfl
    have h0 : x₁ ^ 3 * y₂ ^ 2 = 0 := by rw [key]; ring
    simp [hx₁, hy₂] at h0
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (y₂ * x₁ / (y₁ * x₂)) (by norm_num : 0 < 2)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    have h0 : y₂ * x₁ / (y₁ * x₂) = 0 := by simpa [eq_comm] using hμ
    simp [hx₁, hx₂, hy₁, hy₂] at h0
  have h4 : μ ^ 4 = x₂ / x₁ := by
    rw [show μ ^ 4 = (μ ^ 2) ^ 2 by ring, hμ]
    field_simp
    linear_combination key
  refine ⟨μ, hμ0, by rw [h4]; field_simp, ?_⟩
  rw [show μ ^ 6 = μ ^ 2 * μ ^ 4 by ring, hμ, h4]
  field_simp

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem abelian_heights_iff_lem_40 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (a : F →+* L) :
    ∃ (Λ : PeriodPair) (c : ℂ), IsAbelianHeightsEqPred336 (W.map (f.ι.comp a)) Λ ∧ c ≠ 0 ∧
      ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (abelianHeightsDef_192 (f.τ a)).lattice, z = c * ω := by
  have h_le_hyp_11504 : (W.map (f.ι.comp a)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hj : discrMatrixDef (f.τ a) = (W.map (f.ι.comp a)).c₄ ^ 3 / (W.map (f.ι.comp a)).Δ := by
    rw [← f.invariant a, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
    simp [map_div₀, map_pow]
  have h_le_hyp_11480 : abelianHeightsDef_246 (f.τ a) ^ 3 - abelianHeightsDef_328 (f.τ a) ^ 2 ≠ 0 := by
    intro h0
    apply discr_ne_zero_lem_16 (f.τ a)
    rw [abelianHeightsDef_74, h0, zero_div]
  have h_le_hyp_440 : (W.map (f.ι.comp a)).c₄ ^ 3 - (W.map (f.ι.comp a)).c₆ ^ 2 ≠ 0 := by
    rw [← (W.map (f.ι.comp a)).c_relation]
    exact mul_ne_zero (by norm_num) h_le_hyp_11504
  have key : abelianHeightsDef_246 (f.τ a) ^ 3 * (W.map (f.ι.comp a)).c₆ ^ 2 =
      (W.map (f.ι.comp a)).c₄ ^ 3 * abelianHeightsDef_328 (f.τ a) ^ 2 := by
    have h := hj
    rw [← core_arithmetic_ne_zero_lem_430 (f.τ a), zmodDef_170, div_eq_div_iff (discr_ne_zero_lem_16 _) h_le_hyp_11504,
      abelianHeightsDef_74] at h
    linear_combination -1728 * h + abelianHeightsDef_246 (f.τ a) ^ 3 * (W.map (f.ι.comp a)).c_relation
  obtain ⟨μ, hμ, h4, core_arithmetic_eq_lem_23628⟩ := abelian_heights_ne_zero_lem_346 h_le_hyp_11480 h_le_hyp_440 key
  obtain ⟨Λ, hmem, hg₂, hg₃, -⟩ := deriv_iff_lem_18 (abelianHeightsDef_192 (f.τ a)) hμ
  refine ⟨Λ, μ⁻¹, ⟨?_, ?_⟩, inv_ne_zero hμ, fun z => ?_⟩
  · rw [hg₂, h4, abelianHeightsDef_246]
    ring
  · rw [hg₃, core_arithmetic_eq_lem_23628, abelianHeightsDef_328]
    ring
  · rw [hmem]
    constructor
    · intro hz
      exact ⟨μ * z, hz, by rw [inv_mul_cancel_left₀ hμ]⟩
    · rintro ⟨ω, hω, rfl⟩
      rwa [mul_inv_cancel_left₀ hμ]

theorem abelian_heights_eq_lem_976 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (abs_eq_lem_1044 : IsAbelianHeightsExistsPred52 W) (a : F →+* L)
    {α : ℂ} (hα : ∀ ω ∈ (abelianHeightsDef_192 (f.τ a)).lattice, α * ω ∈ (abelianHeightsDef_192 (f.τ a)).lattice) :
    ∃ n : ℤ, α = n := by
  obtain ⟨Λ, c, hΛ, -, hmem⟩ := abelian_heights_iff_lem_40 f hΔ a
  refine abs_eq_lem_1044 (f.ι.comp a) Λ hΛ α fun z hz => ?_
  obtain ⟨ω, hω, rfl⟩ := (hmem z).1 hz
  exact (hmem _).2 ⟨α * ω, hα ω hω, by ring⟩

theorem abelian_heights_ne_zero_lem_322 (f : Frame W p L) (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728) (a : F →+* L) :
    discrMatrixDef (f.τ a) ≠ 0 ∧ discrMatrixDef (f.τ a) ≠ 1728 := by
  have he : discrMatrixDef (f.τ a) = (f.ι.comp a) (jInv W) := (f.invariant a).symm
  rw [he]
  refine ⟨fun h => hj ((f.ι.comp a).injective (by rw [h, map_zero])),
    fun h => hj' ((f.ι.comp a).injective (by rw [h, map_ofNat]))⟩

end Corollaries.ConvexMeasureNs62
