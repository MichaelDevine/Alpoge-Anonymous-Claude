module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private noncomputable def abelianHeightsDef_182 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) : M.lattice ≃ L.lattice where
  toFun l := ⟨c * l, (h l).1 l.2⟩
  invFun l := ⟨c⁻¹ * l, (h _).2 (by rw [mul_inv_cancel_left₀ hc]; exact l.2)⟩
  left_inv l := Subtype.ext (by simp [hc])
  right_inv l := Subtype.ext (by simp [hc])

private lemma abelian_heights_eq_lem_2038 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (n : ℕ) :
    L.G n = (c ^ n)⁻¹ * M.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (abelianHeightsDef_182 L M c hc h).tsum_eq, ← tsum_mul_left]
  congr 1 with l
  simp [abelianHeightsDef_182, mul_pow]
  ring

private lemma abelian_heights_iff_lem_96 (Λ : PeriodPair) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (hω : Λ.ω₂ ≠ 0) (x : ℂ) : x ∈ (abelianHeightsDef_192 τ).lattice ↔ Λ.ω₂ * x ∈ Λ.lattice := by
  simp only [PeriodPair.mem_lattice, abelianHeightsDef_192, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    rw [hτ]
    field_simp
    ring
  · rintro ⟨m, n, e⟩
    refine ⟨n, m, mul_left_cancel₀ hω ?_⟩
    rw [← e, hτ]
    field_simp
    ring


theorem abelian_heights_eq_lem_1470 (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0)
    (Λ : PeriodPair) (hΛ : IsAbelianHeightsEqPred336 W Λ) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    discrMatrixDef τ = jInv W := by
  have hω : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have h := abelian_heights_iff_lem_96 Λ τ hτ hω
  have h4 := abelian_heights_eq_lem_2038 Λ (abelianHeightsDef_192 τ) Λ.ω₂ hω h 4
  have core_arithmetic_eq_lem_23628 := abelian_heights_eq_lem_2038 Λ (abelianHeightsDef_192 τ) Λ.ω₂ hω h 6
  obtain ⟨h2, h3⟩ := hΛ
  have h_eq_hyp_1426 : W.c₄ = (Λ.ω₂ ^ 4)⁻¹ * abelianHeightsDef_246 τ := by
    have e : W.c₄ = 12 * Λ.g₂ := by rw [h2]; ring
    rw [e, PeriodPair.g₂, h4, abelianHeightsDef_246, PeriodPair.g₂]
    ring
  have h_step_hyp_53056 : W.c₆ = (Λ.ω₂ ^ 6)⁻¹ * abelianHeightsDef_328 τ := by
    have e : W.c₆ = 216 * Λ.g₃ := by rw [h3]; ring
    rw [e, PeriodPair.g₃, core_arithmetic_eq_lem_23628, abelianHeightsDef_328, PeriodPair.g₃]
    ring
  have hD : W.Δ = ((Λ.ω₂ ^ 4)⁻¹) ^ 3 * abelianHeightsDef_74 τ := by
    refine mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) ?_
    rw [W.c_relation, h_eq_hyp_1426, h_step_hyp_53056, abelianHeightsDef_74]
    field_simp
  have hk : ((Λ.ω₂ ^ 4)⁻¹) ^ 3 ≠ 0 := by simp [hω]
  rw [← matrix_eq_zero_lem_168 τ, zmodDef_170, jInv, hD, h_eq_hyp_1426, mul_pow, mul_div_mul_left _ _ hk]

end Corollaries
