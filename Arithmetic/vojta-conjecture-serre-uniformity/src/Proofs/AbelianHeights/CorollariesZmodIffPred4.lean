module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

noncomputable def IsZmodIffPred4 (p : ℕ) (Λ : PeriodPair) (v : Fin 2 → ZMod p) : ℂ :=
  (((v 0).val : ℂ) * Λ.ω₂ - ((v 1).val : ℂ) * Λ.ω₁) / p

private noncomputable def abelianHeightsDef_812 (L L' : PeriodPair) {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) : L.lattice ≃ L'.lattice where
  toFun l := ⟨a * l, (h _).2 (by rw [inv_mul_cancel_left₀ ha]; exact l.2)⟩
  invFun l := ⟨a⁻¹ * l, (h _).1 l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ ha _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ ha _)

private lemma abelian_heights_eq_lem_690 {L L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) (n : ℕ) :
    L'.G n = (a ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (abelianHeightsDef_812 L L' ha h).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((a * l : ℂ) ^ n)⁻¹ = (a ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private lemma abelian_heights_eq_lem_3218 {L L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP (a * z) = (a ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (abelianHeightsDef_812 L L' ha h).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (a * z - a * l) ^ 2 - 1 / (a * l) ^ 2 = (a ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

private lemma abelian_heights_ne_zero_lem_352 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  intro h
  have := LinearIndependent.pair_iff.1 Λ.indep 0 1 (by simp [h])
  exact one_ne_zero this.2

private lemma abelian_heights_iff_lem_184 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (z : ℂ) : z ∈ Λ.lattice ↔ Λ.ω₂⁻¹ * z ∈ (abelianHeightsDef_192 τ).lattice := by
  have ha := abelian_heights_ne_zero_lem_352 Λ
  have hω : Λ.ω₁ = τ * Λ.ω₂ := by rw [hτ, div_mul_cancel₀ _ ha]
  simp only [PeriodPair.mem_lattice, abelianHeightsDef_192, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    rw [hω]
    field_simp
    ring
  · rintro ⟨m, n, hmn⟩
    refine ⟨n, m, ?_⟩
    rw [hω, ← mul_inv_cancel_left₀ ha z, ← hmn]
    ring

private lemma abelian_heights_eq_lem_2168 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    Λ.g₂ = (Λ.ω₂ ^ 4)⁻¹ * (abelianHeightsDef_192 τ).g₂ ∧ Λ.g₃ = (Λ.ω₂ ^ 6)⁻¹ * (abelianHeightsDef_192 τ).g₃ := by
  have ha := abelian_heights_ne_zero_lem_352 Λ
  have h := abelian_heights_iff_lem_184 hτ
  constructor
  · rw [PeriodPair.g₂, PeriodPair.g₂, abelian_heights_eq_lem_690 ha h]
    ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, abelian_heights_eq_lem_690 ha h]
    ring

private lemma matrix_linear_eq_lem_9206 {X Y X' Y' c : ℂ} (hc : c ≠ 0) (hX : X' = c * X)
    (hY : Y' = c * Y) : X / Y = X' / Y' := by
  rw [hX, hY, mul_div_mul_left _ _ hc]

theorem abelian_heights_eq_of_zmod_lem_44 (p : ℕ) (Λ : PeriodPair) (τ : ℍ)
    (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (v : Fin 2 → ZMod p) :
    absZmodDef_24 0 p v τ = 12 * Λ.g₂ * (216 * Λ.g₃) * Λ.weierstrassP (IsZmodIffPred4 p Λ v) /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) ∧
      absZmodDef_24 1 p v τ = (12 * Λ.g₂) ^ 2 * Λ.weierstrassP (IsZmodIffPred4 p Λ v) ^ 2 /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) ∧
      absZmodDef_24 2 p v τ = 216 * Λ.g₃ * Λ.weierstrassP (IsZmodIffPred4 p Λ v) ^ 3 /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) := by
  have ha := abelian_heights_ne_zero_lem_352 Λ
  have hc : (Λ.ω₂ ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
  obtain ⟨h₂, h₃⟩ := abelian_heights_eq_lem_2168 hτ
  have hx : Λ.weierstrassP (IsZmodIffPred4 p Λ v) = (Λ.ω₂ ^ 2)⁻¹ * zmodZmodDef_50 p v τ := by
    have hω : Λ.ω₁ = τ * Λ.ω₂ := by rw [hτ, div_mul_cancel₀ _ ha]
    have hP : IsZmodIffPred4 p Λ v = Λ.ω₂ * polynomialRingsDef_88 p v τ := by
      rw [IsZmodIffPred4, polynomialRingsDef_88, hω]
      ring
    rw [hP, abelian_heights_eq_lem_3218 ha (abelian_heights_iff_lem_184 hτ)]
    rfl
  rw [h₂, h₃, hx]
  refine ⟨?_, ?_, ?_⟩ <;>
    refine matrix_linear_eq_lem_9206 hc ?_ ?_ <;>
    simp only [abelianHeightsDef_74, abelianHeightsDef_246, abelianHeightsDef_328] <;>
    ring

theorem abelian_heights_eq_lem_244 (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (Λ : PeriodPair) (τ : ℍ)
    (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    discrMatrixDef τ = (12 * Λ.g₂) ^ 3 / (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) := by
  have hc : (Λ.ω₂ ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (abelian_heights_ne_zero_lem_352 Λ))
  obtain ⟨h₂, h₃⟩ := abelian_heights_eq_lem_2168 hτ
  rw [← matrix_eq_zero_lem_168 τ, zmodDef_170, abelianHeightsDef_74, abelianHeightsDef_246, abelianHeightsDef_328, h₂, h₃]
  refine matrix_linear_eq_lem_9206 hc ?_ ?_ <;> ring

end Corollaries
