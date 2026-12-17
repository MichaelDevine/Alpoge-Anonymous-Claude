module
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

noncomputable def zmodComplexDef_19 (p : ℕ) (Λ : PeriodPair) (v : Fin 2 → ZMod p) : ℂ :=
  (((v 0).val : ℂ) * Λ.ω₂ - ((v 1).val : ℂ) * Λ.ω₁) / p

private noncomputable def auxDef_13399 (L L' : PeriodPair) {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) : L.lattice ≃ L'.lattice where
  toFun l := ⟨a * l, (h _).2 (by rw [inv_mul_cancel_left₀ ha]; exact l.2)⟩
  invFun l := ⟨a⁻¹ * l, (h _).1 l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ ha _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ ha _)

private lemma eq_of_complex_lem_229 {L L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) (n : ℕ) :
    L'.G n = (a ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (auxDef_13399 L L' ha h).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((a * l : ℂ) ^ n)⁻¹ = (a ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private lemma weierstrass_eq_of_complex_lem_33 {L L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP (a * z) = (a ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (auxDef_13399 L L' ha h).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (a * z - a * l) ^ 2 - 1 / (a * l) ^ 2 = (a ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

private lemma aux_ne_zero_lem_1102 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  intro h
  have := LinearIndependent.pair_iff.1 Λ.indep 0 1 (by simp [h])
  exact one_ne_zero this.2

private lemma iff_of_complex_lem_117 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (z : ℂ) : z ∈ Λ.lattice ↔ Λ.ω₂⁻¹ * z ∈ (aux_sym_2315 τ).lattice := by
  have ha := aux_ne_zero_lem_1102 Λ
  have hω : Λ.ω₁ = τ * Λ.ω₂ := by rw [hτ, div_mul_cancel₀ _ ha]
  simp only [PeriodPair.mem_lattice, aux_sym_2315, mul_one]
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

private lemma eq_of_complex_lem_748 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    Λ.g₂ = (Λ.ω₂ ^ 4)⁻¹ * (aux_sym_2315 τ).g₂ ∧ Λ.g₃ = (Λ.ω₂ ^ 6)⁻¹ * (aux_sym_2315 τ).g₃ := by
  have ha := aux_ne_zero_lem_1102 Λ
  have h := iff_of_complex_lem_117 hτ
  constructor
  · rw [PeriodPair.g₂, PeriodPair.g₂, eq_of_complex_lem_229 ha h]
    ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, eq_of_complex_lem_229 ha h]
    ring

private lemma eq_of_complex_lem_716 {X Y X' Y' c : ℂ} (hc : c ≠ 0) (hX : X' = c * X)
    (hY : Y' = c * Y) : X / Y = X' / Y' := by
  rw [hX, hY, mul_div_mul_left _ _ hc]

theorem weierstrass_eq_of_zmod_complex_lem (p : ℕ) (Λ : PeriodPair) (τ : ℍ)
    (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (v : Fin 2 → ZMod p) :
    zmodComplexDef_17 0 p v τ = 12 * Λ.g₂ * (216 * Λ.g₃) * Λ.weierstrassP (zmodComplexDef_19 p Λ v) /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) ∧
      zmodComplexDef_17 1 p v τ = (12 * Λ.g₂) ^ 2 * Λ.weierstrassP (zmodComplexDef_19 p Λ v) ^ 2 /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) ∧
      zmodComplexDef_17 2 p v τ = 216 * Λ.g₃ * Λ.weierstrassP (zmodComplexDef_19 p Λ v) ^ 3 /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) := by
  have ha := aux_ne_zero_lem_1102 Λ
  have hc : (Λ.ω₂ ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
  obtain ⟨h₂, h₃⟩ := eq_of_complex_lem_748 hτ
  have hx : Λ.weierstrassP (zmodComplexDef_19 p Λ v) = (Λ.ω₂ ^ 2)⁻¹ * weierstrassZmodComplexDef p v τ := by
    have hω : Λ.ω₁ = τ * Λ.ω₂ := by rw [hτ, div_mul_cancel₀ _ ha]
    have hP : zmodComplexDef_19 p Λ v = Λ.ω₂ * aux_sym_728 p v τ := by
      rw [zmodComplexDef_19, aux_sym_728, hω]
      ring
    rw [hP, weierstrass_eq_of_complex_lem_33 ha (iff_of_complex_lem_117 hτ)]
    rfl
  rw [h₂, h₃, hx]
  refine ⟨?_, ?_, ?_⟩ <;>
    refine eq_of_complex_lem_716 hc ?_ ?_ <;>
    simp only [complexDef_55, complexDef_157, complexDef_214] <;>
    ring

theorem eq_of_complex_lem_93 (aux_sym_5952 : auxDef_3268) (Λ : PeriodPair) (τ : ℍ)
    (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    aux_sym_10519 τ = (12 * Λ.g₂) ^ 3 / (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) := by
  have hc : (Λ.ω₂ ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (aux_ne_zero_lem_1102 Λ))
  obtain ⟨h₂, h₃⟩ := eq_of_complex_lem_748 hτ
  rw [← aux_sym_5952 τ, aux_sym_4549, complexDef_55, complexDef_157, complexDef_214, h₂, h₃]
  refine eq_of_complex_lem_716 hc ?_ ?_ <;> ring

end AuxNs3019
