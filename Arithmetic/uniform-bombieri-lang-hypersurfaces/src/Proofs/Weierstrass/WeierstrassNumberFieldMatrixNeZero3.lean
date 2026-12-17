module
public import Proofs.NumberField.NumberFieldMatrixDet47
public import Proofs.Weierstrass.WeierstrassLinIndepComplex
public import Proofs.Complex.ComplexEq2
public import Proofs.Topology.ComplexFilterEq2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma complex_ne_zero_lem_85 {x₁ y₁ x₂ y₂ : ℂ} (h₁ : x₁ ^ 3 - y₁ ^ 2 ≠ 0)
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

theorem complex_iff_of_ring_hom_lem_3 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (a : F →+* L) :
    ∃ (Λ : PeriodPair) (c : ℂ), weierstrassComplexDef_10 (W.map (f.ι.comp a)) Λ ∧ c ≠ 0 ∧
      ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (aux_sym_2315 (f.τ a)).lattice, z = c * ω := by
  have h_step_41326 : (W.map (f.ι.comp a)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hj : aux_sym_10519 (f.τ a) = (W.map (f.ι.comp a)).c₄ ^ 3 / (W.map (f.ι.comp a)).Δ := by
    rw [← f.invariant a, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
    simp [map_div₀, map_pow]
  have h_step_41229 : complexDef_157 (f.τ a) ^ 3 - complexDef_214 (f.τ a) ^ 2 ≠ 0 := by
    intro h0
    apply aux_ne_zero_lem_948 (f.τ a)
    rw [complexDef_55, h0, zero_div]
  have h_step_1551 : (W.map (f.ι.comp a)).c₄ ^ 3 - (W.map (f.ι.comp a)).c₆ ^ 2 ≠ 0 := by
    rw [← (W.map (f.ι.comp a)).c_relation]
    exact mul_ne_zero (by norm_num) h_step_41326
  have key : complexDef_157 (f.τ a) ^ 3 * (W.map (f.ι.comp a)).c₆ ^ 2 =
      (W.map (f.ι.comp a)).c₄ ^ 3 * complexDef_214 (f.τ a) ^ 2 := by
    have h := hj
    rw [← aux_lem_17339 (f.τ a), aux_sym_4549, div_eq_div_iff (aux_ne_zero_lem_948 _) h_step_41326,
      complexDef_55] at h
    linear_combination -1728 * h + complexDef_157 (f.τ a) ^ 3 * (W.map (f.ι.comp a)).c_relation
  obtain ⟨μ, hμ, h4, aux_sym_10106⟩ := complex_ne_zero_lem_85 h_step_41229 h_step_1551 key
  obtain ⟨Λ, hmem, hg₂, hg₃, -⟩ := weierstrass_iff_of_complex_lem_2 (aux_sym_2315 (f.τ a)) hμ
  refine ⟨Λ, μ⁻¹, ⟨?_, ?_⟩, inv_ne_zero hμ, fun z => ?_⟩
  · rw [hg₂, h4, complexDef_157]
    ring
  · rw [hg₃, aux_sym_10106, complexDef_214]
    ring
  · rw [hmem]
    constructor
    · intro hz
      exact ⟨μ * z, hz, by rw [inv_mul_cancel_left₀ hμ]⟩
    · rintro ⟨ω, hω, rfl⟩
      rwa [mul_inv_cancel_left₀ hμ]

theorem eq_of_ring_hom_complex_lem_31 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (aux_sym_7610 : weierstrassRingHomComplexDef_3 W) (a : F →+* L)
    {α : ℂ} (hα : ∀ ω ∈ (aux_sym_2315 (f.τ a)).lattice, α * ω ∈ (aux_sym_2315 (f.τ a)).lattice) :
    ∃ n : ℤ, α = n := by
  obtain ⟨Λ, c, hΛ, -, hmem⟩ := complex_iff_of_ring_hom_lem_3 f hΔ a
  refine aux_sym_7610 (f.ι.comp a) Λ hΛ α fun z hz => ?_
  obtain ⟨ω, hω, rfl⟩ := (hmem z).1 hz
  exact (hmem _).2 ⟨α * ω, hα ω hω, by ring⟩

theorem ne_zero_of_ring_hom_lem_14 (f : Frame W p L) (hj : aux_sym_4971 W ≠ 0) (hj' : aux_sym_4971 W ≠ 1728) (a : F →+* L) :
    aux_sym_10519 (f.τ a) ≠ 0 ∧ aux_sym_10519 (f.τ a) ≠ 1728 := by
  have he : aux_sym_10519 (f.τ a) = (f.ι.comp a) (aux_sym_4971 W) := (f.invariant a).symm
  rw [he]
  refine ⟨fun h => hj ((f.ι.comp a).injective (by rw [h, map_zero])),
    fun h => hj' ((f.ι.comp a).injective (by rw [h, map_ofNat]))⟩

end AuxNs3019.AuxNs273
