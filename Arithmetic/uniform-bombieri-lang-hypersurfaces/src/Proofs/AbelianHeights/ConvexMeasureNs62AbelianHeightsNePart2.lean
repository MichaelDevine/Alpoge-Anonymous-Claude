module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart4
import Proofs.AbelianHeights.CorollariesAbelianHeights346

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

private lemma abelian_heights_ne_zero_lem_334 {c₄ c₆ e₄ e₆ : ℂ} (hc : c₄ ^ 3 ≠ c₆ ^ 2) (he : e₄ ^ 3 ≠ e₆ ^ 2)
    (hK : e₄ ^ 3 * c₆ ^ 2 = c₄ ^ 3 * e₆ ^ 2) : ∃ μ : ℂ, μ ≠ 0 ∧ c₄ = μ ^ 4 * e₄ ∧ c₆ = μ ^ 6 * e₆ := by
  by_cases h4 : c₄ = 0
  · have core_arithmetic_eq_lem_23628 : c₆ ≠ 0 := by rintro rfl; simp [h4] at hc
    have h_lt_hyp_2108 : e₄ = 0 := by  simpa [h4, core_arithmetic_eq_lem_23628] using hK
    have h_exp_le_hyp_48 : e₆ ≠ 0 := by  rintro rfl; simp [h_lt_hyp_2108] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ / e₆) (by norm_num : 0 < 6)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact core_arithmetic_eq_lem_23628 (by simpa [h_exp_le_hyp_48] using hμ.symm)
    refine ⟨μ, hμ0, by simp      [h4, h_lt_hyp_2108], ?_⟩
    rw [hμ]; field_simp
  by_cases core_arithmetic_eq_lem_23628 : c₆ = 0
  · have h_exp_le_hyp_48 : e₆ = 0 := by simpa [h4, core_arithmetic_eq_lem_23628] using hK.symm
    have h_lt_hyp_2108 : e₄ ≠ 0 := by rintro rfl; simp [h_exp_le_hyp_48] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₄ / e₄) (by norm_num : 0 < 4)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact h4 (by simpa [h_lt_hyp_2108] using hμ.symm)
    refine ⟨μ, hμ0, ?_, by simp  [core_arithmetic_eq_lem_23628, h_exp_le_hyp_48]⟩
    rw [hμ]; field_simp
  have h_lt_hyp_2108 : e₄ ≠ 0 := by
    rintro rfl
    have : c₄ ^ 3 * e₆ ^ 2 = 0 := by simpa [core_arithmetic_eq_lem_23628] using hK.symm
    have h_exp_le_hyp_48 : e₆ = 0 := by simpa [h4] using this
    simp [h_exp_le_hyp_48] at he
  have h_exp_le_hyp_48 : e₆ ≠ 0 := by
    rintro rfl
    have : e₄ ^ 3 * c₆ ^ 2 = 0 := by simpa using hK
    simp [h_lt_hyp_2108, core_arithmetic_eq_lem_23628] at this
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ * e₄ / (e₆ * c₄)) (by norm_num : 0 < 2)
  have h_lt_hyp_468 : ν ≠ 0 := by
    rintro rfl
    exact div_ne_zero (mul_ne_zero core_arithmetic_eq_lem_23628 h_lt_hyp_2108) (mul_ne_zero h_exp_le_hyp_48 h4) (by simpa using hν.symm)
  refine ⟨ν, h_lt_hyp_468, ?_, ?_⟩
  · rw [show ν ^ 4 = (ν ^ 2) ^ 2 by ring, hν]
    field_simp
    linear_combination -hK
  · rw [show ν ^ 6 = (ν ^ 2) ^ 3 by ring, hν]
    field_simp
    linear_combination -hK

theorem abelian_heights_prop_lem_68 {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (jInv V) = jInv W) (h : IsAbelianHeightsExistsPred52 W) : IsAbelianHeightsExistsPred52 V := by
  intro σ L hL α hα
  let τ₀ : F →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := F) (M := ℂ)).toRingHom
  obtain ⟨g, hg⟩ := polynomial_rings_eq_lem_702 (τ₀.comp (algebraMap K F)) σ
  set τ : F →+* ℂ := (g : ℂ →+* ℂ).comp τ₀ with h_step_hyp_22742
  have hτ : ∀ x, τ (algebraMap K F x) = σ x := fun x ↦ hg x
  have h_ne_zero_hyp_140 : σ V.Δ ≠ 0 := (map_ne_zero σ).2 hV
  have h_ne_zero_hyp_420 : τ W.Δ ≠ 0 := (map_ne_zero τ).2 hW
  have h_step_hyp_21996 : τ W.c₄ ^ 3 / τ W.Δ = σ V.c₄ ^ 3 / σ V.Δ := by
    have := congrArg τ hj
    simp only [jInv, map_div₀, map_pow, hτ] at this
    exact this.symm
  have h_step_hyp_27662 := congrArg σ V.c_relation
  have h_eq_hyp_702 := congrArg τ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at h_step_hyp_27662 h_eq_hyp_702
  have h_mem_hyp_452 : σ V.c₄ ^ 3 ≠ σ V.c₆ ^ 2 := by
    intro h0; apply h_ne_zero_hyp_140; linear_combination h_step_hyp_27662 / 1728 + h0 / 1728
  have h_step_hyp_42952 : τ W.c₄ ^ 3 ≠ τ W.c₆ ^ 2 := by
    intro h0; apply h_ne_zero_hyp_420; linear_combination h_eq_hyp_702 / 1728 + h0 / 1728
  have hK : σ V.c₄ ^ 3 * τ W.c₆ ^ 2 = τ W.c₄ ^ 3 * σ V.c₆ ^ 2 := by
    rw [div_eq_div_iff h_ne_zero_hyp_420 h_ne_zero_hyp_140] at h_step_hyp_21996
    linear_combination 1728 * h_step_hyp_21996 - τ W.c₄ ^ 3 * h_step_hyp_27662 + σ V.c₄ ^ 3 * h_eq_hyp_702
  obtain ⟨μ, hμ0, h4, core_arithmetic_eq_lem_23628⟩ := abelian_heights_ne_zero_lem_334 h_step_hyp_42952 h_mem_hyp_452 hK
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := deriv_iff_lem_18 L hμ0
  have hPL : IsAbelianHeightsEqPred336 (W.map τ) L' := by
    obtain ⟨h₂, h₃⟩ := hL
    refine ⟨?_, ?_⟩
    · rw [hg₂, h₂, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄, h4]; ring
    · rw [hg₃, h₃, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆, core_arithmetic_eq_lem_23628]; ring
  refine h τ L' hPL α fun ω hω ↦ ?_
  rw [hL'] at hω ⊢
  have := hα _ hω
  rwa [mul_left_comm]

end Corollaries.ConvexMeasureNs62
