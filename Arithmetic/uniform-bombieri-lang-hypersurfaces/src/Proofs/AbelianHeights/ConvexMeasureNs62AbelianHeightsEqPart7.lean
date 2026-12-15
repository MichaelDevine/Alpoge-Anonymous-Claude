module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.ZetaLSeries.CorollariesZetaLseriesEqPart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart51
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart16

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField

private lemma abelian_heights_eq_zero_lem_130 : ModularForm.E₄ UpperHalfPlane.ρ = 0 := by
  have h := core_arithmetic_eq_zero_lem_18
  rw [discrMatrixDef, div_eq_zero_iff] at h
  exact pow_eq_zero_iff three_ne_zero |>.mp (h.resolve_right (ModularForm.discriminant_ne_zero _))

private lemma abelian_heights_ne_zero_lem_230 : ModularForm.E₆ UpperHalfPlane.ρ ≠ 0 := by
  intro h
  have h1 := discr_eq_lem_46 UpperHalfPlane.ρ
  rw [core_arithmetic_eq_zero_lem_18, h] at h1
  norm_num at h1

theorem abelian_heights_ne_zero_lem_318 {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (h : IsAbelianHeightsExistsPred52 W) : jInv W ≠ 0 := by
  intro hj
  have hc₄ : W.c₄ = 0 := by
    rw [jInv, div_eq_zero_iff] at hj
    exact pow_eq_zero_iff three_ne_zero |>.mp (hj.resolve_right hΔ)
  have h_ne_zero_hyp_1800 : W.c₆ ≠ 0 := by
    intro core_arithmetic_eq_lem_23628
    have hrel := W.c_relation
    rw [hc₄, core_arithmetic_eq_lem_23628] at hrel
    have h0 : (1728 : F) * W.Δ = 0 := by simpa using hrel
    exact hΔ ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  let σ : F →+* ℂ := Classical.arbitrary _
  have hσ : σ W.c₆ ≠ 0 := (map_ne_zero σ).mpr h_ne_zero_hyp_1800
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 6 * ModularForm.E₆ UpperHalfPlane.ρ / σ W.c₆ with hc
  have hc0 : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) abelian_heights_ne_zero_lem_230) hσ
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 6)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := matrixLinearDef_820 UpperHalfPlane.ρ μ hμ0 with hL
  have hper : IsAbelianHeightsEqPred336 (W.map σ) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, zeta_lseries_eq_lem_6, abelian_heights_eq_zero_lem_130, WeierstrassCurve.map_c₄, hc₄, map_zero]
      simp
    · rw [hL, zeta_lseries_eq_lem_32, WeierstrassCurve.map_c₆, hμ, hc]
      have hE := abelian_heights_ne_zero_lem_230
      field_simp
  have hmul : ∀ ω ∈ L.lattice, (UpperHalfPlane.ρ : ℂ) * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * UpperHalfPlane.ρ := rfl
    rw [h1, h2]
    push_cast
    linear_combination (-(n : ℂ) * μ) * UpperHalfPlane.ρ_sq
  obtain ⟨k, hk⟩ := h σ L hper _ hmul
  have core_arithmetic_eq_of_has_deriv_lem : (UpperHalfPlane.ρ : ℂ).im = 0 := by rw [hk]; simp
  exact UpperHalfPlane.ρ.im_pos.ne' core_arithmetic_eq_of_has_deriv_lem

theorem abelian_heights_ne_lem_38 {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (h : IsAbelianHeightsExistsPred52 W) : jInv W ≠ 1728 := by
  intro hj
  rw [jInv, div_eq_iff hΔ] at hj
  have h_ne_zero_hyp_1800 : W.c₆ = 0 := by
    have hrel := W.c_relation
    have h2 : W.c₆ ^ 2 = 0 := by linear_combination hj + hrel
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have hc₄ : W.c₄ ≠ 0 := by
    intro h4
    rw [h4] at hj
    have h0 : (1728 : F) * W.Δ = 0 := by simpa using hj.symm
    exact hΔ ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  let σ : F →+* ℂ := Classical.arbitrary _
  have hσ : σ W.c₄ ≠ 0 := (map_ne_zero σ).mpr hc₄
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ UpperHalfPlane.I / σ W.c₄ with hc
  have hc0 : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) abelian_heights_ne_zero_lem_376) hσ
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 4)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := matrixLinearDef_820 UpperHalfPlane.I μ hμ0 with hL
  have hper : IsAbelianHeightsEqPred336 (W.map σ) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, zeta_lseries_eq_lem_6, WeierstrassCurve.map_c₄, hμ, hc]
      have hE := abelian_heights_ne_zero_lem_376
      field_simp
    · rw [hL, zeta_lseries_eq_lem_32, abelian_heights_eq_zero_lem_144, WeierstrassCurve.map_c₆, h_ne_zero_hyp_1800, map_zero]
      simp
  have hmul : ∀ ω ∈ L.lattice, Complex.I * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * Complex.I := rfl
    rw [h1, h2]
    push_cast
    linear_combination -(n : ℂ) * μ * Complex.I_sq
  obtain ⟨k, hk⟩ := h σ L hper Complex.I hmul
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im hk
  simp at core_arithmetic_eq_of_has_deriv_lem

end Corollaries.ConvexMeasureNs62
