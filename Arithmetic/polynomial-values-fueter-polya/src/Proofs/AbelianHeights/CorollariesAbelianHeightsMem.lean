module
public import Proofs.AbelianHeights.CorollariesAbelianHeights64
public import Proofs.AbelianHeights.CorollariesAbelianHeights346
public import Proofs.MatrixLinear.CorollariesMatrixLinearIffPart2
public import Proofs.PolynomialRings.CorollariesStablePolynomialRings750

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

private theorem abelian_heights_mem_lem_14 {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ)
    (a : F) : σ a ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic a).algHom σ.toRatAlgHom)

private theorem abelian_heights_mem_lem_86 (hU : IsAbelianHeightsExistsPred252)
    (hF : IsAbelianHeightsExistsPred152) {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (hΔ : W.Δ ≠ 0) {L : PeriodPair} (hL : IsAbelianHeightsEqPred336 (W.map σ) L) {n : ℕ}
    (hn : 0 < n) {t : ℂ} (ht : t ∉ L.lattice) (hnt : (n : ℂ) * t ∈ L.lattice) :
    L.weierstrassP t ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨h, hP⟩ := abelian_heights_eq_lem_882 hF hL ht
  have hmul : matrixMatrixDef_236 (W.map σ) L ((n : ℂ) * t) = n • matrixMatrixDef_236 (W.map σ) L t := by
    rw [← nsmul_eq_mul]
    exact map_nsmul (abelianHeightsDef_606 hF hL) n t
  have h0 : n • (Point.some _ _ h : (W.map σ).toAffine.Point) = 0 := by
    rw [← hP, ← hmul]
    exact (abelian_heights_iff_lem_158 hF hL _).2 hnt
  have hx := (polynomial_rings_prop_lem_482 hU hF W σ hΔ hn h h0).1
  have hP' : L.weierstrassP t = abelianHeightsDef_220 (W.map σ) L t + σ W.b₂ / 12 := by
    rw [abelianHeightsDef_220, map_b₂]
    ring
  rw [hP']
  exact add_mem (mem_algebraicClosure_iff.2 hx)
    (div_mem (abelian_heights_mem_lem_14 σ _) (ofNat_mem _ 12))

theorem abelian_heights_prop_lem_558 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152) :
    AbelianHeightsStruct222 := by
  intro F _ _ W₁ W₂ σ α hΔ₁ h_ne_zero_hyp_408 ⟨L₁, L₂, hL₁, hL₂, hα⟩
  rcases eq_or_ne α 0 with rfl | hα0
  · exact isAlgebraic_zero
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := deriv_iff_lem_18 L₂ hα0
  have hle : L₁.lattice ≤ L'.lattice := fun z hz => (hL' z).2 (hα z hz)
  obtain ⟨s, hs⟩ := core_arithmetic_prop_lem_1794 hle
  obtain ⟨n, hn, prop_fld_1452⟩ := matrix_linear_lt_lem_300 hle
  have hP : ∀ t ∈ s, L₁.weierstrassP t ∈ algebraicClosure ℚ ℂ := fun t ht =>
    abelian_heights_mem_lem_86 hU hF W₁ σ hΔ₁ hL₁ hn (hs.2.1 t ht).2
      (prop_fld_1452 t (hs.2.1 t ht).1)
  have h_mem_hyp_3810 : L₁.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.1, map_c₄]
    exact div_mem (abelian_heights_mem_lem_14 σ _) (ofNat_mem _ 12)
  have h_mem_hyp_2956 : L₁.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.2, map_c₆]
    exact div_mem (abelian_heights_mem_lem_14 σ _) (ofNat_mem _ 216)
  have h_mem_hyp_2212 : L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.1, map_c₄]
    exact div_mem (abelian_heights_mem_lem_14 σ _) (ofNat_mem _ 12)
  have h_mem_hyp_810 : L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.2, map_c₆]
    exact div_mem (abelian_heights_mem_lem_14 σ _) (ofNat_mem _ 216)
  have h4 : α ^ 4 * L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₂, sum_mem_lem_284 hs]
    exact add_mem h_mem_hyp_3810 (sum_mem fun t ht =>
      sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (hP t ht) 2)) (mul_mem (ofNat_mem _ 5) h_mem_hyp_3810))
  have core_arithmetic_eq_lem_23628 : α ^ 6 * L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₃, sum_mem_lem_354 hs]
    exact add_mem h_mem_hyp_2956 (sum_mem fun t ht => sub_mem (sub_mem
      (mul_mem (ofNat_mem _ 140) (pow_mem (hP t ht) 3))
      (mul_mem (mul_mem (ofNat_mem _ 21) h_mem_hyp_3810) (hP t ht))) (mul_mem (ofNat_mem _ 14) h_mem_hyp_2956))
  by_cases h2 : L₂.g₂ = 0
  · have h3 : L₂.g₃ ≠ 0 := by
      intro h3
      apply h_ne_zero_hyp_408
      rw [hL₂.1] at h2
      rw [hL₂.2] at h3
      have hc := (W₂.map σ).c_relation
      have hc₄ : (W₂.map σ).c₄ = 0 := by linear_combination 12 * h2
      have h_ne_zero_hyp_1800 : (W₂.map σ).c₆ = 0 := by linear_combination 216 * h3
      rw [hc₄, h_ne_zero_hyp_1800, map_Δ] at hc
      exact (map_eq_zero σ).1 (by linear_combination hc / 1728)
    refine IsAlgebraic.of_pow (n := 6) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 6 = α ^ 6 * L₂.g₃ / L₂.g₃ by field_simp]
    exact div_mem core_arithmetic_eq_lem_23628 h_mem_hyp_810
  · refine IsAlgebraic.of_pow (n := 4) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 4 = α ^ 4 * L₂.g₂ / L₂.g₂ by field_simp]
    exact div_mem h4 h_mem_hyp_2212

end Corollaries
