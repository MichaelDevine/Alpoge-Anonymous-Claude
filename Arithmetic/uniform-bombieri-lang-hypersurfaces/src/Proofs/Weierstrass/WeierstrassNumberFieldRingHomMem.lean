module
public import Proofs.Weierstrass.WeierstrassComplexFinset2
public import Proofs.Weierstrass.WeierstrassLinIndepComplex
public import Proofs.Matrix.MatrixFinrankSubmoduleIff2
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField15

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

private theorem complex_mem_of_number_field_ring_hom_lem {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ)
    (a : F) : σ a ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic a).algHom σ.toRatAlgHom)

private theorem weierstrass_complex_mem_of_number_field_lem (hU : weierstrassComplexDef_31)
    (hF : weierstrassComplexDef_18) {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (hΔ : W.Δ ≠ 0) {L : PeriodPair} (hL : weierstrassComplexDef_10 (W.map σ) L) {n : ℕ}
    (hn : 0 < n) {t : ℂ} (ht : t ∉ L.lattice) (hnt : (n : ℂ) * t ∈ L.lattice) :
    L.weierstrassP t ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨h, hP⟩ := eq_of_complex_lem_283 hF hL ht
  have hmul : aux_sym_8733 (W.map σ) L ((n : ℂ) * t) = n • aux_sym_8733 (W.map σ) L t := by
    rw [← nsmul_eq_mul]
    exact map_nsmul (complexDef_458 hF hL) n t
  have h0 : n • (Point.some _ _ h : (W.map σ).toAffine.Point) = 0 := by
    rw [← hP, ← hmul]
    exact (iff_of_complex_lem_109 hF hL _).2 hnt
  have hx := (aux_lem_7691 hU hF W σ hΔ hn h h0).1
  have hP' : L.weierstrassP t = aux_sym_2585 (W.map σ) L t + σ W.b₂ / 12 := by
    rw [aux_sym_2585, map_b₂]
    ring
  rw [hP']
  exact add_mem (mem_algebraicClosure_iff.2 hx)
    (div_mem (complex_mem_of_number_field_ring_hom_lem σ _) (ofNat_mem _ 12))

theorem aux_lem_24699 (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18) :
    weierstrassNumberFieldRingHomDef_5 := by
  intro F _ _ W₁ W₂ σ α hΔ₁ h_step_12010 ⟨L₁, L₂, hL₁, hL₂, hα⟩
  rcases eq_or_ne α 0 with rfl | hα0
  · exact isAlgebraic_zero
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := weierstrass_iff_of_complex_lem_2 L₂ hα0
  have hle : L₁.lattice ≤ L'.lattice := fun z hz => (hL' z).2 (hα z hz)
  obtain ⟨s, hs⟩ := complex_finset_exists_lem hle
  obtain ⟨n, hn, aux_sym_6924⟩ := complex_lt_lem_19 hle
  have hP : ∀ t ∈ s, L₁.weierstrassP t ∈ algebraicClosure ℚ ℂ := fun t ht =>
    weierstrass_complex_mem_of_number_field_lem hU hF W₁ σ hΔ₁ hL₁ hn (hs.2.1 t ht).2
      (aux_sym_6924 t (hs.2.1 t ht).1)
  have h_step_48862 : L₁.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.1, map_c₄]
    exact div_mem (complex_mem_of_number_field_ring_hom_lem σ _) (ofNat_mem _ 12)
  have h_step_38257 : L₁.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.2, map_c₆]
    exact div_mem (complex_mem_of_number_field_ring_hom_lem σ _) (ofNat_mem _ 216)
  have h_step_28822 : L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.1, map_c₄]
    exact div_mem (complex_mem_of_number_field_ring_hom_lem σ _) (ofNat_mem _ 12)
  have h_step_9949 : L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.2, map_c₆]
    exact div_mem (complex_mem_of_number_field_ring_hom_lem σ _) (ofNat_mem _ 216)
  have h4 : α ^ 4 * L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₂, weierstrass_sum_eq_lem hs]
    exact add_mem h_step_48862 (sum_mem fun t ht =>
      sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (hP t ht) 2)) (mul_mem (ofNat_mem _ 5) h_step_48862))
  have aux_sym_10106 : α ^ 6 * L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₃, weierstrass_sum_eq_lem_2 hs]
    exact add_mem h_step_38257 (sum_mem fun t ht => sub_mem (sub_mem
      (mul_mem (ofNat_mem _ 140) (pow_mem (hP t ht) 3))
      (mul_mem (mul_mem (ofNat_mem _ 21) h_step_48862) (hP t ht))) (mul_mem (ofNat_mem _ 14) h_step_38257))
  by_cases h2 : L₂.g₂ = 0
  · have h3 : L₂.g₃ ≠ 0 := by
      intro h3
      apply h_step_12010
      rw [hL₂.1] at h2
      rw [hL₂.2] at h3
      have hc := (W₂.map σ).c_relation
      have hc₄ : (W₂.map σ).c₄ = 0 := by linear_combination 12 * h2
      have h_step_48336 : (W₂.map σ).c₆ = 0 := by linear_combination 216 * h3
      rw [hc₄, h_step_48336, map_Δ] at hc
      exact (map_eq_zero σ).1 (by linear_combination hc / 1728)
    refine IsAlgebraic.of_pow (n := 6) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 6 = α ^ 6 * L₂.g₃ / L₂.g₃ by field_simp]
    exact div_mem aux_sym_10106 h_step_9949
  · refine IsAlgebraic.of_pow (n := 4) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 4 = α ^ 4 * L₂.g₂ / L₂.g₂ by field_simp]
    exact div_mem h4 h_step_28822

end AuxNs3019
