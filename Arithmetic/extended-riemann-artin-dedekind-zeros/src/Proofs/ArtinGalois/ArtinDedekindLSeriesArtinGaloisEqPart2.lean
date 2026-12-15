module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinDedekindLSeriesSchemesCurves8

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_eq_lem_10036 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) (hR : IsGaloisExistsPred6 L) (hC : ArtinGaloisNs2122 (idealDiscrPrimeDef L)) : IsLogExistsPred38 L := by
  intro w₀ β₀ h_ne_zero_hyp_1696 h_le_hyp_2972
  obtain ⟨K₀, Q, cH, h_step_hyp_57742⟩ := artin_galois_le_lem_1760 hH hR hC
  refine ⟨K₀, Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q, 12, fun a => ?_⟩
  by_cases ha : 0 ≤ a
  · obtain ⟨c₀, h_eq_hyp_1326⟩ := ArtinGaloisNs1672.ideal_exists_of_prime_lem hH hR hC β₀ 12 a K₀ Q cH
    obtain ⟨convexMeasureDef_830, primitiveElementConstant, c₁, h_step_hyp_60046⟩ := h_step_hyp_57742 β₀ 12 a h_ne_zero_hyp_1696 h_le_hyp_2972 le_rfl ha c₀
    refine ⟨c₁, fun B => ?_⟩
    obtain ⟨x₁, hx₁⟩ := h_step_hyp_60046 c₁ le_rfl B
    obtain ⟨x₂, hx₂⟩ := h_eq_hyp_1326 c₀ le_rfl convexMeasureDef_830 primitiveElementConstant c₁ B
    refine ⟨max x₁ x₂, ?_⟩
    intro x hx η h_le_hyp_6070 h_step_hyp_33804 K hK w _ sc h hS q _ polynomial_rings_eq_lem_774 norm_le_lem_540 N I core_arithmetic_eq_lem_17920 hN hI h_eq_hyp_4536 start num ψ hψ hnum h_ne_zero_hyp_1598 hst hap D J
      h_eq_hyp_8388
    let ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ 12 a c₁ B :=
      { x := x, η := η, K := K, w := w, sc := sc, h := h, q := q, val_fld_724 := inferInstance, N := N, I := I,
        core_arithmetic_eq_lem_17920 := core_arithmetic_eq_lem_17920, start := start, num := num, ψ := ψ, D := D, J := J, prop_fld_2004 := h_le_hyp_6070, prop_fld_1322 := h_step_hyp_33804, matrix_linear_eq_lem_10742 := hK,
        prime_val_lt_lem_2 := hS, log_le_fld_28 := polynomial_rings_eq_lem_774, log_eventually_lem_2 := norm_le_lem_540, exp_le_lem_612 := hN, matrix_linear_mem_lem_1192 := hI, card_le_fld_10 := h_eq_hyp_4536, prop_fld_628 := hψ,
        num_le := hnum, ψ_zero := h_ne_zero_hyp_1598, abelian_heights_le_lem_1134 := hst, IsMatrixLePred24 := hap, prop_fld_2356 := h_eq_hyp_8388 }
    by_cases hI0 : I = 0
    · exact ArtinGaloisNs692.log_sum_le_lem_164 ArtinGaloisNs846 hI0 K₀ _
    · obtain ⟨R⟩ := hx₁ ArtinGaloisNs846 (le_of_max_le_left hx) (Nat.one_le_iff_ne_zero.mpr hI0)
      exact hx₂ ArtinGaloisNs846 R (le_of_max_le_right hx)
  · refine ⟨0, fun B => ⟨1, ?_⟩⟩
    intro x hx η h_le_hyp_6070 h_step_hyp_33804
    have h1 : (1 : ℝ) ≤ x ^ (-a) := Real.one_le_rpow hx (by linarith)
    linarith

end ArtinDedekindLSeries
