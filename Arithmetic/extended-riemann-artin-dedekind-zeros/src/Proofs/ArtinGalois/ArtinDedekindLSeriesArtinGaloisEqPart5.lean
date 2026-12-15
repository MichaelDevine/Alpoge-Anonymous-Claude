module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesFieldArtinGalois898
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs2760ConvexMeasureLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_1898 (hq : IsArtinGaloisExistsPred488) (hh : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) : IsArtinGaloisExistsPred274 L := by
  intro w₀ β₀ hβ₀ h_step_hyp_11720
  obtain ⟨ϖ, hgen, hconj, coreArithmeticDef_2740⟩ := ArtinGaloisNs38.prod_eq_zero_of_coeff_lem (L := L)
  obtain ⟨c₁, C, hc₁, hQ⟩ := hq β₀ hβ₀ h_step_hyp_11720
  obtain ⟨c₁', C', h_lt_hyp_970, hB⟩ := ArtinGaloisNs38.artin_galois_le_lem_2828 w₀ ϖ hβ₀ h_step_hyp_11720 hc₁ C
  refine ⟨c₁', C', h_lt_hyp_970, fun ϑ δ val_fld_2606 hδ A => ?_⟩
  set PolynomialRingsNs402 : ℝ := max A 0 with h_eq_hyp_6110
  have h_ne_zero_hyp_1368 : 0 ≤ PolynomialRingsNs402 := le_max_right _ _
  obtain ⟨h_lt_hyp_1122, h_le_hyp_10000, hB1⟩ := hB ϑ val_fld_2606 δ hδ
  obtain ⟨h₀', h_lt_hyp_1322, h_step_hyp_9322⟩ := hQ ϑ h_lt_hyp_1122 val_fld_2606 h_le_hyp_10000 (3 * PolynomialRingsNs402 + 12)
  refine ⟨max h₀' (2 * PolynomialRingsNs402 + 8), lt_max_of_lt_left h_lt_hyp_1322, fun a => ?_⟩
  obtain ⟨aQ, IsZmodLePred10, h_le_hyp_5894⟩ := h_step_hyp_9322 a
  obtain ⟨h_exists_hyp_218, val_fld_2436⟩ := hB1 PolynomialRingsNs402 a aQ h_ne_zero_hyp_1368
  obtain ⟨c₀, h_step_hyp_6548, hc₀, hR1⟩ := ArtinGaloisNs38.artin_galois_le_lem_1272 w₀ hgen hconj coreArithmeticDef_2740 hβ₀ h_step_hyp_11720 PolynomialRingsNs402 a aQ h_exists_hyp_218 h_ne_zero_hyp_1368
  obtain ⟨a', x₂, val_fld_5392⟩ := val_fld_2436 c₀ h_step_hyp_6548
  obtain ⟨c, h_eq_hyp_6320, h_le_hyp_668⟩ := hR1 IsZmodLePred10
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨xQ, h_le_hyp_13352⟩ := h_le_hyp_5894 B
  obtain ⟨x₁, h_le_hyp_13582⟩ := h_le_hyp_668 B
  refine ⟨max (max xQ x₁) (max x₂ 1), fun x hx η hη val_fld_128 n hn hn' => ?_⟩
  have hxQ : xQ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have h_eq_hyp_7326 : η ≤ x ^ (-h₀') :=
    le_trans val_fld_128 (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have h_step_hyp_22602 : η ≤ x ^ (-(2 * PolynomialRingsNs402 + 8)) :=
    le_trans val_fld_128 (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have h_le_hyp_12934 : (n : ℝ) ≤ x ^ (0.95 : ℝ) :=
    le_trans hn' (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hx1 val_fld_2606.le) hn
    exact_mod_cast h1
  obtain ⟨N, M, f, hN, hM, hsize, h_le_hyp_860, h_sum_hyp_258, h_eq_hyp_8388⟩ := h_le_hyp_13352 x hxQ η hη h_eq_hyp_7326 n hn h_le_hyp_12934
  obtain ⟨⟨hK1, h_coeff_nat_deg_eq_hyp_2, h_step_hyp_46810, h_step_hyp_39106, h_step_hyp_4564, h_step_hyp_59202⟩, hfin⟩ :=
    val_fld_5392 x hx₂ η hη h_step_hyp_22602 n hn1 hn hn' N M f hN hM hsize h_le_hyp_860 h_sum_hyp_258
  refine ⟨ArtinGaloisNs38.cardDef_112 N n M (ArtinGaloisNs38.combinatoricsGraphDef_260 PolynomialRingsNs402 x), ArtinGaloisNs38.cardDef_24 N n M (ArtinGaloisNs38.combinatoricsGraphDef_260 PolynomialRingsNs402 x),
    ArtinGaloisNs38.artinGaloisDef_1032 (n := n) (M := M) f (ArtinGaloisNs38.combinatoricsGraphDef_260 PolynomialRingsNs402 x),
    ArtinGaloisNs38.artinGaloisDef_1230 (n := n) (M := M) f (ArtinGaloisNs38.combinatoricsGraphDef_260 PolynomialRingsNs402 x) η x, hK1, h_coeff_nat_deg_eq_hyp_2, h_step_hyp_46810, h_step_hyp_39106, h_step_hyp_4564, h_step_hyp_59202, ?_⟩
  intro w hw sc h h_step_hyp_19374 τ q _ polynomial_rings_eq_lem_774 norm_le_lem_540 J
  obtain ⟨G, m, ν, sc', hnz, h_le_hyp_4028, h_step_hyp_59874, h_lt_hyp_1508, h_step_hyp_25444, hn'', hT', matrix_linear_eq_zero_lem_1192, hτ', h_step_hyp_37690, h_step_hyp_36028, h_step_hyp_44598, h_step_hyp_14242, ⟨h_le_hyp_11868⟩,
    val_fld_3994, h_lt_hyp_468, h_le_hyp_538, hnx, h_step_hyp_42862⟩ :=
    h_le_hyp_13582 x hx₁ η hη h_step_hyp_22602 n hn1 hn' N M f hN hM hsize h_le_hyp_860 w hw sc h h_step_hyp_19374 q polynomial_rings_eq_lem_774 norm_le_lem_540
  haveI := hnz
  have h_step_hyp_26740 : 1 ≤ h := h_le_hyp_4028.coreArithmeticDef_804.2.2.2.2.2.2.1
  obtain ⟨⟨prop_fld_734, h_le_hyp_14486, h_submodule_eq_hyp_14, he, h_le_hyp_7698, h_le_hyp_2024⟩, val_fld_2760, val_fld_6084, val_fld_4034⟩ :=
    hfin h h_step_hyp_26740 h_lt_hyp_1508 q (ArtinGaloisNs38.artinGaloisDef_1146 q (ArtinGaloisNs38.combinatoricsGraphDef_260 PolynomialRingsNs402 x) (x ^ c₀) m) polynomial_rings_eq_lem_774 norm_le_lem_540 h_step_hyp_36028 h_step_hyp_14242 ν h_lt_hyp_468 h_le_hyp_538 τ
  have hP := h_eq_hyp_8388 (ArtinGaloisNs38.artinGaloisDef_1146 q (ArtinGaloisNs38.combinatoricsGraphDef_260 PolynomialRingsNs402 x) (x ^ c₀) m) h_step_hyp_36028 h_step_hyp_44598 w.combinatoricsGraphDef_32 sc' h h_step_hyp_37690
  have matrix_linear_eq_zero_lem_110 : (0 : ℝ) ≤ x ^ (-(3 * PolynomialRingsNs402 + 12)) := Real.rpow_nonneg (by linarith) _
  have hW := ArtinGaloisNs38.IsCombinatoricsGraphIffPred16 w sc h f q (ArtinGaloisNs38.combinatoricsGraphDef_260 PolynomialRingsNs402 x) w₀ ϖ h_le_hyp_4028 τ hN hM hn1 val_fld_3994 matrix_linear_eq_zero_lem_110 prop_fld_734 h_le_hyp_14486
    (h_submodule_eq_hyp_14.trans h_step_hyp_59874) h_lt_hyp_468 he (h_le_hyp_7698.trans h_step_hyp_59874) (h_le_hyp_2024.trans h_step_hyp_59874) h_step_hyp_42862 sc' h_step_hyp_25444 hn'' hT' matrix_linear_eq_zero_lem_1192 hτ' hP ⟨h_le_hyp_11868⟩ x hnx J
  exact ArtinGaloisNs38.ArtinGaloisNs408.mono hW val_fld_2760 val_fld_6084
    (val_fld_4034.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left A 0))))

end ArtinDedekindLSeries
