module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisLog
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegrableExpEq
public import Proofs.ArtinGalois.ArtinDedekindLSeriesSumLe360
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCombinatoricsGraphIff
public import Proofs.ArtinGalois.ArtinGaloisNs2342SqrtLe8
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois1946
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois828
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois14

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs1672.abelian_heights_le_lem (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) (hR : IsGaloisExistsPred6 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * ∑ b, (R.L' p).CoreArithmeticNs30 (R.sumDef_126 p.1 p.2 b) ≤
        ArtinGaloisNs846.D - R.r' * Real.log Q * ArtinGaloisNs846.a₀ * ∑ b, sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (ArtinGaloisNs846.CoreArithmeticNs2796 b) +
          Real.log Q / 2 * ArtinGaloisNs846.a₀ * (∑ ν : Fin ArtinGaloisNs846.N, ∑ τ,
            ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
          ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ / (3 * Real.sqrt ArtinGaloisNs846.x) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c1, hW⟩ := ArtinGaloisNs1672.IsCombinatoricsGraphIffPred16 hH β₀ A a K₀ Q cH
  obtain ⟨c2, hG⟩ := ArtinGaloisNs1672.artin_galois_prop_lem_1946 hH β₀ A a K₀ Q cH
  obtain ⟨matrix_linear_eq_lem_12938, hC⟩ := ArtinGaloisNs1672.artin_galois_prop_lem_828 hH β₀ A a K₀ Q cH
  obtain ⟨combinatoricsGraphDef_634, hF⟩ := ArtinGaloisNs1672.artinGaloisDef_14 hH β₀ A a K₀ Q cH
  obtain ⟨combinatoricsGraphDef_290, hN⟩ := ArtinGaloisNs1672.artin_galois_eq_zero_lem_634 (L := L) β₀ A a K₀ Q cH
  obtain ⟨polynomial_rings_prop_lem_1164, hP⟩ := ArtinGaloisNs1672.artin_galois_prop_lem_2758 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max c1 c2) (max matrix_linear_eq_lem_12938 combinatoricsGraphDef_634)) (max (max combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164) 1), fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  simp only [max_le_iff] at h_le_hyp_5986
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, core_arithmetic_eq_lem_23628⟩, h7⟩ := h_le_hyp_5986
  obtain ⟨x1, hx1⟩ := hW h_le_hyp_6298 h1 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨core_arithmetic_le_lem_5742, hx2⟩ := hG h_le_hyp_6298 h2 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨core_arithmetic_le_lem_5916, hx3⟩ := hC h_le_hyp_6298 h3 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨core_arithmetic_le_lem_306, h_le_hyp_7894⟩ := hF h_le_hyp_6298 h4 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨core_arithmetic_le_lem_2382, h_eq_hyp_2324⟩ := hN h_le_hyp_6298 h5 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨core_arithmetic_le_lem_2118, h_le_hyp_4202⟩ := hP h_le_hyp_6298 core_arithmetic_eq_lem_23628 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨core_arithmetic_le_lem_1870, h_eq_hyp_9676⟩ := ArtinGaloisNs1672.sum_le_lem_360 (L := L) β₀ A a K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c B
  obtain ⟨core_arithmetic_le_lem_5120, h_le_hyp_6580⟩ := ArtinGaloisNs1672.log_sqrt_le_lem_4 (L := L) (ConvexMeasureIncNs.disjoint_le_lem_4 (L := L)).choose β₀ A a K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c B
  refine ⟨max (max (max x1 core_arithmetic_le_lem_5742) (max core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306)) (max (max core_arithmetic_le_lem_2382 core_arithmetic_le_lem_2118) (max (max core_arithmetic_le_lem_1870 core_arithmetic_le_lem_5120) ((99 + 18 * Real.log Q) ^ 2))),
    fun ArtinGaloisNs846 R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨h_step_hyp_8388, h_supp_mem_hyp_6⟩, h_step_hyp_29478, h_step_hyp_10086⟩, ⟨h_step_hyp_36202, h_step_hyp_48368⟩, ⟨h_step_hyp_23830, h_step_hyp_56740⟩, h_step_hyp_10250⟩ := hx
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_15664⟩ := hx2 ArtinGaloisNs846 R h_supp_mem_hyp_6
  obtain ⟨X, artinGaloisDef_1172, h_ideal_le_hyp_2⟩ := R.convex_measure_exists_lem_22
  obtain ⟨matrix_linear_mem_lem_2216, hgq⟩ := h_step_hyp_15664 X artinGaloisDef_1172 h_ideal_le_hyp_2
  obtain ⟨hcc, h_le_hyp_2628⟩ := hx3 ArtinGaloisNs846 R h_step_hyp_29478 v core_arithmetic_eq_lem_15176 X artinGaloisDef_1172 h_ideal_le_hyp_2
  obtain ⟨hm1, matrix_linear_eq_zero_lem_508, prop_fld_212, h_le_hyp_3382, hn1, -⟩ := h_eq_hyp_2324 ArtinGaloisNs846 R h_step_hyp_36202 X artinGaloisDef_1172 h_ideal_le_hyp_2
  obtain ⟨yp, mvpolyPolyDef_1426, y2, ⟨hyp, h_step_hyp_2118, h_step_hyp_20634⟩, ⟨hyA, h_step_hyp_13864, h_step_hyp_28736⟩, ⟨hy2, h_le_hyp_5294, h_step_hyp_8608⟩⟩ := hx1 ArtinGaloisNs846 R h_step_hyp_8388 X artinGaloisDef_1172 h_ideal_le_hyp_2
  exact ArtinGaloisNs1258.artin_galois_prop_of_log_lem_8 ArtinGaloisNs846 R h7 h_step_hyp_10250 (h_le_hyp_6580 ArtinGaloisNs846 R h_step_hyp_56740) (h_eq_hyp_9676 ArtinGaloisNs846 R h_step_hyp_23830) R.log_sum_mem_lem_14 R.log_sum_eq_lem_18
    v X artinGaloisDef_1172 matrix_linear_mem_lem_2216 hgq hcc h_le_hyp_2628 (h_le_hyp_7894 ArtinGaloisNs846 R h_step_hyp_10086 X artinGaloisDef_1172 h_ideal_le_hyp_2) hm1 matrix_linear_eq_zero_lem_508 prop_fld_212 (h_le_hyp_3382 v core_arithmetic_eq_lem_15176) hn1 (h_le_hyp_4202 ArtinGaloisNs846 R h_step_hyp_48368 v core_arithmetic_eq_lem_15176 X artinGaloisDef_1172 h_ideal_le_hyp_2)
    yp mvpolyPolyDef_1426 y2 hyp h_step_hyp_2118 h_step_hyp_20634 hyA h_step_hyp_13864 h_step_hyp_28736 hy2 h_le_hyp_5294 h_step_hyp_8608

theorem ArtinGaloisNs1672.log_le_lem_42 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
    (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) (hlo : 1 ≤ ArtinGaloisNs846.sc.lo) :
    Real.log ArtinGaloisNs846.q - ArtinGaloisNs846.sc.n * Real.log R.q₀ - 3 * Real.log ArtinGaloisNs846.sc.lo - Real.log Q ≤ R.r' * Real.log Q := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast R.prime_fld.pos
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_4.pos
  have h_le_hyp_15048 : (0 : ℝ) < ArtinGaloisNs846.sc.lo := by linarith
  have hq : (0 : ℝ) < ArtinGaloisNs846.q := by
    haveI := ArtinGaloisNs846.val_fld_724
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 := Real.log_le_log hq R.val_fld_1696.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  nlinarith [h1]

end ArtinDedekindLSeries
