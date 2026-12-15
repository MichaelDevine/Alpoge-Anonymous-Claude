module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1016ConvexMeasureMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs1016

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

def polynomialRingsDef_182 (a : AbsAbsStruct r) (μ : ℝ) : Fin (r + 1) → ℕ → ℝ≥0 := fun i j => a i j μ / μ.toNNReal

set_option maxHeartbeats 800000 in
theorem witt_subspace_le_of_matrix_zmod_lem (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {J : Type} [Fintype J] (a : J → AbsAbsStruct r)
    (ha : ∀ j, IsConvexMeasureEqPred56 n (a j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ) (μ : ι → ℝ),
      (∀ k, IsOpen (U k) ∧ U k ⊆ matrix_linear_eq_lem_80 p ∧ ∃ lam : ℝ≥0, ConvexMeasureSitesNs2 p (artinGaloisDef_1432 (U k)) lam) ∧ Pairwise (Function.onFun Disjoint U) ∧
      (∀ k, ∃ lo : ℝ, 0 < lo ∧ U k ⊆ Set.Icc lo ((1 + δ) * lo)) ∧ (∀ k, μ k ∈ U k) ∧
      ∀ j, ∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (a j i) (∑ k, convexMeasureDef_830 (polynomialRingsDef_182 (a j) (μ k)) (U k) i) ≤ δ := by
  classical
  have h_step_hyp_17944 : matrix_linear_eq_lem_80 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h_measurable_hyp_32 : MeasurableSet (matrix_linear_eq_lem_80 p) := by rw [h_step_hyp_17944]; exact measurableSet_Ioo
  have hb : ∀ q : J × Fin (r + 1), ∃ B : ℝ≥0, ∀ m μ, a q.1 q.2 m μ ≤ B := fun q => (ha q.1 q.2).2.1
  choose MatrixLinearNs1248 h_step_hyp_25968 using hb
  set B : ℝ≥0 := ∑ q, MatrixLinearNs1248 q with h_step_hyp_21066
  have hB : ∀ j i m μ, a j i m μ ≤ B := fun j i m μ =>
    (h_step_hyp_25968 (j, i) m μ).trans (Finset.single_le_sum (fun q _ => zero_le) (Finset.mem_univ (j, i)))
  set C : ℝ := (B : ℝ) * (1 + p) with hC
  set ε0 : ℝ := δ / ((r + 1) * n + 1) with h_step_hyp_25374
  have hε0 : 0 < ε0 := by positivity
  set h_eq_hyp_8616 : ℝ := min (1 / p) (ε0 / (2 * p ^ 2)) with h_step_hyp_42740
  have prop_fld_734 : 0 < h_eq_hyp_8616 := lt_min (by positivity) (by positivity)
  set h : ℝ := δ / 3 with h_step_hyp_46598
  have hh : 0 < h := by positivity
  let g : Option (J × Fin (r + 1) × Fin n) → ℝ → ℝ := fun o μ =>
    o.elim (μ / h) fun t => (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / h_eq_hyp_8616
  have hgm : ∀ o, Measurable (g o) := by
    intro o
    cases o with
    | none => exact measurable_id.div_const _
    | some t => exact (((ha t.1 t.2.1).1 t.2.2).coe_nnreal_real.div measurable_id).div_const _
  have hgb : ∀ o, ∃ B' : ℝ, ∀ μ ∈ matrix_linear_eq_lem_80 p, |g o μ| ≤ B' := by
    intro o
    cases o with
    | none =>
      refine ⟨p / h, fun μ hμ => ?_⟩
      rw [h_step_hyp_17944] at hμ
      change |μ / h| ≤ p / h
      rw [abs_of_pos (div_pos (by linarith [hμ.1]) hh)]
      exact div_le_div_of_nonneg_right hμ.2.le hh.le
    | some t =>
      refine ⟨B / h_eq_hyp_8616, fun μ hμ => ?_⟩
      rw [h_step_hyp_17944] at hμ
      change |(a t.1 t.2.1 t.2.2 μ : ℝ) / μ / h_eq_hyp_8616| ≤ B / h_eq_hyp_8616
      have h0 : 0 ≤ (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / h_eq_hyp_8616 :=
        div_nonneg (div_nonneg (NNReal.coe_nonneg _) (by linarith [hμ.1])) prop_fld_734.le
      rw [abs_of_nonneg h0]
      refine div_le_div_of_nonneg_right ?_ prop_fld_734.le
      exact (div_le_self (NNReal.coe_nonneg _) hμ.1.le).trans (NNReal.coe_le_coe.2 (hB _ _ _ _))
  obtain ⟨h_step_hyp_63156, _, V, h_mem_hyp_500, h_mem_hyp_744, hVU, hfl⟩ := convex_measure_mem_of_measurable_disjoint_lem h_measurable_hyp_32 g hgm hgb
  choose schemesCurvesDef_654 hzf using hfl
  set h_eq_hyp_6226 : ℝ := ε0 / (2 * (C ^ 2 + 1) * (Fintype.card h_step_hyp_63156 + 1)) with h_step_hyp_21170
  have hε2 : 0 < h_eq_hyp_6226 := by positivity
  have h_scheme_hyp_2 : ∀ σ, V σ ⊆ matrix_linear_eq_lem_80 p := fun σ => hVU ▸ Set.subset_iUnion V σ
  have hK : ∀ σ, ∃ K ⊆ V σ, IsCompact K ∧ volume (V σ \ K) < ENNReal.ofReal h_eq_hyp_6226 := by
    intro σ
    refine (h_mem_hyp_500 σ).exists_isCompact_sdiff_lt ?_ (by simpa using hε2)
    refine ne_top_of_le_ne_top (b := volume (Set.Ioo 1 (p : ℝ))) ?_
      (measure_mono ((h_scheme_hyp_2 σ).trans h_step_hyp_17944.le))
    simp [Real.volume_Ioo]
  choose K hKV hKc h_step_hyp_48708 using hK
  have h_step_hyp_15468 : Pairwise (Function.onFun Disjoint K) := fun σ τ coeff_ne_zero_of_val_lem => (h_mem_hyp_744 coeff_ne_zero_of_val_lem).mono (hKV σ) (hKV τ)
  obtain ⟨Wo, h_eq_hyp_8942, h_nat_deg_eq_hyp⟩ := disjoint_subset_of_compact_lem K hKc h_step_hyp_15468
  let ι := {σ : h_step_hyp_63156 // (K σ).Nonempty}
  let h_step_hyp_37322 : ι → ℝ := fun k => k.2.some
  let U : ι → Set ℝ := fun k =>
    Wo k.1 ∩ matrix_linear_eq_lem_80 p ∩ Set.Ioo (h * (schemesCurvesDef_654 none k.1 - 1)) (h * (schemesCurvesDef_654 none k.1 + 2))
  have h_mem_hyp_3358 : ∀ (σ : h_step_hyp_63156) (μ : ℝ) (hμ : μ ∈ K σ), μ ∈ U ⟨σ, ⟨μ, hμ⟩⟩ := by
    intro σ μ hμ
    have hV := hKV σ hμ
    have hfl := hzf none σ μ hV
    have h1 := Int.floor_le (μ / h)
    have h2 := Int.lt_floor_add_one (μ / h)
    change ⌊μ / h⌋ = _ at hfl
    rw [hfl] at h1 h2
    have e1 : h * schemesCurvesDef_654 none σ ≤ μ := by rw [le_div_iff₀ hh] at h1; linarith
    have e2 : μ < h * (schemesCurvesDef_654 none σ + 1) := by rw [div_lt_iff₀ hh] at h2; linarith
    exact ⟨⟨((h_eq_hyp_8942 σ).2 hμ), h_scheme_hyp_2 σ hV⟩, by nlinarith, by nlinarith⟩
  have h_mem_hyp_2534 : ∀ k, h_step_hyp_37322 k ∈ U k := fun k => h_mem_hyp_3358 k.1 _ k.2.some_mem
  have hUI : ∀ k, U k ⊆ Set.Ioo 1 (p : ℝ) := fun k μ hμ => h_step_hyp_17944 ▸ hμ.1.2
  have prop_fld_1338 : Pairwise (Function.onFun Disjoint U) := by
    intro k l artin_galois_exists_lem_838
    have : k.1 ≠ l.1 := fun e => artin_galois_exists_lem_838 (Subtype.ext e)
    exact (h_nat_deg_eq_hyp this).mono (fun μ hμ => hμ.1.1) (fun μ hμ => hμ.1.1)
  have h_eq_hyp_5226 : ∀ j i m k, polynomialRingsDef_182 (a j) (h_step_hyp_37322 k) i m ≤ B := by
    intro j i m k
    have h1 : 1 < h_step_hyp_37322 k := (hUI k (h_mem_hyp_2534 k)).1
    have h_eq_hyp_8490 : (1 : ℝ≥0) ≤ (h_step_hyp_37322 k).toNNReal := by simpa using Real.toNNReal_le_toNNReal h1.le
    exact (div_le_self zero_le h_eq_hyp_8490).trans (hB _ _ _ _)

  refine ⟨ι, inferInstance, U, h_step_hyp_37322, fun k => ?_, prop_fld_1338, fun k => ?_, h_mem_hyp_2534, fun j => ?_⟩
  · have hUo : IsOpen (U k) := ((h_eq_hyp_8942 k.1).1.inter (by rw [h_step_hyp_17944]; exact isOpen_Ioo)).inter isOpen_Ioo
    have h_subset_hyp_90 : U k ⊆ matrix_linear_eq_lem_80 p := fun μ hμ => hμ.1.2
    exact ⟨hUo, h_subset_hyp_90, (p : ℝ).toNNReal,
      ⟨convex_measure_eq_of_measurable_lem_10 hUo.measurableSet h_subset_hyp_90, artin_galois_le_of_val_lem (hUI k), convex_measure_lt_lem_412 hUo ⟨h_step_hyp_37322 k, h_mem_hyp_2534 k⟩ (hUI k)⟩⟩
  · refine ⟨max (h * (schemesCurvesDef_654 none k.1 - 1)) 1, by positivity, fun μ hμ => ⟨?_, ?_⟩⟩
    · exact max_le hμ.2.1.le (hUI k hμ).1.le
    · have hm1 : (1 : ℝ) ≤ max (h * (schemesCurvesDef_654 none k.1 - 1)) 1 := le_max_right _ _
      have matrix_linear_eq_zero_lem_508 : h * (schemesCurvesDef_654 none k.1 - 1) ≤ max (h * (schemesCurvesDef_654 none k.1 - 1)) 1 := le_max_left _ _
      have prop_fld_212 := mul_le_mul_of_nonneg_left hm1 hδ.le
      have h_le_hyp_15306 := hμ.2.2
      nlinarith
  · have hG : ∀ i m μ, (∑ k, convexMeasureDef_830 (polynomialRingsDef_182 (a j) (h_step_hyp_37322 k)) (U k) i) m μ =
        ∑ k, polynomialRingsDef_182 (a j) (h_step_hyp_37322 k) i m * artinGaloisDef_1432 (U k) μ := by
      intro i m μ
      simp only [Finset.sum_apply, convexMeasureDef_830, Pi.smul_apply, smul_eq_mul]
    let Z : Set ℝ := matrix_linear_eq_lem_80 p \ ⋃ σ, K σ
    have h_exists_hyp_214 : MeasurableSet Z := h_measurable_hyp_32.diff (MeasurableSet.iUnion fun σ => (hKc σ).isClosed.measurableSet)
    have hfin := measurable_integral_le_lem_2 (p := p)
    have h_prod_le_hyp_14 : (zmodDef_38 p).real Z ≤ ε0 / (2 * (C ^ 2 + 1)) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      have hsub : Z ∩ Set.Ico 1 (p : ℝ) ⊆ ⋃ σ, V σ \ K σ := by
        intro μ hμ
        have h_step_hyp_54352 : μ ∈ ⋃ σ, V σ := hVU ▸ hμ.1.1
        obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 h_step_hyp_54352
        exact Set.mem_iUnion.2 ⟨σ, hσ, fun hK => hμ.1.2 (Set.mem_iUnion.2 ⟨σ, hK⟩)⟩
      calc zmodDef_38 p Z ≤ volume (Z ∩ Set.Ico 1 (p : ℝ)) := integral_le_of_measurable_lem_2 Z h_exists_hyp_214
        _ ≤ volume (⋃ σ, V σ \ K σ) := measure_mono hsub
        _ ≤ ∑ σ, volume (V σ \ K σ) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _σ : h_step_hyp_63156, ENNReal.ofReal h_eq_hyp_6226 := Finset.sum_le_sum fun σ _ => (h_step_hyp_48708 σ).le
        _ = ENNReal.ofReal (Fintype.card h_step_hyp_63156 * h_eq_hyp_6226) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (ε0 / (2 * (C ^ 2 + 1))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : ((Fintype.card h_step_hyp_63156 : ℝ) + 1) * h_eq_hyp_6226 = ε0 / (2 * (C ^ 2 + 1)) := by
            rw [h_step_hyp_21170]; field_simp
          nlinarith

    have h_abs_hyp_36 : ∀ (i : Fin (r + 1)) (m : ℕ), m < n →
        primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a j i m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((∑ k, convexMeasureDef_830 (polynomialRingsDef_182 (a j) (h_step_hyp_37322 k)) (U k) i) m)) ≤ ε0 := by
      intro i m hm
      have matrix_linear_exists_lem_288 : ∀ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a j i m) μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((∑ k, convexMeasureDef_830 (polynomialRingsDef_182 (a j) (h_step_hyp_37322 k)) (U k) i) m) μ) ^ 2
          ≤ (p * h_eq_hyp_8616) ^ 2 + C ^ 2 * Z.indicator 1 μ := by
        intro μ
        by_cases h_step_hyp_47430 : μ ∈ matrix_linear_eq_lem_80 p
        swap
        · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem h_step_hyp_47430, NNReal.coe_zero, sub_zero]
          have : 0 ≤ C ^ 2 * Z.indicator 1 μ :=
            mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          nlinarith [sq_nonneg ((p : ℝ) * h_eq_hyp_8616)]
        simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem h_step_hyp_47430]
        rw [hG]
        have hμ1 : 1 < μ := (h_step_hyp_17944 ▸ h_step_hyp_47430).1
        have hμp : μ < p := (h_step_hyp_17944 ▸ h_step_hyp_47430).2
        by_cases h_exists_hyp_314 : ∃ σ, μ ∈ K σ
        · obtain ⟨σ, hσ⟩ := h_exists_hyp_314
          have IsConvexMeasureExistsPred82 : μ ∉ Z := fun hz => hz.2 (Set.mem_iUnion.2 ⟨σ, hσ⟩)
          rw [Set.indicator_of_notMem IsConvexMeasureExistsPred82, mul_zero, add_zero]
          let k : ι := ⟨σ, μ, hσ⟩
          rw [sum_eq_of_disjoint_lem prop_fld_1338 _ (h_mem_hyp_3358 σ μ hσ : μ ∈ U k)]
          have h_le_hyp_13728 : h_step_hyp_37322 k ∈ K σ := k.2.some_mem
          have schemes_curves_mem_lem_272 : 1 < h_step_hyp_37322 k := (hUI k (h_mem_hyp_2534 k)).1
          have e1 := hzf (some (j, i, ⟨m, hm⟩)) σ μ (hKV σ hσ)
          have e2 := hzf (some (j, i, ⟨m, hm⟩)) σ (h_step_hyp_37322 k) (hKV σ h_le_hyp_13728)
          have hlt := Int.abs_sub_lt_one_of_floor_eq_floor (e1.trans e2.symm)
          change |(a j i m μ : ℝ) / μ / h_eq_hyp_8616 - (a j i m (h_step_hyp_37322 k) : ℝ) / (h_step_hyp_37322 k) / h_eq_hyp_8616| < 1 at hlt
          rw [← sub_div, abs_div, abs_of_pos prop_fld_734, div_lt_one prop_fld_734] at hlt
          have hc : ((polynomialRingsDef_182 (a j) (h_step_hyp_37322 k) i m * μ.toNNReal : ℝ≥0) : ℝ) = (a j i m (h_step_hyp_37322 k) : ℝ) / h_step_hyp_37322 k * μ := by
            simp only [polynomialRingsDef_182, NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ h_step_hyp_37322 k),
              Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
          rw [hc]
          have habs : |(a j i m μ : ℝ) - (a j i m (h_step_hyp_37322 k) : ℝ) / h_step_hyp_37322 k * μ| ≤ p * h_eq_hyp_8616 := by
            have : (a j i m μ : ℝ) - (a j i m (h_step_hyp_37322 k) : ℝ) / h_step_hyp_37322 k * μ =
                ((a j i m μ : ℝ) / μ - (a j i m (h_step_hyp_37322 k) : ℝ) / h_step_hyp_37322 k) * μ := by
              rw [sub_mul, div_mul_cancel₀ _ (by linarith : μ ≠ 0)]
            rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < μ)]
            nlinarith [abs_nonneg ((a j i m μ : ℝ) / μ - (a j i m (h_step_hyp_37322 k) : ℝ) / h_step_hyp_37322 k)]
          calc _ = |(a j i m μ : ℝ) - (a j i m (h_step_hyp_37322 k) : ℝ) / h_step_hyp_37322 k * μ| ^ 2 := (sq_abs _).symm
            _ ≤ (p * h_eq_hyp_8616) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        · have IsConvexMeasureExistsPred82 : μ ∈ Z := ⟨h_step_hyp_47430, fun hu => h_exists_hyp_314 (Set.mem_iUnion.1 hu)⟩
          rw [Set.indicator_of_mem IsConvexMeasureExistsPred82, Pi.one_apply, mul_one]
          have h_le_hyp_14222 : (∑ k, polynomialRingsDef_182 (a j) (h_step_hyp_37322 k) i m * artinGaloisDef_1432 (U k) μ) ≤ B * (p : ℝ).toNNReal := by
            by_cases hU : ∃ k, μ ∈ U k
            · obtain ⟨k, hk⟩ := hU
              rw [sum_eq_of_disjoint_lem prop_fld_1338 _ hk]
              exact mul_le_mul' (h_eq_hyp_5226 j i m k) (Real.toNNReal_le_toNNReal (hUI k hk).2.le)
            · rw [sum_eq_zero_lem_210 _ fun k hk => hU ⟨k, hk⟩]
              exact zero_le
          have h_mem_hyp_3442 : ((∑ k, polynomialRingsDef_182 (a j) (h_step_hyp_37322 k) i m * artinGaloisDef_1432 (U k) μ : ℝ≥0) : ℝ) ≤ B * p := by
            have := NNReal.coe_le_coe.2 h_le_hyp_14222
            rwa [NNReal.coe_mul, Real.coe_toNNReal _ hp0.le] at this
          have h_ne_zero_hyp_1506 := NNReal.coe_nonneg (∑ k, polynomialRingsDef_182 (a j) (h_step_hyp_37322 k) i m * artinGaloisDef_1432 (U k) μ)
          have hA := NNReal.coe_le_coe.2 (hB j i m μ)
          have h_ne_zero_hyp_1368 := NNReal.coe_nonneg (a j i m μ)
          have hB0 := NNReal.coe_nonneg B
          have hsq : ((a j i m μ : ℝ) - (∑ k, polynomialRingsDef_182 (a j) (h_step_hyp_37322 k) i m * artinGaloisDef_1432 (U k) μ : ℝ≥0)) ^ 2 ≤ C ^ 2 := by
            refine sq_le_sq' ?_ ?_ <;> rw [hC] <;> nlinarith
          nlinarith [sq_nonneg ((p : ℝ) * h_eq_hyp_8616)]
      have h_le_hyp_11406 : h_eq_hyp_8616 ≤ 1 / p := min_le_left _ _
      have h_le_hyp_1602 : h_eq_hyp_8616 ≤ ε0 / (2 * p ^ 2) := min_le_right _ _
      have hu1 : (p : ℝ) * h_eq_hyp_8616 ≤ 1 := by
        calc (p : ℝ) * h_eq_hyp_8616 ≤ p * (1 / p) := mul_le_mul_of_nonneg_left h_le_hyp_11406 hp0.le
          _ = 1 := by field_simp
      have hu2 : (p : ℝ) * h_eq_hyp_8616 ≤ ε0 / (2 * p) := by
        calc (p : ℝ) * h_eq_hyp_8616 ≤ p * (ε0 / (2 * p ^ 2)) := mul_le_mul_of_nonneg_left h_le_hyp_1602 hp0.le
          _ = ε0 / (2 * p) := by field_simp
      have hu0 : 0 ≤ (p : ℝ) * h_eq_hyp_8616 := by positivity
      have hL := measurable_prime_le_lem (p := p)
      have h_le_hyp_4022 : 0 ≤ (zmodDef_38 p).real Set.univ := measureReal_nonneg
      have h_diff_hyp : 0 ≤ (zmodDef_38 p).real Z := measureReal_nonneg
      have hi1 : Integrable (fun μ => C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (zmodDef_38 p) :=
        ((integrable_const (1 : ℝ)).indicator h_exists_hyp_214).const_mul _
      have hint : Integrable (fun μ => (p * h_eq_hyp_8616) ^ 2 + C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (zmodDef_38 p) :=
        (integrable_const _).add hi1
      unfold primeIntegralPrimeDef_4
      calc _ ≤ ∫ μ, ((p * h_eq_hyp_8616) ^ 2 + C ^ 2 * Z.indicator 1 μ) ∂zmodDef_38 p :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
              (Filter.Eventually.of_forall matrix_linear_exists_lem_288)
        _ = (p * h_eq_hyp_8616) ^ 2 * (zmodDef_38 p).real Set.univ + C ^ 2 * (zmodDef_38 p).real Z := by
          rw [integral_add (integrable_const _) hi1,
            integral_const, integral_const_mul, integral_indicator_one h_exists_hyp_214, smul_eq_mul]
          ring
        _ ≤ ε0 / 2 + ε0 / 2 := by
          refine add_le_add ?_ ?_
          · have s1 : (p * h_eq_hyp_8616) ^ 2 * (zmodDef_38 p).real Set.univ ≤ (p * h_eq_hyp_8616) * p := by
              nlinarith [mul_le_mul_of_nonneg_left hL hu0, mul_nonneg hu0 h_le_hyp_4022]
            have s2 : (p * h_eq_hyp_8616) * p ≤ ε0 / (2 * p) * p := mul_le_mul_of_nonneg_right hu2 hp0.le
            have witt_subspace_eq_lem_2272 : ε0 / (2 * p) * p = ε0 / 2 := by field_simp
            linarith
          · have s1 : C ^ 2 * (zmodDef_38 p).real Z ≤ (C ^ 2 + 1) * (zmodDef_38 p).real Z := by nlinarith
            have s2 := mul_le_mul_of_nonneg_left h_prod_le_hyp_14 (by positivity : (0 : ℝ) ≤ C ^    2 + 1)
            have witt_subspace_eq_lem_2272 : (C ^ 2 + 1) * (ε0 / (2 * (C ^ 2 + 1))) = ε0 / 2 := by field_simp
            linarith
        _ = ε0 := by ring
    calc ∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (a j i) (∑ k, convexMeasureDef_830 (polynomialRingsDef_182 (a j) (h_step_hyp_37322 k)) (U k) i)
        ≤ ∑ _i : Fin (r + 1), ∑ _m ∈ Finset.range n, ε0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [AnalyticZeroFree.Cone.finrankSubmoduleLogDef]
          exact Finset.sum_le_sum fun m hm => h_abs_hyp_36 i m (Finset.mem_range.1 hm)
      _ = ((r : ℝ) + 1) * n * ε0 := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ δ := by
          have hden : (0 : ℝ) < ((r : ℝ) + 1) * n + 1 := by positivity
          have e : (((r : ℝ) + 1) * n + 1) * ε0 = δ := by rw [h_step_hyp_25374]; exact mul_div_cancel₀ δ hden.ne'
          nlinarith

theorem convex_measure_eq_lem_4522 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (μ : ℝ) : IsConvexMeasureEqZeroPred4 n (polynomialRingsDef_182 a μ) := by
  refine ⟨fun i => antitone_nat_of_succ_le fun j => ?_, fun i j hj => ?_⟩
  · exact div_le_div_of_nonneg_right ((ha i).2.2.1 j μ) zero_le
  · simp only [polynomialRingsDef_182, (ha i).2.2.2 j hj, Pi.zero_apply, zero_div]

end ArtinDedekindLSeries.ConvexMeasureNs188
