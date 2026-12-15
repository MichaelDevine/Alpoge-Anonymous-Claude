module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsLe1342
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_74 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : towerBound → convexMeasureDef_696 E.w.D F.q,
      MatrixLinearNs1134 (fun ω => (X₀ ω, fun k => F.CombinatoricsGraphNs270 k ω)) →
      E.S.b (artinGaloisDef_226 F X₀) (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀ ⊞₂ artinGaloisDef_458 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (artinGaloisDef_226 F X₀) (E.artinGaloisDef_548 (artinGaloisDef_480 F X₀)) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := ArtinGaloisNs2912.artin_galois_eq_lem_1042 (L := L)
  obtain ⟨c₂, hc₂⟩ := ArtinGaloisNs2912.artin_galois_le_lem_2268 (L := L) κ
  refine ⟨c₁ + c₂ + κ + k + 8, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hcR : c₁ + c₂ + κ + k + 8 ≤ E.matrixDef_284 := hE.1
  have hZc : E.Z ^ (c₁ + c₂ + κ + k + 8) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.prop_fld_1336
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : ArtinDedekindLSeries.ConvexMeasureNs1540 E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have h_le_hyp_15186 : norm_integral_eq_of_measurable_lem (artinGaloisDef_226 F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := hc₂ E (hE.mono (by omega)) F hM X₀ hU
  have h_step_hyp_40824 : MatrixLinearNs1134 X₀ := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := X₀) (E' := fun ω k => F.CombinatoricsGraphNs270 k ω) hU
  have hXs : MatrixLinearNs1134 (fun ω k => F.CombinatoricsGraphNs270 k ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := X₀) (E' := fun ω k => F.CombinatoricsGraphNs270 k ω) hU
  have h_step_hyp_26658 := (convex_measure_iff_lem_102 (E := X₀) (E' := fun ω k => F.CombinatoricsGraphNs270 k ω)).mp hU |>.2.2
  have h_step_hyp_7792 : ∀ k', MatrixLinearNs1134 (F.CombinatoricsGraphNs270 k') := (convex_measure_iff_lem_316 (E := F.CombinatoricsGraphNs270)).mp hXs |>.1
  have core_arithmetic_prop_of_prime_lem_8 : ∀ a : ConvexMeasureNs884 L, ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m a → ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h⟩
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_hyp_1368 : (0 : ℝ) < (E.A : ℝ≥0) := by rw [hA]; positivity
  have h_norm_lt_hyp_2 : F.deriv_coeff_abs_mem_lem = F.mvpolyPolyDef_720 + F.c := ArtinGaloisNs2912.abs_eq_lem_1152 F
  have h_step_hyp_12036 : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.deriv_coeff_abs_mem_lem := by
    refine ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E (fun τ j k' => ?_) (fun τ j k' => ?_) (fun τ j k' hk' => ?_)
    · simp only [SchemesCurvesNs564.IsArtinGaloisLtPred38]
      split_ifs
      · exact Real.toNNReal_le_one.mpr ((div_le_one h_ne_zero_hyp_1368).mpr (F.prop_fld_866 k'))
      · exact zero_le
    · simp only [SchemesCurvesNs564.IsArtinGaloisLtPred38]
      split_ifs with h1 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.val_fld_1466 (Nat.le_succ k')) h_ne_zero_hyp_1368.le)
      · exact absurd ⟨h1.1, h1.2.1, by omega⟩ h2
      · exact zero_le
      · exact le_refl _
    · simp only [SchemesCurvesNs564.IsArtinGaloisLtPred38]
      have : ¬ k' < F.r := by have := F.r_le; omega
      simp [this]
  have h_eq_hyp_1070 := core_arithmetic_prop_of_prime_lem_8 _ (ArtinGaloisNs2912.artin_galois_lt_lem_172 F)
  have h_mem_hyp_1064 := core_arithmetic_prop_of_prime_lem_8 _ (ArtinGaloisNs2912.artin_galois_eq_lem_3780 F)
  have hTs := core_arithmetic_prop_of_prime_lem_8 _ (ArtinGaloisNs2912.artin_galois_le_lem_3778 F)
  have h_step_hyp_17190 : ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (F.mvpolyPolyDef_720 + F.c) := h_norm_lt_hyp_2 ▸ core_arithmetic_prop_of_prime_lem_8 _ h_step_hyp_12036
  have hd : dist (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀) (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q X₀ ⊞₂ E.ℛ.matrix_linear_exists_lem_470 F.c F.q X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [h_norm_lt_hyp_2]
    exact ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_3156 E.ℛ (by omega) h_eq_hyp_1070 h_mem_hyp_1064 h_step_hyp_17190 F.adm h_step_hyp_40824
  have : E.w.W.IsDense := E.w.toExt.artin_galois_eq_lem_1964
  have hsN : ConvexMeasureConeNs14 (artinGaloisDef_458 F) :=
    ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_prop_lem_1354 hXs _ (fun k' => E.ℛ.coreArithmeticDef_824 _ hTs hq₁ (h_step_hyp_7792 k')) (fun k' => E.ℛ.fix _ hTs hq₁ (h_step_hyp_7792 k'))
  have hsF : ConvexMeasureConeNs2 (fun ω k' => F.CombinatoricsGraphNs270 k' ω) (artinGaloisDef_458 F) :=
    ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_2052 hXs _ (fun k' => E.ℛ.coreArithmeticDef_824 _ hTs hq₁ (h_step_hyp_7792 k')) (fun k' => E.ℛ.fix _ hTs hq₁ (h_step_hyp_7792 k'))
  have haF : ConvexMeasureConeNs2 X₀ (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q X₀) := E.ℛ.fix X₀ h_eq_hyp_1070 F.adm h_step_hyp_40824
  have hcF : ConvexMeasureConeNs2 X₀ (E.ℛ.matrix_linear_exists_lem_470 F.c F.q X₀) := E.ℛ.fix X₀ h_mem_hyp_1064 F.adm h_step_hyp_40824
  have core_arithmetic_eq_of_has_deriv_lem_2 := (convex_measure_eq_lem_3186 h_step_hyp_26658.symm hsN hsF haF hcF).2
  have matrix_linear_exists_lem_288 : artinGaloisDef_480 F X₀ = artinGaloisDef_458 F ⊞₂ (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q X₀ ⊞₂ E.ℛ.matrix_linear_exists_lem_470 F.c F.q X₀) := by
    unfold artinGaloisDef_480
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q X₀) (artinGaloisDef_458 F), core_arithmetic_eq_of_has_deriv_lem_2]
  have hP : dist (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀ ⊞₂ artinGaloisDef_458 F) (artinGaloisDef_480 F X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [matrix_linear_exists_lem_288, CoreArithmeticNs3666.convex_measure_eq_lem_5090 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀) (artinGaloisDef_458 F)]
    calc _ ≤ dist (artinGaloisDef_458 F) (artinGaloisDef_458 F) + dist (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀) (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q X₀ ⊞₂ E.ℛ.matrix_linear_exists_lem_470 F.c F.q X₀) :=
          CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _
      _ ≤ _ := by rw [dist_self, zero_add]; exact hd
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (E.w.toConvexMeasureReductionNs.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact E.w.toConvexMeasureReductionNs.W.mass
  set u₁ := E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀ ⊞₂ artinGaloisDef_458 F with hu₁
  set tensorLiouvilleDef_56 := artinGaloisDef_480 F X₀ with hu₂
  have hv₁ : E.S.norm_iff_lem.convex_measure_eq_lem_7024 (E.S.norm_iff_lem.nu_2 (E.A • u₁)) = 0 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 _ 0).2.1
  have hv₂ : E.S.norm_iff_lem.convex_measure_eq_lem_7024 (E.S.norm_iff_lem.nu_2 (E.A • tensorLiouvilleDef_56)) = 0 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 _ 0).2.1
  have hn : dist (E.S.norm_iff_lem.nu_2 (E.A • u₁)) (E.S.norm_iff_lem.nu_2 (E.A • tensorLiouvilleDef_56)) ≤
      (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    calc dist (E.S.norm_iff_lem.nu_2 (E.A • u₁)) (E.S.norm_iff_lem.nu_2 (E.A • tensorLiouvilleDef_56)) ≤ dist (E.A • u₁).matrix_linear_eq_lem_3254 (E.A • tensorLiouvilleDef_56).matrix_linear_eq_lem_3254 :=
          (E.S.norm_iff_lem.abs_eq_zero_lem_218 _ _).1
      _ ≤ dist (E.A • u₁) (E.A • tensorLiouvilleDef_56) := PlacedTensorLiouville.FilteredRingGrading.abs_le_lem_1176 h_sum_hyp_258 _ _
      _ = (E.A : ℝ) * dist u₁ tensorLiouvilleDef_56 := CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (NNReal.coe_nonneg _)
  have hb := AnalyticZeroFree.CoreArithmeticNs884.abs_le_lem_1342 E.S.norm_iff_lem (artinGaloisDef_226 F X₀) hv₁ hv₂
  have h_mem_hyp_3636 : norm_integral_eq_of_measurable_lem (artinGaloisDef_226 F X₀).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem (artinGaloisDef_226 F X₀) := PlacedTensorLiouville.FilteredRingGrading.matrix_linear_le_lem_668 h_sum_hyp_258 (artinGaloisDef_226 F X₀)
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ val_fld_588 (by omega : c₁ + c₂ + κ + k + 8 ≠ 0)).trans hZc
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.polynomial_rings_lt_lem_40.le
  have h_lt_hyp_1880 : 0 < E.Z ^ k := by positivity
  have h2 : 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T ^ E.matrixDef_284 := by
    calc 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 := by
          gcongr; linarith
      _ = E.sc.T ^ (κ + k + 5) := by ring
      _ ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : E.sc.e * E.sc.T ^ E.matrixDef_284 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have h_eq_hyp_1326 : 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ h_lt_hyp_1880]
    have h1 : E.Z ^ (κ + 1 + k) ≤ E.sc.T ^ (κ + 1 + k) := pow_le_pow_left₀ (by linarith) hZT _
    calc 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) * E.Z ^ k
        = 2 * E.Z ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by ring
      _ ≤ 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by gcongr
      _ ≤ E.sc.T ^ E.matrixDef_284 * E.sc.e := mul_le_mul_of_nonneg_right h2 he0
      _ ≤ 1 := by linarith [h3]
  have hfin : norm_integral_eq_of_measurable_lem (artinGaloisDef_226 F X₀).matrix_linear_eq_lem_3254 * dist (E.S.norm_iff_lem.nu_2 (E.A • u₁)) (E.S.norm_iff_lem.nu_2 (E.A • tensorLiouvilleDef_56)) ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    calc norm_integral_eq_of_measurable_lem (artinGaloisDef_226 F X₀).matrix_linear_eq_lem_3254 * dist (E.S.norm_iff_lem.nu_2 (E.A • u₁)) (E.S.norm_iff_lem.nu_2 (E.A • tensorLiouvilleDef_56))
        ≤ (2 * E.Z ^ κ * E.sc.T) * ((E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul (h_mem_hyp_3636.trans h_le_hyp_15186) hn dist_nonneg (by positivity)
      _ = E.g.β * (2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2))) := by rw [hA]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h_eq_hyp_1326 h_ne_zero_hyp_1696.le
  have hb' := (abs_le.mp hb).2
  show E.S.norm_iff_lem.b (artinGaloisDef_226 F X₀) (E.S.norm_iff_lem.nu_2 (E.A • u₁)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.norm_iff_lem.b (artinGaloisDef_226 F X₀) (E.S.norm_iff_lem.nu_2 (E.A • tensorLiouvilleDef_56))
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414

end
