module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs1522ArtinGaloisLt
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsLe1342

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs1954
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2000 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ (E.A : ℝ) * tensorLiouvilleDef_126 F.artinGaloisDef_1116 (artinGaloisDef_458 F) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := ArtinGaloisNs2912.artin_galois_eq_lem_1042 (L := L)
  obtain ⟨c₂, hc₂⟩ := ArtinGaloisNs1522.artin_galois_le_lem_1950 hH (k + κ + 1)
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM
  classical
  have hq₁ : ArtinDedekindLSeries.ConvexMeasureNs1540 E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have h_step_hyp_36490 := hc₂ E (hE.mono (by omega)) F
  have hXs : MatrixLinearNs1134 (fun ω k' => F.CombinatoricsGraphNs270 k' ω) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := F.X) (E' := fun ω k' => F.CombinatoricsGraphNs270 k' ω) F.deriv_norm_eventually_lem
  have h_step_hyp_7792 : ∀ k', MatrixLinearNs1134 (F.CombinatoricsGraphNs270 k') := (convex_measure_iff_lem_316 (E := F.CombinatoricsGraphNs270)).mp hXs |>.1
  have core_arithmetic_prop_of_prime_lem_8 : ∀ a : ConvexMeasureNs884 L, ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m a → ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m a :=
    fun a h => ⟨F.prop_fld_1336, F.m_le_n, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h⟩
  have h_step_hyp_5276 := core_arithmetic_prop_of_prime_lem_8 _ (ArtinGaloisNs2912.artin_galois_eq_lem_1854 F)
  have hTs := core_arithmetic_prop_of_prime_lem_8 _ (ArtinGaloisNs2912.artin_galois_le_lem_3778 F)
  have h_le_hyp_5110 : ∀ j, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) := fun j => E.ℛ.coreArithmeticDef_824 _ h_step_hyp_5276 hq₁ (h_step_hyp_7792 j)
  have polynomial_rings_eq_lem_5492 : ∀ j, ConvexMeasureConeNs2 (F.CombinatoricsGraphNs270 j) (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) := fun j => E.ℛ.fix _ h_step_hyp_5276 hq₁ (h_step_hyp_7792 j)
  have hsN : ∀ j, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j)) := fun j => E.ℛ.coreArithmeticDef_824 _ hTs hq₁ (h_step_hyp_7792 j)
  have hsF : ∀ j, ConvexMeasureConeNs2 (F.CombinatoricsGraphNs270 j) (E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j)) := fun j => E.ℛ.fix _ hTs hq₁ (h_step_hyp_7792 j)
  have h1 : tensorLiouvilleDef_126 F.artinGaloisDef_1116 (artinGaloisDef_458 F) =
      ∑ j, tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) (E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j)) :=
    ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 hXs _ _ h_le_hyp_5110 hsN polynomial_rings_eq_lem_5492 hsF
  have h2 : norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ^ 2 = ∑ j, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) ^ 2 := by
    rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
    rw [show F.artinGaloisDef_1116 = core_arithmetic_prop_lem_1546 Finset.univ fun j => E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j) from rfl]
    rw [ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 hXs _ _ h_le_hyp_5110 h_le_hyp_5110 polynomial_rings_eq_lem_5492 polynomial_rings_eq_lem_5492]
    simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
  have h3 : ∑ j, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) ^ 2 ≤
      ∑ j, tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 j)) (E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j)) +
        (F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹ := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_step_hyp_36490 j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_lt_hyp_1880 : 0 < E.Z ^ k := pow_pos h_diff_hyp k
  have h_sqrt_le_hyp_14 : 0 < E.Z ^ κ := pow_pos h_diff_hyp κ
  have h_eq_hyp_322 : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have he : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) = (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ := by
      rw [pow_add, pow_add, pow_one]
      field_simp
    rw [he]
    calc (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := by
          gcongr
          exact (div_le_one h_sqrt_le_hyp_14).2 hM
      _ = (E.Z ^ k)⁻¹ := one_mul _
  rw [h1, h2, hA]
  have e1 := mul_le_mul_of_nonneg_left h3 (le_of_lt (mul_pos h_ne_zero_hyp_1696 h_diff_hyp))
  have e2 := mul_le_mul_of_nonneg_left h_eq_hyp_322 h_ne_zero_hyp_1696.le
  nlinarith [e1, e2]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs1954

end
