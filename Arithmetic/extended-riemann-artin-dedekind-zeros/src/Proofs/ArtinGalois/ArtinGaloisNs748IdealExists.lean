module

public import Proofs.ArtinGalois.ArtinGaloisNs748AbsExistsPred58
public import Proofs.ArtinGalois.ArtinGaloisNs748ConeArtinGaloisEqPart2
public import Proofs.ArtinGalois.ArtinGaloisConeNs2IntegralEq410
public import Proofs.ConvexMeasure.ArtinGaloisNs748ConvexMeasureEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs276SubmoduleMatrixCard

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace ConvexMeasureNs30

theorem ideal_exists_lem (U : ConvexMeasureNs30 h p ℓ A ρ o) (hρ : 1 ≤ ρ) {γ : ℝ}
    (hγ : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ AbsVariant h.toExt ℓ o → ∀ z w : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z →
      ConvexMeasurePermNs h.toExt ρ w → CoreArithmeticNs1634 h.toExt {y} {z, w} → ∀ o' : ℝ, 0 ≤ o' → PolynomialRingsNs1660 h.toExt ρ o' w →
        tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef (y ⊞₂ z)) (U.s.prodDef_4.zmodZmodDef w) ≤ tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef z) (U.s.prodDef_4.zmodZmodDef w) + γ + 3 * ρ * o' := by
  intro y u h_step_hyp_306 z w hz hw hap o' ho' h_step_hyp_53530
  have h_eq_hyp_976 := h_step_hyp_306
  obtain ⟨h_ne_zero_hyp_98, -, i, g, h_step_hyp_44464, -⟩ := h_eq_hyp_976
  have hy0 : y.integrable_integral_eq_of_tendsto_lem = 0 := h_ne_zero_hyp_98
  have hyg : dist y (g • (ℓ i).1) ≤ o := h_step_hyp_44464
  have hθ : 0 < U.θ := U.val_fld_6056
  have hmM : mass_2 (h.W.M.Sub Unit) = 1 := U.s.prodDef_4.norm_iff_lem.convex_measure_eq_lem_1214
  have hΛ : U.s.IsConvexMeasureExistsPred2 ∈ (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).coreArithmeticDef_120 (IsAbsExistsPred58 h.toExt U.r') U.s.IsConvexMeasureExistsPred2 2 := by
    simp [CoreArithmeticNs3676.coreArithmeticDef_120]
  have he : 0 ≤ U.e := by
    have := U.schemes_curves_eq_lem_248.abelian_heights_le_lem_226 _ hΛ _ (U.mem i).1
    simpa only [CoreArithmeticNs3676.wittSubspaceDef_534, sub_self] using this
  have hε : 0 ≤ U.ε := (abs_nonneg _).trans (U.schemes_curves_eq_lem_248.abs_mem_fld _ hΛ _ (U.mem i).2.2.2)
  have hr : 0 ≤ U.r := (convex_measure_eq_zero_lem_728 _).trans (U.IsCoreArithmeticMemPred22.1 _ (U.mem i).1).2
  have hκ := U.prop_fld_2326
  have ht : (0 : ℝ) < U.t := by exact_mod_cast U.convex_measure_le_lem_750
  have hpos : 0 < ρ + U.θ := by linarith
  have coeff_ne_zero_of_val_lem : ρ + U.θ ≠ 0 := hpos.ne'
  set B : ℝ := (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) with hB
  have hB0 : 0 ≤ B := by
    have t1 : 0 ≤ (ρ + U.θ + U.r) ^ 2 / (2 * U.t) := by positivity
    have matrix_linear_le_lem_2088 : 0 ≤ 5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (by linarith) _)
    have matrix_linear_eq_lem_12402 : 0 ≤ (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [hB]; linarith
  have h_eq_hyp_32 : 0 ≤ 9 * U.θ * (ρ + U.θ + 1) := mul_nonneg (mul_nonneg (by norm_num) hθ.le) (by linarith)
  set c : ℝ := B + 9 * U.θ * (ρ + U.θ + 1) with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  try rw [← hB] at hγ
  clear_value c B
  have hny : norm_integral_eq_of_measurable_lem y ≤ ρ + U.θ := by
    have h1 : norm_integral_eq_of_measurable_lem y ≤ dist y (g • (ℓ i).1) + norm_integral_eq_of_measurable_lem (g • (ℓ i).1) := by unfold norm_integral_eq_of_measurable_lem; exact dist_triangle _ _ _
    have h2 : norm_integral_eq_of_measurable_lem (g • (ℓ i).1) = norm_integral_eq_of_measurable_lem (ℓ i).1 := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs276.convex_measure_mem_lem_478 (h := h.toExt) g _
    have h3 : norm_integral_eq_of_measurable_lem (ℓ i).1 ≤ dist (ℓ i).1 (U.val_fld_2370 i).1 + norm_integral_eq_of_measurable_lem (U.val_fld_2370 i).1 := by
      unfold norm_integral_eq_of_measurable_lem; exact dist_triangle _ _ _
    have h4 := (U.sum_ne_zero_of_abs_lem i).1
    have h5 := (U.norm_le i).1
    rw [dist_comm] at h4
    linarith
  set t : ℝ≥0 := ⟨ρ / (ρ + U.θ), div_nonneg (by linarith) hpos.le⟩ with h_step_hyp_45322
  set s : ℝ≥0 := ⟨U.θ / (ρ + U.θ), div_nonneg hθ.le hpos.le⟩ with h_step_hyp_2560
  have primeSpectrumIdealPrimeDef : t + s = 1 := by
    apply NNReal.eq
    show ρ / (ρ + U.θ) + U.θ / (ρ + U.θ) = (1 : ℝ)
    rw [← add_div, div_self coeff_ne_zero_of_val_lem]
  set y' : h.W.M.F := t • y with hy'
  have h_step_hyp_19990 : y' ⊞₂ s • y = y := by rw [hy', convex_measure_mem_lem_142, primeSpectrumIdealPrimeDef, one_smul]
  have hdy : dist y y' ≤ U.θ := by
    have e := convex_measure_le_lem_3588 y' (s • y)
    rw [h_step_hyp_19990, convex_measure_eq_lem_6884] at e
    rw [dist_comm, e]
    show U.θ / (ρ + U.θ) * norm_integral_eq_of_measurable_lem y ≤ U.θ
    calc U.θ / (ρ + U.θ) * norm_integral_eq_of_measurable_lem y ≤ U.θ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg hθ.le hpos.le)
      _ = U.θ := by field_simp
  have h_step_hyp_10584 : norm_integral_eq_of_measurable_lem y' ≤ ρ := by
    rw [hy', convex_measure_eq_lem_6884]
    show ρ / (ρ + U.θ) * norm_integral_eq_of_measurable_lem y ≤ ρ
    calc ρ / (ρ + U.θ) * norm_integral_eq_of_measurable_lem y ≤ ρ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg (by linarith) hpos.le)
      _ = ρ := by field_simp
  set A' : ℝ≥0 := ρ.toNNReal with hA'
  have hA : (A' : ℝ) = ρ := Real.coe_toNNReal _ (by linarith)
  set IsFinrankHasSumSumExistsPred : h.W.M.F := w.convex_measure_le_lem_8 A' with h_step_hyp_630
  have hwb : FilteredRingGrading.ConvexMeasureNs78 IsFinrankHasSumSumExistsPred ρ := by have := FilteredRingGrading.convex_measure_prop_lem_1338 w A'; rwa [hA] at this
  obtain ⟨z', h_step_hyp_24330, h_step_hyp_56560⟩ := h_step_hyp_53530
  have h_deg_hyp_22 : dist w IsFinrankHasSumSumExistsPred ≤ o' := (witt_subspace_le_lem_1156 A' w z' (by rwa [hA])).trans h_step_hyp_56560
  have h_le_hyp_4702 : norm_integral_eq_of_measurable_lem IsFinrankHasSumSumExistsPred ≤ ρ := hwb.abs_le_lem_2132 (by linarith) hmM.le
  have h_eq_hyp_8354 : (y ⊞₂ z).integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hy0, hz.1, zero_add]
  have h_integral_hyp_42 := ArtinGaloisConeNs2.artin_galois_le_lem_2976 U.s.prodDef_4 (x := y ⊞₂ z) (z := z) (w := IsFinrankHasSumSumExistsPred) (by linarith) hwb h_eq_hyp_8354 hc0
    (fun a => by
      have e : IsFinrankHasSumSumExistsPred.step a = if a ≤ -(A' : ℝ) then ⊤ else if a ≤ (A' : ℝ) then w.step a else ⊥ := rfl
      rw [e]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (ArtinGaloisConeNs2.matrix_linear_eq_lem_192 U hρ (le_of_eq (by rw [hc, hB])) y u h_step_hyp_306 z w hz hap a))
      · exact Or.inr (Or.inl rfl))
  have h_step_hyp_48050 : ∀ x, norm_integral_eq_of_measurable_lem (U.s.prodDef_4.zmodZmodDef x) = norm_integral_eq_of_measurable_lem x := fun x => (U.s.prodDef_4.res.convex_measure_eq_lem_1674 x).2
  have h_step_hyp_9474 : ∀ x x', dist (U.s.prodDef_4.zmodZmodDef x) (U.s.prodDef_4.zmodZmodDef x') ≤ dist x x' :=
    fun x x' => U.s.prodDef_4.res.core_arithmetic_le_of_prime_lem_46 x x'
  have core_arithmetic_eq_lem_3242 : dist (U.s.prodDef_4.zmodZmodDef (y ⊞₂ z)) (U.s.prodDef_4.zmodZmodDef (y' ⊞₂ z)) ≤ U.θ := by
    refine (h_step_hyp_9474 _ _).trans ((convex_measure_eq_lem_7224 _ _ _ _).trans ?_)
    rw [dist_self, add_zero]; exact hdy
  have h_tot_deg_le_hyp_12 : dist (U.s.prodDef_4.zmodZmodDef w) (U.s.prodDef_4.zmodZmodDef IsFinrankHasSumSumExistsPred) ≤ o' := (h_step_hyp_9474 _ _).trans h_deg_hyp_22
  have h_log_le_hyp_506 : norm_integral_eq_of_measurable_lem (y' ⊞₂ z) ≤ 2 * ρ := by
    have hb : norm_integral_eq_of_measurable_lem (y' ⊞₂ z) ≤ norm_integral_eq_of_measurable_lem y' + norm_integral_eq_of_measurable_lem z := by
      have := convex_measure_eq_lem_7224 y' z 0 0
      rwa [convex_measure_eq_lem_2852] at this
    linarith [hz.2]
  have l1 := AnalyticZeroFree.convex_measure_le_lem_66 (U.s.prodDef_4.zmodZmodDef (y ⊞₂ z)) (U.s.prodDef_4.zmodZmodDef (y' ⊞₂ z)) (U.s.prodDef_4.zmodZmodDef w)
  have sqrtNormIntegralDef := AnalyticZeroFree.convex_measure_le_lem_66 (U.s.prodDef_4.zmodZmodDef w) (U.s.prodDef_4.zmodZmodDef IsFinrankHasSumSumExistsPred) (U.s.prodDef_4.zmodZmodDef (y' ⊞₂ z))
  have core_arithmetic_le_lem_1308 := AnalyticZeroFree.convex_measure_le_lem_66 (U.s.prodDef_4.zmodZmodDef (y' ⊞₂ z)) (U.s.prodDef_4.zmodZmodDef (y ⊞₂ z)) (U.s.prodDef_4.zmodZmodDef IsFinrankHasSumSumExistsPred)
  have core_arithmetic_le_lem_6338 := AnalyticZeroFree.convex_measure_le_lem_66 (U.s.prodDef_4.zmodZmodDef IsFinrankHasSumSumExistsPred) (U.s.prodDef_4.zmodZmodDef w) (U.s.prodDef_4.zmodZmodDef z)
  rw [h_step_hyp_48050] at l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_6338
  rw [convex_measure_eq_lem_500 (U.s.prodDef_4.zmodZmodDef w) (U.s.prodDef_4.zmodZmodDef (y' ⊞₂ z)),
    convex_measure_eq_lem_500 (U.s.prodDef_4.zmodZmodDef IsFinrankHasSumSumExistsPred) (U.s.prodDef_4.zmodZmodDef (y' ⊞₂ z))] at sqrtNormIntegralDef
  rw [convex_measure_eq_lem_500 (U.s.prodDef_4.zmodZmodDef IsFinrankHasSumSumExistsPred) (U.s.prodDef_4.zmodZmodDef z), convex_measure_eq_lem_500 (U.s.prodDef_4.zmodZmodDef w) (U.s.prodDef_4.zmodZmodDef z)] at core_arithmetic_le_lem_6338
  have p1 : dist (U.s.prodDef_4.zmodZmodDef (y ⊞₂ z)) (U.s.prodDef_4.zmodZmodDef (y' ⊞₂ z)) * norm_integral_eq_of_measurable_lem w ≤ U.θ * ρ :=
    mul_le_mul core_arithmetic_eq_lem_3242 hw.2 (convex_measure_eq_zero_lem_728 _) hθ.le
  have p2 : dist (U.s.prodDef_4.zmodZmodDef w) (U.s.prodDef_4.zmodZmodDef IsFinrankHasSumSumExistsPred) * norm_integral_eq_of_measurable_lem (y' ⊞₂ z) ≤ o' * (2 * ρ) :=
    mul_le_mul h_tot_deg_le_hyp_12 h_log_le_hyp_506 (convex_measure_eq_zero_lem_728 _) ho'
  have core_arithmetic_ne_zero_lem_70 : dist (U.s.prodDef_4.zmodZmodDef (y' ⊞₂ z)) (U.s.prodDef_4.zmodZmodDef (y ⊞₂ z)) * norm_integral_eq_of_measurable_lem IsFinrankHasSumSumExistsPred ≤ U.θ * ρ := by
    rw [dist_comm]; exact mul_le_mul core_arithmetic_eq_lem_3242 h_le_hyp_4702 (convex_measure_eq_zero_lem_728 _) hθ.le
  have core_arithmetic_iff_lem_736 : dist (U.s.prodDef_4.zmodZmodDef IsFinrankHasSumSumExistsPred) (U.s.prodDef_4.zmodZmodDef w) * norm_integral_eq_of_measurable_lem z ≤ o' * ρ := by
    rw [dist_comm]; exact mul_le_mul h_tot_deg_le_hyp_12 hz.2 (convex_measure_eq_zero_lem_728 _) ho'
  have h_lt_hyp_2 : U.θ * ρ ≤ ρ * U.θ * (ρ + U.θ + 1) := by nlinarith
  have hγ' : 2 * ρ * c + 2 * (U.θ * ρ) ≤ γ := by
    have : 2 * ρ * c = 2 * ρ * (B + 10 * U.θ * (ρ + U.θ + 1)) - 2 * (ρ * U.θ * (ρ + U.θ + 1)) := by
      rw [hc]; ring
    linarith only [this, hγ, h_lt_hyp_2]
  linarith only [l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_6338, p1, p2, core_arithmetic_ne_zero_lem_70, core_arithmetic_iff_lem_736, h_integral_hyp_42, hγ']

end ConvexMeasureNs30

end ArtinDedekindLSeries.ArtinGaloisNs748
