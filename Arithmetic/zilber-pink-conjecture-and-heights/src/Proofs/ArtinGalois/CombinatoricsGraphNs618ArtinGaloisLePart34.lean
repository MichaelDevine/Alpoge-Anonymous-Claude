module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FinrankCardLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart5
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1740
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2078 {T x N : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ T) (val_fld_4070 : 0 ≤ N)
    (hN : N ≤ T ^ 4 / 2) : N * (2 * x * T + 1) ≤ T ^ 6 := by
  have h_step_hyp_16180 : x ≤ T / 10 := by nlinarith
  have h1 : 0 ≤ 2 * x * T + 1 := by positivity
  have val_fld_1524 : 0 ≤ T ^ 4 := by positivity
  calc N * (2 * x * T + 1) ≤ T ^ 4 / 2 * (2 * x * T + 1) := mul_le_mul_of_nonneg_right hN h1
    _ ≤ T ^ 4 / 2 * (2 * (T / 10) * T + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    _ ≤ T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2]

open Classical in
theorem artin_galois_le_lem_2390 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s → σ = 1 →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, letI := U.lv.prop_fld_1292;
      norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, fun c _ w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hyp _ U => ?_⟩
  letI := U.lv.prop_fld_1292
  have hU : MatrixLinearNs1134 (fun o γ => U.lv.prop_fld_274 γ o) :=
    MatrixLinearNs1134.computable_eq_lem_10 (E := fun o γ => U.lv.prop_fld_274 γ o) (E' := fun o α => V α o) U.lv.val_fld_5478
  obtain ⟨h_step_hyp_24086, hI⟩ := convex_measure_iff_lem_316.mp hU
  have h_exp_eq_hyp_10 : ∀ γ, ConvexMeasureConeNs14 (U.lv.Λ.part γ (U.lv.prop_fld_274 γ)) ∧ ConvexMeasureConeNs2 (U.lv.prop_fld_274 γ) (U.lv.Λ.part γ (U.lv.prop_fld_274 γ)) :=
    fun γ => ⟨U.lv.Λ.coreArithmeticDef_824 γ _ (h_step_hyp_24086 γ), U.lv.Λ.fix γ _ (h_step_hyp_24086 γ)⟩
  have hsum : norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) ^ 2 = ∑ γ, norm_integral_eq_of_measurable_lem (U.lv.Λ.part γ (U.lv.prop_fld_274 γ)) ^ 2 :=
    (AnalyticZeroFree.Field.Quantitative.IsMvpolyPolyEqPred34 (h := w.toConvexMeasureReductionNs) hI h_exp_eq_hyp_10 h_exp_eq_hyp_10).2.1
  have h_step_hyp_20182 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := hyp.exp_eventually_lem_18.2.2.2
  have h_le_hyp_13652 : (100 : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have h_card_le_hyp_408 : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.convex_measure_le_lem_1108
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_ne_hyp_148 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith
  have h_eq_hyp_7690 : ((Fintype.card w.D : ℝ) ^ 2) ^ 2 ≤ sc.T := by
    calc ((Fintype.card w.D : ℝ) ^ 2) ^ 2 = (Fintype.card w.D : ℝ) ^ 4 := by ring
      _ ≤ w.artinGaloisDef_1328 ^ 4 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 h_card_le_hyp_408 4
      _ ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_right₀ h_ne_hyp_148 (by norm_num)
      _ ≤ sc.T := prop_fld_2202
  have h_le_hyp_12366 : (10 : ℝ) ^ 20 ≤ sc.T := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_left₀ (by norm_num) h_le_hyp_13652 10
      _ ≤ sc.T := prop_fld_2202
  have h_step_hyp_60940 : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have h_step_hyp_40126 : (0 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith
    have h1 : w.artinGaloisDef_1328 = (w.artinGaloisDef_1328 ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_hyp_40126]; norm_num
    have hD : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by exact_mod_cast w.finrank_card_le_lem_2
    rw [← hD]
    calc (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := h_card_le_hyp_408
      _ = (w.artinGaloisDef_1328 ^ 10) ^ ((1 : ℝ) / 10) := h1
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) prop_fld_2202 (by norm_num)
  have hcard := hyp.card_le_of_finrank_lem h_le_hyp_12366 h_step_hyp_60940 (CoreArithmeticNs3364.combinatorics_graph_le_lem_3096 sc)
  have hn : U.sc₂.n = sc.n := U.inner.1.2.1
  have hY : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have core_arithmetic_le_lem_6836 : ∀ γ, norm_integral_eq_of_measurable_lem (U.lv.Λ.part γ (U.lv.prop_fld_274 γ)) ^ 2 ≤
      2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
    intro γ
    have h := U.lv.Λ.finrank_abs_zmod_eq_lem γ _ (h_step_hyp_24086 γ)
    rw [hn, hY] at h
    have hnl : (sc.n : ℝ) * Real.log sc.Y ≤ sc.T := sc.log_le_fld_60
    have has_deriv_eq_lem_62 : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by positivity
    calc _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := h
      _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) + 1 := by ring
      _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
        gcongr
  rw [hsum]
  calc ∑ γ, norm_integral_eq_of_measurable_lem (U.lv.Λ.part γ (U.lv.prop_fld_274 γ)) ^ 2
      ≤ ∑ h_sum_hyp_148 : ArtinGaloisStruct538 κ Ps sc.n, (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) :=
        Finset.sum_le_sum fun γ _ => core_arithmetic_le_lem_6836 γ
    _ = (Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) : ℝ) * (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 6 := artin_galois_le_lem_2078 h_step_hyp_20182 (by positivity) h_eq_hyp_7690 (Nat.cast_nonneg _) hcard

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1740
