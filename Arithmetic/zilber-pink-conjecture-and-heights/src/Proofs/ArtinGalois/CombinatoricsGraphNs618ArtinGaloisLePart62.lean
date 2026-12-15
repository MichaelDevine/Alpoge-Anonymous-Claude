module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct158
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FinrankCardLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart38
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2680
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_le_lem_1184 (hH : IsExpGaloisExistsPred L) : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, letI := U.lv.prop_fld_1292;
      (Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 ∧ norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hyp U
  letI := U.lv.prop_fld_1292
  have prop_fld_2202 : (100 : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have h_le_hyp_13716 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := hyp.exp_eventually_lem_18.2.2.2
  have h_step_hyp_40126 : (0 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith
  have h_card_le_hyp_408 : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := CombinatoricsGraphNs232.finrank_card_le_lem_22 (w := w)
  have IsPolyCoeffNatDegLePred6 : (Module.finrank ℚ L : ℝ) = Fintype.card w.D := by
    exact_mod_cast (CombinatoricsGraphNs232.finrank_card_le_lem_2 (w := w)).symm
  have h_le_hyp_12366 : (10 : ℝ) ^ 20 ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_left₀ (by norm_num) prop_fld_2202 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_12366
  have h_lt_hyp_1864 : w.artinGaloisDef_1328 ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have h := Real.rpow_le_rpow (pow_nonneg h_step_hyp_40126 10) h_le_hyp_13716 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul h_step_hyp_40126,
      show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [IsPolyCoeffNatDegLePred6]; exact h_card_le_hyp_408.trans h_lt_hyp_1864
  have hcard : (Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 :=
    hyp.card_le_of_finrank_lem h_le_hyp_12366 hd sc.combinatorics_graph_le_lem_3096
  refine ⟨hcard.trans (by nlinarith [pow_nonneg (zero_le_one.trans val_fld_5822) 4]), ?_⟩
  have hX : MatrixLinearNs1134 (fun t γ => U.lv.prop_fld_274 γ t) :=
    MatrixLinearNs1134.computable_eq_lem_10 (E := fun o γ => U.lv.prop_fld_274 γ o) (E' := fun o α => V α o) U.lv.val_fld_5478
  have h_le_hyp_15192 : ∀ γ, MatrixLinearNs1134 (U.lv.prop_fld_274 γ) := ((convex_measure_iff_lem_316 (E := fun γ o => U.lv.prop_fld_274 γ o)).1 hX).1
  have hn₂ : U.sc₂.n = sc.n := U.inner.1.2.1
  have h_eq_hyp_428 : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have h_log_hyp_74 : (0 : ℝ) ≤ sc.n * Real.log sc.Y :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans sc.log_le_lem_1052)
  have has_deriv_eq_lem_62 : 2 * (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T := by
    have h_dvd_hyp_98 : (2 : ℝ) ≤ w.artinGaloisDef_1328 ^ 8 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) prop_fld_2202 8)
    have hsq : (Fintype.card w.D : ℝ) ^ 2 ≤ w.artinGaloisDef_1328 ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h_card_le_hyp_408 2
    have h_step_hyp_48100 : w.artinGaloisDef_1328 ^ 10 = w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_1328 ^ 8 := by ring
    nlinarith [pow_nonneg h_step_hyp_40126 2]
  have core_arithmetic_le_lem_6836 : ∀ γ, norm_integral_eq_of_measurable_lem (U.lv.Λ.part γ (U.lv.prop_fld_274 γ)) ^ 2 ≤ 2 * sc.T ^ 2 := by
    intro γ
    have h := U.lv.Λ.finrank_abs_zmod_eq_lem γ (U.lv.prop_fld_274 γ) (h_le_hyp_15192 γ)
    rw [hn₂, h_eq_hyp_428] at h
    have h2 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ sc.T * sc.T := by
      have := mul_le_mul has_deriv_eq_lem_62 sc.log_le_fld_60 h_log_hyp_74 (zero_le_one.trans val_fld_5822)
      linarith
    nlinarith
  have hsplit := (WittSubspaceNs138.ConvexMeasureNs1988.artin_galois_eq_lem_5960 U.lv.Λ U.lv.prop_fld_274 hX).2.2.2
  rw [hsplit]
  calc ∑ γ, norm_integral_eq_of_measurable_lem (U.lv.Λ.part γ (U.lv.prop_fld_274 γ)) ^ 2 ≤ ∑ h_sum_hyp_148 : ArtinGaloisStruct538 κ Ps sc.n, 2 * sc.T ^ 2 :=
        Finset.sum_le_sum fun γ _ => core_arithmetic_le_lem_6836 γ
    _ = (Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) : ℝ) * (2 * sc.T ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * (2 * sc.T ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = sc.T ^ 6 := by ring

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2680
