module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs866ArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasure1594
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs954LogLeExp
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs962ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasure1072
public import Proofs.ConvexMeasure.ConvexMeasureNs958ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs954LogExpLe
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasure280
public import Proofs.ConvexMeasure.ConvexMeasureNs562ZmodEq802
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

open ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs562

theorem convex_measure_prop_of_log_lem_24 (val_fld_4140 : lam ≤ 1) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (h_card_lt_hyp : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hst : AnalyticZeroFree.ConvexMeasureNs1910 sc.n p ∧ AnalyticZeroFree.ConvexMeasureNs1910 sc.n g ∧ AnalyticZeroFree.ConvexMeasureNs1910 sc.n g' ∧ AnalyticZeroFree.ConvexMeasureNs1910 sc.n top)
    (h_eq_hyp_7156 : matrixLinearDef_1292.CoreArithmeticNs2604 p ∧ matrixLinearDef_1292.CoreArithmeticNs2604 g ∧ matrixLinearDef_1292.CoreArithmeticNs2604 g' ∧ matrixLinearDef_1292.CoreArithmeticNs2604 top)
    (hg : ∀ j μ, g j μ = 0 ∨ g j μ = 1) (hg' : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1)
    (h_step_hyp_40792 : ∀ j μ, top j μ = 0 ∨ top j μ = 1)
    (hgg' : ∀ j μ, g j μ ≤ g' j μ) (hp : ∀ j μ, p j μ ≤ lam) (h_dvd_hyp_164 : ∀ j μ, g' j μ ≠ 0 → p j μ = lam)
    (htop : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ)
    (hsup : ∀ (a : ℕ → ℝ → ℝ≥0), AnalyticZeroFree.ConvexMeasureNs1910 sc.n a → matrixLinearDef_1292.CoreArithmeticNs2604 a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.ConvexMeasureNs1206 sc Q a)) ∧
      (∃ ζ : ZmodLogZmodStruct w sc q a, ConvexMeasureNs1482.AbsZmodStruct2 ζ) ∧ (∃ ζ : ZmodLogZmodStruct w sc q' a, ConvexMeasureNs1482.AbsZmodStruct2 ζ))
    (h_step_hyp_62604 : (q' : ℝ) * sc.T ^ 10 ≤ q) (h_step_hyp_43328 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ))
    {ζ₁ : ZmodLogZmodStruct w sc q (p + (1 - lam) • g')} {ζ₂ : ZmodLogZmodStruct w sc q' g} {ζ : ZmodLogZmodStruct w sc q (p + (1 - lam) • g)}
    (hζ₁ : ConvexMeasureNs1482.AbsZmodStruct2 ζ₁) (hζ₂ : ConvexMeasureNs1482.AbsZmodStruct2 ζ₂) (hζ : ConvexMeasureNs1482.AbsZmodStruct2 ζ)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (absDef_484 Z ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂
      lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')) (ζ.Y Z) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  have H : ConvexMeasureNs954.ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam :=
    ⟨val_fld_4140, hT, h_card_lt_hyp, hst, h_eq_hyp_7156, hg, hg', h_step_hyp_40792, hgg', hp, h_dvd_hyp_164, htop, hsup, h_step_hyp_62604, h_step_hyp_43328⟩
  obtain ⟨⟨h_step_hyp_56660, h_step_hyp_40630⟩, ⟨h_step_hyp_18402, h_step_hyp_7588⟩, ⟨h_step_hyp_2982, h_step_hyp_26596⟩, ⟨h_step_hyp_53990, h_step_hyp_9892⟩, ⟨h_step_hyp_46960, h_step_hyp_2022⟩⟩ := ConvexMeasureNs954.convex_measure_exists_lem_394 H
  have hU : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V →
      MatrixLinearNs1134 fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) :=
    convex_measure_eq_lem_5558 (zmod_eq_lem_802 q q')
  have hF : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V → MatrixLinearNs1134 fun o => (V o).1 :=
    convex_measure_eq_lem_5558 matrix_linear_eq_lem_9628
  have hS : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V → MatrixLinearNs1134 fun o => (V o).2 :=
    convex_measure_eq_lem_5558 matrix_linear_eq_lem_9380
  let sh : ZMod q × ZMod q' → ZMod q := fun a => a.1 - ((a.2.val : ℕ) : ZMod q)
  let y₀ : ConvexMeasureNs1988 w (ZMod q × ZMod q') :=
    convex_measure_prop_lem_130 lam Prod.snd (add (ζ₁.toConvexMeasureNs1988.tensorLiouvilleDef_10 sh hU) ((ζ₂.toConvexMeasureNs1988.tensorLiouvilleDef_10 Prod.snd hS).smul (1 - lam)))
  let y₁ : ConvexMeasureNs1988 w (ZMod q × ZMod q') := convex_measure_prop_lem_130 lam Prod.snd (h_step_hyp_56660.toConvexMeasureNs1988.tensorLiouvilleDef_10 sh hU)
  let y₂ : ConvexMeasureNs1988 w (ZMod q × ZMod q') := add (h_step_hyp_18402.toConvexMeasureNs1988.tensorLiouvilleDef_10 sh hU) (h_step_hyp_2982.toConvexMeasureNs1988.tensorLiouvilleDef_10 Prod.snd hS)
  let h_step_hyp_13088 : ConvexMeasureNs1988 w (ZMod q × ZMod q') := convex_measure_prop_lem_130 lam Prod.snd (h_step_hyp_56660.toConvexMeasureNs1988.tensorLiouvilleDef_10 Prod.fst hF)
  let y₂' : ConvexMeasureNs1988 w (ZMod q × ZMod q') := add (h_step_hyp_53990.toConvexMeasureNs1988.tensorLiouvilleDef_10 Prod.snd hS) (h_step_hyp_46960.toConvexMeasureNs1988.tensorLiouvilleDef_10 Prod.fst hF)
  have hsum : MatrixLinearExpansionNs y₀ (add y₁ y₂) (3 * ConvexMeasureNs1482.tendstoDef sc 2) := fun W hW =>
    ConvexMeasureNs954.convex_measure_prop_of_zmod_lem_122 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H hζ₁ hζ₂ h_step_hyp_40630 h_step_hyp_7588 h_step_hyp_26596 hW
  have hg₁ : MatrixLinearExpansionNs (ideal_exists_lem 2 Prod.fst Prod.snd y₁) h_step_hyp_13088 (ConvexMeasureNs1482.tendstoDef sc 2) := fun W hW =>
    ConvexMeasureNs954.zmod_eq_lem_176 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H h_step_hyp_40630 hW
  have hg₂ : MatrixLinearExpansionNs (ideal_exists_lem 2 Prod.fst Prod.snd y₂) y₂' (ConvexMeasureNs1482.tendstoDef sc 3) := fun W hW =>
    ConvexMeasureNs954.convex_measure_prop_of_zmod_lem_90 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H h_step_hyp_7588 h_step_hyp_26596 h_step_hyp_9892 h_step_hyp_2022 hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (h_step_hyp_13088.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2 :=
    ConvexMeasureNs954.convex_measure_prop_lem_1506 H h_step_hyp_40630 h_step_hyp_7588 h_step_hyp_26596 h_step_hyp_9892 h_step_hyp_2022 h_eq_hyp_4346
  have log_height_finrank_log_le_lem_8 : dist (h_step_hyp_13088.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    ConvexMeasureNs954.convex_measure_le_of_zmod_lem_74 H h_step_hyp_40630 h_step_hyp_9892 h_step_hyp_2022 h_eq_hyp_4346
  have h_eq_hyp_5220 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_sum_hyp_8 : ∀ k : ℕ, 0 ≤ ConvexMeasureNs1482.tendstoDef sc k := fun k => Real.rpow_nonneg h_eq_hyp_5220 _
  have h23 : ConvexMeasureNs1482.tendstoDef sc 2 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  set hf : ℝ≥0 := 1 / 2 with hhf
  have core_arithmetic_eq_zero_lem_46 : 0 < hf := by norm_num [hhf]
  have hfr : (hf : ℝ) = 1 / 2 := by norm_num [hhf]
  have h_le_hyp_1738 : ∀ {y y' : ConvexMeasureNs1988 w (ZMod q × ZMod q')} {e : ℝ}, MatrixLinearExpansionNs (ideal_exists_lem 2 Prod.fst Prod.snd y) y' e →
      MatrixLinearExpansionNs (ideal_exists_lem 1 Prod.fst Prod.snd (y.smul hf)) (y'.smul hf) ((hf : ℝ) * e) := by
    intro y y' e h W hW
    have hs := convex_measure_eq_lem_4534 2 hf core_arithmetic_eq_zero_lem_46 Prod.fst Prod.snd y W hW
    rw [show hf * 2 = 1 by norm_num [hhf]] at hs
    rw [hs]
    show dist (hf • _) (hf • y'.Y W) ≤ _
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left (h W hW) hf.2
  have hz₁ : MatrixLinearExpansionNs (ideal_exists_lem 1 Prod.fst Prod.snd (y₁.smul hf)) (h_step_hyp_13088.smul hf) (ConvexMeasureNs1482.tendstoDef sc 3) := fun W hW =>
    (h_le_hyp_1738 hg₁ W hW).trans (by rw [hfr]; linarith [h_sum_hyp_8 2])
  have hz₂ : MatrixLinearExpansionNs (ideal_exists_lem 1 Prod.fst Prod.snd (y₂.smul hf)) (y₂'.smul hf) (ConvexMeasureNs1482.tendstoDef sc 3) := fun W hW =>
    (h_le_hyp_1738 hg₂ W hW).trans (by rw [hfr]; linarith [h_sum_hyp_8 3])
  set D' := dist (h_step_hyp_13088.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) with hD'
  set s := sc.T ^ (1 / 100 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2 with hs
  have hs0 : 0 ≤ s := mul_nonneg (Real.rpow_nonneg h_eq_hyp_5220 _) (h_sum_hyp_8 2)
  have h_eq_hyp_6942 : dist ((h_step_hyp_13088.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) = 1 / 2 * D' := by
    show dist (hf • _) (hf • _) = _
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, hfr]
  have h_norm_lt_hyp_44 : dist ((y₁.smul hf).Y fun o => (Z o, X' o)) ((y₂.smul hf).Y fun o => (Z o, X' o)) ^ 2 ≤
      dist ((h_step_hyp_13088.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) ^ 2 + s / 4 := by
    rw [h_eq_hyp_6942]
    show dist (hf • _) (hf • _) ^ 2 ≤ _
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, hfr]
    nlinarith [hd]
  have hmid := ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs866.convex_measure_le_lem_4348 (h_sum_hyp_8 3) (by positivity) hz₁ hz₂ h_eq_hyp_4346 h_norm_lt_hyp_44
  rw [h_eq_hyp_6942] at hmid
  have hsum' : MatrixLinearExpansionNs (y₀.smul hf) (add (y₁.smul hf) (y₂.smul hf)) ((hf : ℝ) * (3 * ConvexMeasureNs1482.tendstoDef sc 2)) := fun W hW => by
    show dist (hf • y₀.Y W) (hf • y₁.Y W ⊞₂ hf • y₂.Y W) ≤ _
    rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left (hsum W hW) hf.2
  have hA := MatrixLinearExpansionNs.ideal_exists_lem 2 Prod.fst Prod.snd hsum' _ h_eq_hyp_4346
  have h_step_hyp_608 : 0 ≤ D' := dist_nonneg
  have h_step_hyp_19944 : dist ((ideal_exists_lem 2 Prod.fst Prod.snd (add (y₁.smul hf) (y₂.smul hf))).Y fun o => (Z o, X' o))
      ((add (h_step_hyp_13088.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ^ 2 ≤
      s + 4 * ConvexMeasureNs1482.tendstoDef sc 3 * √(D' ^ 2 + s) + 4 * ConvexMeasureNs1482.tendstoDef sc 3 ^ 2 := by
    refine hmid.trans ?_
    have e1 : √((1 / 2 * D') ^ 2 + s / 4) ≤ √(D' ^ 2 + s) := Real.sqrt_le_sqrt (by nlinarith)
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith [h_sum_hyp_8 3] : (0 : ℝ) ≤ 4 * ConvexMeasureNs1482.tendstoDef sc 3)
    linarith
  have hnum := convex_measure_le_lem_1044 hT (dA := (hf : ℝ) * (3 * ConvexMeasureNs1482.tendstoDef sc 2)) (by rw [hfr]; linarith [h_sum_hyp_8 2])
    dist_nonneg h_step_hyp_608 log_height_finrank_log_le_lem_8 h_step_hyp_19944
  have h_step_hyp_39600 : dist ((ideal_exists_lem 2 Prod.fst Prod.snd (y₀.smul hf)).Y fun o => (Z o, X' o))
      ((add (h_step_hyp_13088.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ≤ ConvexMeasureNs1482.tendstoDef sc 4 :=
    (dist_triangle _ _ _).trans (le_trans (add_le_add hA le_rfl) hnum)
  have hpr := ConvexMeasureNs954.convex_measure_eq_of_zmod_lem_62 h_eq_hyp_4346 (y₀ := y₀.smul hf) (y := ζ.toConvexMeasureNs1988.smul hf) (ε' := (hf : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2)
    (δ := (hf : ℝ) ^ 2 * ConvexMeasureNs1482.tendstoDef sc 3) h_step_hyp_39600
    (fun v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246 => by
      show tensorLiouvilleDef_126 (hf • (h_step_hyp_13088.Y fun o => (Z o, X' o)) ⊞₂ hf • (y₂'.Y fun o => (Z o, X' o))) v ≤
        tensorLiouvilleDef_126 (hf • ζ.Y Z) v + (hf : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2 * norm_integral_eq_of_measurable_lem v
      have h_step_hyp_18170 : tensorLiouvilleDef_126 ((h_step_hyp_13088.Y fun o => (Z o, X' o)) ⊞₂ (y₂'.Y fun o => (Z o, X' o))) v ≤
          tensorLiouvilleDef_126 (ζ.Y Z) v + ConvexMeasureNs1482.tendstoDef sc 2 * norm_integral_eq_of_measurable_lem v := ConvexMeasureNs954.convex_measure_prop_of_zmod_lem_290 H h_step_hyp_40630 h_step_hyp_9892 h_step_hyp_2022 hζ h_eq_hyp_4346 v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
      exact convex_measure_le_lem_2188 hf _ _ _ v _ h_step_hyp_18170)
    (by
      show norm_integral_eq_of_measurable_lem (hf • ζ.Y Z) ^ 2 - (hf : ℝ) ^ 2 * ConvexMeasureNs1482.tendstoDef sc 3 ≤
        tensorLiouvilleDef_126 (hf • (y₀.Y fun o => (Z o, X' o))) (hf • ζ.Y Z)
      have polynomial_rings_le_of_mvpoly_poly_lem_152 : norm_integral_eq_of_measurable_lem (ζ.Y Z) ^ 2 - ConvexMeasureNs1482.tendstoDef sc 3 ≤ tensorLiouvilleDef_126 (y₀.Y fun o => (Z o, X' o)) (ζ.Y Z) :=
        ConvexMeasureNs954.zmod_le_lem_26 H hζ₁ hζ₂ hζ h_eq_hyp_4346
      exact convex_measure_le_lem_262 hf _ _ _ polynomial_rings_le_of_mvpoly_poly_lem_152)
  change dist (absDef_484 Z (hf • (y₀.Y fun o => (Z o, X' o)))) (hf • ζ.Y Z) ^ 2 ≤
    (ConvexMeasureNs1482.tendstoDef sc 4 + (hf : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2) * norm_integral_eq_of_measurable_lem (absDef_484 Z (hf • (y₀.Y fun o => (Z o, X' o)))) +
      (hf : ℝ) ^ 2 * ConvexMeasureNs1482.tendstoDef sc 3 at hpr
  rw [convex_measure_eq_lem_1294, CoreArithmeticNs3666.convex_measure_eq_zero_lem, CoreArithmeticNs3666.convex_measure_eq_lem_6884, hfr] at hpr
  set m := absDef_484 Z (y₀.Y fun o => (Z o, X' o)) with hm
  have hl := ConvexMeasureNs954.convex_measure_le_of_zmod_lem_100 H hζ (hF _ h_eq_hyp_4346)
  have hN : norm_integral_eq_of_measurable_lem m ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + dist m (ζ.Y Z) := by
    have := dist_triangle m (ζ.Y Z) 0
    show dist m 0 ≤ _
    change norm_integral_eq_of_measurable_lem (ζ.Y Z) ≤ _ at hl
    change dist (ζ.Y Z) 0 ≤ _ at hl
    linarith
  have hD : dist m (ζ.Y Z) ^ 2 ≤ (2 * ConvexMeasureNs1482.tendstoDef sc 4 + ConvexMeasureNs1482.tendstoDef sc 2) * norm_integral_eq_of_measurable_lem m + ConvexMeasureNs1482.tendstoDef sc 3 := by
    nlinarith [h_sum_hyp_8 2, h_sum_hyp_8 3, h_sum_hyp_8 4]
  exact convex_measure_le_lem_4228 hT dist_nonneg hN hD

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226
