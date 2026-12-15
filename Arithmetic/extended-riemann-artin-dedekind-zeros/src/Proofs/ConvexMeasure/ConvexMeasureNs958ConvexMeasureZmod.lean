module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.CombinatoricsGraph.CutOutInWeightCombinatoricsGraphLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs958

open AnalyticZeroFree PlacedTensorLiouville ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_prop_of_zmod_lem_238 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    (ξ : ConvexMeasureNs1988 w (∀ α, ZMod (Q α))) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) : Le IsZmodZmodEqPred20 ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => IsZmodZmodEqPred20 (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

theorem convex_measure_prop_lem_1010 {r : ℕ} {k₀ k₁ : ℤ} {ω P : AbelianHeightsNs136} (hr : 1 ≤ r) (hP : P.ConvexMeasureSitesNs2 r k₀ k₁)
    (hs : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ P j k) :
    ω.ConvexMeasureSitesNs2 r k₀ k₁ := by
  obtain ⟨_, h1, h2, h3⟩ := hP
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => (hle j k).trans (h1 j k),
    fun j k hj => le_antisymm ((hle j k).trans (h2 j k hj).le) (by positivity), fun j k coeff_ne_zero_of_val_lem => h3 j k ?_⟩
  · have h := hs j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have key : ((ω (j + 1) k : ℝ≥0) : ℝ) ≤ ω j k := by
      by_contra hlt
      push_neg at hlt
      nlinarith [mul_pos (by linarith : (0 : ℝ) < r) (sub_pos.mpr hlt)]
    exact_mod_cast key
  · intro hz
    apply coeff_ne_zero_of_val_lem
    exact le_antisymm (hz ▸ hle j k) (by positivity)

theorem convex_measure_prop_lem_1114 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {R o o' : ℝ} (h : WittSubspaceNs982 y R o)
    (ho : o ≤ o') : WittSubspaceNs982 y R o' := fun X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans ho⟩

theorem matrix_linear_le_lem_866 {sc : CoreArithmeticNs3364} (hT : 1 ≤ sc.T) {k k' : ℕ} (hk : k ≤ k') : ConvexMeasureNs1482.tendstoDef sc k ≤ ConvexMeasureNs1482.tendstoDef sc k' := by
  unfold ConvexMeasureNs1482.tendstoDef
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 / 3 : ℝ)) ^ k' ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem convex_measure_le_lem_1244 {sc : CoreArithmeticNs3364} (hT : 1 ≤ sc.T) : sc.T⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
  unfold ConvexMeasureNs1482.tendstoDef
  rw [← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hT
  norm_num

theorem convex_measure_prop_lem_570 {c : ℕ} {Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ : ℝ}
    (hR : ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ) :
    ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 :=
  ⟨hR.env, hR.val_fld_5334, hR.core_arithmetic_le_lem_4808, hR.exp_le_of_log_lem_10, hR.prop_fld_358, hR.r_le, hR.abelian_heights_eq_lem_2442, hR.prop_fld_536, hR.prop_fld_1306,
    hR.log_le_fld_10, hR.prop_fld_1702, hR.combinatorics_graph_le_lem_2790, hR.log_le_lem_208, hR.val_fld_6110, hR.card_le, hR.prop_fld_1886, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl⟩


theorem combinatorics_graph_prop_of_card_sum_lem_4 {s δ e1 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972 h_eq_hyp_5750 κ u v h_step_hyp_31056 convexMeasureDef_866 o h_step_hyp_30626 h_step_hyp_2762 C1 : ℝ} (hs : 1 ≤ s) (hδ : 0 ≤ δ)
    (he1 : 0 ≤ e1) (h_lt_hyp_1600 : e1 ≤ h_eq_hyp_5750) (h_le_hyp_5278 : 0 ≤ matrix_linear_eq_lem_8308) (h_step_hyp_31998 : matrix_linear_eq_lem_8308 ≤ h_eq_hyp_5750) (h_exp_le_hyp_48 : 0 ≤ core_arithmetic_eq_lem_18972) (h_exp_le_hyp_26 : core_arithmetic_eq_lem_18972 ≤ h_eq_hyp_5750)
    (hκ : κ ≤ 2 * h_eq_hyp_5750) (hu : u ≤ h_eq_hyp_5750) (abs_sum_le_lem_246 : 0 ≤ v) (core_arithmetic_eq_lem_15176 : v ≤ h_eq_hyp_5750) (h_le_hyp_13594 : 0 ≤ h_step_hyp_31056) (hrx : 0 ≤ convexMeasureDef_866) (ho : 0 ≤ o)
    (hδr : 0 ≤ h_step_hyp_30626) (val_fld_5610 : 0 ≤ C1) :
    δ * s + e1 * s + 8 * κ + matrix_linear_eq_lem_8308 + 20 * (core_arithmetic_eq_lem_18972 + C1 * (convexMeasureDef_866 * o + h_step_hyp_30626)) + u
        + 2 * ((h_step_hyp_2762 * h_eq_hyp_5750 + h_step_hyp_2762 * h_step_hyp_31056) * s + h_step_hyp_2762 * h_eq_hyp_5750 + h_step_hyp_2762 * v) ≤
      (δ + (100 + 10 * |h_step_hyp_2762| + 20 * C1) * h_eq_hyp_5750 + (100 + 10 * |h_step_hyp_2762| + 20 * C1) * h_step_hyp_31056
        + (100 + 10 * |h_step_hyp_2762| + 20 * C1) * convexMeasureDef_866 * o + (100 + 10 * |h_step_hyp_2762| + 20 * C1) * h_step_hyp_30626 - 2 * e1) * s := by
  have hs0 : 0 ≤ s := by linarith
  have h_eq_hyp_7116 : 0 ≤ h_eq_hyp_5750 := he1.trans h_lt_hyp_1600
  have hA := abs_nonneg h_step_hyp_2762
  have h_step_hyp_22550 := le_abs_self h_step_hyp_2762
  have up : ∀ x : ℝ, 0 ≤ x → x ≤ x * s := fun x hx => le_mul_of_one_le_right hx hs
  have f1 : h_step_hyp_2762 * h_eq_hyp_5750 * s ≤ |h_step_hyp_2762| * h_eq_hyp_5750 * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_hyp_22550 h_eq_hyp_7116) hs0
  have f2 : h_step_hyp_2762 * h_step_hyp_31056 * s ≤ |h_step_hyp_2762| * h_step_hyp_31056 * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_hyp_22550 h_le_hyp_13594) hs0
  have linear_recurrence_eq_lem_228 : h_step_hyp_2762 * h_eq_hyp_5750 ≤ |h_step_hyp_2762| * h_eq_hyp_5750 * s :=
    (mul_le_mul_of_nonneg_right h_step_hyp_22550 h_eq_hyp_7116).trans (up _ (mul_nonneg hA h_eq_hyp_7116))
  have linear_recurrence_eq_lem_836 : h_step_hyp_2762 * v ≤ |h_step_hyp_2762| * h_eq_hyp_5750 * s :=
    ((mul_le_mul_of_nonneg_right h_step_hyp_22550 abs_sum_le_lem_246).trans (mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176 hA)).trans (up _ (mul_nonneg hA h_eq_hyp_7116))
  have linear_recurrence_eq_lem_360 : h_eq_hyp_5750 ≤ h_eq_hyp_5750 * s := up _ h_eq_hyp_7116
  have linear_recurrence_iff_lem_14 : C1 * convexMeasureDef_866 * o ≤ C1 * convexMeasureDef_866 * o * s := up _ (mul_nonneg (mul_nonneg val_fld_5610 hrx) ho)
  have matrix_linear_eq_zero_lem_944 : C1 * h_step_hyp_30626 ≤ C1 * h_step_hyp_30626 * s := up _ (mul_nonneg val_fld_5610 hδr)
  have core_arithmetic_eq_lem_2278 : e1 * s ≤ h_eq_hyp_5750 * s := mul_le_mul_of_nonneg_right h_lt_hyp_1600 hs0
  have g1 : 0 ≤ C1 * h_eq_hyp_5750 * s := mul_nonneg (mul_nonneg val_fld_5610 h_eq_hyp_7116) hs0
  have g2 : 0 ≤ |h_step_hyp_2762| * h_eq_hyp_5750 * s := mul_nonneg (mul_nonneg hA h_eq_hyp_7116) hs0
  have coreArithmeticDef_2204 : 0 ≤ h_step_hyp_31056 * s := mul_nonneg h_le_hyp_13594 hs0
  have artin_galois_eq_lem_10278 : 0 ≤ |h_step_hyp_2762| * h_step_hyp_31056 * s := mul_nonneg (mul_nonneg hA h_le_hyp_13594) hs0
  have artin_galois_eq_lem_1364 : 0 ≤ C1 * h_step_hyp_31056 * s := mul_nonneg (mul_nonneg val_fld_5610 h_le_hyp_13594) hs0
  have artin_galois_eq_lem_4184 : 0 ≤ convexMeasureDef_866 * o * s := mul_nonneg (mul_nonneg hrx ho) hs0
  have matrix_linear_eq_lem_266 : 0 ≤ |h_step_hyp_2762| * convexMeasureDef_866 * o * s := mul_nonneg (mul_nonneg (mul_nonneg hA hrx) ho) hs0
  have matrix_linear_eq_lem_11610 : 0 ≤ h_step_hyp_30626 * s := mul_nonneg hδr hs0
  have finrank_eq_lem_10 : 0 ≤ |h_step_hyp_2762| * h_step_hyp_30626 * s := mul_nonneg (mul_nonneg hA hδr) hs0
  have prop_fld_1818 : 0 ≤ h_eq_hyp_5750 * s := mul_nonneg h_eq_hyp_7116 hs0
  nlinarith only [f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944, core_arithmetic_eq_lem_2278, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610, finrank_eq_lem_10, prop_fld_1818, h_step_hyp_31998, h_exp_le_hyp_26, hκ, hu, hδ]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs958
