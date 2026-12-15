module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLt
public import Proofs.CoreArithmetic.CoreArithmeticNs2512CoreArithmeticLog
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs796CombinatoricsGraphEq
public import Proofs.MatrixLinear.MatrixLinearNs1286CardLe82
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1058CombinatoricsGraphEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3632CoreArithmeticLePart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs128CardEq632
public import Proofs.CoreArithmetic.CoreArithmeticNs982CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs702CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1578ConvexMeasure96
public import Proofs.ConvexMeasure.ConvexMeasureNs1482CardZmodEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem card_le_lem_166 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R' : ℕ} {o' δ : ℝ}
    (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ConvexMeasureNs1330 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → ArtinGaloisStruct162 a ν Hn wi → (∀ α, Real.log (q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    ∀ y : ConvexMeasureNs1988 w (Box q), (∀ v, WittSubspaceNs982 (e.IsLogNeZeroPred (ν v) y) (R' / t) o') →
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) y lo U δ →
        ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f)) (e.injDef_16 hH.inj wi t R' hH.convex_measure_eq_zero_lem_160 y) lo
          (U - Real.log Hn - 20 * Real.log sc.T) (δ + 100 * o' + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₁, h_prod_le_hyp_18⟩ := MatrixLinearNs1286.card_le_lem_82
  obtain ⟨c₂, h_step_hyp_98⟩ := CombinatoricsGraphNs1058.log_ne_zero_of_inj_card_lem
  refine ⟨2 * (c₁ + c₂) + 10, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_hyp_49496 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R' o' δ hH hE htc h_le_hyp_6188 hS
    matrix_linear_exists_lem_288 hqz h_ne_zero_hyp_434 hlo hUT h_mem_hyp_3974 y val_fld_5684 hab
  classical
  haveI : Fintype h_step_hyp_49496 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  intro Q' _ hQ' h_le_hyp_860 J'
  rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | h_step_hyp_22660
  · have h0 := CoreArithmeticNs1578.convex_measure_prop_lem_96 (w := w) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)
      (e.injDef_16 hH.inj wi t R' hH.convex_measure_eq_zero_lem_160 y)
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact h0
  have hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hE.polynomial_rings_exists_lem_300
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_step_hyp_29554 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.prop_fld_500
  have h_step_hyp_3212 : (3 : ℝ) ≤ sc.lo := by
    have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans hE.polynomial_rings_le_lem_1844
    have h_mem_hyp_2814 : (3 : ℝ) ≤ h * sc.T := by nlinarith [sc.artin_galois_le_lem_1846]
    exact h_mem_hyp_2814.trans ((le_self_pow₀ (by linarith) (by omega)).trans hE.convex_measure_le_lem_1784)
  obtain ⟨h_step_hyp_23638, h_step_hyp_51742, -, -, -, -⟩ := CoreArithmeticNs982.core_arithmetic_le_lem_3664 (c' := c₁) (by omega) hE htc hH.matrix_linear_le_lem_810
  obtain ⟨-, -, h_step_hyp_48482, he₂, h_le_hyp_1836, core_arithmetic_eq_lem_1284⟩ := CoreArithmeticNs982.core_arithmetic_le_lem_3664 (c' := c₂) (by omega) hE htc hH.matrix_linear_le_lem_810
  have matrix_linear_exists_lem_1318 : 0 < t := hH.convex_measure_le_lem_750
  have core_arithmetic_exists_lem_758 : 0 < k := by have := hH.artin_galois_le_lem_1336; omega
  have h_le_hyp_10888 : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, core_arithmetic_exists_lem_758⟩
    exact le_trans (by exact_mod_cast h1.1) h1.2
  obtain ⟨Q₀, h_step_hyp_54322, h_step_hyp_8418, h_step_hyp_18252, h_step_hyp_35370, h_step_hyp_22636, h_step_hyp_21466, h_step_hyp_43270, h_le_hyp_7016⟩ :=
    CoreArithmeticNs2512.core_arithmetic_prop_of_log_lem_4 hH.convex_measure_eq_zero_lem_160 hH.artin_galois_le_lem_954 h_le_hyp_10888 val_fld_6406 h_mem_hyp_3974 Q' hQ' h_le_hyp_860
  have h_log_hyp_520 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(h_step_hyp_22636 α).2]
  have h_log_hyp_150 : ∀ α, Real.log (e.matrix_linear_prop_lem_860 a Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(h_step_hyp_43270 α).2]
  have J₀ : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (convexMeasureDef_770 h η (convexMeasureDef_650 A f) α) := fun α =>
    Classical.choice ((hS _ (hH.ok α)).1 (Q₀ α) (h_step_hyp_22636 α).1 (by linarith [(h_step_hyp_22636 α).2]))
  have J₀' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q₀ α) (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α) := fun α =>
    Classical.choice ((hS _ (convex_measure_prop_lem_1672 hH α)).1 (e.matrix_linear_prop_lem_860 a Q₀ α) (h_step_hyp_43270 α).1 (by linarith [(h_step_hyp_43270 α).2]))
  have h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q₀ (e.lo π)) (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hS _ (convex_measure_prop_lem_1672 hH (e.lo π))).1 (Q₀ (e.lo π)) (h_step_hyp_22636 (e.lo π)).1
      (by linarith [(h_step_hyp_22636 (e.lo π)).2]))
  have h0 := hab Q₀ h_step_hyp_35370 h_step_hyp_22636 J₀
  have h_step_hyp_59094 : ∀ v π, ν v * (q (e.lo π) : ℤ) ≤ q (e.up π) := by
    intro v π
    have h1 := (hH.nodes v).2
    have h2 := hH.abelian_heights_eq_lem_3072 π
    have h3 := hH.combinatorics_graph_le_lem_480
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h5 : (ν v : ℝ) * q (e.lo π) ≤ Hn * q (e.lo π) := mul_le_mul_of_nonneg_right h1 polynomial_rings_eq_lem_1442
    have core_arithmetic_eq_lem_23628 : 0 ≤ Hn * q (e.lo π) * (J - 1) :=
      mul_nonneg (mul_nonneg (by linarith) polynomial_rings_eq_lem_1442) (by linarith)
    have h4 : (ν v : ℝ) * q (e.lo π) ≤ q (e.up π) := by linarith
    exact_mod_cast h4
  have h_lt_hyp_468 : ∀ v, 0 ≤ ν v := fun v => le_trans zero_le_one (hH.nodes v).1
  have h_eq_hyp_9240 := fun v => CombinatoricsGraphNs796.combinatorics_graph_prop_of_log_card_lem_12 hT h_step_hyp_29554 (h_lt_hyp_468 v) (h_step_hyp_59094 v) h_step_hyp_35370 h_log_hyp_520 J₀ y h0 (e := e)
  have hcp : IsInjNeZeroPred ν ((a : ℤ) * wi + 1, (a : ℤ)) :=
    ⟨Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩, fun v core_arithmetic_eq_lem_15176 => matrix_linear_exists_lem_288.2.2 v (by
      have h5 : (a : ℤ) * wi + 1 - ν v * a = 0 := core_arithmetic_eq_lem_15176
      linear_combination h5)⟩
  set PolynomialRingsNs1604 : ℕ := ⌈(Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)⌉₊ with h_step_hyp_8836
  have h_step_hyp_24194 : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ PolynomialRingsNs1604 := Nat.le_ceil _
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  have h_card_le_hyp_36 : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ PolynomialRingsNs1604 := by
    refine le_trans ?_ h_step_hyp_24194
    have h_ne_zero_hyp_1770 : (0 : ℝ) ≤ t := t.2
    have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card σ := by positivity
    apply mul_le_mul_of_nonneg_left _ prop_fld_1538
    nlinarith
  have h_mem_hyp_2010 := convex_measure_prop_of_inj_lem_18 hH.inj hcp core_arithmetic_exists_lem_758 matrix_linear_exists_lem_1318 (R := PolynomialRingsNs1604) (R' := R') h_eq_hyp_9240
    (fun v => fun X hX => (CombinatoricsGraphNs128.card_eq_lem_632 J₀ _ (e.core_arithmetic_prop_lem_1088 (ν v)) matrix_linear_exists_lem_1318 h_card_le_hyp_36 X hX).imp
      fun u hu => ⟨hu.1, hu.2.trans (le_max_right _ _)⟩)
    (fun v => fun X hX => (val_fld_5684 v X hX).imp fun u hu => ⟨hu.1, hu.2.trans (le_max_left o' _)⟩)
  have h_step_hyp_54020 : ∀ i, convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e (Sum.inr i)) =
      convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e (Sum.inr i)) := by
    intro i
    show (convexMeasureDef_336 e h η lam A f (e (Sum.inr i))).convex_measure_eq_lem_2594 h η = (convexMeasureDef_650 A f (e (Sum.inr i))).convex_measure_eq_lem_2594 h η
    congr 1
    funext j k
    simp only [convexMeasureDef_336, CombinatoricsGraphPairNs.IsAbsEqZeroPred8, Equiv.symm_apply_apply]
  have h_step_hyp_47996 := h_step_hyp_98 e h_step_hyp_18252 hH.artin_galois_le_lem_954 hT h_step_hyp_29554 hH.inj hH.artin_galois_le_lem_1336 (hH.mvpoly_poly_le_lem_180.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))) hH.nodes wi matrix_linear_exists_lem_288.1 matrix_linear_exists_lem_288.2.1 matrix_linear_exists_lem_288.2.2 hH.log_le_fld_46
    h_le_hyp_7016 t core_arithmetic_eq_lem_1284 h_step_hyp_48482 PolynomialRingsNs1604 h_step_hyp_24194 h_step_hyp_54020 J₀ J₀' h_step_hyp_48312 (Θ * Real.sqrt η / 2)
    (h_prod_le_hyp_18 hH h_step_hyp_23638 h_le_hyp_6188 h_step_hyp_51742 matrix_linear_exists_lem_288) he₂
  have schemes_curves_eq_lem_3492 := CoreArithmeticNs3632.core_arithmetic_prop_of_card_lem_6 hH.convex_measure_eq_zero_lem_160 h_step_hyp_18252 hH.artin_galois_le_lem_954 hT h_step_hyp_3212 h_step_hyp_29554 matrix_linear_exists_lem_288.1 matrix_linear_exists_lem_288.2.1 h_le_hyp_10888 hH.abelian_heights_eq_lem_3072 hH.combinatorics_graph_le_lem_480 h_le_hyp_7016 h_step_hyp_35370 h_log_hyp_520 h_log_hyp_150
    hH.inj core_arithmetic_eq_lem_1284 PolynomialRingsNs1604 R' J₀ J₀' h_step_hyp_48312 _ h_mem_hyp_2010 h_step_hyp_47996
  have h_lt_hyp_2154 : (0 : ℝ) < Real.sqrt (Fintype.card σ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have h_eq_hyp_7720 := polynomial_rings_prop_lem_1776 schemes_curves_eq_lem_3492 (div_mul_cancel₀ _ h_lt_hyp_2154.ne').ge
  have hq4 : ∀ α, (e.matrix_linear_prop_lem_860 a q α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α => by
    have core_arithmetic_eq_lem_23628 := hQ' α
    have h7 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have h_dvd_hyp_98 : (0 : ℝ) ≤ e.matrix_linear_prop_lem_860 a q α := by positivity
    nlinarith
  have hfin := ConvexMeasureNs1482.computable_abs_le_lem hT h_step_hyp_29554 (e.injDef_16 hH.inj wi t R' hH.convex_measure_eq_zero_lem_160 y) h_log_hyp_150 J₀' h_eq_hyp_7720 hq4 h_step_hyp_21466 J'
  have h_eq_hyp_5400 : 2 * Fintype.card Pl ≤ Fintype.card σ := by
    have h_eq_hyp_32 := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h_eq_hyp_32
    omega
  refine polynomial_rings_prop_lem_1776 hfin (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hx : 0 ≤ Θ * Real.sqrt η := mul_nonneg (le_trans h_log_height_hyp_12 hE.log_le_lem_1572) (Real.sqrt_nonneg _)
  have ho' : 0 ≤ o' := by
    obtain ⟨E, -, -, h_step_hyp_57612, -⟩ := disjoint_exists_lem_62 (Box q) ∅
    obtain ⟨u, -, hu⟩ := val_fld_5684 ⟨0, core_arithmetic_exists_lem_758⟩ E h_step_hyp_57612
    exact le_trans dist_nonneg hu
  exact CoreArithmeticNs702.sum_le_lem_506 hT (Fintype.card_pos) h_eq_hyp_5400 h_step_hyp_29554 h_le_hyp_1836 ho' hx

end ArtinDedekindLSeries.CoreArithmeticNs2200
