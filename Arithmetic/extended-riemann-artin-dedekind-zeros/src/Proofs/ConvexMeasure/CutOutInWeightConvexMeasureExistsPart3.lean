module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureExistsPart6
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure686
public import Proofs.ConvexMeasure.ConvexMeasureNs440ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs440CombinatoricsGraph970
public import Proofs.ConvexMeasure.ConvexMeasureNs440SumLe340
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureLog
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482CardZmodEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure578
public import Proofs.CoreArithmetic.ConvexMeasureNs440CoreArithmeticLt
public import Proofs.ConvexMeasure.ConvexMeasureNs958ConvexMeasureZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1956ConvexMeasureLe
public import Proofs.ConvexMeasure.CutOutInWeightLogProdLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376
public import Proofs.CombinatoricsGraph.CutOutInWeightCombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticNs548CoreArithmeticLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def IsConvexMeasureExistsPred30 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e mvpolyPolyDef_184 S₁ h_step_hyp_30626 z : ℝ} {R₀ : ℕ} {Θ h_step_hyp_43606 US zc : ℝ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ s : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626 → Real.log q ≤ z → 1 ≤ z →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) + C * Real.sqrt (convexMeasureDef_68 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * convexMeasureDef_276 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ S₁ → convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) ^ 2 * D ≤ mvpolyPolyDef_184 / 10 ^ 10 →
    ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun x : ArtinGaloisNs1314 Φ β r => (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).convex_measure_eq_lem_2594 h η)
      (convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)) lo (U - C * Real.log sc.T - 2 * convexMeasureDef_68 β r)
      (δ + C * ConvexMeasureNs1482.tendstoDef sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (convexMeasureDef_68 β r + 1) * o + C * h_step_hyp_30626)

theorem convex_measure_eq_lem_5716 : IsConvexMeasureExistsPred30 := by
  obtain ⟨artinGaloisDef_324, h_step_hyp_2762, hI⟩ := convex_measure_eq_lem_2466
  obtain ⟨matrixDef_284, h_le_hyp_1140⟩ := ConvexMeasureNs440.convex_measure_prop_of_log_lem
  obtain ⟨C1, h_lt_hyp_1034, h_step_hyp_56674⟩ := ConvexMeasureNs440.log_sqrt_card_le_lem_12
  refine ⟨artinGaloisDef_324 + matrixDef_284 + 4000, 100 + 10 * |h_step_hyp_2762| + 20 * C1, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e mvpolyPolyDef_184 S₁ h_step_hyp_30626 z R₀ Θ h_step_hyp_43606 US zc
    hN hT s h_step_hyp_62604 h_step_hyp_6192 h_eq_hyp_1778 hqz hz hR₀ h_le_hyp_14616 hS₁ hD h_le_hyp_14146 hU
  unfold ConvexMeasureNs1482.ArtinGaloisMemNs2
  intro Q _ hQq h_step_hyp_20778 J
  rcases isEmpty_or_nonempty (ArtinGaloisNs1314 Φ β r) with hE | hNe
  · refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (ConvexMeasureNs958.convex_measure_prop_of_zmod_lem_238 _ _) ?_
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
  obtain ⟨x₀⟩ := hNe
  have env := h_le_hyp_14146.env
  have h_step_hyp_48100 : (100 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := h_step_hyp_48100.trans hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  clear h_step_hyp_48100
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_le_hyp_15452 : 4000 ≤ artinGaloisDef_324 + matrixDef_284 + 4000 := by omega
  have h_step_hyp_60522 := abs_nonneg h_step_hyp_2762
  have h_step_hyp_9764 : h_step_hyp_2762 ≤ 100 + 10 * |h_step_hyp_2762| + 20 * C1 := by have := le_abs_self h_step_hyp_2762; linarith
  have h_abs_le_hyp_164 : C1 ≤ 100 + 10 * |h_step_hyp_2762| + 20 * C1 := by linarith
  have h_le_hyp_9218 : (20 : ℝ) ≤ 100 + 10 * |h_step_hyp_2762| + 20 * C1 := by linarith
  have hr1 : 1 ≤ r := hN.prop_fld_2116
  have hrr' : r ≤ convexMeasureDef_68 β r := by
    have hβ := hN.val_fld_5168
    have hβ' := hN.prop_fld_1198
    have hle : (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]
      have h1 : (r : ℝ) * β ≤ r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (Nat.cast_nonneg r)
      have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    have := hle.trans (Nat.le_ceil _)
    unfold convexMeasureDef_68
    exact_mod_cast this
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by
    have : (1 : ℝ) ≤ convexMeasureDef_68 β r := by exact_mod_cast (hr1.trans hrr')
    exact this.trans h_le_hyp_14146.val_fld_5334
  have prop_fld_1586 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans env.prop_fld_1010
  have h_le_hyp_1860 : (convexMeasureDef_276 β r : ℝ) ≤ 3 * Θ := by
    unfold convexMeasureDef_276
    push_cast
    have h1 : (convexMeasureDef_68 β r : ℝ) ≤ Θ := h_le_hyp_14146.val_fld_5334
    have h2 : (r : ℝ) ≤ convexMeasureDef_68 β r := by exact_mod_cast hrr'
    linarith
  have h_le_hyp_11236 : 3 * Θ ≤ sc.T := by
    rcases le_or_gt Θ 3 with h3 | h3
    · linarith only [h3, h_le_hyp_13692]
    · nlinarith only [h3, prop_fld_1586]
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by
    have : 1 ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
    exact_mod_cast this
  have h_le_hyp_2102 : (convexMeasureDef_68 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have : (convexMeasureDef_68 β r : ℝ) + 2 * r = convexMeasureDef_276 β r := by unfold convexMeasureDef_276; push_cast; ring
    push_cast
    linarith
  have h_eq_hyp_1070 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans env.polynomial_rings_le_lem_1844
  have infPlaceFinPlaceDiscrDef : 0 < h := hN.h_pos
  have h_card_lt_hyp_24 : 0 < convexMeasureDef_756 h * convexMeasureDef_276 β r := by unfold convexMeasureDef_756; positivity
  have h_mem_hyp_2864 : sc.T ^ 2 ≤ convexMeasureDef_756 h * convexMeasureDef_276 β r := by
    unfold convexMeasureDef_756
    nlinarith only [h_eq_hyp_1070, mul_le_mul_of_nonneg_left h_le_hyp_10326 infPlaceFinPlaceDiscrDef.le, infPlaceFinPlaceDiscrDef]
  have h_step_hyp_35408 : sc.T ≤ convexMeasureDef_756 h * convexMeasureDef_276 β r := by nlinarith only [h_mem_hyp_2864, val_fld_5822]
  have h_sum_hyp_8 : ∀ k, 0 ≤ ConvexMeasureNs1482.tendstoDef sc k := fun k => by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have hcard : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (convexMeasureDef_68 β r + 1)), Fintype.card_fin]
    push_cast
    ring
  have h_le_hyp_13774 : (1 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt h_le_hyp_13774
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) =
      Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h_step_hyp_42952 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_le_hyp_14146.card_le.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have h_le_hyp_6554 : 0 ≤ U := by
    have := h_le_hyp_14146.combinatorics_graph_le_lem_2790
    have : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hUS : U ≤ US := by have := h_le_hyp_14146.log_le_fld_10; linarith
  have h_le_hyp_6522 : h_step_hyp_43606 ≤ lo := h_le_hyp_14146.prop_fld_536
  obtain ⟨wittSubspaceDef_836, -, hxm⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨x₀, Finset.mem_univ _⟩ Q
  have h_le_hyp_2852 : ∀ x, Q x ≤ Finset.univ.sup Q := fun x => Finset.le_sup (Finset.mem_univ x)
  have hM1 : 1 ≤ Finset.univ.sup Q := (Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q x₀))).trans (h_le_hyp_2852 x₀)
  have h_log_hyp_104 : Real.log (Finset.univ.sup Q : ℕ) ≤ U - 20 * Real.log sc.T - 2 * convexMeasureDef_68 β r := by
    rw [hxm]
    have := (h_step_hyp_20778 wittSubspaceDef_836).2
    linarith only [this, mul_nonneg (sub_nonneg.2 h_le_hyp_9218) h_log_height_hyp_12]
  obtain ⟨Q₀, MatrixLinearNs900, h_ne_zero_hyp_1296, h_lt_hyp_432, h_le_hyp_1214, h_step_hyp_41862, h_step_hyp_50066, h_step_hyp_16130, h_step_hyp_58926⟩ :=
    ConvexMeasureNs440.convex_measure_exists_of_log_lem h_le_hyp_15452 hN h_le_hyp_14146 hqz hz hM1 h_log_hyp_104
  have : NeZero Q₀ := ⟨h_ne_zero_hyp_1296.ne'⟩
  have : NeZero MatrixLinearNs900 := ⟨h_lt_hyp_432.ne'⟩
  have val_fld_1524 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
  have h_le_hyp_13204 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_ne_zero_hyp_1986 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_step_hyp_8144 : ∀ x, (0 : ℝ) < Q x := fun x => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q x))
  have h_step_hyp_8022 : ∀ x, (Q x : ℝ) * sc.T ^ 4 ≤ Q₀ := fun x =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_2852 x) (by positivity)).trans h_le_hyp_1214
  have h_le_hyp_12938 : ∀ x, (q' : ℝ) * sc.T ^ 4 ≤ Q x := fun x =>
    (mul_le_mul_of_nonneg_left h_le_hyp_13204 h_ne_zero_hyp_1986.le).trans (hQq x)
  have h_step_hyp_158 : ∀ x, (Q x : ℝ) ≤ Q₀ := fun x => by nlinarith only [h_step_hyp_8022 x, h_step_hyp_8144 x, val_fld_1524]
  have h_le_hyp_1156 : (q' : ℝ) * sc.T ^ 4 ≤ Q₀ := (h_le_hyp_12938 x₀).trans (h_step_hyp_158 x₀)
  have hfac : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 := by
    have h4 : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r := one_le_pow₀ (by norm_num)
    have hr : (1 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ _)]
    have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have h_le_hyp_6364 : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le h4 hr
    exact one_le_mul_of_one_le_of_one_le h_le_hyp_6364 h_ne_zero_hyp_2010
  have h_lt_hyp_814 : (0 : ℝ) < Q₀ := by exact_mod_cast h_ne_zero_hyp_1296
  have h_le_hyp_13954 : (Q₀ : ℝ) ≤ MatrixLinearNs900 := by nlinarith only [h_step_hyp_50066, hfac, h_lt_hyp_814]
  have h_log_le_hyp_1158 : lo ≤ Real.log Q₀ := (h_step_hyp_20778 x₀).1.trans (Real.log_le_log (h_step_hyp_8144 x₀) (h_step_hyp_158 x₀))
  have h_log_le_hyp_576 : Real.log Q₀ ≤ Real.log MatrixLinearNs900 := Real.log_le_log h_lt_hyp_814 h_le_hyp_13954
  have h_log_le_hyp_1162 : lo ≤ Real.log MatrixLinearNs900 := h_log_le_hyp_1158.trans h_log_le_hyp_576
  have h_log_le_hyp_1146 : 0 ≤ Real.log Q₀ := Real.log_nonneg (by exact_mod_cast h_ne_zero_hyp_1296)
  have h_log_le_hyp_186 : 0 ≤ Real.log MatrixLinearNs900 := h_log_le_hyp_1146.trans h_log_le_hyp_576
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ N : ℕ, Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (N : ℝ)) =
      Fintype.card (ArtinGaloisNs1314 Φ β r) * Real.log N := by
    intro N
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have h_sum_le_hyp_100 : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ)) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [mvpoly_poly_tot_deg_le_lem_206]
    calc (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * Real.log MatrixLinearNs900
        ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul h_le_hyp_14146.card_le (h_step_hyp_58926.trans hUT) h_log_le_hyp_186 (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add val_fld_2864 _ _).symm
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_log_hyp_414 : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (Q₀ : ℝ)) + Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [mvpoly_poly_tot_deg_le_lem_206, mvpoly_poly_tot_deg_le_lem_206]
    have h2 : Real.log Q₀ + Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    calc (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * Real.log Q₀ + Fintype.card (ArtinGaloisNs1314 Φ β r) * Real.log MatrixLinearNs900
        = (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * (Real.log Q₀ + Real.log MatrixLinearNs900) := by ring
      _ ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul h_le_hyp_14146.card_le h2 (by linarith) (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add val_fld_2864 _ _).symm
      _ ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_card_le_hyp_322 : (3 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := by
    refine le_trans ?_ h_step_hyp_62604
    have complex_analytic_lt_lem_12 : (3 : ℝ) ^ convexMeasureDef_68 β r ≤ 4 ^ convexMeasureDef_68 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by positivity
    calc (3 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4
        ≤ 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right complex_analytic_lt_lem_12 hr0) h_ne_zero_hyp_1986.le) h_le_hyp_13204
            (by positivity) (by positivity)
      _ = 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * q' := by ring
  have h_step_hyp_26222 : ∀ α, (h_step_hyp_58240 α).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := fun α =>
    ConvexMeasureNs958.convex_measure_prop_lem_1010 hr1 (CombinatoricsGraphNs682.combinatorics_graph_lt_lem_720 hN _) (s.prop_fld_1368 α) (s.prop_fld_376 α)
  let prop_fld_1008 : ∀ α, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η) := fun α =>
    Classical.choice ((h_le_hyp_14146.abelian_heights_eq_lem_2442 (h_step_hyp_58240 α) (h_step_hyp_26222 α)).1 MatrixLinearNs900 (h_le_hyp_6522.trans h_log_le_hyp_1162) (h_step_hyp_58926.trans hUS))
  let J₀ : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc Q₀ ((convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).convex_measure_eq_lem_2594 h η) := fun x =>
    Classical.choice ((h_le_hyp_14146.abelian_heights_eq_lem_2442 _ (convex_measure_prop_lem_686 hN (h_step_hyp_26222 x.1) (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₀
      (h_le_hyp_6522.trans h_log_le_hyp_1158) ((h_log_le_hyp_576.trans h_step_hyp_58926).trans hUS))
  have prop_fld_1244 : 0 ≤ δ := h_le_hyp_14146.prop_fld_1998
  have hA := s.abv (fun _ => MatrixLinearNs900) (fun _ => h_step_hyp_16130) (fun _ => ⟨h_log_le_hyp_1162, h_step_hyp_58926⟩) prop_fld_1008
  have hW := ConvexMeasureNs1956.convex_measure_prop_lem_442 (β := β) (mul_nonneg prop_fld_1244 (Real.sqrt_nonneg _)) hA
  have h_eq_hyp_3024 := PolynomialRingsNs52.convex_measure_eq_lem_1682 hW (convexMeasureDef_276 β r : ℝ≥0)
  have hMod := ConvexMeasureNs440.convex_measure_prop_of_log_card_lem_4 (S := sc.T ^ (1 / 2 : ℝ)) hT prop_fld_1008 h_step_hyp_42952 (h_step_hyp_58926.trans hUT)
    (by rw [← mvpoly_poly_tot_deg_le_lem_206]; exact h_sum_le_hyp_100)
  have h_eq_hyp_6324 := PolynomialRingsNs52.convex_measure_prop_lem_350 (convexMeasureDef_276 β r : ℝ≥0) hMod
  have h_step_hyp_4362 : ∀ i : Fin 3, Le IsZmodZmodEqPred20
      (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) Q₀ (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (prop_fld_1008 α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) s.y))
      (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) +
        ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) +
        8 * artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) + ConvexMeasureNs1482.tendstoDef sc 5) := by
    intro i
    have core_arithmetic_eq_lem_15176 : ∀ u : ℤ, some (primeDef_168 i) = some u → |u| ≤ 2 := by
      intro u hu
      rw [Option.some.injEq] at hu
      subst hu
      fin_cases i <;> simp [primeDef_168]
    have hE := CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_24 (Φ := Φ × Fin (r + 1)) (r := convexMeasureDef_68 β r) (Q := fun _ => MatrixLinearNs900)
      (q := fun _ => q) (Q' := fun _ => Q₀) (q' := fun _ => q') hT (some (primeDef_168 i)) core_arithmetic_eq_lem_15176 (2 * r : ℝ≥0)
      h_le_hyp_2102 _ _ h_eq_hyp_3024 h_eq_hyp_6324 h_sum_le_hyp_100 (fun _ => h_le_hyp_1156) (fun _ _ => h_card_le_hyp_322) h_log_hyp_414 h_step_hyp_42952
    have h2 := PolynomialRingsNs52.convex_measure_eq_lem_1682 hE ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
    refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h2 ?_
    rw [NNReal.coe_inv]
    have hx : (0 : ℝ) < ((convexMeasureDef_276 β r : ℝ≥0) : ℝ) := by push_cast; linarith
    have hx1 : (1 : ℝ) ≤ ((convexMeasureDef_276 β r : ℝ≥0) : ℝ) := by push_cast; exact h_le_hyp_10326
    generalize ((convexMeasureDef_276 β r : ℝ≥0) : ℝ) = X at hx hx1 ⊢
    have h_mem_hyp_3608 : X ≠ 0 := hx.ne'
    rw [mul_add, mul_add, mul_add, inv_mul_cancel_left₀ h_mem_hyp_3608, inv_mul_cancel_left₀ h_mem_hyp_3608, mul_assoc X 8,
      inv_mul_cancel_left₀ h_mem_hyp_3608]
    have : X⁻¹ * ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
      calc X⁻¹ * ConvexMeasureNs1482.tendstoDef sc 5 ≤ 1 * ConvexMeasureNs1482.tendstoDef sc 5 :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hx1) (h_sum_hyp_8 5)
        _ = ConvexMeasureNs1482.tendstoDef sc 5 := one_mul _
    linarith
  have h_lt_hyp_462 : 0 < Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) := Real.toNNReal_pos.mpr h_card_lt_hyp_24
  have matrix_linear_mem_lem_1702 : ((Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ≥0) : ℝ) = convexMeasureDef_756 h * convexMeasureDef_276 β r :=
    Real.coe_toNNReal _ h_card_lt_hyp_24.le
  obtain ⟨R₀', h_le_hyp_8592⟩ : ∃ n : ℕ, n = ⌈convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2⌉₊ + 2 := ⟨_, rfl⟩
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
  have h_le_hyp_4442 : convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [h_le_hyp_8592]
    push_cast
    linarith [Nat.le_ceil (convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2)]
  have h_le_hyp_14846 : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [h_le_hyp_8592]
    push_cast
    have hc := Nat.ceil_lt_add_one (mul_nonneg h_card_lt_hyp_24.le h_ne_zero_hyp_1506)
    have h_le_hyp_4734 : 1 ≤ h * sc.T := by nlinarith only [h_eq_hyp_1070, val_fld_5822]
    have hG : (h * sc.T) ^ 2 ≤ sc.G := (pow_le_pow_right₀ h_le_hyp_4734 (by omega)).trans env.prop_fld_2206
    have val_fld_2938 : 1 ≤ sc.G := by nlinarith only [hG, h_le_hyp_4734]
    have h_step_hyp_53030 : convexMeasureDef_756 h * convexMeasureDef_276 β r ≤ 7 / 5 * (h * sc.T) := by
      unfold convexMeasureDef_756
      linarith only [mul_le_mul_of_nonneg_left (h_le_hyp_1860.trans h_le_hyp_11236) infPlaceFinPlaceDiscrDef.le]
    have h_step_hyp_26376 : sc.T ≤ h * sc.T := by nlinarith only [h_eq_hyp_1070, val_fld_5822]
    have hx : 100 ≤ h * sc.T := le_trans h_le_hyp_13692 h_step_hyp_26376
    have hx2 : 100 * (h * sc.T) ≤ (h * sc.T) ^ 2 := by nlinarith only [hx]
    have h_step_hyp_40434 : sc.G ≤ sc.G ^ 2 := by nlinarith only [val_fld_2938]
    have h3 : convexMeasureDef_756 h * convexMeasureDef_276 β r + 3 ≤ sc.G ^ 2 := by linarith only [h_step_hyp_53030, hG, h_step_hyp_40434, hx2, hx]
    have h4 := mul_le_mul_of_nonneg_right h3 h_ne_zero_hyp_1506
    have val_fld_4718 : 1 ≤ sc.G ^ 2 := le_trans val_fld_2938 h_step_hyp_40434
    linarith only [hc, h4, val_fld_4718]
  have h_le_hyp_1724 : 0 ≤ o := h_le_hyp_14146.prop_fld_1642
  have h_le_hyp_14406 : 0 ≤ h_step_hyp_30626 := by
    have h1 := h_eq_hyp_1778.prop_fld_1112
    have h2 : 0 < 1 / S₁ := one_div_pos.2 (lt_of_lt_of_le (by norm_num) h_eq_hyp_1778.prop_fld_2148)
    linarith
  have h_le_hyp_13462 : ConvexMeasureNs1482.tendstoDef sc 6 ≤ ConvexMeasureNs1482.tendstoDef sc 6 + C1 * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * o + h_step_hyp_30626) := by
    have : 0 ≤ C1 * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * o + h_step_hyp_30626) := by positivity
    linarith
  have h_step_hyp_37302 : C1 * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * o + h_step_hyp_30626) ≤
      ConvexMeasureNs1482.tendstoDef sc 6 + C1 * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * o + h_step_hyp_30626) := by
    linarith [h_sum_hyp_8 6]
  have h_step_hyp_48338 : ConvexMeasureNs326 matrixDef_284 Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 :=
    ConvexMeasureNs326.mono (by omega) (ConvexMeasureNs958.convex_measure_prop_lem_570 h_le_hyp_14146)
  have h_step_hyp_35190 : ConvexMeasureNs326 artinGaloisDef_324 Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 :=
    ConvexMeasureNs326.mono (by omega) (ConvexMeasureNs958.convex_measure_prop_lem_570 h_le_hyp_14146)
  have h_eq_hyp_2082 := h_le_hyp_1140 hN h_step_hyp_48338 (h_step_hyp_58926.trans hUS) ((h_log_le_hyp_576.trans h_step_hyp_58926).trans hUS) prop_fld_1008
  have h_step_hyp_44860 : ∀ i : Fin 3, WittSubspaceNs982
      (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) Q₀ (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (prop_fld_1008 α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      ((R₀' : ℝ) / ((Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ≥0) : ℝ))
      (ConvexMeasureNs1482.tendstoDef sc 6 + C1 * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * o + h_step_hyp_30626)) := by
    intro i
    refine ConvexMeasureNs958.convex_measure_prop_lem_1114 (ConvexMeasureNs2154.convex_measure_prop_lem_376 (h_eq_hyp_2082 i) ?_) h_le_hyp_13462
    rw [matrix_linear_mem_lem_1702, le_div_iff₀ h_card_lt_hyp_24]
    linarith
  have h_lt_hyp_894 : (0 : ℝ) ≤ convexMeasureDef_276 β r := by positivity
  have hr0 : (0 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by positivity
  have h_le_hyp_9340 : C1 * convexMeasureDef_276 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
      (convexMeasureDef_68 β r + 1) ≤ S₁ := by
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hS₁ ⊢
    have hS0 : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) h_eq_hyp_1778.prop_fld_2148
    rcases le_or_gt 0 X with hX | hX
    · have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_abs_le_hyp_164 h_lt_hyp_894) hX) hr0
      linarith
    · have hp : 0 ≤ C1 * convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, hS0]
  have h_step_hyp_4348 := h_step_hyp_56674 (q' := q') s.y hN h_eq_hyp_1778 s.rat hqz hz h_le_hyp_9340 hD
  have h_step_hyp_5406 : ∀ i : Fin 3, WittSubspaceNs982 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) s.y))
      ((R₀ : ℝ) / ((Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ≥0) : ℝ))
      (ConvexMeasureNs1482.tendstoDef sc 6 + C1 * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * o + h_step_hyp_30626)) := by
    intro i
    refine ConvexMeasureNs958.convex_measure_prop_lem_1114 (ConvexMeasureNs2154.convex_measure_prop_lem_376 (CoreArithmeticNs2200.convex_measure_prop_lem_578 (h_step_hyp_4348 i)) ?_) h_step_hyp_37302
    rw [matrix_linear_mem_lem_1702, le_div_iff₀ h_card_lt_hyp_24]
    have h_prod_mem_hyp_4 : 0 ≤ (100 + 10 * |h_step_hyp_2762| + 20 * C1) * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (o + 1) := by positivity
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hR₀ ⊢
    rcases le_or_gt 0 X with hX | hX
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_abs_le_hyp_164 hX) hr0
      have h2 := mul_le_mul_of_nonneg_left
        (show C1 * X * (convexMeasureDef_68 β r + 1) ≤ (100 + 10 * |h_step_hyp_2762| + 20 * C1) * X * (convexMeasureDef_68 β r + 1) +
          (100 + 10 * |h_step_hyp_2762| + 20 * C1) * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (o + 1) by linarith) h_card_lt_hyp_24.le
      linarith only [h2, hR₀]
    · have hp : 0 ≤ C1 * (convexMeasureDef_68 β r + 1) * (convexMeasureDef_756 h * convexMeasureDef_276 β r) := by positivity
      have h0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, h0]
  have h_mem_hyp_2010 := PolynomialRingsNs52.convex_measure_prop_of_inj_lem_18 inj_eq_lem_68 log_prod_le_lem_4 (by norm_num) h_lt_hyp_462 (R := R₀') (R' := R₀)
    (ξ := fun i => convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) Q₀ (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (prop_fld_1008 α).toArtinGaloisNs814.toConvexMeasureNs1988)))
    (y := fun i => convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) s.y)) h_step_hyp_4362 h_step_hyp_44860 h_step_hyp_5406
  have h_le_hyp_6806 : sc.T ^ h_step_hyp_2762 ≤ (Q₀ : ℝ) := by
    have h1 : sc.T ^ h_step_hyp_2762 ≤ sc.T ^ (100 + 10 * |h_step_hyp_2762| + 20 * C1) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 h_step_hyp_9764
    have h2 : (q' : ℝ) ≤ Q x₀ := by nlinarith only [h_le_hyp_12938 x₀, val_fld_1524, h_ne_zero_hyp_1986]
    linarith [h_step_hyp_158 x₀]
  have h_eq_hyp_9768 := hI (Q := MatrixLinearNs900) (Q' := Q₀) (R₀ := R₀') hN h_step_hyp_35190 s.prop_fld_1368 s.prop_fld_376 s.prop_fld_1660 s.prop_fld_1416
    h_step_hyp_50066 h_le_hyp_6806 (h_le_hyp_6522.trans h_log_le_hyp_1162) (h_step_hyp_58926.trans hUS) h_step_hyp_41862 (by linarith) h_le_hyp_4442 h_le_hyp_14846 prop_fld_1008 J₀
  have hL := PolynomialRingsNs52.convex_measure_prop_lem_472 h_mem_hyp_2010 h_eq_hyp_9768
  have hκ : artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 7 := by
    have h1 := ArtinDedekindLSeries.CoreArithmeticNs32.CoreArithmeticNs548.core_arithmetic_le_lem_1436 val_fld_5822
    have h2 : sc.T ^ (-(9 / 8) : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
      unfold ConvexMeasureNs1482.tendstoDef
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    linarith
  have hu : 100 / ((Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ≥0) : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
    rw [matrix_linear_mem_lem_1702]
    refine le_trans ?_ (ConvexMeasureNs958.convex_measure_le_lem_1244 val_fld_5822)
    rw [div_le_iff₀ h_card_lt_hyp_24, le_inv_mul_iff₀ val_fld_2864]
    nlinarith only [h_mem_hyp_2864, h_le_hyp_13692, val_fld_2864]
  have core_arithmetic_eq_lem_15176 : (convexMeasureDef_756 h * convexMeasureDef_276 β r)⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 7 :=
    (inv_anti₀ val_fld_2864 h_step_hyp_35408).trans (ConvexMeasureNs958.convex_measure_le_lem_1244 val_fld_5822)
  have h_ne_zero_hyp_1010 : 1 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) := hsq ▸ hs1
  have key := ConvexMeasureNs958.combinatorics_graph_prop_of_card_sum_lem_4 (h_step_hyp_2762 := h_step_hyp_2762) h_ne_zero_hyp_1010 prop_fld_1244 (h_sum_hyp_8 1) (ConvexMeasureNs958.matrix_linear_le_lem_866 val_fld_5822 (by norm_num))
    (h_sum_hyp_8 5) (ConvexMeasureNs958.matrix_linear_le_lem_866 val_fld_5822 (by norm_num)) (h_sum_hyp_8 6) (ConvexMeasureNs958.matrix_linear_le_lem_866 val_fld_5822 (by norm_num)) hκ hu
    (inv_nonneg.2 h_card_lt_hyp_24.le) core_arithmetic_eq_lem_15176 (mul_nonneg hN.val_fld_6058.le (Real.sqrt_nonneg (r * Θ)))
    (Real.sqrt_nonneg ((convexMeasureDef_68 β r : ℝ) + 1)) h_le_hyp_1724 h_le_hyp_14406 h_lt_hyp_1034.le
  have hL2 := PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hL (le_trans (le_of_eq (by rw [← hsq]; ring)) key)
  rw [hsq] at hL2
  have hfin := ConvexMeasureNs1482.computable_abs_le_lem hT h_step_hyp_42952 (convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)) (Q₀ := fun _ => Q₀) (Q := Q)
    (fun _ => (h_log_le_hyp_576.trans h_step_hyp_58926).trans hUT) J₀ hL2 h_le_hyp_12938 h_step_hyp_8022 J
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hfin (le_of_eq ?_)
  ring

end ArtinDedekindLSeries.CutOutInWeight
