module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureExistsPart7
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure686
public import Proofs.ConvexMeasure.CutOutInWeightLogProdLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs584ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs584ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs584CardZmodLe
public import Proofs.ConvexMeasure.ConvexMeasureNs584ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs584ConvexMeasureExistsPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsConvexMeasureExistsPred40 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e mvpolyPolyDef_184 S₁ h_step_hyp_30626 z : ℝ} {R₀ : ℕ} {Θ h_step_hyp_43606 US zc : ℝ} {q₂ : ℕ} [NeZero q₂],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ s : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626 → Real.log q ≤ z → 1 ≤ z →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) + C * Real.sqrt (convexMeasureDef_68 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * convexMeasureDef_276 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ S₁ → convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) ^ 2 * D ≤ mvpolyPolyDef_184 / 10 ^ 10 →
    ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ →
    zc ≤ Real.log q₂ → 4 ^ convexMeasureDef_68 β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₂ ((convexMeasureDef_86 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) →
      Le IsZmodZmodEqPred20 (convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)
        ((8 * δ₁ + C * ConvexMeasureNs1482.tendstoDef sc 8 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (convexMeasureDef_68 β r + 1) * o + C * h_step_hyp_30626 +
          C * (convexMeasureDef_68 β r + 1) * (e + Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))

theorem convex_measure_eq_lem_7196 : IsConvexMeasureExistsPred40 := by
  obtain ⟨coreArithmeticDef_1054, coreArithmeticDef_1114, hW⟩ := ConvexMeasureNs584.convex_measure_eq_lem_3094
  obtain ⟨artinGaloisDef_1328, CoreArithmeticNs2082, hL⟩ := ConvexMeasureNs584.matrix_linear_mem_lem_2650
  obtain ⟨h_le_hyp_6934, MatrixLinearFramesNs, hU⟩ := convex_measure_eq_lem_4178
  obtain ⟨c, hc₀, h_step_hyp_568⟩ := ConvexMeasureNs584.convex_measure_le_lem_508 (max 1 (max coreArithmeticDef_1054 (max artinGaloisDef_1328 h_le_hyp_6934)))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |coreArithmeticDef_1114| + |CoreArithmeticNs2082| + |MatrixLinearFramesNs| + 1 := ⟨_, rfl⟩
  have hKW : coreArithmeticDef_1114 ≤ K := by linarith [le_abs_self coreArithmeticDef_1114, abs_nonneg CoreArithmeticNs2082, abs_nonneg MatrixLinearFramesNs]
  have hKL : CoreArithmeticNs2082 ≤ K := by linarith [le_abs_self CoreArithmeticNs2082, abs_nonneg coreArithmeticDef_1114, abs_nonneg MatrixLinearFramesNs]
  have hKU : MatrixLinearFramesNs ≤ K := by linarith [le_abs_self MatrixLinearFramesNs, abs_nonneg CoreArithmeticNs2082, abs_nonneg coreArithmeticDef_1114]
  have hK1 : 1 ≤ K := by linarith [abs_nonneg MatrixLinearFramesNs, abs_nonneg CoreArithmeticNs2082, abs_nonneg coreArithmeticDef_1114]
  refine ⟨c, max CoreArithmeticNs2082 (8 * K), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e mvpolyPolyDef_184 S₁ h_step_hyp_30626 z R₀ Θ h_step_hyp_43606 US zc q₂ _
    hN hT s hq h_step_hyp_6192 h_eq_hyp_1778 hz matrix_linear_eq_lem_13028 hR₀ h_le_hyp_14616 hS₁ hD h_le_hyp_14146 deriv_card_coeff_prop_lem hq₂ h_step_hyp_17264 h_ideal_hyp_96 h_log_hyp_60 ζ hζ
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_42952 : coreArithmeticDef_1054 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc₀
  have prop_fld_2202 : artinGaloisDef_1328 ≤ c :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hcU : h_le_hyp_6934 ≤ c :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc₀
  obtain ⟨artinGaloisDef_686, q₁', R', h_le_hyp_8374, h_lt_hyp_2166, h_step_hyp_55750, h_step_hyp_37524, h_step_hyp_3978, h_le_hyp_5842, h_step_hyp_61356, h_le_hyp_7244, h_le_hyp_8144⟩ :=
    h_step_hyp_568 hN h_le_hyp_14146 (Nat.pos_of_ne_zero (NeZero.ne q₂)) hq₂ h_step_hyp_17264
  haveI : NeZero artinGaloisDef_686 := ⟨h_le_hyp_8374.ne'⟩
  haveI : NeZero q₁' := ⟨h_lt_hyp_2166.ne'⟩
  have h_step_hyp_32752 := h_le_hyp_14146.mono h_step_hyp_42952
  have h_step_hyp_21180 := h_le_hyp_14146.mono prop_fld_2202
  have h_eq_hyp_6836 := h_le_hyp_14146.mono hcU
  have h_step_hyp_53542 : ConvexMeasureNs326 h_le_hyp_6934 Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 :=
    { env := h_eq_hyp_6836.env, val_fld_5334 := h_eq_hyp_6836.val_fld_5334, core_arithmetic_le_lem_4808 := h_eq_hyp_6836.core_arithmetic_le_lem_4808, exp_le_of_log_lem_10 := h_eq_hyp_6836.exp_le_of_log_lem_10,
      prop_fld_358 := h_eq_hyp_6836.prop_fld_358, r_le := h_eq_hyp_6836.r_le, abelian_heights_eq_lem_2442 := h_eq_hyp_6836.abelian_heights_eq_lem_2442, prop_fld_536 := h_eq_hyp_6836.prop_fld_536,
      prop_fld_1306 := h_eq_hyp_6836.prop_fld_1306, log_le_fld_10 := h_eq_hyp_6836.log_le_fld_10, prop_fld_1702 := h_eq_hyp_6836.prop_fld_1702, combinatorics_graph_le_lem_2790 := h_eq_hyp_6836.combinatorics_graph_le_lem_2790,
      log_le_lem_208 := h_eq_hyp_6836.log_le_lem_208, val_fld_6110 := h_eq_hyp_6836.val_fld_6110, card_le := h_eq_hyp_6836.card_le, prop_fld_1886 := h_eq_hyp_6836.prop_fld_1886,
      prop_fld_1998 := le_rfl, prop_fld_2366 := le_rfl, prop_fld_1642 := le_rfl, convex_measure_le_lem_1218 := le_rfl, prop_fld_1696 := le_rfl }
  have h_lt_hyp_918 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have h_lt_hyp_2250 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr h_lt_hyp_2166
  have h_lt_hyp_1020 : (0 : ℝ) < artinGaloisDef_686 := Nat.cast_pos.mpr h_le_hyp_8374
  have h_le_hyp_2214 : (q₁' : ℝ) ≤ q₁ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)) h_le_hyp_5842
  have h_le_hyp_2766 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)) s.val_fld_4388
  have h_le_hyp_4654 : (q₁' : ℝ) ≤ q := le_trans h_le_hyp_2214 h_le_hyp_2766
  have h_le_hyp_10812 : (q₁' : ℝ) * sc.T ^ coreArithmeticDef_1054 ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822
      (le_trans (le_max_left _ _) (le_max_right _ _))) (Nat.cast_nonneg _)) h_le_hyp_5842
  have h_log_le_hyp_602 : zc ≤ Real.log q₁' := le_trans deriv_card_coeff_prop_lem (Real.log_le_log h_lt_hyp_918 h_step_hyp_61356)
  have h_log_hyp_32 : Real.log q₁' ≤ z := le_trans (Real.log_le_log h_lt_hyp_2250 h_le_hyp_4654) hz
  have h_log_le_hyp_864 : Real.log q₁' ≤ US := by
    have h1 := h_le_hyp_14146.log_le_fld_10
    have h2 := h_le_hyp_14146.combinatorics_graph_le_lem_2790
    have h3 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
    have h4 := Real.rpow_nonneg val_fld_2864.le (1 / 2000 : ℝ)
    linarith
  have h_step_hyp_33396 : ∀ x : ArtinGaloisNs1314 Φ β r,
      ∃ ζ' : ZmodLogZmodStruct w sc q₁' ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ' := fun x =>
    (h_le_hyp_14146.abelian_heights_eq_lem_2442 (convexMeasureDef_690 (β := β) h η k₀ x) (convex_measure_prop_lem_292 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).2 q₁' h_log_le_hyp_602 h_log_le_hyp_864
  choose h_step_hyp_54638 h_mem_hyp_1702 using h_step_hyp_33396
  by_cases prop_fld_1538 : Fintype.card (ArtinGaloisNs1314 Φ β r) = 0
  · haveI : IsEmpty (ArtinGaloisNs1314 Φ β r) := Fintype.card_eq_zero_iff.mp prop_fld_1538
    have hsub : ∀ a b : (∀ _x : ArtinGaloisNs1314 Φ β r, ZMod q'), a = b := fun a b => funext fun x => isEmptyElim x
    rw [prop_fld_1538, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    unfold Le
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X _ => ?_⟩
    have hA : (fun o => IsZmodZmodEqPred20 (A o) (X o)) = A := funext fun o => hsub _ _
    simp [hA]
  have h_le_hyp_9018 := hW hN s h_step_hyp_32752 hz h_le_hyp_10812 h_log_le_hyp_602 h_ideal_hyp_96 h_step_hyp_54638 h_mem_hyp_1702
  have h_le_hyp_10150 := hL (max CoreArithmeticNs2082 (8 * K)) (le_max_left _ _) hN hT s hq h_step_hyp_6192 h_eq_hyp_1778 hz matrix_linear_eq_lem_13028 hR₀ h_le_hyp_14616 hS₁ hD h_step_hyp_21180 h_step_hyp_37524
    h_step_hyp_3978 h_le_hyp_4654 h_ideal_hyp_96 h_log_hyp_60 h_le_hyp_7244 h_le_hyp_8144 h_step_hyp_54638 h_mem_hyp_1702 _ h_le_hyp_9018
  have hUle := hU hN h_step_hyp_53542 h_step_hyp_3978 h_step_hyp_55750 h_log_le_hyp_602 deriv_card_coeff_prop_lem h_log_hyp_32 h_le_hyp_7244 h_le_hyp_8144 h_step_hyp_54638 h_mem_hyp_1702 ζ hζ
  have hbij : ∀ d : (∀ _x : ArtinGaloisNs1314 Φ β r, ZMod q₂),
      Function.Bijective fun a : (∀ _x : ArtinGaloisNs1314 Φ β r, ZMod q') => IsZmodZmodEqPred20 a d := by
    intro d
    have hf : (fun a : (∀ _x : ArtinGaloisNs1314 Φ β r, ZMod q') => IsZmodZmodEqPred20 a d) =
        fun a => a + fun x => ((d x).val : ZMod q') := by
      funext a x
      rfl
    rw [hf]
    exact (Equiv.addRight _).bijective
  have hM1 : (1 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr prop_fld_1538
  have h_step_hyp_39898 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_hyp_14146.env.prop_fld_500
  have h_ne_zero_hyp_2010 : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_le_hyp_8702 : (0 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) * sc.T ^ (-10 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg val_fld_2864.le _)
  have hτ1 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 :=
    calc (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)
        ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right h_step_hyp_39898 (Real.rpow_nonneg val_fld_2864.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + (-10)) := (Real.rpow_add val_fld_2864 _ _).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have hsum : (∑ _x : ArtinGaloisNs1314 Φ β r, (q₂ : ℝ) / artinGaloisDef_686) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) * sc.T ^ (-10 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [h_ne_zero_hyp_2010, div_le_iff₀ h_lt_hyp_1020, inv_mul_eq_div, le_div_iff₀ (pow_pos val_fld_2864 10)]
    exact h_step_hyp_55750
  have hs := ConvexMeasureNs584.card_sum_zmod_ne_lem (σ := ArtinGaloisNs1314 Φ β r) (Q := fun _ => q') (q := fun _ => artinGaloisDef_686) (p := fun _ => q₂)
  have hMod := convex_measure_prop_of_log_prod_lem (q' := q') hN.h_pos hN.prop_fld_2116 R₀ (artinGaloisDef_42 (β := β) s.y) h_log_hyp_60
  have hτ : ((Finset.univ.filter fun p : (∀ _x : ArtinGaloisNs1314 Φ β r, ZMod q') × (∀ _x : ArtinGaloisNs1314 Φ β r, ZMod artinGaloisDef_686) ×
        (∀ _x : ArtinGaloisNs1314 Φ β r, ZMod q₂) =>
        IsZmodZmodEqPred20 (IsZmodZmodEqPred20 p.1 p.2.2) p.2.1 ≠ IsZmodZmodEqPred20 p.1 (IsZmodZmodEqPred20 p.2.1 p.2.2)).card : ℝ) ≤
      ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)) *
        (Fintype.card (∀ _x : ArtinGaloisNs1314 Φ β r, ZMod q') * Fintype.card (∀ _x : ArtinGaloisNs1314 Φ β r, ZMod artinGaloisDef_686) *
          Fintype.card (∀ _x : ArtinGaloisNs1314 Φ β r, ZMod q₂)) := by
    have h' := le_trans hs (mul_le_mul_of_nonneg_right hsum (by positivity))
    first
    | exact h'
    | (convert h' using 3 <;> simp)
  have hch := PolynomialRingsNs52.convex_measure_prop_of_bij_card_lem_2 (h_step_hyp_41292 := IsZmodZmodEqPred20) (τ := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ))
    h_le_hyp_10150 hUle hbij h_le_hyp_8702 hτ1 (by
      convert hτ using 3 <;>
        first
        | exact Finset.filter_congr_decidable _ _ _
        | exact Fintype.card_congr' rfl
        | (congr; done)
        | simp) hMod
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hch ?_
  have h_eq_hyp_1070 : sc.T ≤ h := le_trans (le_self_pow₀ val_fld_5822 (by omega)) h_le_hyp_14146.env.polynomial_rings_le_lem_1844
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by
    have : 1 ≤ convexMeasureDef_276 β r := by
      unfold convexMeasureDef_276
      have := hN.prop_fld_2116
      omega
    exact_mod_cast this
  have h_step_hyp_35408 : sc.T ≤ convexMeasureDef_756 h * convexMeasureDef_276 β r := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_10326 (le_trans val_fld_2864.le h_eq_hyp_1070)
    unfold convexMeasureDef_756
    linarith
  have h_step_hyp_47216 := ConvexMeasureNs584.convex_measure_le_lem_1722 hT hM1 h_step_hyp_39898 h_step_hyp_35408
  set m := Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) with hm
  have hm1 : 1 ≤ m := by
    rw [hm, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  set a := ConvexMeasureNs1482.tendstoDef sc 8 with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg val_fld_2864.le _
  have polynomial_rings_eq_lem_496 : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.val_fld_6058.le (Real.sqrt_nonneg _)
  have h_le_hyp_1724 : 0 ≤ Real.sqrt (convexMeasureDef_68 β r + 1) * o := mul_nonneg (Real.sqrt_nonneg _) h_le_hyp_14146.prop_fld_1642
  have core_arithmetic_exists_lem_828 : 0 ≤ h_step_hyp_30626 := le_trans (by have := h_eq_hyp_1778.prop_fld_2148; positivity) h_eq_hyp_1778.prop_fld_1112
  have core_arithmetic_eq_zero_lem_46 : 0 ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * (e + Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S) :=
    mul_nonneg (by positivity) (add_nonneg h_le_hyp_14146.convex_measure_le_lem_1218 (mul_nonneg h_le_hyp_14146.prop_fld_1696 (Real.sqrt_nonneg _)))
  have hδ₁ : 0 ≤ δ₁ * m := mul_nonneg h_le_hyp_14146.prop_fld_2366 (by linarith)
  have artinGaloisDef_970 : 0 ≤ a * m := mul_nonneg ha0 (by linarith)
  have matrix_linear_le_lem_412 : 0 ≤ η * Real.sqrt (r * Θ) * m := mul_nonneg polynomial_rings_eq_lem_496 (by linarith)
  have h_mem_hyp_1224 : 0 ≤ Real.sqrt (convexMeasureDef_68 β r + 1) * o * m := mul_nonneg h_le_hyp_1724 (by linarith)
  have coreArithmeticDef_2268 : 0 ≤ h_step_hyp_30626 * m := mul_nonneg core_arithmetic_exists_lem_828 (by linarith)
  have artinGaloisDef_74 : 0 ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * (e + Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S) * m := mul_nonneg core_arithmetic_eq_zero_lem_46 (by linarith)
  have h_step_hyp_4288 : 8 * K ≤ max CoreArithmeticNs2082 (8 * K) := le_max_right _ _
  have hX : ∀ X Y t : ℝ, X ≤ Y → 0 ≤ t → X * t ≤ Y * t := fun X Y t h ht => mul_le_mul_of_nonneg_right h ht
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : a ≤ a * m := le_mul_of_one_le_right ha0 hm1
  linarith [hX _ _ _ hKW artinGaloisDef_970, hX _ _ _ hKW artinGaloisDef_74, hX _ _ _ hKL artinGaloisDef_970, hX _ _ _ hKL h_mem_hyp_1224, hX _ _ _ hKL coreArithmeticDef_2268,
    hX _ _ _ hKL artinGaloisDef_74, hX _ _ _ hKU artinGaloisDef_970, hX _ _ _ hKU matrix_linear_le_lem_412, hX _ _ _ h_step_hyp_4288 artinGaloisDef_970, hX _ _ _ h_step_hyp_4288 matrix_linear_le_lem_412, hX _ _ _ h_step_hyp_4288 h_mem_hyp_1224,
    hX _ _ _ h_step_hyp_4288 coreArithmeticDef_2268, hX _ _ _ h_step_hyp_4288 artinGaloisDef_74, hX _ _ _ hK1 artinGaloisDef_970, hX _ _ _ hK1 matrix_linear_le_lem_412, hX _ _ _ hK1 h_mem_hyp_1224, hX _ _ _ hK1 coreArithmeticDef_2268,
    hX _ _ _ hK1 artinGaloisDef_74]

end ArtinDedekindLSeries.CutOutInWeight
