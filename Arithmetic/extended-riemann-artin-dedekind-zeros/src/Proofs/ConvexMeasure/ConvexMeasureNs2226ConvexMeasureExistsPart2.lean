module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.ConvexMeasureNs146ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs146SumExists286
public import Proofs.ConvexMeasure.ConvexMeasureNs146ConvexMeasureExistsPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs146ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs146ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs146Split
public import Proofs.ConvexMeasure.ConvexMeasureNs146LogExistsPred46
public import Proofs.ConvexMeasure.ConvexMeasureNs146CoreArithmeticEq
public import Proofs.ConvexMeasure.ConvexMeasureNs146ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

def IsConvexMeasureExistsPred16 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q q₁ artinGaloisDef_686 : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero q₁] [NeZero artinGaloisDef_686],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 ≤ q₁ →
    sc.T ^ C * artinGaloisDef_686 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 → Real.log MatrixLinearNs900 + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log artinGaloisDef_686 → h_step_hyp_43606 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∀ ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₁ ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) →
        ∀ (v : Fin 3) (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686),
          MatrixLinearNs1134 (fun o => (B' o, Z o)) →
            norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ^ 2 - C * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ tensorLiouvilleDef_126 (((convex_measure_eq_lem_6218 (some (primeDef_168 v)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)).Y Z) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))

set_option maxHeartbeats 800000 in
theorem convex_measure_eq_lem_586 : IsConvexMeasureExistsPred16 := by
  obtain ⟨artinGaloisDef_1328, hL⟩ := ConvexMeasureNs146.convex_measure_le_lem_1294
  obtain ⟨cS, IsTendstoNeZeroPred2, hS⟩ := ConvexMeasureNs146.wittSubspaceDef_454
  obtain ⟨cN, MatrixLinearNs826, h_eq_hyp_1912⟩ := ConvexMeasureNs146.exp_norm_le_of_coeff_deg_lem
  obtain ⟨artinGaloisDef_92, CoreArithmeticNs2008, hB⟩ := ConvexMeasureNs146.polynomial_rings_prop_of_finrank_lem
  refine ⟨max (max artinGaloisDef_1328 cS) (max (max cN artinGaloisDef_92) 2000),
    max 10 (|MatrixLinearNs826| + 14 * Real.sqrt |CoreArithmeticNs2008| + 3 * Real.sqrt |CoreArithmeticNs2008| * |IsTendstoNeZeroPred2|), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q q₁ artinGaloisDef_686 _ _ _ _ hN hR h_le_hyp_8790 hq₁ hQ hY hl₁ hl₂ h_step_hyp_1076 h_step_hyp_59314 h_step_hyp_272 h_step_hyp_11946
    J ζ hζ v B' Z hU
  have h_step_hyp_21180 := hR.mono ((le_max_left artinGaloisDef_1328 cS).trans (le_max_left _ _))
  have hRS := hR.mono ((le_max_right artinGaloisDef_1328 cS).trans (le_max_left _ _))
  have h_mem_hyp_1210 := hR.mono ((le_max_left cN artinGaloisDef_92).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h_le_hyp_8554 := hR.mono ((le_max_right cN artinGaloisDef_92).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h_le_hyp_14224 : 2000 ≤ max (max artinGaloisDef_1328 cS) (max (max cN artinGaloisDef_92) 2000) := (le_max_right _ 2000).trans (le_max_right _ _)
  set K : ℝ := |MatrixLinearNs826| + 14 * Real.sqrt |CoreArithmeticNs2008| + 3 * Real.sqrt |CoreArithmeticNs2008| * |IsTendstoNeZeroPred2| with hK
  set M : ℝ := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) with h_step_hyp_22732
  have mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hR.env.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_step_hyp_39898 : M ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.prop_fld_500
  have prop_fld_1538 : 0 ≤ M := Nat.cast_nonneg _
  have hUS : US ≤ sc.T ^ (1 / 1000 : ℝ) := hR.prop_fld_1702
  have h_le_hyp_8220 : sc.T ^ 2 ≤ h :=
    le_trans (pow_le_pow_right₀ val_fld_5822 (le_trans (by norm_num) h_le_hyp_14224)) hR.env.polynomial_rings_le_lem_1844
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) h_le_hyp_8220
  have h_step_hyp_36492 : 0 ≤ Real.log h := Real.log_nonneg h_step_hyp_26740
  have hf : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ _)]))
      (one_le_pow₀ val_fld_5822)
  have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_lt_hyp_1020 : (0 : ℝ) < artinGaloisDef_686 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne artinGaloisDef_686)
  have h_le_hyp_11248 : (Q : ℝ) ≤ MatrixLinearNs900 := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) h_le_hyp_8790
  have h_log_le_hyp_1154 : Real.log MatrixLinearNs900 ≤ US := by linarith
  have h_le_hyp_7830 : Real.log Q ≤ US := (Real.log_le_log h_lt_hyp_742 h_le_hyp_11248).trans h_log_le_hyp_1154
  obtain ⟨Q₂, h_step_hyp_55798, Q₃, i₁, i₂, i₃, hQ₂, h_step_hyp_27704, h_step_hyp_25492, h_step_hyp_48192, h_lt_hyp_1814, h_log_le_hyp_348, h_step_hyp_29486, ⟨J₂⟩, ⟨tensorLiouvilleDef_34⟩⟩ :=
    hL hN h_step_hyp_21180 h_le_hyp_8790 hl₁ hl₂ h_step_hyp_11946
  obtain ⟨A, hAU⟩ := ConvexMeasureNs146.core_arithmetic_eq_lem_5888 (Q₂ := Q₂) B' Z hU
  have h_step_hyp_11076 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have h_lt_hyp_1906 : (0 : ℝ) < h_step_hyp_55798 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h_step_hyp_55798)
  have h_le_hyp_5098 : (Q₂ : ℝ) ≤ h_step_hyp_55798 := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) h_step_hyp_27704
  have h_log_le_hyp_942 : Real.log h_step_hyp_55798 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_le_hyp_956 : 0 ≤ Real.log h_step_hyp_55798 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne h_step_hyp_55798))
  have h_log_hyp_336 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log h_step_hyp_11076 h_le_hyp_5098).trans h_log_le_hyp_942
  have h_log_le_hyp_96 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_hyp_29486.trans hUS
  have h_le_hyp_14684 : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    calc (Q : ℝ) * sc.T ^ 4 = sc.T ^ 2 * sc.T ^ 2 * Q := by ring
      _ ≤ h * sc.T ^ 2 * Q := by gcongr
      _ ≤ Q₂ := hQ₂
  set C : ℝ := max 10 K with h_step_hyp_33144
  have h_eq_hyp_2366 : (10 : ℝ) ≤ C := le_max_left _ _
  have h_lt_hyp_1882 : (1 : ℝ) ≤ sc.T ^ C := Real.one_le_rpow val_fld_5822 (by linarith)
  have h_le_hyp_1844 : (artinGaloisDef_686 : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h_lt_hyp_1882) hQ
  have h_step_hyp_29554 : M ≤ sc.T ^ C := h_step_hyp_39898.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by linarith))
  have h_le_hyp_2990 : M * artinGaloisDef_686 ≤ Q := le_trans (mul_le_mul_of_nonneg_right h_step_hyp_29554 (Nat.cast_nonneg _)) hQ
  have h_le_hyp_4874 := ConvexMeasureNs146.val_le_lem_112 h_le_hyp_14224 hN hR
  have h_eq_hyp_2228 := ConvexMeasureNs146.convex_measure_prop_of_card_lem_22 mvpoly_poly_supp_mem_lem_114 hN.prop_fld_2116 h_le_hyp_4874 h_step_hyp_39898 J₂ tensorLiouvilleDef_34 ζ hζ h_step_hyp_48192 h_log_le_hyp_96 h_step_hyp_25492 h_log_le_hyp_942 h_log_hyp_336 hq₁
    h_le_hyp_14684 h_le_hyp_1844 h_le_hyp_2990 v A B' Z hAU
  have h_eq_hyp_9522 := hS hN hRS h_le_hyp_8790 h_step_hyp_27704 hY hQ₂ hl₁ h_log_le_hyp_1154 h_lt_hyp_1814 h_log_le_hyp_348 J J₂ v A B' Z hAU
  have h_step_hyp_12358 := h_eq_hyp_1912 hN h_mem_hyp_1210 h_le_hyp_8790 h_step_hyp_27704 hY hQ₂ hl₁ h_log_le_hyp_1154 h_lt_hyp_1814 h_log_le_hyp_348 J J₂ v A B' Z hAU
  have h_step_hyp_16512 := hB hN h_le_hyp_8554 h_step_hyp_27704 h_lt_hyp_1814 h_log_le_hyp_348 h_le_hyp_7830 h_step_hyp_1076 h_step_hyp_11946 J₂ ζ hζ v A B' Z hAU
  have hSp := ConvexMeasureNs146.split (convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988))
    (convex_measure_eq_lem_6218 (some (primeDef_168 v)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)) (convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
    A B' Z hAU
  have hC := ConvexMeasureNs146.convex_measure_le_lem_3704 _ _ _ _ le_rfl le_rfl hSp.1 hSp.2.1 hSp.2.2.1 hSp.2.2.2
  have matrix_linear_eq_lem_8308 := ConvexMeasureNs146.convex_measure_le_lem_1566 sc 5
  have hκ₁ : artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) (M * Real.log h_step_hyp_55798) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    refine ConvexMeasureNs146.convex_measure_le_lem_1804 mvpoly_poly_supp_mem_lem_114 (by positivity)
      (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)) (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add val_fld_2864]
      exact (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul h_step_hyp_39898 h_log_le_hyp_942 h_log_le_hyp_956 (by positivity)).trans e
  have hτ₂ : M * artinGaloisDef_686 / Q ≤ sc.T ^ (-2 : ℝ) := by
    rw [div_le_iff₀ h_lt_hyp_742]
    have e1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C := by
      rw [← Real.rpow_add val_fld_2864]; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by linarith)
    calc M * artinGaloisDef_686 ≤ sc.T ^ (1 / 1000 : ℝ) * artinGaloisDef_686 := mul_le_mul_of_nonneg_right h_step_hyp_39898 (Nat.cast_nonneg _)
      _ ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C * artinGaloisDef_686 := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg _)
      _ = sc.T ^ (-2 : ℝ) * (sc.T ^ C * artinGaloisDef_686) := by ring
      _ ≤ sc.T ^ (-2 : ℝ) * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hκ₂ : artinGaloisDef_72 (M * artinGaloisDef_686 / Q) (M * Real.log h_step_hyp_55798) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    refine ConvexMeasureNs146.convex_measure_le_lem_1804 mvpoly_poly_supp_mem_lem_114 (by positivity) hτ₂ (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add val_fld_2864]
      exact (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul h_step_hyp_39898 h_log_le_hyp_942 h_log_le_hyp_956 (by positivity)).trans e
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by
    have : 1 ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; have := hN.prop_fld_2116; omega
    exact_mod_cast this
  have h_step_hyp_12360 : ConvexMeasureNs1482.tendstoDef sc 5 / (convexMeasureDef_276 β r : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := div_le_self matrix_linear_eq_lem_8308 h_le_hyp_10326
  have h_le_hyp_2036 : ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M ≤ ConvexMeasureNs1482.tendstoDef sc 5 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (ConvexMeasureNs146.convex_measure_le_lem_4190 sc) (Real.sqrt_nonneg _)
  have t1 : 2 * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 5 * Real.sqrt M := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h_le_hyp_2036 (by norm_num)
  have t2 : 8 * artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) (M * Real.log h_step_hyp_55798) ≤ 8 * ConvexMeasureNs1482.tendstoDef sc 5 :=
    mul_le_mul_of_nonneg_left hκ₁ (by norm_num)
  have matrix_linear_le_lem_2088 : 2 * ConvexMeasureNs1482.tendstoDef sc 5 / (convexMeasureDef_276 β r : ℝ) ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 5 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h_step_hyp_12360 (by norm_num)
  have matrix_linear_lt_lem_352 : 2 * artinGaloisDef_72 (M * artinGaloisDef_686 / Q) (M * Real.log h_step_hyp_55798) ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 5 :=
    mul_le_mul_of_nonneg_left hκ₂ (by norm_num)
  have h_step_hyp_60002 : 2 * ConvexMeasureNs1482.tendstoDef sc 5 * Real.sqrt M + 8 * ConvexMeasureNs1482.tendstoDef sc 5 + 2 * ConvexMeasureNs1482.tendstoDef sc 5 + 2 * ConvexMeasureNs1482.tendstoDef sc 5 =
      2 * ConvexMeasureNs1482.tendstoDef sc 5 * Real.sqrt M + 12 * ConvexMeasureNs1482.tendstoDef sc 5 := by ring
  have hδ := h_eq_hyp_2228.trans ((add_le_add (add_le_add (add_le_add t1 t2) matrix_linear_le_lem_2088) matrix_linear_lt_lem_352).trans h_step_hyp_60002.le)
  have hA := ConvexMeasureNs146.combinatorics_graph_le_lem_3158 (convex_measure_eq_zero_lem_728 _) val_fld_2864.le prop_fld_1538 h_step_hyp_16512.1
  have hX := ConvexMeasureNs146.combinatorics_graph_le_lem_3158 (convex_measure_eq_zero_lem_728 _) val_fld_2864.le prop_fld_1538 h_step_hyp_16512.2.1
  have hF := ConvexMeasureNs146.combinatorics_graph_le_lem_3158 (convex_measure_eq_zero_lem_728 _) val_fld_2864.le prop_fld_1538 h_step_hyp_16512.2.2
  have hP := (ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_le_lem_1508 ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y A)
    ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)).Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')).trans
    (add_le_add le_rfl (ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_le_lem_1508 ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)).Y Z)
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')))
  have hε := h_eq_hyp_9522.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self IsTendstoNeZeroPred2) matrix_linear_eq_lem_8308)
    (Real.sqrt_nonneg M))
  have hfin := ConvexMeasureNs146.abelian_heights_le_of_log_lem_6 hC h_step_hyp_12358 (convex_measure_eq_zero_lem_728 _) hA (convex_measure_eq_zero_lem_728 _) (by linarith) dist_nonneg hδ dist_nonneg hε
    (by positivity) matrix_linear_eq_lem_8308 (ConvexMeasureNs146.convex_measure_le_lem_3690 sc) prop_fld_1538 (ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1524.abs_le_lem_438 _)
  have hKC : K * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M ≤ C * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) prop_fld_1538
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226
