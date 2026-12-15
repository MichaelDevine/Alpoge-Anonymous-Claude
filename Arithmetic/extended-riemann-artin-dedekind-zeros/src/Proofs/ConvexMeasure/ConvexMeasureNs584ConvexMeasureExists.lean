module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs720ConvexMeasure1148
public import Proofs.ConvexMeasure.ConvexMeasureNs720SumLe340
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureLog
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.CutOutInWeightLogProdLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2162ConvexMeasure578
public import Proofs.ConvexMeasure.ConvexMeasureNs584ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs584ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 ArtinDedekindLSeries.ConvexMeasureNs720

def IsConvexMeasureExistsPred142 : Prop :=
  ∃ c : ℕ, ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {q q₁ q' q₁' artinGaloisDef_686 : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] [NeZero q₁'] [NeZero artinGaloisDef_686]
    {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ e mvpolyPolyDef_184 S₁ h_step_hyp_30626 z : ℝ} {R₀ R' : ℕ}
    {Θ h_step_hyp_43606 US zc : ℝ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ s : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626 → Real.log q ≤ z → 1 ≤ z →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) + C * Real.sqrt (convexMeasureDef_68 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * convexMeasureDef_276 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ S₁ → convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) ^ 2 * D ≤ mvpolyPolyDef_184 / 10 ^ 10 →
    ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ →
    (artinGaloisDef_686 : ℝ) * sc.T ^ 4 ≤ q' → 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 ≤ q₁' → (q₁' : ℝ) ≤ q →
    Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ h_step_hyp_54638 : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₁' ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_54638 x)) →
    ∀ ε : ℝ, Le IsZmodZmodEqPred20 (artinGaloisDef_42 (β := β) s.y) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (h_step_hyp_54638 x).toConvexMeasureNs1988) ε →
      Le IsZmodZmodEqPred20 (convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)) (convexMeasureDef_618 h artinGaloisDef_686 R' (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (h_step_hyp_54638 x).toConvexMeasureNs1988))
        (ε + (C₀ * ConvexMeasureNs1482.tendstoDef sc 8 + C₀ * Real.sqrt (convexMeasureDef_68 β r + 1) * o + C₀ * h_step_hyp_30626 +
          C₀ * (convexMeasureDef_68 β r + 1) * (e + Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))

set_option maxHeartbeats 800000 in
theorem matrix_linear_mem_lem_2650 : IsConvexMeasureExistsPred142 := by
  obtain ⟨coreArithmeticDef_2748, hA⟩ := convex_measure_prop_of_log_lem_32
  obtain ⟨CoreArithmeticNs2082, h_le_hyp_10236, val_fld_4704⟩ := ConvexMeasureNs2162.log_sqrt_card_le_lem_18
  refine ⟨max coreArithmeticDef_2748 2, 20 * CoreArithmeticNs2082 + 200, ?_⟩
  intro C hC w sc h η β r Φ _ _ q q₁ q' q₁' artinGaloisDef_686 _ _ _ _ _ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e mvpolyPolyDef_184 S₁ h_step_hyp_30626 z R₀ R'
    Θ h_step_hyp_43606 US zc hN hT s hq h_step_hyp_6192 h_eq_hyp_1778 hz matrix_linear_eq_lem_13028 hR₀ h_le_hyp_14616 hS₁ hD h_le_hyp_14146 h_step_hyp_56282 h_step_hyp_27734 h_le_hyp_4654 h_ideal_hyp_96 h_log_hyp_60 h_le_hyp_7244 h_le_hyp_8144 h_step_hyp_54638 h_mem_hyp_1702
    ε hε
  have env := h_le_hyp_14146.env
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  by_cases prop_fld_1538 : Fintype.card (ArtinGaloisNs1314 Φ β r) = 0
  · have hE : IsEmpty (ArtinGaloisNs1314 Φ β r) := Fintype.card_eq_zero_iff.mp prop_fld_1538
    rw [prop_fld_1538, Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero]
    have hsub : ∀ {m : ℕ} (a b : CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => m), a = b := fun a b =>
      funext fun x => hE.elim x
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X h_log_hyp_334 => ?_⟩
    have hA' : (fun o => IsZmodZmodEqPred20 (A o) (X o)) = A := funext fun o => hsub _ _
    rw [hA', dist_self]
    let E : (CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => q') × CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686)) ≃
        (CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => q) × CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => q₁')) :=
      { toFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        invFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        left_inv := fun p => Prod.ext (hsub _ _) (hsub _ _)
        right_inv := fun p => Prod.ext (hsub _ _) (hsub _ _) }
    have hU := convex_measure_eq_lem_4042 h_log_hyp_334 E
    have h0 := hε.2 (fun o => (E (A o, X o)).1) (fun o => (E (A o, X o)).2) hU
    exact le_trans dist_nonneg h0
  have hM1 : (1 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr prop_fld_1538
  have norm_le_lem_26 : 2 ≤ max coreArithmeticDef_2748 2 := le_max_right _ _
  have h_ne_zero_hyp_1696 := hN.val_fld_5168
  have h_le_hyp_2972 : β ≤ 1 := by linarith [hN.prop_fld_1198]
  have h_le_hyp_11928 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ h_ne_zero_hyp_1696]; linarith [hN.prop_fld_1198]
    linarith [h_le_hyp_14146.prop_fld_358]
  have h_le_hyp_3790 : Θ ^ 2 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) norm_le_lem_26) env.prop_fld_1010
  have h_le_hyp_14926 : Θ ≤ Θ ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_norm_sum_le_hyp_6 : 2 * Θ ≤ Θ ^ 2 := by
    have h1 : 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Θ ^ 2 = Θ * Θ := by ring
    linarith
  have h_eq_hyp_1070 : sc.T ≤ h := le_trans (le_self_pow₀ val_fld_5822 (by omega)) env.polynomial_rings_le_lem_1844
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have h_le_hyp_7764 : 2 * (r : ℝ) ≤ convexMeasureDef_68 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (convexMeasureDef_68 β r : ℝ) := by unfold convexMeasureDef_68; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ h_ne_zero_hyp_1696]
      have := mul_le_mul_of_nonneg_left h_le_hyp_2972 (by linarith : (0 : ℝ) ≤ 60 * r)
      linarith
    linarith
  have hρ : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by simp [convexMeasureDef_276]
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by rw [hρ]; linarith
  have h_le_hyp_4874 : (convexMeasureDef_68 β r : ℝ) + 2 * r ≤ sc.T := by linarith [h_le_hyp_14146.val_fld_5334]
  have h_ne_zero_hyp_844 : (0 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) := Nat.cast_nonneg _
  have h_mem_hyp_2864 : convexMeasureDef_756 h = 7 / 5 * h := rfl
  have h_ne_zero_hyp_1368 : 0 < convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := by
    rw [h_mem_hyp_2864]; have := hN.h_pos; positivity
  have ht := Real.coe_toNNReal (convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ)) h_ne_zero_hyp_1368.le
  obtain ⟨t, h_step_hyp_45322⟩ : ∃ t : ℝ≥0, t = Real.toNNReal (convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ)) := ⟨_, rfl⟩
  rw [← h_step_hyp_45322] at ht
  have h_tendsto_hyp_58 : sc.T ≤ (t : ℝ) := by
    rw [ht, h_mem_hyp_2864]
    have h1 := mul_le_mul_of_nonneg_left h_le_hyp_10326 hN.h_pos.le
    have h2 : 0 ≤ h * (convexMeasureDef_276 β r : ℝ) := mul_nonneg hN.h_pos.le (by linarith)
    linarith
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < (t : ℝ) := by linarith
  have h_ne_zero_hyp_1770 : 0 < t := by exact_mod_cast matrix_linear_exists_lem_1318
  have h_ne_zero_hyp_1986 : (0 : ℝ) < q' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q'))
  have h_lt_hyp_2166 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have h_step_hyp_25678 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith)) (one_le_pow₀ val_fld_5822)
    have h2 := mul_le_mul_of_nonneg_right h1 h_ne_zero_hyp_1986.le
    linarith
  have hq3 : 3 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * (artinGaloisDef_686 : ℝ) * sc.T ^ 4 ≤ q₁' := by
    have complex_analytic_lt_lem_12 : (3 : ℝ) ^ convexMeasureDef_68 β r ≤ 4 ^ convexMeasureDef_68 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h_le_hyp_13204 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have h_le_hyp_8374 : (0 : ℝ) ≤ artinGaloisDef_686 := Nat.cast_nonneg _
    calc 3 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * (artinGaloisDef_686 : ℝ) * sc.T ^ 4
        ≤ 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * (artinGaloisDef_686 : ℝ) * sc.T ^ 10 := by gcongr
      _ = 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * artinGaloisDef_686 := by ring
      _ ≤ q₁' := h_step_hyp_27734
  have h_log_le_hyp_12 : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q' : ℝ)) ≤ Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q : ℝ)) :=
    Real.log_le_log (by simp only [Finset.prod_const]; positivity)
      (by simp only [Finset.prod_const]; exact pow_le_pow_left₀ h_ne_zero_hyp_1986.le h_step_hyp_25678 _)
  have diff_on_diff_exists_lem_8 := convex_measure_le_lem_2328 hT h_log_le_hyp_12 h_log_hyp_60
  have h_log_hyp_70 : Real.log q ≤ sc.T := by linarith [h_le_hyp_14146.core_arithmetic_le_lem_4808]
  have h_log_hyp_32 : Real.log q₁' ≤ sc.T := le_trans (Real.log_le_log h_lt_hyp_2166 h_le_hyp_4654) h_log_hyp_70
  have hMod := convex_measure_prop_lem_1406 (β := β) h_le_hyp_14146.prop_fld_1696 h_le_hyp_14146.convex_measure_le_lem_1218 s.mod
  have core_arithmetic_eq_lem_15176 : ∀ i : Fin 3, ∀ u : ℤ, some (primeDef_168 i) = some u → |u| ≤ 2 := by
    intro i u hu
    cases Option.some.inj hu
    fin_cases i <;> simp [primeDef_168]
  have h_step_hyp_2576 : ∀ i : Fin 3, Le IsZmodZmodEqPred20 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) s.y))
      (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (h_step_hyp_54638 x).toConvexMeasureNs1988))
      (ε + ((convexMeasureDef_68 β r : ℝ) + 1) * e + ((convexMeasureDef_68 β r : ℝ) + 1) * Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S +
        ConvexMeasureNs1482.tendstoDef sc 5) := fun i =>
    convex_measure_prop_of_log_prod_lem_2 hT hN.prop_fld_2116 h_le_hyp_4874 _ _ hε hMod h_ideal_hyp_96 h_step_hyp_56282 hq3 diff_on_diff_exists_lem_8 env.prop_fld_500 _ (core_arithmetic_eq_lem_15176 i)
  have h_le_hyp_12186 : CoreArithmeticNs2082 ≤ C := by linarith
  have h_le_hyp_1724 := h_le_hyp_14146.prop_fld_1642
  have h_le_hyp_12680 : (0 : ℝ) ≤ S₁ := by linarith [h_eq_hyp_1778.prop_fld_2148]
  have h_eq_hyp_2764 := convex_measure_le_lem_4074 h_le_hyp_10236 h_le_hyp_12186 (by linarith) (by linarith) h_le_hyp_12680 hS₁
  have hy0 : 0 ≤ C * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (o + 1) := by
    have : 0 ≤ C := by linarith
    positivity
  have h_le_hyp_8592 : convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) *
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
        ((convexMeasureDef_68 β r : ℝ) + 1) + C * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (o + 1)) + 2 ≤ R₀ := hR₀
  have h_eq_hyp_1934 := convex_measure_le_lem_2828 h_le_hyp_10236 h_le_hyp_12186 h_ne_zero_hyp_1368 (by linarith) hy0 (Nat.cast_nonneg R₀) h_le_hyp_8592
  rw [← ht] at h_eq_hyp_1934
  have h_le_hyp_14406 : 0 ≤ h_step_hyp_30626 := le_trans (by have := h_eq_hyp_1778.prop_fld_2148; positivity) h_eq_hyp_1778.prop_fld_1112
  have h_le_hyp_15176 : 0 ≤ CoreArithmeticNs2082 * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (o + h_step_hyp_30626)) := by positivity
  have h_le_hyp_13686 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := Real.rpow_nonneg val_fld_2864.le _
  have h_step_hyp_28618 : ∀ i : Fin 3, WittSubspaceNs982 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) s.y))
      ((R₀ : ℝ) / (t : ℝ)) (CoreArithmeticNs2082 * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (o + h_step_hyp_30626)) + ConvexMeasureNs1482.tendstoDef sc 6) := fun i =>
    convex_measure_prop_lem_1148 (val_fld_4704 hN s.rat h_le_hyp_1724 h_eq_hyp_1778 hz matrix_linear_eq_lem_13028 h_eq_hyp_2764 hD h_eq_hyp_1934 i) (le_add_of_nonneg_right h_le_hyp_13686)
  have val_fld_4718 : sc.G ^ 2 ≤ (R' : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ matrix_linear_exists_lem_1318, ht]
    have h1 : sc.G ^ 2 * (convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ)) = convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) * sc.G ^ 2 := by ring
    linarith
  have hyR : ∀ i : Fin 3, WittSubspaceNs982 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (h_step_hyp_54638 x).toConvexMeasureNs1988))
      ((R' : ℝ) / (t : ℝ)) (CoreArithmeticNs2082 * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (o + h_step_hyp_30626)) + ConvexMeasureNs1482.tendstoDef sc 6) := fun i =>
    convex_measure_prop_lem_1148 (ConvexMeasureNs2154.convex_measure_prop_lem_376 (hA hN (h_le_hyp_14146.mono (le_max_left _ _)) h_log_hyp_32 h_step_hyp_54638 h_mem_hyp_1702 i) val_fld_4718)
      (le_add_of_nonneg_left h_le_hyp_15176)
  have h_mem_hyp_2010 := PolynomialRingsNs52.convex_measure_prop_of_inj_lem_18 inj_eq_lem_68 log_prod_le_lem_4 (by norm_num) h_ne_zero_hyp_1770 h_step_hyp_2576 h_step_hyp_28618 hyR
  have hcard : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((convexMeasureDef_68 β r : ℝ) + 1) := by
    simp [ArtinGaloisNs1314, Fintype.card_prod, Fintype.card_fin]
  have hm1 : 1 ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have hΦ : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by
    have h0 : Fintype.card (Φ × Fin (r + 1)) ≠ 0 := by
      intro h0
      have : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) = 0 := by rw [hcard, h0]; simp
      exact prop_fld_1538 (by exact_mod_cast this)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have h_le_hyp_10594 : Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    have := mul_le_mul_of_nonneg_right hΦ (by linarith : (0 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1)
    linarith
  have h_le_hyp_10574 : ∀ k, k ≤ 8 → ConvexMeasureNs1482.tendstoDef sc k ≤ ConvexMeasureNs1482.tendstoDef sc 8 := by
    intro k hk
    unfold ConvexMeasureNs1482.tendstoDef
    apply Real.rpow_le_rpow_of_exponent_le val_fld_5822
    have : ((1 : ℝ) / 3) ^ 8 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith
  have h_eq_hyp_7530 : 1 / (t : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 8 := by
    have h1 := convex_measure_le_lem_1722 hT (le_refl (1 : ℝ)) (Real.one_le_rpow val_fld_5822 (by norm_num)) h_tendsto_hyp_58
    have h2 : 0 ≤ AnalyticZeroFree.artinGaloisDef_72 (1 * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) := Real.sqrt_nonneg _
    have h3 : 2 / (t : ℝ) = 2 * (1 / (t : ℝ)) := by ring
    linarith
  have hfin := convex_measure_le_lem_2092 (ε := ε) (κ := AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S) (r₁ := (convexMeasureDef_68 β r : ℝ) + 1)
    (sq := Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1)) (m := Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) (o := o) (h_step_hyp_30626 := h_step_hyp_30626)
    (t := (t : ℝ)) h_le_hyp_10236 h_le_hyp_14146.convex_measure_le_lem_1218 h_le_hyp_14146.prop_fld_1696
    (Real.sqrt_nonneg _) (h_le_hyp_10574 5 (by norm_num)) (h_le_hyp_10574 6 (by norm_num)) h_eq_hyp_7530
    (Real.rpow_nonneg val_fld_2864.le _) (by linarith) (Real.sqrt_nonneg _) h_le_hyp_1724 h_le_hyp_14406 hm1 h_le_hyp_10594
  subst h_step_hyp_45322
  unfold convexMeasureDef_618
  exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h_mem_hyp_2010 hfin

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584
