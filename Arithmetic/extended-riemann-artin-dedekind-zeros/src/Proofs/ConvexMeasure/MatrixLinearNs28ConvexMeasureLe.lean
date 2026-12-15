module
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs364InjCardAbs
public import Proofs.CoreArithmetic.CoreArithmeticNs3838CoreArithmeticLePart3
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs28
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_le_lem_4052 {Θ T : ℝ} (hΘ : 1 ≤ Θ) {c k n : ℕ} (hn : 0 < n) (hk : k * n ≤ c)
    (h : Θ ^ c ≤ T) : Θ ^ k ≤ T ^ (1 / (n : ℝ)) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  have h1 : Θ ^ k = ((Θ ^ k) ^ n) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast (Θ ^ k) n, ← Real.rpow_mul h0, mul_one_div_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
  rw [h1]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hΘ hk).trans h

theorem convex_measure_le_lem_3978 {Θ : ℝ} (h : 100 ≤ Θ) :
    2 * Θ ≤ Θ ^ 2 ∧ Θ * (2 * Θ) ≤ Θ ^ 3 ∧ 2 * (Θ + Θ) ≤ Θ ^ 2 ∧ Θ * Θ ≤ Θ ^ 3 := by
  have h1 := mul_nonneg (sq_nonneg Θ) (sub_nonneg.2 h)
  exact ⟨by nlinarith, by nlinarith [sq_nonneg Θ], by nlinarith, by nlinarith [sq_nonneg Θ]⟩

theorem log_le_lem_376 (hTS : IsLogExistsPred12) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ,
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ), kl ≤ i₀ → i₀ + val_fld_1420 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → val_fld_1420 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q q' : ℕ) [NeZero q] [NeZero q']
      (Y : Node2 → ConvexMeasureNs1988 w (ZmodStruct6 G κ m → ZMod q)) (ρ : Node2 → ℕ),
      (Fintype.card G : ℝ) ≤ sc.T → (∀ v, (ρ v : ℝ) ≤ Θ) → (q' : ℝ) ≤ q → Real.log q ≤ Θ →
      (Fintype.card (ZmodStruct6 G κ m) : ℝ) ≤ Θ →
    ∀ (Rx : ℕ) (o : ℝ),
      (∀ i : Fin 3, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i))
        (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ZmodStruct6 G κ m => q') (injAbsDef_2 i) (ρ (injAbsDef_2 i) : ℝ≥0) (Y (injAbsDef_2 i)))) (Rx / ϖ) o) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
      ((C : ℝ) / ε) ^ (2 * m) * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : ZmodStruct6 G κ m, ZmodLogZmodStruct w sc N₁ (IsSumLePred86 g i₀ kl val_fld_1420 (α.1.2, α.2)), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le (IsZmodZmodEqPred20 (q := fun _ => N₁)) (convexMeasureDef_876 ϖ Rx fun v => CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ZmodStruct6 G κ m => q') v (ρ v : ℝ≥0) (Y v))
        (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 (5 * m + matrixLinearDef_392 fun v => (ρ v : ℝ≥0)))
          (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)))
        (C₀ * (C * m ^ 3 * √ε + ConvexMeasureNs1482.tendstoDef sc 5 + o + ConvexMeasureNs1482.tendstoDef sc 7) * √(Fintype.card (ZmodStruct6 G κ m))) := by
  classical
  obtain ⟨c₀, h_step_hyp_22364⟩ := hTS
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨IsMatrixLinearExistsPred540, IsMatrixLinearEqPred1664, convexMeasureDef_830, hT⟩ := h_step_hyp_22364 ce hce
  obtain ⟨MatrixLinearNs826, h_step_hyp_27968, cN, hN⟩ := CoreArithmeticNs130.CoreArithmeticNs3838.core_arithmetic_le_lem_3656 IsMatrixLinearEqPred1664 convexMeasureDef_830
  refine ⟨IsMatrixLinearExistsPred540, max IsMatrixLinearEqPred1664 ⌈MatrixLinearNs826⌉₊, convexMeasureDef_830 + cN + IsMatrixLinearEqPred1664 + 3000, ?_⟩
  intro w sc g h_step_hyp_6722 h_eq_hyp_6304 h_mem_hyp_2032 h_le_hyp_8320 he h_step_hyp_56632 ε Θ m κ hε0 prop_fld_734 hη hκ hm1 hmn h_le_hyp_6188 h_le_hyp_4042 h_le_hyp_13772 h_step_hyp_39054 h_le_hyp_4388 h_step_hyp_40896 prop_fld_1586 ϖ i₀ kl val_fld_1420
    artin_galois_exists_lem_838 hi₀ hϖ h_ne_hyp_194 h_le_hyp_2592 G _ _ _ q q' _ _ Y ρ h_step_hyp_14776 h_step_hyp_932 h_step_hyp_25678 h_log_hyp_70 h_card_le_hyp_364 Rx o h_step_hyp_2664 N₁ _ h_step_hyp_1628 h_step_hyp_6302 ζ hζ
  set C : ℕ := max IsMatrixLinearEqPred1664 ⌈MatrixLinearNs826⌉₊ with h_step_hyp_33144
  set c : ℕ := convexMeasureDef_830 + cN + IsMatrixLinearEqPred1664 + 3000 with h_step_hyp_53444
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_12918 : (IsMatrixLinearEqPred1664 : ℝ) ≤ C := by exact_mod_cast le_max_left _ _
  have h_le_hyp_4300 : MatrixLinearNs826 ≤ (C : ℝ) := (Nat.le_ceil MatrixLinearNs826).trans (by exact_mod_cast le_max_right _ _)
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_eq_hyp_6304.2.2.1
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_mem_hyp_3552).trans h_mem_hyp_2032
  have h_step_hyp_41672 : ArtinGaloisNs1314 convexMeasureDef_830 sc g sc.T := AnalyticZeroFree.ArtinGaloisNs1314.convex_measure_prop_lem_1146 h_eq_hyp_6304 val_fld_5822 (by omega)
  have h_log_hyp_106 : (g.β * sc.T) ^ convexMeasureDef_830 ≤ sc.G := (pow_le_pow_right₀ h_mem_hyp_3552 (by omega)).trans h_mem_hyp_2032
  have h_le_hyp_412 : sc.G ^ convexMeasureDef_830 ≤ sc.ω.Λ := (pow_le_pow_right₀ val_fld_2938 (by omega)).trans h_le_hyp_8320
  have h_le_hyp_8128 : Θ ^ convexMeasureDef_830 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans prop_fld_1586
  have h_le_hyp_2576 : 1 ≤ κ := by
    rw [hκ]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.2 (by positivity))
  have h_le_hyp_10548 : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have hcast : ((κ * m : ℕ) : ℝ) ^ (2 * (C : ℝ)) = ((κ : ℝ) * m) ^ (2 * C) := by
    rw [show (2 * (C : ℝ)) = ((2 * C : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast
    ring
  obtain ⟨N, hN1, h_le_hyp_6428, h_step_hyp_31086, hNB, h_step_hyp_29566, h_step_hyp_11474⟩ := hN (C : ℝ) h_le_hyp_4300 c (by omega) sc.T ε κ m N₁ q' h_le_hyp_13692 hε0 prop_fld_734
    hm1 h_le_hyp_2576 h_le_hyp_10548 (by rw [hcast]; exact_mod_cast h_step_hyp_1628) (by exact_mod_cast h_step_hyp_6302)
  haveI : NeZero N := ⟨by omega⟩
  have h_log_le_hyp_632 : Real.log N ≤ Θ := by
    have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log val_fld_4070 (h_le_hyp_6428.trans h_step_hyp_25678)).trans h_log_hyp_70
  obtain ⟨𝓔, -, hinj, log_height_finrank_log_le_lem_8, core_arithmetic_eq_lem_7230⟩ := hT w sc g h_step_hyp_6722 h_step_hyp_41672 h_log_hyp_106 h_le_hyp_412 he h_step_hyp_56632 ε Θ m κ hε0 prop_fld_734 hη hκ hm1 hmn h_le_hyp_6188
    h_le_hyp_4042 h_le_hyp_13772 h_step_hyp_39054 h_le_hyp_4388 (h_le_hyp_12918.trans h_step_hyp_40896) h_le_hyp_8128 ϖ i₀ kl val_fld_1420 artin_galois_exists_lem_838 hi₀ hϖ h_ne_hyp_194 h_le_hyp_2592 N h_step_hyp_31086 h_log_le_hyp_632
  have matrix_linear_eq_lem_5150 : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.val_fld_6058.le; positivity)
  have h_val_lt_hyp : (2 / 5 : ℝ) ≤ ϖ := by
    have : (1 : ℝ) ≤ g.β * Real.exp (i₀ * g.η) := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 matrix_linear_eq_lem_5150
    rw [hϖ]
    linarith
  have h_le_hyp_6958 : Θ ^ IsMatrixLinearEqPred1664 * 100 ≤ sc.T := by
    have h1 : Θ ^ IsMatrixLinearEqPred1664 * Θ ≤ sc.T := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans prop_fld_1586
    have h2 : (0 : ℝ) ≤ Θ ^ IsMatrixLinearEqPred1664 := by positivity
    exact (mul_le_mul_of_nonneg_left h_le_hyp_4388 h2).trans h1
  have h_ne_zero_hyp_1776 : (0 : ℝ) ≤ ϖ := ϖ.2
  have h_le_hyp_1090 : 40 ≤ (ϖ : ℝ) * sc.T := by linarith [mul_le_mul h_val_lt_hyp h_le_hyp_13692 (by norm_num) h_ne_zero_hyp_1776]
  have hR1 : (ϖ : ℝ) * Θ ^ IsMatrixLinearEqPred1664 ≤ (⌈(ϖ : ℝ) * Θ ^ IsMatrixLinearEqPred1664⌉₊ : ℕ) := Nat.le_ceil _
  have h_le_hyp_668 : ((⌈(ϖ : ℝ) * Θ ^ IsMatrixLinearEqPred1664⌉₊ : ℕ) : ℝ) ≤ ϖ * sc.T := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ϖ * Θ ^ IsMatrixLinearEqPred1664 by positivity)
    have h3 : (ϖ : ℝ) * (Θ ^ IsMatrixLinearEqPred1664 * 100) ≤ ϖ * sc.T := mul_le_mul_of_nonneg_left h_le_hyp_6958 h_ne_zero_hyp_1776
    linarith [h1, h3, h_le_hyp_1090]
  obtain ⟨-, -, -, mvpoly_poly_ideal_exists_lem_42⟩ := core_arithmetic_eq_lem_7230 _ hR1 h_le_hyp_668
  have hM1 : (1 : ℝ) ≤ √(Fintype.card (ZmodStruct6 G κ m) : ℝ) := by
    haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos
  have h_le_hyp_14168 : (0 : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have h_le_hyp_2042 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := convex_measure_le_lem_4052 h_le_hyp_10286 (k := 3) (n := 1000) (by norm_num) (by omega) prop_fld_1586
    convert this using 2 <;> norm_num
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have := convex_measure_le_lem_4052 h_le_hyp_10286 (k := 2) (n := 100) (by norm_num) (by omega) prop_fld_1586
    convert this using 2 <;> norm_num
  have h_le_hyp_5096 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans prop_fld_1586
  obtain ⟨h_le_hyp_2988, h_le_hyp_14296, h_step_hyp_4862, h_eq_hyp_7168⟩ := convex_measure_le_lem_3978 h_le_hyp_4388
  have hM : (Fintype.card (ZmodStruct6 G κ m) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ((mul_le_mul_of_nonneg_right h_card_le_hyp_364 (by linarith)).trans h_le_hyp_14296).trans h_le_hyp_2042
  have hr : ∀ v, (m : ℝ) + (ρ v : ℝ) ≤ sc.T := fun v => by linarith [h_step_hyp_932 v]
  have hS : Real.log (∏ _α : ZmodStruct6 G κ m, (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ h_le_hyp_2042
    have h_ne_zero_hyp_608 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have h1 : (Fintype.card (ZmodStruct6 G κ m) : ℝ) * Real.log q ≤ Θ * Θ := mul_le_mul h_card_le_hyp_364 h_log_hyp_70 h_ne_zero_hyp_608 (by linarith)
    linarith
  have hΛ : 2 * (Θ + Θ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith
  have absDef_164 : ∀ v, PolynomialRingsNs52.TensorLiouvilleNs16 (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ZmodStruct6 G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (Real.log (∏ _α : ZmodStruct6 G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    refine PolynomialRingsNs52.convex_measure_prop_lem_278 (CoreArithmeticNs32.convex_measure_prop_of_log_prod_lem_4 (q' := fun _ : ZmodStruct6 G κ m => q') v (ρ v : ℝ≥0) (Y v) le_rfl) ?_ le_rfl
    push_cast
    linarith [h_step_hyp_932 v]
  have hle : ∀ v, Le (IsZmodZmodPropPred30 𝓔 N) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ZmodStruct6 G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => PolynomialRingsNs52.convex_measure_prop_lem_130 (ρ v : ℝ≥0) id (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)))
      (ConvexMeasureNs1482.tendstoDef sc 5 * √(Fintype.card (ZmodStruct6 G κ m) : ℝ)) := fun v =>
    PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (CombinatoricsGraphNs364.combinatorics_graph_prop_of_log_inj_lem h_step_hyp_56632 v 𝓔 N _ Θ hinj log_height_finrank_log_le_lem_8 hNB h_step_hyp_25678 h_log_hyp_70 h_le_hyp_4388 (ρ v)
      (h_step_hyp_932 v) (hr v) hM (Y v)) (le_mul_of_one_le_right h_le_hyp_14168 hM1)
  have h_le_hyp_6862 : (0 : ℝ) ≤ 2 * (Θ + Θ) := by linarith
  let h_step_hyp_40886 : Node2 → Prop := fun v => ∃ i : Fin 3, injAbsDef_2 i = v
  let x : Node2 → ConvexMeasureNs1988 w (∀ _ : ZmodStruct6 G κ m, ZMod q') := fun v =>
    if h_step_hyp_40886 v then CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ZmodStruct6 G κ m => q') v (ρ v : ℝ≥0) (Y v) else PolynomialRingsNs52.mvpoly_poly_eq_lem_20
  have hxB : ∀ i : Fin 3, x (injAbsDef_2 i) =
      CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ZmodStruct6 G κ m => q') (injAbsDef_2 i) (ρ (injAbsDef_2 i) : ℝ≥0) (Y (injAbsDef_2 i)) :=
    fun i => if_pos ⟨i, rfl⟩
  have h_step_hyp_48954 : ∀ v, PolynomialRingsNs52.TensorLiouvilleNs16 (x v) (Real.log (∏ _α : ZmodStruct6 G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : h_step_hyp_40886 v
    · have hxv : x v = CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ZmodStruct6 G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos core_arithmetic_eq_lem_15176
      rw [hxv]
      exact absDef_164 v
    · have hxv : x v = PolynomialRingsNs52.mvpoly_poly_eq_lem_20 := if_neg core_arithmetic_eq_lem_15176
      rw [hxv]
      intro X X' _ _ τ _ _ _
      simp only [PolynomialRingsNs52.mvpoly_poly_eq_lem_20, dist_self, zero_add]
      exact mul_nonneg h_le_hyp_6862 (by unfold artinGaloisDef_72; positivity)
  have hle' : ∀ v, Le (IsZmodZmodPropPred30 𝓔 N) (x v)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => PolynomialRingsNs52.convex_measure_prop_lem_130 (ρ v : ℝ≥0) id (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)))
      (ConvexMeasureNs1482.tendstoDef sc 5 * √(Fintype.card (ZmodStruct6 G κ m) : ℝ)) := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : h_step_hyp_40886 v
    · have hxv : x v = CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ZmodStruct6 G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos core_arithmetic_eq_lem_15176
      rw [hxv]
      exact hle v
    · have hxv : x v = PolynomialRingsNs52.mvpoly_poly_eq_lem_20 := if_neg core_arithmetic_eq_lem_15176
      rw [hxv]
      refine ⟨(hle v).1, fun A X _ => ?_⟩
      simp only [PolynomialRingsNs52.mvpoly_poly_eq_lem_20, dist_self]
      exact mul_nonneg h_le_hyp_14168 (Real.sqrt_nonneg _)
  have h_step_hyp_53674 : ∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (x v)) (Rx / ϖ) o := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : h_step_hyp_40886 v
    · obtain ⟨i, rfl⟩ := core_arithmetic_eq_lem_15176
      rw [hxB i]
      exact h_step_hyp_2664 i
    · have hxv : x v = PolynomialRingsNs52.mvpoly_poly_eq_lem_20 := if_neg core_arithmetic_eq_lem_15176
      rw [hxv]
      intro X hX
      obtain ⟨u, -, hu⟩ := h_step_hyp_2664 0 X hX
      refine ⟨0, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_le_lem_2760 (by positivity), ?_⟩
      have h0 : (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ _ : ZmodStruct6 G κ m, ZMod q'))).Y X = 0 := by
        simp [ConvexMeasureNs1988.smul, PolynomialRingsNs52.mvpoly_poly_eq_lem_20]
      rw [h0, dist_self]
      exact dist_nonneg.trans hu
  have hx := mvpoly_poly_ideal_exists_lem_42 G (fun _ => q') x ρ (ConvexMeasureNs1482.tendstoDef sc 5) (Real.log (∏ _α : ZmodStruct6 G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0
    h_step_hyp_14776 hS hΛ h_step_hyp_932 (fun _ => hNB) h_step_hyp_48954 Rx o h_step_hyp_53674 hle' N₁ h_step_hyp_29566 h_step_hyp_11474 ζ hζ
  have h_mem_hyp_2336 : convexMeasureDef_876 ϖ Rx x = convexMeasureDef_876 ϖ Rx fun v => CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ZmodStruct6 G κ m => q') v (ρ v : ℝ≥0) (Y v) := by
    unfold convexMeasureDef_876
    simp only [hxB]
  rw [h_mem_hyp_2336] at hx
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hx ?_
  have h1 : (IsMatrixLinearEqPred1664 : ℝ) * m ^ 3 * √ε ≤ (C : ℝ) * m ^ 3 * √ε := by gcongr
  have prop_fld_1538 : (0 : ℝ) ≤ √(Fintype.card (ZmodStruct6 G κ m) : ℝ) := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) prop_fld_1538

end ArtinDedekindLSeries.MatrixLinearNs28
