module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.CutOutInWeightAbsZmodZmod
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic3648

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

structure MatrixLinearNs1402 (ce c C₀ : ℕ) (B x h_step_hyp_47426 Θ : ℝ) (sc : CoreArithmeticNs3364) (h η : ℝ) (M : ℕ) : Prop where
  prime_val_lt_lem_2 : ConvexMeasureNs1532.LogStruct46 ce c B x sc h
  step : CoreArithmeticNs130.LogStruct c Θ sc h η M
  prop_fld_1494 : 100 ≤ h_step_hyp_47426
  prop_fld_430 : h_step_hyp_47426 ≤ Θ
  val_fld_6058 : 0 < η
  prop_fld_1322 : η ≤ h_step_hyp_47426 ^ (-(C₀ : ℝ))
  coreArithmeticDef_1150 : sc.n * Real.log sc.Y ≤ h_step_hyp_47426
  hT : Real.log (h * sc.T) ≤ h_step_hyp_47426
  log_le_fld_56 : c * Real.log (h * sc.T) ≤ sc.n

theorem MatrixLinearNs1402.mono {ce c c' C₀ C₀' : ℕ} {B x h_step_hyp_47426 Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x)
    (hc : c' ≤ c) (hC : C₀' ≤ C₀) (hM : M' ≤ M) (s : MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η M) :
    MatrixLinearNs1402 ce c' C₀' B x h_step_hyp_47426 Θ sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.prime_val_lt_lem_2.prop_fld_1688
  have h_mem_hyp_2814 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have h_mem_hyp_3464 : (1 : ℝ) ≤ h_step_hyp_47426 := le_trans (by norm_num) s.prop_fld_1494
  refine ⟨CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx hc s.prime_val_lt_lem_2, { s.step with
      pow_le := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
      names := (Nat.cast_le.mpr hM).trans s.step.names }, s.prop_fld_1494, s.prop_fld_430, s.val_fld_6058, ?_, s.coreArithmeticDef_1150, s.hT, ?_⟩
  · refine s.prop_fld_1322.trans (Real.rpow_le_rpow_of_exponent_le h_mem_hyp_3464 ?_)
    have : (C₀' : ℝ) ≤ C₀ := Nat.cast_le.mpr hC
    linarith
  · have : (c' : ℝ) ≤ c := Nat.cast_le.mpr hc
    nlinarith [s.log_le_fld_56]

theorem MatrixLinearNs1402.pow {ce c C₀ j : ℕ} {B x h_step_hyp_47426 Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x) (hj : 1 ≤ j)
    (hM : (M' : ℝ) ≤ Θ ^ j) (s : MatrixLinearNs1402 ce (c * j) C₀ B x h_step_hyp_47426 Θ sc h η M) :
    MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 (Θ ^ j) sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.prime_val_lt_lem_2.prop_fld_1688
  have h_mem_hyp_2814 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have h_le_hyp_3498 : Θ ≤ Θ ^ j := le_self_pow₀ hΘ (by omega)
  have hcj : c ≤ c * j := Nat.le_mul_of_pos_right c hj
  refine ⟨CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx hcj s.prime_val_lt_lem_2, { s.step with
      ge := s.step.ge.trans h_le_hyp_3498
      pow_le := by rw [← pow_mul, mul_comm]; exact s.step.pow_le
      names := hM
      eta := s.step.eta.trans h_le_hyp_3498
      coreArithmeticDef_1150 := s.step.coreArithmeticDef_1150.trans h_le_hyp_3498
      hT := s.step.hT.trans h_le_hyp_3498 }, s.prop_fld_1494, s.prop_fld_430.trans h_le_hyp_3498, s.val_fld_6058, s.prop_fld_1322, s.coreArithmeticDef_1150, s.hT, ?_⟩
  have : (c : ℝ) ≤ ((c * j : ℕ) : ℝ) := Nat.cast_le.mpr hcj
  nlinarith [s.log_le_fld_56]

structure MvpolyPolyStruct230 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136) (k₀ : ℤ) (e e₂ : ℕ) (D R o S Λ em lo U δ δ₁ : ℝ) where
  u : ConvexMeasureNs1988 w (Box fun _ : ArtinGaloisNs1314 Φ β r => 2 ^ e)
  rat : WittSubspaceNs42 u R D o
  mod : TensorLiouvilleNs16 u S Λ em
  abv : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun x : ArtinGaloisNs1314 Φ β r => (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).convex_measure_eq_lem_2594 h η) u lo U δ
  upper : ∀ ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc (2 ^ e₂) ((convexMeasureDef_86 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) →
    Le IsZmodZmodEqPred20 u (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988) (δ₁ * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))

structure ConvexMeasureStruct16 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (θ : ℝ≥0)
    (K P : σ → AbelianHeightsNs136) (e ex e₃ : ℕ) (D R o ε S Λ em lo U δ δ₁ : ℝ) where
  st : AbelianHeightsNs16 w sc h η (Sum.elim (convexMeasureDef_368 θ K) P) (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex)) D R o ε
  mod : TensorLiouvilleNs16 st.y S Λ em
  abs_le_lem_984 : ∀ (PolynomialRingsNs2192 : σ → ℕ) [∀ i, NeZero (PolynomialRingsNs2192 i)], (∀ i, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ PolynomialRingsNs2192 i) →
    (∀ i, lo ≤ Real.log (PolynomialRingsNs2192 i) ∧ Real.log (PolynomialRingsNs2192 i) ≤ U) → ∀ J : ∀ i, w.ConvexMeasureNs1206 sc (PolynomialRingsNs2192 i) (convexMeasureDef_770 h η P i),
      Le IsAbsZmodZmodExistsPred2 (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (J i).toArtinGaloisNs814.toConvexMeasureNs1988) st.y (δ * Real.sqrt (Fintype.card σ))
  upper : ∀ h_step_hyp_47706 : ∀ i, ZmodLogZmodStruct w sc (2 ^ e₃) (convexMeasureDef_770 h η P i), (∀ i, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_47706 i)) →
    Le IsAbsZmodPropPred10 st.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (h_step_hyp_47706 i).toConvexMeasureNs1988) (δ₁ * Real.sqrt (Fintype.card σ))

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
