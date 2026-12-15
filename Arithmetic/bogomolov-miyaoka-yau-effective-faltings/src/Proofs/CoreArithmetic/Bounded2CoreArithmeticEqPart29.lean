import Proofs.CoreArithmetic.Bounded2CoreArithmeticLePart26
import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 CoreArithmeticNs82)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_eq_lem_1230 {σ : Type} [Finite σ] (Z : σ → convexMeasureDef_52) (IsConvexMeasureExistsPred82 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82).comp f

private theorem core_arithmetic_eq_lem_24930 {σ τ : Type} (g : SchemesCurvesNs400) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → convexMeasureDef_52) :
    convexMeasureDef_90 g (matrix_linear_exists_lem_20 φ Z) = matrix_linear_exists_lem_20 φ (convexMeasureDef_90 g Z) :=
  rfl

theorem core_arithmetic_eq_lem_7444 : IsCoreArithmeticEqPred36 := by
  intro h_eq_hyp_7860 h_step_hyp_16870 h_step_hyp_29370 h_step_hyp_5500 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_step_hyp_26678, -, -, -, -, h_step_hyp_61678, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_38768,
    h_step_hyp_54214, -, -, -, -, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨contDef_50, h_step_hyp_41970, h_eq_hyp_5348⟩, h_step_hyp_18150, -⟩ := h_step_hyp_5500 K dep τ hN hS R q m hG
  have h_step_hyp_21180 := h_eq_hyp_7860 K dep τ hN hS
  have val_fld_5846 := h_step_hyp_16870 K dep τ hN hS
  have IsConvexMeasureExistsPred82 : ∀ α, Loc (R.Z α) := R.val_fld_160.1
  have hπ := hN.normDef_24.1
  have h_step_hyp_9082 : CoreArithmeticNs82 (fun β : WittSubspaceNs122 dep => (Sum.inr (β, false) : MatrixLinearNs1568 K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have side : ∀ l I, I ≠ ∅ → y l I = 0 := fun l I hI => by simpa [hI] using hy l I
  have h_step_hyp_17684 : ∀ (β : WittSubspaceNs122 dep) (I : K.C), |((y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) I : ℤ) : ℝ)| *
      Real.exp (matrix_linear_le_lem_4 K dep τ (.inr (β, true)) + K.val_fld_6270) ≤ Real.exp (matrix_linear_le_lem_4 K dep τ (.inr (β, false)) - K.IsTensorLiouvilleLtPred I) := by
    intro β I
    by_cases hI : I = ∅
    · subst hI
      refine (mul_le_mul_of_nonneg_right (((hy _ _).trans_eq (if_pos rfl)).trans
        (Real.exp_le_exp.2 (hN.exp_abs_eq_zero_lem _ _))) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by simp only [matrix_linear_le_lem_4]; linarith [hN.IsSchemesCurvesNeZeroPred10.1, hN.IsSchemesCurvesNeZeroPred10.2.2.2.1])
    · simpa [side _ I hI] using (Real.exp_pos _).le
  have h_eq_hyp_5314 : (fun l I => y l I * (((q : ℕ) : ℤ) ^ m) ^ top K τ l) = fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l) := by
    funext l I
    by_cases h : top K τ l = core_arithmetic_le_lem_14 K τ l
    · rw [h, pow_mul]
    · have h₀ : y l ∅ = 0 := hN.core_arithmetic_eq_zero_of_exp_abs_lem (c := 1) (I := ∅) (log_lt_of_prime_lem_2 hN h_step_hyp_21180 hG h) (by norm_num)
        (((hy l ∅).trans_eq (if_pos rfl)).trans ((le_mul_of_one_le_left (Real.exp_pos _).le
          (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)))).trans_eq (one_mul _).symm))
      rw [show y l I = 0 from if hI : I = ∅ then hI ▸ h₀ else side l I hI, zero_mul, zero_mul]
  obtain ⟨IsConvexMeasureExistsPred54, h_integral_le_hyp_12⟩ := ((h_step_hyp_29370 K hN).2 R.Z (matrix_linear_le_lem_4 K dep τ) R.val_fld_160 h_step_hyp_21180.card.1).2.2
    (fun β : WittSubspaceNs122 dep => (Sum.inr (β, false) : MatrixLinearNs1568 K dep)) (fun β => .inr (β, true))
    (fun β => y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) h_step_hyp_9082 (fun _ => le_rfl) h_step_hyp_17684
  have hW : MatrixLinearNs2764 (convexMeasureDef_90 IsConvexMeasureExistsPred54 R.Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_2810 K dep y) R.Z) (K.π / 4) := h_integral_le_hyp_12
  have h_step_hyp_1702 : MatrixLinearNs2764 (convexMeasureDef_90 IsConvexMeasureExistsPred54 (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : CoreArithmeticStruct12 K dep × K.C) (ω : towerBound) => matrix_linear_exists_lem_20 (coreArithmeticDef_2810 K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    h_step_hyp_26678 _ _ _ hW fun (x : CoreArithmeticStruct12 K dep × K.C) v => v (.inl x.1, x.2)
  have h_eq_hyp_8080 : (fun (x : CoreArithmeticStruct12 K dep × K.C) (ω : towerBound) => matrix_linear_exists_lem_20 (coreArithmeticDef_2810 K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact val_fld_5846.prop_fld_1944 y _ x.1 x.2
  rw [h_eq_hyp_8080] at h_step_hyp_1702
  have h_nat_deg_eq_hyp : dist (IsConvexMeasureExistsPred54 • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) ≤ m * (3 * K.coreArithmeticDef_1504 60) :=
    h_step_hyp_18150 IsConvexMeasureExistsPred54 (le_trans h_step_hyp_1702 (by linarith))
  refine ⟨contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50, ?_, ?_⟩
  ·
    have hdist : dist ((contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) ≤
        2 * dist (contDef_50 • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) + dist (IsConvexMeasureExistsPred54 • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) := by
      calc dist ((contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m)
          = dist (IsConvexMeasureExistsPred54 • contDef_50 • R.IsConvexMeasureExistsPred2 q m) (contDef_50 • R.IsConvexMeasureExistsPred2 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul contDef_50, smul_inv_smul]
        _ ≤ dist (IsConvexMeasureExistsPred54 • contDef_50 • R.IsConvexMeasureExistsPred2 q m) (IsConvexMeasureExistsPred54 • R.IsConvexMeasureExistsPred2 q m) + dist (IsConvexMeasureExistsPred54 • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) +
            dist (R.IsConvexMeasureExistsPred2 q m) (contDef_50 • R.IsConvexMeasureExistsPred2 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (contDef_50 • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) + dist (IsConvexMeasureExistsPred54 • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) := by
            rw [_root_.dist_smul, dist_comm (R.IsConvexMeasureExistsPred2 q m)]; ring
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have h_log_hyp_228 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.IsSchemesCurvesNeZeroPred10.1])
    have matrix_eq_zero_lem_168 := hN.core_arithmetic_le_lem_4924
    have h_eq_hyp_3380 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.coreArithmeticDef_1504 11 * K.J := by
      have h1 : K.L * K.coreArithmeticDef_1504 0 = K.coreArithmeticDef_1504 13 * K.J := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186 0
      have h2 : (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_1504 13 = K.coreArithmeticDef_1504 11 := hN.core_arithmetic_eq_lem_15244 rfl
      rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.coreArithmeticDef_1504 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have h_eq_hyp_7632 : K.L * K.coreArithmeticDef_1504 60 = K.coreArithmeticDef_1504 73 * K.J := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186 60
    have h_le_hyp_2322 : K.coreArithmeticDef_1504 73 ≤ K.coreArithmeticDef_1504 11 := hN.convex_measure_le_lem_3740 (by norm_num)
    have h_step_hyp_13094 : 100 * K.coreArithmeticDef_1504 11 ≤ K.coreArithmeticDef_1504 10 := hN.core_arithmetic_le_lem_574 (by norm_num)
    have h_eq_hyp_8510 := hN.convex_measure_lt_lem_126 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.coreArithmeticDef_1504 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.core_arithmetic_le_lem_6550.le 2) hN.tendsto_eventually_lem_46.le))
        (mul_nonneg (by norm_num) (hN.convex_measure_lt_lem_126 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.coreArithmeticDef_1504 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) diff_on_diff_exists_lem_8
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.coreArithmeticDef_1504 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.coreArithmeticDef_1504 60) := mul_le_mul_of_nonneg_right h_log_hyp_228 hB
      _ = (4 * K.coreArithmeticDef_1504 11 + 3 * K.coreArithmeticDef_1504 73) * K.J := by
          linear_combination 4 * h_eq_hyp_3380 + 3 * h_eq_hyp_7632
      _ ≤ K.coreArithmeticDef_1504 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) matrix_eq_zero_lem_168.le
  ·
    have CoreArithmeticNs3744 : MatrixLinearNs2764 (convexMeasureDef_90 contDef_50 R.F) (fun (x : MatrixLinearNs1586 dep × K.C) (ω : towerBound) =>
        coreArithmeticDef_2408 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (ArtinGaloisStruct12 K dep τ x.1, x.2))
        (K.π / 4) :=
      h_step_hyp_26678 _ _ _ h_step_hyp_41970 fun (x : MatrixLinearNs1586 dep × K.C) v => v (ArtinGaloisStruct12 K dep τ x.1, x.2)
    have h_step_hyp_1564 : ∀ x, Loc (convexMeasureDef_90 contDef_50 R.F x) := fun x => (IsConvexMeasureExistsPred82 _).convex_measure_eq_lem_1760 contDef_50
    have h_step_hyp_62470 : ∀ x : MatrixLinearNs1586 dep × K.C, Loc (fun ω : towerBound =>
        coreArithmeticDef_2408 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (ArtinGaloisStruct12 K dep τ x.1, x.2)) :=
      fun x => core_arithmetic_eq_lem_1230 R.Z IsConvexMeasureExistsPred82 fun v =>
        coreArithmeticDef_2408 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (ArtinGaloisStruct12 K dep τ x.1, x.2)
    have E2 := h_step_hyp_61678 _ _ _ IsConvexMeasureExistsPred54 h_step_hyp_1564 h_step_hyp_62470 CoreArithmeticNs3744
    have CoreArithmeticNs2568 : MatrixLinearNs2764 (convexMeasureDef_90 IsConvexMeasureExistsPred54 (fun (x : MatrixLinearNs1586 dep × K.C) (ω : towerBound) =>
          coreArithmeticDef_2408 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (ArtinGaloisStruct12 K dep τ x.1, x.2)))
        (fun (x : MatrixLinearNs1586 dep × K.C) (ω : towerBound) =>
          coreArithmeticDef_2408 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (coreArithmeticDef_2810 K dep y fun α => R.Z α ω)
            (ArtinGaloisStruct12 K dep τ x.1, x.2)) (K.π / 4) :=
      h_step_hyp_26678 _ _ _ hW fun (x : MatrixLinearNs1586 dep × K.C) v =>
        coreArithmeticDef_2408 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (ArtinGaloisStruct12 K dep τ x.1, x.2)
    have ArtinGaloisNs896 : (fun (x : MatrixLinearNs1586 dep × K.C) (ω : towerBound) =>
          coreArithmeticDef_2408 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (coreArithmeticDef_2810 K dep y fun α => R.Z α ω)
            (ArtinGaloisStruct12 K dep τ x.1, x.2)) =
        matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l))
          (fun (x : MatrixLinearNs1586 dep × K.C) (ω : towerBound) =>
            coreArithmeticDef_2408 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (ArtinGaloisStruct12 K dep τ x.1, x.2)) := by
      funext x ω
      exact h_eq_hyp_5314 ▸ congrFun (val_fld_5846.prop_fld_1424 (((q : ℕ) : ℤ) ^ m) y (fun α => R.Z α ω) side) x
    rw [ArtinGaloisNs896] at CoreArithmeticNs2568
    have E6 := h_step_hyp_26678 _ _ _ (h_step_hyp_38768 _ _ _ CoreArithmeticNs3744) fun (x : MatrixLinearNs1586 dep × K.C) v =>
      coreArithmeticDef_356 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l)) v x
    have T : MatrixLinearNs2764 (convexMeasureDef_90 IsConvexMeasureExistsPred54 (convexMeasureDef_90 contDef_50 R.F))
        (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l)) (convexMeasureDef_90 contDef_50 R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      h_step_hyp_54214 _ _ _ _ _ (h_step_hyp_54214 _ _ _ _ _ E2 CoreArithmeticNs2568) E6
    have h_step_hyp_16726 : ∀ x, Loc (convexMeasureDef_90 IsConvexMeasureExistsPred54 (convexMeasureDef_90 contDef_50 R.F) x) := fun x => ((IsConvexMeasureExistsPred82 _).convex_measure_eq_lem_1760 contDef_50).convex_measure_eq_lem_1760 IsConvexMeasureExistsPred54
    have h_step_hyp_51300 : ∀ x, Loc (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l))
        (convexMeasureDef_90 contDef_50 R.F) x) := fun x =>
      core_arithmetic_eq_lem_1230 (convexMeasureDef_90 contDef_50 R.F) h_step_hyp_1564 fun v =>
        coreArithmeticDef_356 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l)) v x
    have E7 := h_step_hyp_61678 _ _ _ contDef_50⁻¹ h_step_hyp_16726 h_step_hyp_51300 T
    have hInv : convexMeasureDef_90 contDef_50⁻¹ (convexMeasureDef_90 contDef_50 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : convexMeasureDef_90 (contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) R.F = convexMeasureDef_90 contDef_50⁻¹ (convexMeasureDef_90 IsConvexMeasureExistsPred54 (convexMeasureDef_90 contDef_50 R.F)) := by
      rw [hComp, hComp]
    rw [core_arithmetic_eq_lem_24930, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
