import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_eq_lem_1230 {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_52) (IsConvexMeasureExistsPred82 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82).comp f

private theorem core_arithmetic_eq_lem_5484 {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : MatrixLinearNs1586 dep → convexMeasureDef_52) (α : MatrixLinearNs1586 dep) (ω : towerBound) :
    G.matrix_linear_exists_lem dep z E α ω = G.matrix_linear_exists_lem dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

private theorem convex_measure_eq_of_zmod_lem_38 {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : MatrixLinearNs1586 dep → convexMeasureDef_52) :
    G.matrix_linear_exists_lem dep z E = fun α ω => G.matrix_linear_exists_lem dep z (fun α' => E α' ω) α :=
  funext fun α => funext fun ω => core_arithmetic_eq_lem_5484 z E α ω

private theorem core_arithmetic_eq_lem_6358 {ι : Type} {dep : ι → ℕ} (g : SchemesCurvesNs400) (z : ι → ℤ) (E : MatrixLinearNs1586 dep → convexMeasureDef_52) :
    convexMeasureDef_90 g (G.matrix_linear_exists_lem dep z E) = G.matrix_linear_exists_lem dep z (convexMeasureDef_90 g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

theorem core_arithmetic_eq_lem_7444 : IsCoreArithmeticEqPred36 := by
  intro core_arithmetic_prop_lem_3032 _ h_step_hyp_16870 h_step_hyp_38194 h_step_hyp_5500 A d n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_step_hyp_26678, -, -, -, -, h_step_hyp_61678, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_38768, h_step_hyp_54214,
    -, -, -, -, -⟩ := core_arithmetic_prop_lem_3032.var
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨contDef_50, h_step_hyp_41970, h_eq_hyp_5348⟩, h_step_hyp_18150, -⟩ := h_step_hyp_5500 K dep τ hN hS R q m hG
  have val_fld_5846 := h_step_hyp_16870 K dep τ hN hS
  have IsConvexMeasureExistsPred82 : ∀ α, Loc (R.Z α) := R.val_fld_160.1
  have hπ := hN.normDef_24.1
  have h_step_hyp_9082 : CoreArithmeticNs82 (fun β : WittSubspaceNs122 dep => (Sum.inr (β, false) : MatrixLinearNs1568 K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_step_hyp_17684 : ∀ β : WittSubspaceNs122 dep, |((y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ℝ)| * Real.exp (matrix_linear_le_lem_4 K dep (.inr (β, true)) + K.val_fld_6270) ≤
      Real.exp (matrix_linear_le_lem_4 K dep (.inr (β, false))) := by
    intro β
    simp only [matrix_linear_le_lem_4]
    calc |((y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ℝ)| * Real.exp (K.val_fld_6270 + K.val_fld_6270)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.val_fld_6270 + K.val_fld_6270) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.val_fld_6270) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.val_fld_610 := Real.exp_le_exp.2 hN.IsSchemesCurvesNeZeroPred10.2.2.2.1
  obtain ⟨IsConvexMeasureExistsPred54, h_integral_le_hyp_12⟩ := h_step_hyp_38194 K hN (fun β : WittSubspaceNs122 dep => (Sum.inr (β, false) : MatrixLinearNs1568 K dep))
    (fun β => .inr (β, true)) (fun β => y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) R.Z (matrix_linear_le_lem_4 K dep) h_step_hyp_9082 hS.card R.val_fld_160 h_step_hyp_17684
  have h_step_hyp_1702 : MatrixLinearNs2764 (convexMeasureDef_90 IsConvexMeasureExistsPred54 (R.Z ∘ Sum.inl)) (fun (x : CoreArithmeticStruct12 K dep) (ω : towerBound) => matrix_linear_exists_lem_20 (coreArithmeticDef_2810 K dep y) R.Z (.inl x) ω)
      (K.π / 4) := h_step_hyp_26678 _ _ _ h_integral_le_hyp_12 fun (x : CoreArithmeticStruct12 K dep) v => v (.inl x)
  have h_eq_hyp_8080 : (fun (x : CoreArithmeticStruct12 K dep) (ω : towerBound) => matrix_linear_exists_lem_20 (coreArithmeticDef_2810 K dep y) R.Z (.inl x) ω) = R.Z ∘ Sum.inl := by
    funext x ω
    exact val_fld_5846.prop_fld_1944 y _ x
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
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.coreArithmeticDef_1504 60) := by ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.coreArithmeticDef_1504 60) := mul_le_mul_of_nonneg_right h_log_hyp_228 hB
      _ = (4 * K.coreArithmeticDef_1504 11 + 3 * K.coreArithmeticDef_1504 73) * K.J := by
          linear_combination 4 * h_eq_hyp_3380 + 3 * h_eq_hyp_7632
      _ ≤ K.coreArithmeticDef_1504 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) matrix_eq_zero_lem_168.le
  ·
    have CoreArithmeticNs3744 : MatrixLinearNs2764 (convexMeasureDef_90 contDef_50 R.F)
        (fun α ω => absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (ArtinGaloisStruct12 K dep τ α)) (K.π / 4) :=
      h_step_hyp_26678 _ _ _ h_step_hyp_41970 fun α v => v (ArtinGaloisStruct12 K dep τ α)
    have h_step_hyp_1564 : ∀ α, Loc (convexMeasureDef_90 contDef_50 R.F α) := fun α => (IsConvexMeasureExistsPred82 _).convex_measure_eq_lem_1760 contDef_50
    have h_step_hyp_62470 : ∀ α, Loc ((fun α ω => absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω)
        (ArtinGaloisStruct12 K dep τ α) : MatrixLinearNs1586 dep → convexMeasureDef_52) α) :=
      fun α => core_arithmetic_eq_lem_1230 R.Z IsConvexMeasureExistsPred82 fun v => absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m) v (ArtinGaloisStruct12 K dep τ α)
    have E2 := h_step_hyp_61678 _ _ _ IsConvexMeasureExistsPred54 h_step_hyp_1564 h_step_hyp_62470 CoreArithmeticNs3744
    have CoreArithmeticNs2568 : MatrixLinearNs2764 (convexMeasureDef_90 IsConvexMeasureExistsPred54 (fun α ω => absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (ArtinGaloisStruct12 K dep τ α)))
        (fun α ω => absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m) (coreArithmeticDef_2810 K dep y fun α' => R.Z α' ω) (ArtinGaloisStruct12 K dep τ α))
        (K.π / 4) :=
      h_step_hyp_26678 _ _ _ h_integral_le_hyp_12 fun α v => absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m) v (ArtinGaloisStruct12 K dep τ α)
    have ArtinGaloisNs896 : (fun α (ω : towerBound) => absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m) (coreArithmeticDef_2810 K dep y fun α' => R.Z α' ω)
          (ArtinGaloisStruct12 K dep τ α)) =
        G.matrix_linear_exists_lem dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l))
          (fun α ω => absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (ArtinGaloisStruct12 K dep τ α)) := by
      funext α ω
      rw [core_arithmetic_eq_lem_5484]
      have h := congrFun (val_fld_5846.prop_fld_1424 (((q : ℕ) : ℤ) ^ m) y fun α' => R.Z α' ω) α
      simp only [Function.comp_apply] at h
      simp only [pow_mul]
      exact h
    rw [ArtinGaloisNs896] at CoreArithmeticNs2568
    have E6 := h_step_hyp_26678 _ _ _ (h_step_hyp_38768 _ _ _ CoreArithmeticNs3744) fun α v => G.matrix_linear_exists_lem dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l)) v α
    rw [← convex_measure_eq_of_zmod_lem_38, ← convex_measure_eq_of_zmod_lem_38] at E6
    have T := h_step_hyp_54214 _ _ _ _ _ (h_step_hyp_54214 _ _ _ _ _ E2 CoreArithmeticNs2568) E6
    have h_step_hyp_16726 : ∀ α, Loc (convexMeasureDef_90 IsConvexMeasureExistsPred54 (convexMeasureDef_90 contDef_50 R.F) α) := fun α => ((IsConvexMeasureExistsPred82 _).convex_measure_eq_lem_1760 contDef_50).convex_measure_eq_lem_1760 IsConvexMeasureExistsPred54
    have h_step_hyp_51300 : ∀ α, Loc (G.matrix_linear_exists_lem dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l)) (convexMeasureDef_90 contDef_50 R.F) α) := by
      intro α
      rw [convex_measure_eq_of_zmod_lem_38]
      exact core_arithmetic_eq_lem_1230 (convexMeasureDef_90 contDef_50 R.F) h_step_hyp_1564 fun v => G.matrix_linear_exists_lem dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l)) v α
    have E7 := h_step_hyp_61678 _ _ _ contDef_50⁻¹ h_step_hyp_16726 h_step_hyp_51300 T
    have hInv : convexMeasureDef_90 contDef_50⁻¹ (convexMeasureDef_90 contDef_50 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : convexMeasureDef_90 (contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) R.F = convexMeasureDef_90 contDef_50⁻¹ (convexMeasureDef_90 IsConvexMeasureExistsPred54 (convexMeasureDef_90 contDef_50 R.F)) := by
      rw [hComp, hComp]
    rw [core_arithmetic_eq_lem_6358, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end Arithmetic2.E.CoreArithmeticNs3364
