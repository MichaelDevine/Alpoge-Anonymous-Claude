import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ}

private theorem core_arithmetic_prop_lem_2308 (hM : ZmodStruct18) (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52}
    {p p' m : ℝ} (h : ConvexMeasureNs1988 S Z p m) (hp : p ≤ p') : ConvexMeasureNs1988 S Z p' m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP h_le_hyp_15198
  exact ⟨E, hM _ Z E p p' hE hp⟩

private theorem core_arithmetic_prop_lem_268 (h_step_hyp_61964 : ZmodStruct4) (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52}
    {p m : ℝ} (h : ConvexMeasureNs1988 S Z p m) (hL : ∀ α, Loc (Z α)) (g : SchemesCurvesNs400) : ConvexMeasureNs1988 S (convexMeasureDef_90 g Z) p m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP h_le_hyp_15198
  exact ⟨_, h_step_hyp_61964 _ Z E p hE hL g⟩

private theorem core_arithmetic_prop_lem_948 (hO : ZmodStruct38) (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z Z' : σ → convexMeasureDef_52}
    {p m π : ℝ} (h : ConvexMeasureNs1988 S Z p m) (IsConvexMeasureExistsPred82 : MatrixLinearNs2764 Z Z' π) : ConvexMeasureNs1988 S Z' (p + π) m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP h_le_hyp_15198
  exact ⟨E, hO _ Z Z' E p π hE IsConvexMeasureExistsPred82⟩

theorem core_arithmetic_eq_lem_13088 : IsCoreArithmeticEqPred1006 := by
  intro core_arithmetic_prop_lem_3032 A d n K hK σ _ _ Z Z' z g hC hz hcard
  obtain ⟨h_step_hyp_51402, -⟩ := core_arithmetic_prop_lem_3032.rep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, zmodZmodDef_144, h_step_hyp_61964, -, -, -, -, -, -, h_step_hyp_34918, -, -, -, -⟩ := core_arithmetic_prop_lem_3032.var
  have hsum : ∑ α, 2 * Real.exp (n * K.S.artinGaloisDef_1300 - z α) ≤ K.π := by
    calc ∑ α, 2 * Real.exp (n * K.S.artinGaloisDef_1300 - z α) ≤ ∑ _α : σ, 2 * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) :=
          Finset.sum_le_sum fun α _ => by
            have := hz α
            gcongr
      _ = (Fintype.card σ : ℝ) * (2 * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K.Q : ℝ) ^ 15 * (2 * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)) := by
          have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
          have := Real.exp_pos (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)
          gcongr
      _ = 2 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) := by ring
      _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.artinGaloisDef_1300 - K.val_fld_6270) := by
          have h₁ := hK.witt_subspace_le_of_submodule_lem_4 (i := 15) (j := 60) (by norm_num)
          have h₂ := hK.core_arithmetic_le_lem_4584 15
          have h₃ := Real.exp_pos (n * K.S.artinGaloisDef_1300 - K.val_fld_6270)
          gcongr
          linarith
      _ ≤ K.π := hK.normDef_24.2.2
  have hπ := hK.normDef_24.1
  have h₀ := h_step_hyp_51402 K.S Z z 0 hC
  have h₁ : ConvexMeasureNs1988 K.S Z K.π 0 := core_arithmetic_prop_lem_2308 h_step_hyp_34918 K.S h₀ (by linarith)
  refine ⟨h₁, core_arithmetic_prop_lem_2308 h_step_hyp_34918 K.S h₁ (by linarith), fun hZ' => ?_⟩
  exact core_arithmetic_prop_lem_2308 h_step_hyp_34918 K.S (core_arithmetic_prop_lem_948 zmodZmodDef_144 K.S (core_arithmetic_prop_lem_268 h_step_hyp_61964 K.S h₁ hC.1 g) hZ') (by linarith)

end Arithmetic2.E.CoreArithmeticNs3364
