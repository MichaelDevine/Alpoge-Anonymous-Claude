module
public import Proofs.PolynomialRings.CoreArithmeticNs58Bounded2
public import Proofs.CombinatoricsGraph.AbelianHeightsZmod376
public import Proofs.MatrixLinear.AbelianHeightsCardEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs58

open Matrix Complex Arithmetic2.PolynomialRingsNs260

variable {g M : ℕ}

def matrixLinearDef_764 (κ : ZmodStruct58 g M) (a : CoreArithmeticNs3768 g M) : combinatoricsGraphDef_64 g :=
  matrixLinearDef_1310 M ^ (κ.2.1 a).val • matrixSumMatrixDef_10 M (κ.1 a)

def sumDef_320 (κ : ZmodStruct58 g M) (E : Fin g → CoreArithmeticNs3768 g M) : combinatoricsGraphDef_64 g :=
  matrixLinearDef_1310 M ^ (κ.2.2.1 + ∑ i, κ.2.1 (E i)).val • matrixDetDef_70 M (κ.1 ∘ E)

def IsSumLtPred6 (κ : ZmodStruct58 g M) (f : Frame g M) : combinatoricsGraphDef_64 g :=
  matrixLinearDef_1310 M ^ (κ.2.2.2 + ∑ s, κ.2.1 (f s)).val • combinatoricsGraphDef_520 M (κ.1 ∘ f)

private theorem matrix_linear_eq_lem_13134 {M : ℕ} (hM : 0 < M) : matrixLinearDef_1310 M ^ (8 * M ^ 2) = 1 := by
  rw [matrixLinearDef_1310, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem zmod_eq_lem_1180 {M : ℕ} (hM : 0 < M) (k : ℕ) :
    matrixLinearDef_1310 M ^ (k : ZMod (8 * M ^ 2)).val = matrixLinearDef_1310 M ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k (8 * M ^ 2), pow_add, pow_mul, matrix_linear_eq_lem_13134 hM, one_pow, one_mul]

private theorem prod_eq_lem_72 (c : matrixDef_596 g → ℂ) (F : matrixDef_596 g → combinatoricsGraphDef_64 g) :
    cardDef_72 (fun s => c s • F s) = (∏ s, c s) • cardDef_72 F := by
  have h : MatrixLinearNs2920.matrixDetDerivDef (fun s => c s • F s) =
      algebraMap ℂ (combinatoricsGraphDef_64 g) (∏ s, c s) * MatrixLinearNs2920.matrixDetDerivDef F := by
    unfold MatrixLinearNs2920.matrixDetDerivDef
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold cardDef_72
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem matrix_linear_eq_lem_6520 (hM : 0 < M) (Γ : MatrixLinearNs1210 g M) (a : CoreArithmeticNs3768 g M) :
    Γ.matrixLinearDef_40 (matrixLinearDef_764 Γ.zmodDef_376 a) = matrixSumMatrixDef_10 M a := by
  rw [matrixLinearDef_764, MatrixLinearNs1210.zmodDef_376, zmod_eq_lem_1180 hM, map_smul, ← Γ.matrix_linear_eq_lem_4808 a]

theorem matrix_linear_eq_lem_11746 (hM : 0 < M) (Γ : MatrixLinearNs1210 g M) (E : Fin g → CoreArithmeticNs3768 g M) :
    Γ.matrixLinearDef_40 (sumDef_320 Γ.zmodDef_376 E) = matrixDetDef_70 M E := by
  have hk : ((Γ.val_fld_1910 : ZMod (8 * M ^ 2)) + ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))) =
      ((Γ.val_fld_1910 + ∑ i, Γ.exponent (E i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.matrixLinearDef_40 (matrixLinearDef_1310 M ^ ((Γ.val_fld_1910 : ZMod (8 * M ^ 2)) +
    ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))).val • matrixDetDef_70 M (Γ.perm ∘ E)) = _
  rw [hk, zmod_eq_lem_1180 hM, map_smul, ← Γ.sum_eq_lem_784 E]

theorem matrix_linear_eq_lem_8584 (hM : 0 < M) (Γ : MatrixLinearNs1210 g M) (f : Frame g M) :
    Γ.matrixLinearDef_40 (IsSumLtPred6 Γ.zmodDef_376 f) = combinatoricsGraphDef_520 M f := by
  have key : combinatoricsGraphDef_520 M f = matrixLinearDef_1310 M ^ (Γ.val_fld_808 + ∑ s, Γ.exponent (f s)) •
      Γ.matrixLinearDef_40 (combinatoricsGraphDef_520 M (Γ.perm ∘ f)) := by
    have hθ : (fun s => matrixSumMatrixDef_10 M (f s)) =
        fun s => matrixLinearDef_1310 M ^ Γ.exponent (f s) • Γ.matrixLinearDef_40 (matrixSumMatrixDef_10 M (Γ.perm (f s))) :=
      funext fun s => Γ.matrix_linear_eq_lem_4808 (f s)
    rw [combinatoricsGraphDef_520, hθ, prod_eq_lem_72, Γ.matrix_linear_eq_lem_7714, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have hk : ((Γ.val_fld_808 : ZMod (8 * M ^ 2)) + ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))) =
      ((Γ.val_fld_808 + ∑ s, Γ.exponent (f s) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.matrixLinearDef_40 (matrixLinearDef_1310 M ^ ((Γ.val_fld_808 : ZMod (8 * M ^ 2)) +
    ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))).val • combinatoricsGraphDef_520 M (Γ.perm ∘ f)) = _
  rw [hk, zmod_eq_lem_1180 hM, map_smul, ← key]

end Arithmetic2.AbelianHeights.CoreArithmeticNs58
