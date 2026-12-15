module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.MatrixLinearNs370Zmod30Part3
public import Proofs.MatrixLinear.LeMatrixLinearEq
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs218
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime]

def matrixAbsDef_6 (n : ℕ) : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, (s.val : ZMod (p ^ n)); 0, 1]

theorem matrix_det_eq_of_zmod_lem_2 (n : ℕ) (v : OnePoint (ZMod p)) : IsUnit (matrixAbsDef_6 n v) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases v with
  | infty => simp [matrixAbsDef_6, Matrix.det_fin_two_of]
  | coe s => simp [matrixAbsDef_6, Matrix.det_fin_two_of]

theorem matrix_linear_eq_of_zmod_lem_186 {n : ℕ} (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixAbsDef_6 n v 0) ![E₁, E₂] = absZmodDef_14 E₁ E₂ v := by
  rw [MatrixLinearNs1332.matrix_linear_eq_lem_2770]
  cases v with
  | infty => funext ω; simp [matrixAbsDef_6, absZmodDef_14]
  | coe s => funext ω; simp [matrixAbsDef_6, absZmodDef_14]

theorem matrix_linear_eq_of_zmod_lem_66 {n : ℕ} (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixAbsDef_6 n v 1) ![E₁, E₂] = absZmodDef_26 E₁ E₂ v := by
  rw [MatrixLinearNs1332.matrix_linear_eq_lem_2770]
  cases v with
  | infty => funext ω; simp [matrixAbsDef_6, absZmodDef_26]
  | coe s => funext ω; simp [matrixAbsDef_6, absZmodDef_26]

theorem zmod_lt_lem_44 {n : ℕ} (hn : 1 ≤ n) : zmodZmodDef_58 p 0 (1 : ZMod (p ^ n)) = 1 := by
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  simp [zmodZmodDef_58, ZMod.val_one]

theorem zmod_lt_lem_30 {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : zmodZmodDef_58 p 0 ((s.val : ℕ) : ZMod (p ^ n)) = s := by
  have hlt : s.val < p ^ n := lt_of_lt_of_le (ZMod.val_lt s) (Nat.le_self_pow (by omega) p)
  unfold zmodZmodDef_58
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem zmod_eq_zero_lem_56 {n : ℕ} : zmodZmodDef_58 p 0 (0 : ZMod (p ^ n)) = 0 := by
  simp [zmodZmodDef_58]

theorem zmod_le_lem_12 {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : zmodZmodDef_58 p 0 (s.cast : ZMod (p ^ n)) = s := by
  rw [← ZMod.natCast_val]
  exact zmod_lt_lem_30 hn s

theorem matrix_linear_eq_of_zmod_lem_74 {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : towerBound → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    zmodZmodDef_18 i (matrixAbsDef_6 n v 0) ![E₁, E₂] = absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, matrixAbsDef_6, absZmodDef_14, Fin.sum_univ_two, zmod_lt_lem_44 hn, zmod_le_lem_12 hn, zmod_eq_zero_lem_56]
  | coe s => simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, matrixAbsDef_6, absZmodDef_14, Fin.sum_univ_two, zmod_lt_lem_44 hn, zmod_le_lem_12 hn, zmod_eq_zero_lem_56]

theorem matrix_linear_eq_of_zmod_lem_100 {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : towerBound → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    zmodZmodDef_18 i (matrixAbsDef_6 n v 1) ![E₁, E₂] = absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, matrixAbsDef_6, absZmodDef_26, Fin.sum_univ_two, zmod_lt_lem_44 hn, zmod_le_lem_12 hn, zmod_eq_zero_lem_56]
  | coe s => simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, matrixAbsDef_6, absZmodDef_26, Fin.sum_univ_two, zmod_lt_lem_44 hn, zmod_le_lem_12 hn, zmod_eq_zero_lem_56]

end AnalyticZeroFree.Cone.ConvexMeasureNs218
