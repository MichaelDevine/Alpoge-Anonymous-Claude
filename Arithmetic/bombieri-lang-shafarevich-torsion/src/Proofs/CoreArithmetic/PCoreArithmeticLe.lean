import Proofs.CombinatoricsGraph.CoreArithmeticNs1418Const

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.P
open MatrixLinearNs2372 Matrix Complex
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
variable {g M : ℕ} {w w' : complexAnalyticDef_90 g → ℝ} {f f' : complexAnalyticDef_90 g → ℂ} {n n' a b c : ℤ} {F F' : complexAnalyticDef_90 g → ArtinGaloisNs1088 g} {v : complexAnalyticDef_90 g}

namespace EuclideanPlaneR2

theorem core_arithmetic_le_lem_1300 (g : ℕ) : 2 * g + 16 ≤ polynomial_rings_eq_lem_2 g := le_trans (by nlinarith) Nat.lt_two_pow_self.le

theorem combinatorics_graph_le_lem_1456 (g : ℕ) : (2 : ℝ) * g ≤ polynomial_rings_eq_lem_2 g ∧ (16 : ℝ) ≤ polynomial_rings_eq_lem_2 g := by
  have := core_arithmetic_le_lem_1300 g
  exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩

theorem det_eq_lem_278 (h : MatrixLinearNs1324 g M) : absDef_436 2 (g + 8) ≤ M / 2 ∧ polynomial_rings_eq_lem_2 g ^ 16 ≤ M / 2 := by
  have a : absDef_436 2 (g + 8) ≤ M / 2 := (Nat.le_div_iff_mul_le two_pos).2 (le_trans
    (show 2 ^ (absDef_436 1 (g + 8) + 1) ≤ _ from Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self) h.1)
  refine ⟨a, le_trans ?_ a⟩
  rw [polynomial_rings_eq_lem_2, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (g + 4 + 4) from (Nat.mul_le_mul_right 16 ?_).trans_eq
    (pow_add 2 _ 4).symm)
  clear a h
  induction g with
  | zero => norm_num
  | succ g ih => rw [add_right_comm, pow_succ 2]; exact le_trans (by ring_nf; omega) (Nat.mul_le_mul_right 2 ih)

theorem core_arithmetic_eq_lem_16472 (v : complexAnalyticDef_90 g) (i j : Fin g) : sym v j i = sym v i j := by
  rcases lt_trichotomy i j with h | rfl | h
  exacts [by simp [sym, h.le, h.not_ge], rfl, by simp [sym, h.le, h.not_ge]]

def matrixLinearDef_920 : complexAnalyticDef_90 g →ₗ[ℂ] ArtinGaloisNs1088 g where
  toFun := sym
  map_add' x y := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' z x := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl

theorem core_arithmetic_le_lem_3516 (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g) (i : Fin g) : 0 < polynomialRingsDef_766 v i i ∧ 1 ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ (2 : ℤ) * polynomialRingsDef_766 v i i ^ 2 := by
  have h := core_arithmetic_eq_lem_15176.1 i
  refine ⟨(mul_pos_iff_of_pos_left (by linarith [(combinatorics_graph_le_lem_1456 g).2])).1 (zero_lt_one.trans h), ?_⟩
  rw [zpow_ofNat, ← mul_pow]
  exact one_le_pow₀ h.le

end EuclideanPlaneR2
end CoreArithmeticNs1418.P
