import Proofs.MvPolynomial.MvpolyMatrixDet5

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.P
open aux_sym_9078 Matrix Complex
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
variable {g M : ℕ} {w w' : complexDef_360 g → ℝ} {f f' : complexDef_360 g → ℂ} {n n' a b c : ℤ} {F F' : complexDef_360 g → aux_sym_3628 g} {v : complexDef_360 g}

namespace AuxNs119

theorem aux_le_lem_1879 (g : ℕ) : 2 * g + 16 ≤ aux_sym_6 g := le_trans (by nlinarith) Nat.lt_two_pow_self.le

theorem aux_le_lem_5009 (g : ℕ) : (2 : ℝ) * g ≤ aux_sym_6 g ∧ (16 : ℝ) ≤ aux_sym_6 g := by
  have := aux_le_lem_1879 g
  exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩

theorem aux_sym_8482 (h : aux_sym_5128 g M) : aux_sym_8248 2 (g + 8) ≤ M / 2 ∧ aux_sym_6 g ^ 16 ≤ M / 2 := by
  have a : aux_sym_8248 2 (g + 8) ≤ M / 2 := (Nat.le_div_iff_mul_le two_pos).2 (le_trans
    (show 2 ^ (aux_sym_8248 1 (g + 8) + 1) ≤ _ from Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self) h.1)
  refine ⟨a, le_trans ?_ a⟩
  rw [aux_sym_6, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (g + 4 + 4) from (Nat.mul_le_mul_right 16 ?_).trans_eq
    (pow_add 2 _ 4).symm)
  clear a h
  induction g with
  | zero => norm_num
  | succ g ih => rw [add_right_comm, pow_succ 2]; exact le_trans (by ring_nf; omega) (Nat.mul_le_mul_right 2 ih)

theorem aux_lem_21318 (v : complexDef_360 g) (i j : Fin g) : sym v j i = sym v i j := by
  rcases lt_trichotomy i j with h | rfl | h
  exacts [by simp [sym, h.le, h.not_ge], rfl, by simp [sym, h.le, h.not_ge]]

def linearMapDef_78 : complexDef_360 g →ₗ[ℂ] aux_sym_3628 g where
  toFun := sym
  map_add' x y := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' z x := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl

theorem aux_le_lem_5359 (aux_sym_6589 : v ∈ aux_sym_6687 g) (i : Fin g) : 0 < aux_sym_6666 v i i ∧ 1 ≤ (aux_sym_6 g : ℝ) ^ (2 : ℤ) * aux_sym_6666 v i i ^ 2 := by
  have h := aux_sym_6589.1 i
  refine ⟨(mul_pos_iff_of_pos_left (by linarith [(aux_le_lem_5009 g).2])).1 (zero_lt_one.trans h), ?_⟩
  rw [zpow_ofNat, ← mul_pow]
  exact one_le_pow₀ h.le

end AuxNs119
end aux_sym_3620.P
