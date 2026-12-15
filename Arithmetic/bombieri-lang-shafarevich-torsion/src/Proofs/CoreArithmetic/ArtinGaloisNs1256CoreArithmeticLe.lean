module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinearNs1432
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Arithmetic2.ArtinGaloisNs1256
open Arithmetic2.V.EffectiveForm

variable {G : ℕ → ℕ}

theorem core_arithmetic_le_lem_6434 (h : CoreArithmeticNs3170 G) (b : ℕ) : 10 * (b + 1) ^ 3 ≤ G^[4] b := by
  have h₁ : b + 1 ≤ G^[2] b := h.up (i := 1) (by simpa using h.core_arithmetic_le_lem_36 b) (by norm_num)
  have h₂ : 3 ≤ G^[2] b := le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 b)
  have h₃ : 10 ≤ G^[3] b := h.up (le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 b)) (by norm_num)
  exact h.tensor_liouville_le_lem_8 h₃ (h.artin_galois_le_of_nat_deg_lem h₁ h₂)

theorem abs_le_lem_1568 (h : CoreArithmeticNs3170 G) (n g : ℕ) : degreeBound n g ≤ G^[5 * n] g := by
  induction n generalizing g with
  | zero => simp [degreeBound]
  | succ n ih =>
    have hs : degreeBound n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3 ≤ G^[5 * n + 1] (10 * (g + 1) ^ 3) :=
      h.log_le_lem_14 (ih _) (h.core_arithmetic_le_lem_262 _ _)
    exact h.up (hs.trans (h.core_arithmetic_le_lem_6198 (5 * n + 1) (core_arithmetic_le_lem_6434 h g))) (by omega)

theorem core_arithmetic_eq_lem_8336 : IsMatrixLinearEqPred1172 := by
  intro G G' matrix_eq_zero_lem_168 n g hn
  have h := matrix_eq_zero_lem_168.1
  have h₅ : 5 * g ≤ G^[99] g :=
    h.up (h.tensor_liouville_le_lem_8 (i := 2) (le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 g)) (h.core_arithmetic_le_lem_262 2 g)) (by norm_num)
  calc degreeBound n g ≤ G^[5 * n] g := abs_le_lem_1568 h n g
    _ ≤ G^[5 * g] g := h.core_arithmetic_le_lem_2330 (by omega) le_rfl
    _ ≤ jump G g := h.core_arithmetic_le_lem_3712 h₅
    _ ≤ G' g := by simpa using matrix_eq_zero_lem_168.2 g

end Arithmetic2.ArtinGaloisNs1256
