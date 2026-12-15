import Proofs.PolynomialRings.ContainsSpecialLinearMatrixDetCoeff
import Proofs.MatrixLinear.ContainsSpecialLinearDetLeMatrixPart2
import Proofs.MatrixLinear.MatrixLinearNs1338MvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs1338DetCardMem
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs2312.ContainsSpecialLinear
open MvPolynomial Module ArtinGaloisNs3042 ArtinGaloisNs2890
noncomputable section
variable {L : Type} [Field L] (O : ValuationSubring L) {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem det_val_le_of_matrix_lem_4 (A : Matrix ι ι L) (n : ι → O.ValueGroup) (h : ∀ i j, O.valuation (A i j) ≤ n j) :
    O.valuation A.det ≤ ∏ j, n j := ArtinGaloisNs2890.ContainsSpecialLinear.det_val_le_of_matrix_lem_4 O A n h
theorem finrank_det_le_of_submodule_matrix_lem (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (S : Submodule L (ι → L)) (t : O.ValueGroup)
    (h : ∀ c ∈ S, (∀ i, c i ∈ O) → ∀ j, O.valuation (Matrix.vecMul c A j) ≤ t) : O.valuation A.det ≤ t ^ finrank L S :=
  ArtinGaloisNs2890.ContainsSpecialLinear.finrank_det_le_of_submodule_matrix_lem O A hA S t h
theorem det_card_le_of_matrix_lem_40 (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (C : Matrix ι' ι L) (B : Matrix ι ι' L) (t : O.ValueGroup)
    (n : ι' → O.ValueGroup) (h : ∀ i j, O.valuation ((C * A) i j) ≤ t) (hB : ∀ j i, O.valuation (B j i) ≤ n i) :
    O.valuation (C * B).det * O.valuation A.det ≤ t ^ Fintype.card ι' * ∏ i, n i := ArtinGaloisNs2890.ContainsSpecialLinear.det_card_le_of_matrix_lem_40 O A hA C B t n h hB
theorem matrix_det_card_eq_lem_8 [CharZero L] (χ : Matrix ι ι L →* L) (M : Matrix ι ι L) (h : M.det ≠ 0) :
    χ M ^ Fintype.card ι = χ (M.det • (1 : Matrix ι ι L)) := ArtinGaloisNs2890.ContainsSpecialLinear.matrix_det_card_eq_lem_8 χ M h
theorem submodule_card_exists_of_mvpoly_poly_lem [CharZero L] (hO : ∀ q : ℚ, (q : L) ∈ O) (y : ι' → ι → L) :
    ∃ c : ι → ℕ, ∀ i, O.valuation (∑ a, c a * y i a) = valDef_34 O (y i) := ArtinGaloisNs2890.ContainsSpecialLinear.submodule_card_exists_of_mvpoly_poly_lem O hO y

variable {N : ℕ}
theorem matrix_det_ne_zero_of_lin_indep_coeff_lem {n m : ℕ} (g : Fin n → MatrixLinearNs70 L N) (hg : LinearIndependent L g) (hm : ∀ a, (g a).IsHomogeneous m)
    (E : Fin n → Subfield L) (z : Fin n → ArtinGaloisStruct14 L N) (hc : ∀ i a α, (g a).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i)
    (h : ∀ i, IsMatrixDetCoeffEqZeroPred (E i) (z i)) : (Matrix.of fun a i => eval (z i) (g a)).det ≠ 0 :=
  MatrixLinearNs1338.matrix_det_ne_zero_of_lin_indep_coeff_lem g hg hm E z hc hz h
theorem card_le_lem_672 (k : ℕ) : Fintype.card (MatrixLinearNs1768 N k) = (k + N).choose N :=
  MatrixLinearNs1338.card_le_lem_672 k
theorem card_le_lem_430 {k k' : ℕ} (h : k ≤ k') : Fintype.card (MatrixLinearNs1768 N k) ≤ Fintype.card (MatrixLinearNs1768 N k') :=
  MatrixLinearNs1338.card_le_lem_430 h
theorem card_le_lem_1064 (n b : ℕ) : Fintype.card (MatrixLinearNs1768 N (8 * n + b)) ≤ 2 ^ N * Fintype.card (MatrixLinearNs1768 N (4 * n + b)) :=
  MatrixLinearNs1338.card_le_lem_1064 n b
theorem card_le_lem_568 (hN : 1 ≤ N) {n b : ℕ} (hb : b + 2 ≤ n) :
    4 * Fintype.card (MatrixLinearNs1768 N (2 * n + b)) ≤ 3 * Fintype.card (MatrixLinearNs1768 N (4 * n + b)) :=
  MatrixLinearNs1338.card_le_lem_568 hN hb
theorem matrix_linear_prop_of_submodule_deg_lem (k : ℕ) : ∃ μ : Basis (MatrixLinearNs1768 N k) L (homogeneousSubmodule (Fin (N + 1)) L k),
    ∀ α, (μ α : MatrixLinearNs70 L N) = X 0 ^ (k - α.1.degree) * ∏ i : Fin N, X i.succ ^ α.1 i :=
  MatrixLinearNs1338.matrix_linear_prop_of_submodule_deg_lem k
theorem submodule_prop_of_sum_lem {s b₀ : ℕ} (Φ : Fin (N + 1) → MatrixLinearNs70 L N) (hΦ : ∀ i, (Φ i).IsHomogeneous s)
    (A : Fin (N + 1) → Fin (N + 1) → MatrixLinearNs70 L N) (h : ∀ j, X j ^ b₀ = ∑ i, A j i * Φ i) (a k : ℕ)
    (hk : k = a * s + (N + 1) * b₀) :
    ∃ g : Basis (MatrixLinearNs1768 N k) L (homogeneousSubmodule (Fin (N + 1)) L k), ∀ α, IsProdExistsPred Φ a ((N + 1) * b₀) (g α) :=
  MatrixLinearNs1338.submodule_prop_of_sum_lem Φ hΦ A h a k hk

end
end PolynomialRingsNs2312.ContainsSpecialLinear
