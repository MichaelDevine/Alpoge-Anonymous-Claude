import Proofs.MvPolynomial.MvpolySubfieldCoeff
import Proofs.Valuation.ValuationMvpolyPolyLe
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq9
import Proofs.MvPolynomial.MvpolyMatrixDetMem6
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6818.aux_sym_6058
open MvPolynomial Module aux_sym_10583 aux_sym_10004
noncomputable section
variable {L : Type} [Field L] (O : ValuationSubring L) {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem det_prod_le_of_matrix_lem_6 (A : Matrix ι ι L) (n : ι → O.ValueGroup) (h : ∀ i j, O.valuation (A i j) ≤ n j) :
    O.valuation A.det ≤ ∏ j, n j := aux_sym_10004.aux_sym_6058.det_prod_le_of_matrix_lem_6 O A n h
theorem aux_sym_5283 (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (S : Submodule L (ι → L)) (t : O.ValueGroup)
    (h : ∀ c ∈ S, (∀ i, c i ∈ O) → ∀ j, O.valuation (Matrix.vecMul c A j) ≤ t) : O.valuation A.det ≤ t ^ finrank L S :=
  aux_sym_10004.aux_sym_6058.aux_sym_5283 O A hA S t h
theorem aux_lem_26327 (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (C : Matrix ι' ι L) (B : Matrix ι ι' L) (t : O.ValueGroup)
    (n : ι' → O.ValueGroup) (h : ∀ i j, O.valuation ((C * A) i j) ≤ t) (hB : ∀ j i, O.valuation (B j i) ≤ n i) :
    O.valuation (C * B).det * O.valuation A.det ≤ t ^ Fintype.card ι' * ∏ i, n i := aux_sym_10004.aux_sym_6058.aux_lem_26327 O A hA C B t n h hB
theorem matrix_det_eq_lem_100 [CharZero L] (χ : Matrix ι ι L →* L) (M : Matrix ι ι L) (h : M.det ≠ 0) :
    χ M ^ Fintype.card ι = χ (M.det • (1 : Matrix ι ι L)) := aux_sym_10004.aux_sym_6058.matrix_det_eq_lem_100 χ M h
theorem aux_lem_8004 [CharZero L] (hO : ∀ q : ℚ, (q : L) ∈ O) (y : ι' → ι → L) :
    ∃ c : ι → ℕ, ∀ i, O.valuation (∑ a, c a * y i a) = aux_sym_9734 O (y i) := aux_sym_10004.aux_sym_6058.aux_lem_8004 O hO y

variable {N : ℕ}
theorem matrix_det_ne_zero_of_lin_indep_lem_6 {n m : ℕ} (g : Fin n → AuxNs223 L N) (hg : LinearIndependent L g) (hm : ∀ a, (g a).IsHomogeneous m)
    (E : Fin n → Subfield L) (z : Fin n → auxDef_270 L N) (hc : ∀ i a α, (g a).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i)
    (h : ∀ i, subfieldCoeffEvalDef (E i) (z i)) : (Matrix.of fun a i => eval (z i) (g a)).det ≠ 0 :=
  AuxNs3360.matrix_det_ne_zero_of_lin_indep_lem_6 g hg hm E z hc hz h
theorem card_eq_lem_110 (k : ℕ) : Fintype.card (aux_sym_6957 N k) = (k + N).choose N :=
  AuxNs3360.card_eq_lem_110 k
theorem card_le_lem_158 {k k' : ℕ} (h : k ≤ k') : Fintype.card (aux_sym_6957 N k) ≤ Fintype.card (aux_sym_6957 N k') :=
  AuxNs3360.card_le_lem_158 h
theorem card_le_lem_368 (n b : ℕ) : Fintype.card (aux_sym_6957 N (8 * n + b)) ≤ 2 ^ N * Fintype.card (aux_sym_6957 N (4 * n + b)) :=
  AuxNs3360.card_le_lem_368 n b
theorem card_le_lem_204 (hN : 1 ≤ N) {n b : ℕ} (hb : b + 2 ≤ n) :
    4 * Fintype.card (aux_sym_6957 N (2 * n + b)) ≤ 3 * Fintype.card (aux_sym_6957 N (4 * n + b)) :=
  AuxNs3360.card_le_lem_204 hN hb
theorem aux_eq_lem_5434 (k : ℕ) : ∃ μ : Basis (aux_sym_6957 N k) L (homogeneousSubmodule (Fin (N + 1)) L k),
    ∀ α, (μ α : AuxNs223 L N) = X 0 ^ (k - α.1.degree) * ∏ i : Fin N, X i.succ ^ α.1 i :=
  AuxNs3360.aux_eq_lem_5434 k
theorem exists_of_sum_lem {s b₀ : ℕ} (Φ : Fin (N + 1) → AuxNs223 L N) (hΦ : ∀ i, (Φ i).IsHomogeneous s)
    (A : Fin (N + 1) → Fin (N + 1) → AuxNs223 L N) (h : ∀ j, X j ^ b₀ = ∑ i, A j i * Φ i) (a k : ℕ)
    (hk : k = a * s + (N + 1) * b₀) :
    ∃ g : Basis (aux_sym_6957 N k) L (homogeneousSubmodule (Fin (N + 1)) L k), ∀ α, prodDef_13 Φ a ((N + 1) * b₀) (g α) :=
  AuxNs3360.exists_of_sum_lem Φ hΦ A h a k hk

end
end AuxNs6818.aux_sym_6058
