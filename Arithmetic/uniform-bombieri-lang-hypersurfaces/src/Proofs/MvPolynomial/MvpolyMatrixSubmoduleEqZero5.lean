import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.MvPolynomial.MvpolyPolyMatrix106

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_9913
open Matrix MvPolynomial
theorem mvpoly_submodule_eq_zero_of_matrix_lem_2 {k σ μ ν : Type} [Field k] [Fintype σ] [Fintype ν] {R b : ℕ} {M : Matrix μ ν (MvPolynomial σ k)} (l : 16 ≤ R)
    (h1 : Fintype.card σ ≤ R) (h2 : aux_sym_9784 R M) (h3 : ∀ i j, (M i j).totalDegree ≤ R) (e : ack 5 R ≤ b) :
    (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ b}) ∧
    ∀ x d, (∀ i, ((M *ᵥ x) i).totalDegree ≤ d) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ b * (d + 1) :=
  have o := (aux_le_lem_3468 h1 le_rfl l).trans e
  (mvpoly_submodule_eq_zero_of_matrix_lem h1 h2 h3).imp (fun h x z => Submodule.span_mono (fun _ y => And.intro y.1 fun j => (y.2 j).trans o) (h x z))
    fun h x d z => (h x d z).imp fun _ y => ⟨y.1, fun j => (y.2 j).trans (Nat.mul_le_mul_right _ o)⟩
theorem aux_sym_8293 : K.mvpolyMatrixSubmoduleDef_3 := fun _ _ _ _ _ _ _ R M b h1 h2 h3 =>
  mvpoly_submodule_eq_zero_of_matrix_lem_2 (le_trans (by norm_num) b) h1 (of_matrix_card_lem_6 h2 M) h3 (ack_mono_left R (by norm_num : 5 ≤ 6))

end aux_sym_4729.aux_sym_9913
