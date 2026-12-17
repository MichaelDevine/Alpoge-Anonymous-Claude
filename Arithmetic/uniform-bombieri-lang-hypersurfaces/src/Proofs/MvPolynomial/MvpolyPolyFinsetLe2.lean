import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
import Proofs.MvPolynomial.MvpolyPolyMatrix85

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs924
open MvPolynomial

theorem aux_le_lem_3538 {k R : ℕ} (h : 4 * k ≤ R) : aux_sym_9569^[k] R ≤ A 1 R := (aux_lem_28344 h).trans (ack_le_ack (by omega) le_rfl)
theorem aux_le_lem_5047 {k R : ℕ} (b : aux_sym_6058 R) (h : k ≤ 16384 := by omega) : aux_sym_9569^[k] R ≤ A 1 R := aux_le_lem_3538 (by unfold aux_sym_6058 at b; omega)
section
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {x y : K} {P Q : MvPolynomial σ K} {s : Finset α}
theorem aux_sym_8505 (h : aux_sym_1701 R x) (l : R ≤ R') : aux_sym_1701 R' x := aux_sym_10453.mono h l
theorem aux_lem_863 (h : aux_sym_1701 R x) : 1 ≤ R := aux_sym_10453.aux_sym_233 h
theorem aux_lem_17504 {c : ℤ} (h : |c| ≤ R) (p : 1 ≤ R) : aux_sym_1701 R (c : K) := aux_lem_6995 h p
theorem aux_sym_738 (p : 1 ≤ R) : aux_sym_1701 R (0 : K) := aux_lem_18898 p
theorem aux_lem_16060 (h : aux_sym_1701 R x) (h' : aux_sym_1701 R y) (l : 2 ≤ R) : aux_sym_1701 (aux_sym_9569^[4] R) (x + y) := aux_sym_10453.add h h' l
theorem aux_lem_24486 (h : aux_sym_1701 R x) (h' : aux_sym_1701 R y) (l : 2 ≤ R) : aux_sym_1701 (aux_sym_9569^[4] R) (x * y) := aux_sym_10453.mul h h' l
theorem sum_mem_of_card_lem_2 {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, aux_sym_1701 R (f a)) : aux_sym_1701 (aux_sym_9569^[4] R) (∑ a ∈ s, f a) := sum_lem_118 c h
theorem prod_lem_103 {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, aux_sym_1701 R (f a)) : aux_sym_1701 (aux_sym_9569^[4] R) (∏ a ∈ s, f a) := aux_lem_20563 c h
theorem aux_sym_2248 (h : AuxNs30 R P) (l : R ≤ R') : AuxNs30 R' P := aux_sym_5458.mono h l
theorem mvpoly_lem_295 (h : aux_sym_1701 R x) : AuxNs30 R (C x : MvPolynomial σ K) := mvpoly_lem_7 h
theorem aux_sym_10128 (l : 1 ≤ R) (i : σ) : AuxNs30 R (X i : MvPolynomial σ K) := aux_lem_9780 l i
theorem sum_of_card_lem_2 {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, AuxNs30 R (f a)) : AuxNs30 (aux_sym_9569^[4] R) (∑ a ∈ s, f a) := sum_mem_of_finset_lem_68 c h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem prod_mem_lem_28 {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, AuxNs30 R (f a)) : AuxNs30 (aux_sym_9569^[8] R) (∏ a ∈ s, f a) :=
  prod_mem_of_mvpoly_finset_lem n c h
theorem aux_lem_8308 (h : AuxNs30 R P) (h' : AuxNs30 R Q) (l : 2 ≤ R) : AuxNs30 (aux_sym_9569^[8] R) (P * Q) := aux_sym_5458.mul n h h' l
theorem of_mvpoly_card_lem_2 [Fintype τ] (n' : Fintype.card τ ≤ R) (l : 2 ≤ R) {f : τ → MvPolynomial σ K} {T : MvPolynomial τ K}
    (h : ∀ i, AuxNs30 R (f i)) (t : AuxNs30 R T) : AuxNs30 (aux_sym_9569^[28] R) (bind₁ f T) := of_mvpoly_card_lem_12 n n' l h t
end
variable {K : Type} [Field K] {R : ℕ} {z : K}
theorem aux_lem_4805 (h : aux_sym_1701 R z) : aux_sym_1701 R z⁻¹ := aux_sym_10453.aux_decl_130 h
theorem aux_sym_1293 {p : Polynomial K} (l : 2 ≤ R) (p0 : p ≠ 0) (d : p.natDegree ≤ R) (h : ∀ i, aux_sym_1701 R (p.coeff i)) (e : p.eval z = 0) :
    aux_sym_1701 (aux_sym_9569^[8] R) z := of_poly_coeff_lem_11 l p0 d h e

end aux_sym_4729.AuxNs924
