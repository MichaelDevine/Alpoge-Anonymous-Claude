module
public import Proofs.WittSubspace.PolynomialRingsNs106System

@[expose] public section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs106
open MvPolynomial

theorem weighted_homog_eq_of_mvpoly_poly_lem_2 {ι B : Type} [Fintype ι] [DecidableEq B] {β : ι → B}
    {φ : MvPolynomial ι ℤ} {k : B → ℕ} (h : φ.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (b : B) :
    φ.IsWeightedHomogeneous (fun l => (Pi.single (β l) 1 : B → ℕ) b) (k b) := by
  intro d hd
  have hk := congrFun (h hd) b
  rw [Finsupp.weight_eq_sum] at hk ⊢
  rw [← hk, Finset.sum_apply]
  rfl

theorem deriv_sum_eq_zero_of_mvpoly_poly_lem_16 {ι B F : Type} [Fintype ι] [DecidableEq B] [Field F] {β : ι → B}
    {φ : MvPolynomial ι ℤ} {k : B → ℕ} (h : φ.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (b : B)
    {x : ι → F} (hx : aeval x φ = 0) :
    ∑ l, (Pi.single (β l) 1 : B → ℕ) b • (x l * aeval x (pderiv l φ)) = 0 := by
  have e := congrArg (aeval x) ((weighted_homog_eq_of_mvpoly_poly_lem_2 h b).sum_weight_X_mul_pderiv)
  simpa [map_sum, map_nsmul, hx] using e

theorem witt_subspace_eq_lem_1648 : IsWittSubspaceEqZeroPred10 := by
  intro S F _ x v hyp l hl
  obtain ⟨witt_subspace_eq_zero_lem_174, diff_det_eq_of_matrix_lem_6, -, -⟩ := hyp
  set b := S.β l
  set y : S.ν → F := fun j => (Pi.single (S.β (.inr j)) 1 : S.B → ℕ) b • x (.inr j) with hy
  have hmul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).mulVec y = 0 := by
    funext i
    obtain ⟨k, hk⟩ := S.homogeneous i
    have e := deriv_sum_eq_zero_of_mvpoly_poly_lem_16 hk b (witt_subspace_eq_zero_lem_174 i)
    rw [Fintype.sum_sum_type] at e
    have h0 : ∀ s, (Pi.single (S.β (.inl s)) 1 : S.B → ℕ) b = 0 := fun s =>
      Pi.single_eq_of_ne (Ne.symm (hl s)) _
    simp only [h0, zero_smul, Finset.sum_const_zero, zero_add] at e
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hy]
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, mul_comm]
  have hy0 := Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 hmul
  cases l with
  | inl s => exact absurd rfl (hl s)
  | inr j =>
    have := congrFun hy0 j
    simpa [hy, b] using this

end Arithmetic2.V.PolynomialRingsNs106
