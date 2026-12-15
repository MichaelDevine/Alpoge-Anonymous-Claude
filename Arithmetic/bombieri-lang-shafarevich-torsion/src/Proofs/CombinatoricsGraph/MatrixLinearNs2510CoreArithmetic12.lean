import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.MatrixLinear.MatrixLinearNs2510MatrixLinearNs2814
set_option autoImplicit false

open Matrix
open Fintype (card)
namespace CanonicalHeights.P.MatrixLinearNs2510
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_prop_lem_12 (hk : IsMatrixLinearExistsPred430) {x : ι → Q} {y : κ → Q} (h : ∀ j, ∃ i, y j = x i ∨ y j = -x i) : ht y ≤ ht x :=
  (hk ι κ x y).2.2.2.2.2.1 fun j => .inr ((h j).imp fun _ e => e.elim (fun e => ⟨1, IsOfFinOrder.one, by rw [e, one_mul]⟩)
    fun e => ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [e, neg_one_mul]⟩)

theorem polynomial_rings_eq_lem_4394 (hk : IsMatrixLinearExistsPred430) (G : Matrix κ ι Q) {B : ℝ} (h : ∀ i, ht (mvpoly_poly_eq_lem (G i)) ≤ B) : ht (mvpoly_poly_eq_lem fun p : κ × ι => G p.1 p.2) ≤ card κ * B := by
  classical
  have : ∀ s : Finset κ, ht (mvpoly_poly_eq_lem fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1) ≤ s.card * B := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (core_arithmetic_prop_lem_12 hk (x := prod_eq_lem_2 0 (1 : Unit → Q)) fun j => ⟨Fin.elim0, .inl (by cases j <;> simp [mvpoly_poly_eq_lem, prod_eq_lem_2])⟩).trans_eq ((hk Unit Unit 1 1).2.2.2.2.1 0 |>.trans (by simp))
    | insert a s n ih =>
      refine (core_arithmetic_prop_lem_12 hk (x := mvpoly_poly_eq_lem (Sum.elim (G a) fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1)) ?_).trans ((hk _ _ _ _).2.2.2.2.2.2.1.trans ?_)
      · rintro (_ | ⟨i, j⟩)
        · exact ⟨none, .inl rfl⟩
        by_cases e : i = a
        · exact ⟨some (.inl j), .inl (by simp [mvpoly_poly_eq_lem, e])⟩
        · exact ⟨some (.inr (i, j)), .inl (by simp [mvpoly_poly_eq_lem, e])⟩
      · rw [Finset.card_insert_of_notMem n]
        push_cast
        linarith [h a]
  simpa using this Finset.univ

end CanonicalHeights.P.MatrixLinearNs2510

theorem CanonicalHeights.P.matrixLinearDef_1088 (idealDef_134 : CanonicalHeights.IsMatrixLinearLePred100) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (lin : CanonicalHeights.SumStruct4) (matrixCoeffSumDef : CanonicalHeights.MvpolyPolyIdealStruct58) : CanonicalHeights.IsMatrixExistsPred166 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ m => CanonicalHeights.P.MatrixLinearNs2510.matrix_linear_prop_of_matrix_lem idealDef_134 hk lin matrixCoeffSumDef (fun _ _ _ _ G _ => CanonicalHeights.P.MatrixLinearNs2510.polynomial_rings_eq_lem_4394 hk G) m
