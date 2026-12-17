import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.MvPolynomial.MvpolyPolyMatrix2
set_option autoImplicit false

open Matrix
open Fintype (card)
namespace aux_sym_3085.P.AuxNs5918
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_sym_60 (hk : aux_sym_7685) {x : ι → Q} {y : κ → Q} (h : ∀ j, ∃ i, y j = x i ∨ y j = -x i) : ht y ≤ ht x :=
  (hk ι κ x y).2.2.2.2.2.1 fun j => .inr ((h j).imp fun _ e => e.elim (fun e => ⟨1, IsOfFinOrder.one, by rw [e, one_mul]⟩)
    fun e => ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [e, neg_one_mul]⟩)

theorem aux_sym_6674 (hk : aux_sym_7685) (G : Matrix κ ι Q) {B : ℝ} (h : ∀ i, ht (aux_sym_62 (G i)) ≤ B) : ht (aux_sym_62 fun p : κ × ι => G p.1 p.2) ≤ card κ * B := by
  classical
  have : ∀ s : Finset κ, ht (aux_sym_62 fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1) ≤ s.card * B := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (aux_sym_60 hk (x := aux_sym_176 0 (1 : Unit → Q)) fun j => ⟨Fin.elim0, .inl (by cases j <;> simp [aux_sym_62, aux_sym_176])⟩).trans_eq ((hk Unit Unit 1 1).2.2.2.2.1 0 |>.trans (by simp))
    | insert a s n ih =>
      refine (aux_sym_60 hk (x := aux_sym_62 (Sum.elim (G a) fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1)) ?_).trans ((hk _ _ _ _).2.2.2.2.2.2.1.trans ?_)
      · rintro (_ | ⟨i, j⟩)
        · exact ⟨none, .inl rfl⟩
        by_cases e : i = a
        · exact ⟨some (.inl j), .inl (by simp [aux_sym_62, e])⟩
        · exact ⟨some (.inr (i, j)), .inl (by simp [aux_sym_62, e])⟩
      · rw [Finset.card_insert_of_notMem n]
        push_cast
        linarith [h a]
  simpa using this Finset.univ

end aux_sym_3085.P.AuxNs5918

theorem aux_sym_3085.P.aux_sym_7377 (aux_sym_4982 : aux_sym_3085.auxDef_8356) (hk : aux_sym_3085.aux_sym_7685) (lin : aux_sym_3085.aux_sym_556) (aux_sym_7111 : aux_sym_3085.mvpolyIdealCardDef_3) : aux_sym_3085.aux_sym_7264 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ m => aux_sym_3085.P.AuxNs5918.aux_sym_216 aux_sym_4982 hk lin aux_sym_7111 (fun _ _ _ _ G _ => aux_sym_3085.P.AuxNs5918.aux_sym_6674 hk G) m
