import Proofs.NumberField.NumberFieldMvpolyMatrix68
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq4
set_option autoImplicit false

namespace AuxNs3482.C.AuxNs1804
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

section
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem aux_lem_6453 (h : g ≤ g') (p : aux_sym_388 g P) : aux_sym_388 g' P := (aux_sym_3452 σ σ g g' P P).1 h p
theorem aux_sym_4556 : aux_sym_388 g (0 : MvPolynomial σ ℤ) := (aux_sym_3452 σ σ g g 0 0).2.1
theorem mvpoly_lem_228 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := (aux_sym_3452 σ σ 0 0 0 0).2.2.1 i
theorem mvpoly_lem_108 : aux_sym_388 0 (1 : MvPolynomial σ ℤ) := (aux_sym_3452 σ σ 0 0 0 0).2.2.2.1 1 le_rfl
theorem aux_lem_22836 (p : aux_sym_388 g P) (q : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (aux_sym_3452 σ σ g g P (-Q)).2.2.2.2.2.1 p ((aux_sym_3452 σ σ g g Q Q).2.2.2.2.1 q)
theorem aux_lem_18098 (p : aux_sym_388 g P) (q : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) := (aux_sym_3452 σ σ g g' P Q).2.2.2.2.2.2.1 p q
theorem aux_lem_20122 (p : aux_sym_388 g P) (k : ℕ) : aux_sym_388 (k * g) (P ^ k) := (aux_sym_3452 σ σ g g P P).2.2.2.2.2.2.2.1 p k
theorem aux_lem_32102 (p : aux_sym_388 g P) (f : σ → τ) : aux_sym_388 g (rename f P) := (aux_sym_3452 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 p f
theorem aeval_of_mvpoly_lem_7 (p : aux_sym_388 g P) {f : σ → MvPolynomial τ ℤ} (q : ∀ i, aux_sym_388 g' (f i)) : aux_sym_388 (g + g * g') (aeval f P) :=
  (aux_sym_3452 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 p f q
theorem card_sum_of_mvpoly_lem_3 [Fintype τ] {f : τ → MvPolynomial σ ℤ} (q : ∀ i, aux_sym_388 g (f i)) :
    aux_sym_388 (g + card τ) (∑ i, f i) ∧ aux_sym_388 (card τ * g) (∏ i, f i) :=
  (aux_sym_3452 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => q i
theorem det_card_of_mvpoly_lem_2 [Fintype τ] [DecidableEq τ] {M : Matrix τ τ (MvPolynomial σ ℤ)} (q : ∀ i j, aux_sym_388 g (M i j)) :
    aux_sym_388 (card τ * (g + card τ)) M.det := (aux_sym_3452 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M q
theorem coeff_of_mvpoly_lem_4 {R : MvPolynomial (σ ⊕ τ) ℤ} (q : aux_sym_388 g R) (a) : aux_sym_388 g ((sumAlgEquiv ℤ σ τ R).coeff a) :=
  (aux_sym_3452 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R q a
end

end AuxNs3482.C.AuxNs1804
