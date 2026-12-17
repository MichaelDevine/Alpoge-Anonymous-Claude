module
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

namespace aux_sym_5167.AuxNs2876.AuxNs695
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {σ τ : Type}

theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 hg hP

theorem mvpoly_lem_83 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.1

theorem aux_lem_8754 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem mvpoly_lem_307 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (i : σ) :
    aux_sym_388 (2 * g) (pderiv i P) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem aux_sym_10023 {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : aux_sym_388 g P) :
    aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

end aux_sym_5167.AuxNs2876.AuxNs695
