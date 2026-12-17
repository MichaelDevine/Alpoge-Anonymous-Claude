module
public import Foundations.WittVector.WittMvpolyPoly3

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace aux_sym_6310
namespace AuxNs6297
open MvPolynomial
open scoped Polynomial

section Theta
variable {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ]

def aux_sym_153 (v : σ) : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] :=
  aeval fun u => if u = v then Polynomial.X else Polynomial.C (X u)

private theorem poly_eq_lem_57 (v u : σ) : aux_sym_153 (k := k) v (X u) =
    if u = v then Polynomial.X else Polynomial.C (X u) := by
  simp [aux_sym_153]

private theorem poly_eq_lem_181 (v : σ) (a : k) : aux_sym_153 (k := k) v (C a) = Polynomial.C (C a) := by
  simp [aux_sym_153, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem poly_eq_lem_165 (v : σ) : aux_sym_153 (k := k) v (X v) = Polynomial.X := by
  simp [poly_eq_lem_57]
theorem eval_eq_of_mvpoly_lem_51 (v : σ) (f : MvPolynomial σ k) : (aux_sym_153 v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [poly_eq_lem_181, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p u hp =>
    rw [map_mul, Polynomial.eval_mul, hp, poly_eq_lem_57]
    split_ifs with h <;> simp [h]
theorem poly_eq_of_mvpoly_lem_26 {v : σ} {s : Set σ} (aux_sym_6589 : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : aux_sym_153 v g = Polynomial.C g := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hg
  obtain ⟨p, rfl⟩ := hg
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C, poly_eq_lem_181]
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp =>
    rw [map_mul, map_mul, hp, rename_X, poly_eq_lem_57, if_neg (fun h : (u : σ) = v => aux_sym_6589 (h ▸ u.2)),
      Polynomial.C_mul]
def AuxNs4237 (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem AuxNs4237.add (hP : AuxNs4237 S P) (hQ : AuxNs4237 S Q) : AuxNs4237 S (P + Q) := by
  intro r
  rw [Polynomial.coeff_add]
  exact S.add_mem (hP r) (hQ r)
theorem AuxNs4237.aux_sym_60 (hP : AuxNs4237 S P) (hQ : AuxNs4237 S Q) : AuxNs4237 S (P - Q) := by
  intro r
  rw [Polynomial.coeff_sub]
  exact S.sub_mem (hP r) (hQ r)
theorem AuxNs4237.mul (hP : AuxNs4237 S P) (hQ : AuxNs4237 S Q) : AuxNs4237 S (P * Q) := by
  intro r
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hP x.1) (hQ x.2)
theorem AuxNs4237.C {a : MvPolynomial σ k} (ha : a ∈ S) : AuxNs4237 S (Polynomial.C a) := by
  intro r
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [ha, S.zero_mem]
theorem AuxNs4237.aux_lem_139 (m : ℕ) : AuxNs4237 S (Polynomial.X ^ m) := by
  intro r
  rw [Polynomial.coeff_X_pow]
  split_ifs
  exacts [S.one_mem, S.zero_mem]
theorem AuxNs4237.X : AuxNs4237 S Polynomial.X := by
  simpa using AuxNs4237.aux_lem_139 (S := S) 1
theorem AuxNs4237.aux_lem_224 (hP : AuxNs4237 S P) : AuxNs4237 S (Polynomial.derivative P) := by
  intro r
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (Subalgebra.natCast_mem S r) S.one_mem)
theorem of_mvpoly_lem_406 {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    AuxNs4237 (supported k (s \ {v})) (aux_sym_153 v f) := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hf
  obtain ⟨p, rfl⟩ := hf
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, poly_eq_lem_181]
    exact AuxNs4237.C (Subalgebra.algebraMap_mem _ a)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p u hp =>
    rw [map_mul, map_mul, rename_X, poly_eq_lem_57]
    refine hp.mul ?_
    split_ifs with h
    exacts [AuxNs4237.X, AuxNs4237.C (X_mem_supported.mpr ⟨u.2, h⟩)]
theorem eval_eq_lem_124 {v : σ} {s : Set σ} (aux_sym_6589 : v ∉ s) (hP : AuxNs4237 (supported k s) P) :
    aux_sym_153 v (P.eval (X v)) = P := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, poly_eq_lem_165, poly_eq_of_mvpoly_lem_26 aux_sym_6589 (hP r)]
theorem eq_zero_of_eval_lem_2 {v : σ} {s : Set σ} (aux_sym_6589 : v ∉ s) (hP : AuxNs4237 (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← eval_eq_lem_124 aux_sym_6589 hP, h, map_zero]
end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def aux_sym_7769 (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem coeff_eq_of_derivation_poly_lem (δ : Derivation k A A) (P : A[X]) (r : ℕ) :
    (aux_sym_7769 δ P).coeff r = δ (P.coeff r) := by
  simp only [aux_sym_7769, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
theorem poly_eval_eq_of_derivation_lem_3 (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (aux_sym_7769 δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have aux_sym_1264 : ∀ P Q : A[X], aux_sym_7769 δ (P + Q) = aux_sym_7769 δ P + aux_sym_7769 δ Q := fun P Q => by
    ext; simp [coeff_eq_of_derivation_poly_lem]
  have h_step_16576 : ∀ n (a : A), aux_sym_7769 δ (Polynomial.monomial n a) = Polynomial.monomial n (δ a) :=
    fun n a => by ext; simp [coeff_eq_of_derivation_poly_lem, Polynomial.coeff_monomial, apply_ite δ]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add, hP, hQ, aux_sym_1264, Polynomial.derivative_add]
    ring
  | monomial n a =>
    simp [h_step_16576, Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    ring
end Dc

end AuxNs6297
end aux_sym_6310
