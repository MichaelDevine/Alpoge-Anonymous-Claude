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

theorem poly_eq_lem_165 (v : σ) : aux_sym_153 (k := k) v (X v) = Polynomial.X := by simp [aux_sym_153]

theorem eval_eq_of_mvpoly_lem_51 (v : σ) (f : MvPolynomial σ k) : (aux_sym_153 v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [aux_sym_153, Polynomial.algebraMap_apply]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f u hf =>
    rw [map_mul, Polynomial.eval_mul, hf]
    simp only [aux_sym_153, aeval_X]
    split_ifs with h <;> simp [h]

theorem poly_eq_of_mvpoly_lem_26 {v : σ} {s : Set σ} (aux_sym_6589 : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : aux_sym_153 v g = Polynomial.C g := by
  rw [supported_eq_adjoin_X] at hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    have : u ≠ v := fun h => aux_sym_6589 (h ▸ hu)
    simp [aux_sym_153, this]
  | algebraMap r => simp [aux_sym_153, Polynomial.algebraMap_apply]
  | add x y _ _ hx hy => rw [map_add, hx, hy, Polynomial.C_add]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, Polynomial.C_mul]

def AuxNs4237 (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem AuxNs4237.add (hP : AuxNs4237 S P) (hQ : AuxNs4237 S Q) : AuxNs4237 S (P + Q) := fun r => by
  rw [Polynomial.coeff_add]; exact S.add_mem (hP r) (hQ r)

theorem AuxNs4237.aux_sym_60 (hP : AuxNs4237 S P) (hQ : AuxNs4237 S Q) : AuxNs4237 S (P - Q) := fun r => by
  rw [Polynomial.coeff_sub]; exact S.sub_mem (hP r) (hQ r)

theorem AuxNs4237.mul (hP : AuxNs4237 S P) (hQ : AuxNs4237 S Q) : AuxNs4237 S (P * Q) := fun r => by
  rw [Polynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _)

theorem AuxNs4237.C {a : MvPolynomial σ k} (ha : a ∈ S) : AuxNs4237 S (Polynomial.C a) := fun r => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

theorem AuxNs4237.aux_lem_139 (m : ℕ) : AuxNs4237 S (Polynomial.X ^ m) := fun r => by
  rw [Polynomial.coeff_X_pow]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem AuxNs4237.X : AuxNs4237 S Polynomial.X := by
  simpa using AuxNs4237.aux_lem_139 (S := S) 1

theorem AuxNs4237.aux_lem_224 (hP : AuxNs4237 S P) : AuxNs4237 S (Polynomial.derivative P) := fun r => by
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (S.natCast_mem r) S.one_mem)

theorem of_mvpoly_lem_406 {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    AuxNs4237 (supported k (s \ {v})) (aux_sym_153 v f) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases h : u = v
    · simp only [aux_sym_153, aeval_X, h, if_true]; exact AuxNs4237.X
    · simp only [aux_sym_153, aeval_X, h, if_false]
      exact AuxNs4237.C (X_mem_supported.mpr ⟨hu, h⟩)
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply]
    exact AuxNs4237.C (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

theorem eval_eq_lem_124 {v : σ} {s : Set σ} (aux_sym_6589 : v ∉ s) (hP : AuxNs4237 (supported k s) P) :
    aux_sym_153 v (P.eval (X v)) = P := by
  calc aux_sym_153 v (P.eval (X v))
      = aux_sym_153 v (∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * X v ^ r) := by
        rw [Polynomial.eval_eq_sum_range]
    _ = ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r := by
        simp only [map_sum, map_mul, map_pow, poly_eq_of_mvpoly_lem_26 aux_sym_6589 (hP _), poly_eq_lem_165]
    _ = P := P.as_sum_range_C_mul_X_pow.symm

theorem eq_zero_of_eval_lem_2 {v : σ} {s : Set σ} (aux_sym_6589 : v ∉ s) (hP : AuxNs4237 (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← eval_eq_lem_124 aux_sym_6589 hP, h, map_zero]

end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def aux_sym_7769 (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem coeff_eq_of_derivation_poly_lem (δ : Derivation k A A) (P : A[X]) (r : ℕ) : (aux_sym_7769 δ P).coeff r = δ (P.coeff r) := by
  classical
  simp only [aux_sym_7769, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]

theorem poly_eval_eq_of_derivation_lem_3 (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (aux_sym_7769 δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have hd : Polynomial.derivative P = ∑ r ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff r * r) * Polynomial.X ^ (r - 1) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, Polynomial.derivative_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, hd, aux_sym_7769]
  simp only [map_sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end Dc

end AuxNs6297
end aux_sym_6310
