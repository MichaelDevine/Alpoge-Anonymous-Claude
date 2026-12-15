module
public import Foundations.WittJets.WittJetPolynomialsWittPolynomialRingsNs1934

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittJetPolynomials
namespace PolynomialRingsThetaNs2
open MvPolynomial
open scoped Polynomial

section Theta
variable {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ]

def matrixLinearDef_20 (v : σ) : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] :=
  aeval fun u => if u = v then Polynomial.X else Polynomial.C (X u)

private theorem poly_eq_lem_86 (v u : σ) : matrixLinearDef_20 (k := k) v (X u) =
    if u = v then Polynomial.X else Polynomial.C (X u) := by
  simp [matrixLinearDef_20]

private theorem mvpoly_poly_eq_lem_2376 (v : σ) (a : k) : matrixLinearDef_20 (k := k) v (C a) = Polynomial.C (C a) := by
  simp [matrixLinearDef_20, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem mvpoly_poly_eq_lem_2204 (v : σ) : matrixLinearDef_20 (k := k) v (X v) = Polynomial.X := by
  simp [poly_eq_lem_86]
theorem mvpoly_poly_supp_lt_lem_8 (v : σ) (f : MvPolynomial σ k) : (matrixLinearDef_20 v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [mvpoly_poly_eq_lem_2376, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p u hp =>
    rw [map_mul, Polynomial.eval_mul, hp, poly_eq_lem_86]
    split_ifs with h <;> simp [h]
theorem poly_eq_of_mvpoly_lem_146 {v : σ} {s : Set σ} (core_arithmetic_eq_lem_15176 : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : matrixLinearDef_20 v g = Polynomial.C g := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hg
  obtain ⟨p, rfl⟩ := hg
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C, mvpoly_poly_eq_lem_2376]
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp =>
    rw [map_mul, map_mul, hp, rename_X, poly_eq_lem_86, if_neg (fun h : (u : σ) = v => core_arithmetic_eq_lem_15176 (h ▸ u.2)),
      Polynomial.C_mul]
def PolynomialRingsThetaNs (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem PolynomialRingsThetaNs.add (hP : PolynomialRingsThetaNs S P) (hQ : PolynomialRingsThetaNs S Q) : PolynomialRingsThetaNs S (P + Q) := by
  intro r
  rw [Polynomial.coeff_add]
  exact S.add_mem (hP r) (hQ r)
theorem PolynomialRingsThetaNs.core_arithmetic_prop_lem_12 (hP : PolynomialRingsThetaNs S P) (hQ : PolynomialRingsThetaNs S Q) : PolynomialRingsThetaNs S (P - Q) := by
  intro r
  rw [Polynomial.coeff_sub]
  exact S.sub_mem (hP r) (hQ r)
theorem PolynomialRingsThetaNs.mul (hP : PolynomialRingsThetaNs S P) (hQ : PolynomialRingsThetaNs S Q) : PolynomialRingsThetaNs S (P * Q) := by
  intro r
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hP x.1) (hQ x.2)
theorem PolynomialRingsThetaNs.C {a : MvPolynomial σ k} (ha : a ∈ S) : PolynomialRingsThetaNs S (Polynomial.C a) := by
  intro r
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [ha, S.zero_mem]
theorem PolynomialRingsThetaNs.mvpoly_poly_coeff_exists_lem (m : ℕ) : PolynomialRingsThetaNs S (Polynomial.X ^ m) := by
  intro r
  rw [Polynomial.coeff_X_pow]
  split_ifs
  exacts [S.one_mem, S.zero_mem]
theorem PolynomialRingsThetaNs.X : PolynomialRingsThetaNs S Polynomial.X := by
  simpa using PolynomialRingsThetaNs.mvpoly_poly_coeff_exists_lem (S := S) 1
theorem PolynomialRingsThetaNs.mvpoly_poly_deriv_mem_lem (hP : PolynomialRingsThetaNs S P) : PolynomialRingsThetaNs S (Polynomial.derivative P) := by
  intro r
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (Subalgebra.natCast_mem S r) S.one_mem)
theorem supp_prop_of_mvpoly_poly_lem {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    PolynomialRingsThetaNs (supported k (s \ {v})) (matrixLinearDef_20 v f) := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hf
  obtain ⟨p, rfl⟩ := hf
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, mvpoly_poly_eq_lem_2376]
    exact PolynomialRingsThetaNs.C (Subalgebra.algebraMap_mem _ a)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p u hp =>
    rw [map_mul, map_mul, rename_X, poly_eq_lem_86]
    refine hp.mul ?_
    split_ifs with h
    exacts [PolynomialRingsThetaNs.X, PolynomialRingsThetaNs.C (X_mem_supported.mpr ⟨u.2, h⟩)]
theorem polynomial_rings_eq_of_supp_lem_12 {v : σ} {s : Set σ} (core_arithmetic_eq_lem_15176 : v ∉ s) (hP : PolynomialRingsThetaNs (supported k s) P) :
    matrixLinearDef_20 v (P.eval (X v)) = P := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, mvpoly_poly_eq_lem_2204, poly_eq_of_mvpoly_lem_146 core_arithmetic_eq_lem_15176 (hP r)]
theorem polynomial_rings_eq_zero_of_supp_lem {v : σ} {s : Set σ} (core_arithmetic_eq_lem_15176 : v ∉ s) (hP : PolynomialRingsThetaNs (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← polynomial_rings_eq_of_supp_lem_12 core_arithmetic_eq_lem_15176 hP, h, map_zero]
end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def supp_coeff_eq_lem_16 (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem poly_deriv_coeff_eq_lem_2 (δ : Derivation k A A) (P : A[X]) (r : ℕ) :
    (supp_coeff_eq_lem_16 δ P).coeff r = δ (P.coeff r) := by
  simp only [supp_coeff_eq_lem_16, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
theorem poly_deriv_eq_lem_130 (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (supp_coeff_eq_lem_16 δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have matrix_linear_le_lem_250 : ∀ P Q : A[X], supp_coeff_eq_lem_16 δ (P + Q) = supp_coeff_eq_lem_16 δ P + supp_coeff_eq_lem_16 δ Q := fun P Q => by
    ext; simp [poly_deriv_coeff_eq_lem_2]
  have h_step_hyp_18768 : ∀ n (a : A), supp_coeff_eq_lem_16 δ (Polynomial.monomial n a) = Polynomial.monomial n (δ a) :=
    fun n a => by ext; simp [poly_deriv_coeff_eq_lem_2, Polynomial.coeff_monomial, apply_ite δ]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add, hP, hQ, matrix_linear_le_lem_250, Polynomial.derivative_add]
    ring
  | monomial n a =>
    simp [h_step_hyp_18768, Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    ring
end Dc

end PolynomialRingsThetaNs2
end WittJetPolynomials
