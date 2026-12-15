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

theorem mvpoly_poly_eq_lem_2204 (v : σ) : matrixLinearDef_20 (k := k) v (X v) = Polynomial.X := by simp [matrixLinearDef_20]

theorem mvpoly_poly_supp_lt_lem_8 (v : σ) (f : MvPolynomial σ k) : (matrixLinearDef_20 v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [matrixLinearDef_20, Polynomial.algebraMap_apply]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f u hf =>
    rw [map_mul, Polynomial.eval_mul, hf]
    simp only [matrixLinearDef_20, aeval_X]
    split_ifs with h <;> simp [h]

theorem poly_eq_of_mvpoly_lem_146 {v : σ} {s : Set σ} (core_arithmetic_eq_lem_15176 : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : matrixLinearDef_20 v g = Polynomial.C g := by
  rw [supported_eq_adjoin_X] at hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    have : u ≠ v := fun h => core_arithmetic_eq_lem_15176 (h ▸ hu)
    simp [matrixLinearDef_20, this]
  | algebraMap r => simp [matrixLinearDef_20, Polynomial.algebraMap_apply]
  | add x y _ _ hx hy => rw [map_add, hx, hy, Polynomial.C_add]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, Polynomial.C_mul]

def PolynomialRingsThetaNs (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem PolynomialRingsThetaNs.add (hP : PolynomialRingsThetaNs S P) (hQ : PolynomialRingsThetaNs S Q) : PolynomialRingsThetaNs S (P + Q) := fun r => by
  rw [Polynomial.coeff_add]; exact S.add_mem (hP r) (hQ r)

theorem PolynomialRingsThetaNs.core_arithmetic_prop_lem_12 (hP : PolynomialRingsThetaNs S P) (hQ : PolynomialRingsThetaNs S Q) : PolynomialRingsThetaNs S (P - Q) := fun r => by
  rw [Polynomial.coeff_sub]; exact S.sub_mem (hP r) (hQ r)

theorem PolynomialRingsThetaNs.mul (hP : PolynomialRingsThetaNs S P) (hQ : PolynomialRingsThetaNs S Q) : PolynomialRingsThetaNs S (P * Q) := fun r => by
  rw [Polynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _)

theorem PolynomialRingsThetaNs.C {a : MvPolynomial σ k} (ha : a ∈ S) : PolynomialRingsThetaNs S (Polynomial.C a) := fun r => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

theorem PolynomialRingsThetaNs.mvpoly_poly_coeff_exists_lem (m : ℕ) : PolynomialRingsThetaNs S (Polynomial.X ^ m) := fun r => by
  rw [Polynomial.coeff_X_pow]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem PolynomialRingsThetaNs.X : PolynomialRingsThetaNs S Polynomial.X := by
  simpa using PolynomialRingsThetaNs.mvpoly_poly_coeff_exists_lem (S := S) 1

theorem PolynomialRingsThetaNs.mvpoly_poly_deriv_mem_lem (hP : PolynomialRingsThetaNs S P) : PolynomialRingsThetaNs S (Polynomial.derivative P) := fun r => by
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (S.natCast_mem r) S.one_mem)

theorem supp_prop_of_mvpoly_poly_lem {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    PolynomialRingsThetaNs (supported k (s \ {v})) (matrixLinearDef_20 v f) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases h : u = v
    · simp only [matrixLinearDef_20, aeval_X, h, if_true]; exact PolynomialRingsThetaNs.X
    · simp only [matrixLinearDef_20, aeval_X, h, if_false]
      exact PolynomialRingsThetaNs.C (X_mem_supported.mpr ⟨hu, h⟩)
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply]
    exact PolynomialRingsThetaNs.C (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

theorem polynomial_rings_eq_of_supp_lem_12 {v : σ} {s : Set σ} (core_arithmetic_eq_lem_15176 : v ∉ s) (hP : PolynomialRingsThetaNs (supported k s) P) :
    matrixLinearDef_20 v (P.eval (X v)) = P := by
  calc matrixLinearDef_20 v (P.eval (X v))
      = matrixLinearDef_20 v (∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * X v ^ r) := by
        rw [Polynomial.eval_eq_sum_range]
    _ = ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r := by
        simp only [map_sum, map_mul, map_pow, poly_eq_of_mvpoly_lem_146 core_arithmetic_eq_lem_15176 (hP _), mvpoly_poly_eq_lem_2204]
    _ = P := P.as_sum_range_C_mul_X_pow.symm

theorem polynomial_rings_eq_zero_of_supp_lem {v : σ} {s : Set σ} (core_arithmetic_eq_lem_15176 : v ∉ s) (hP : PolynomialRingsThetaNs (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← polynomial_rings_eq_of_supp_lem_12 core_arithmetic_eq_lem_15176 hP, h, map_zero]

end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def supp_coeff_eq_lem_16 (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem poly_deriv_coeff_eq_lem_2 (δ : Derivation k A A) (P : A[X]) (r : ℕ) : (supp_coeff_eq_lem_16 δ P).coeff r = δ (P.coeff r) := by
  classical
  simp only [supp_coeff_eq_lem_16, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]

theorem poly_deriv_eq_lem_130 (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (supp_coeff_eq_lem_16 δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have hd : Polynomial.derivative P = ∑ r ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff r * r) * Polynomial.X ^ (r - 1) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, Polynomial.derivative_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, hd, supp_coeff_eq_lem_16]
  simp only [map_sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end Dc

end PolynomialRingsThetaNs2
end WittJetPolynomials
