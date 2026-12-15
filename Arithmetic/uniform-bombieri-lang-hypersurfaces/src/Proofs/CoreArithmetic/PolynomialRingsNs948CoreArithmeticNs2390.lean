import Proofs.SchemesCurves.HyperbolicHyperbolicFinite

open Arithmetic2.Hyperbolic Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs948

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def CoreArithmeticNs2390 (ξ : Fin n → K) (J : ℕ) (w : K) : Prop :=
  Dominates k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ J) w

variable {ξ : Fin n → K} {J J' : ℕ} {w w' : K}

theorem prime_norm_abs_iff_lem_2 : CoreArithmeticNs2390 k ξ J w ↔
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
    ∀ i0 : Fin (n + 1), (∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) →
        O.valuation w ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) ^ J := by
  constructor
  · intro h O hO i0 hmax
    obtain ⟨j, hj⟩ := h O hO
    rw [map_pow] at hj
    exact hj.trans (pow_le_pow_left₀ zero_le (hmax j) J)
  · intro h O hO
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := Finite.exists_max fun i => O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i)
    exact ⟨i0, by rw [map_pow]; exact h O hO i0 matrix_linear_eq_zero_lem_1390⟩

theorem matrix_linear_eq_zero_of_coprime_lem_2 {O : ValuationSubring K} {i0 : Fin (n + 1)}
    (hmax : ∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) :
    1 ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) := by
  simpa using hmax 0

theorem CoreArithmeticNs2390.mvpoly_poly_eq_lem_20 : CoreArithmeticNs2390 k ξ J 0 :=
  prime_norm_abs_iff_lem_2.2 fun O _ _ _ => by simp

theorem CoreArithmeticNs2390.add (h : CoreArithmeticNs2390 k ξ J w) (h' : CoreArithmeticNs2390 k ξ J w') :
    CoreArithmeticNs2390 k ξ J (w + w') := by
  refine prime_norm_abs_iff_lem_2.2 fun O hO i0 hmax => ?_
  exact (O.valuation.map_add w w').trans
    (max_le (prime_norm_abs_iff_lem_2.1 h O hO i0 hmax) (prime_norm_abs_iff_lem_2.1 h' O hO i0 hmax))

theorem CoreArithmeticNs2390.smul (c : k) (h : CoreArithmeticNs2390 k ξ J w) :
    CoreArithmeticNs2390 k ξ J (algebraMap k K c * w) := by
  refine prime_norm_abs_iff_lem_2.2 fun O hO i0 hmax => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans
    (prime_norm_abs_iff_lem_2.1 h O hO i0 hmax)

theorem CoreArithmeticNs2390.mul (h : CoreArithmeticNs2390 k ξ J w) (h' : CoreArithmeticNs2390 k ξ J' w') :
    CoreArithmeticNs2390 k ξ (J + J') (w * w') := by
  refine prime_norm_abs_iff_lem_2.2 fun O hO i0 hmax => ?_
  rw [map_mul, pow_add]
  exact mul_le_mul' (prime_norm_abs_iff_lem_2.1 h O hO i0 hmax) (prime_norm_abs_iff_lem_2.1 h' O hO i0 hmax)

theorem CoreArithmeticNs2390.mono (matrix_eq_zero_lem_168 : J ≤ J') (h : CoreArithmeticNs2390 k ξ J w) : CoreArithmeticNs2390 k ξ J' w := by
  refine prime_norm_abs_iff_lem_2.2 fun O hO i0 hmax => ?_
  exact (prime_norm_abs_iff_lem_2.1 h O hO i0 hmax).trans (pow_le_pow_right₀ (matrix_linear_eq_zero_of_coprime_lem_2 hmax) matrix_eq_zero_lem_168)

theorem CoreArithmeticNs2390.core_arithmetic_prop_lem_8 {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ a ∈ s, CoreArithmeticNs2390 k ξ J (f a)) :
    CoreArithmeticNs2390 k ξ J (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (CoreArithmeticNs2390.mvpoly_poly_eq_lem_20 : CoreArithmeticNs2390 k ξ J 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem AbelianHeightsNs520.sum_prop_lem_120 {N r E : ℕ} {x : Fin N → K} (c : Fin r → k) (s : Fin r → K)
    (h : ∀ a, AbelianHeightsNs520 k x ξ E J (s a)) :
    AbelianHeightsNs520 k x ξ E J (∑ a, algebraMap k K (c a) * s a) := by
  intro b
  rw [Finset.sum_mul]
  refine CoreArithmeticNs2390.core_arithmetic_prop_lem_8 _ _ fun a _ => ?_
  rw [mul_assoc]
  exact CoreArithmeticNs2390.smul (c a) (h a b : CoreArithmeticNs2390 k ξ J _)

theorem AbelianHeightsNs520.matrix_linear_prop_of_mvpoly_poly_lem_2 {E : ℕ} (Y : ArtinGaloisNs80 k K) {s : K} (h : AbelianHeightsNs520 k Y.x ξ E J s) :
    CoreArithmeticNs2390 k ξ J s := by
  simpa [CoreArithmeticNs2390, Y.x_zero] using h 0

end Arithmetic2.Hyperbolic.PolynomialRingsNs948
