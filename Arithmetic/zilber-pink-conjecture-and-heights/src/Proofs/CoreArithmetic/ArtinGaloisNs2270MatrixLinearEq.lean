import Proofs.MatrixLinear.MatrixLinearNs1606ArtinGaloisNs42

set_option autoImplicit false
namespace PureShimuraBounds.ArtinGaloisNs2270
open Polynomial
theorem matrix_linear_eq_lem_8402 (f : ℕ[X]) {x : ℝ} (h : 2 ≤ x) : aeval x f + 1 ≤ x ^ f.eval 2 ∧ 0 ≤ aeval x f := by
  induction f using Polynomial.induction_on' with
  | add p q a b =>
    rw [map_add, eval_add, pow_add]
    exact ⟨le_trans (by nlinarith [mul_nonneg a.2 b.2]) (mul_le_mul a.1 b.1 (by linarith) (by positivity)), add_nonneg a.2 b.2⟩
  | monomial k a =>
    have o : 1 ≤ x ^ k := one_le_pow₀ (by linarith)
    rw [aeval_monomial, eval_monomial, eq_natCast, pow_mul', add_comm]
    exact ⟨(one_add_mul_le_pow (by linarith) a).trans (pow_le_pow_left₀ (by linarith) (le_trans (by rw [pow_succ]; nlinarith)
      (pow_le_pow_right₀ (by linarith) (Nat.lt_two_pow_self (n := k)))) a), by positivity⟩
theorem core_arithmetic_le_lem_5634 (f : ℕ[X]) : ∃ e ≤ f.eval 2, ∀ x : ℝ, 2 ≤ x → aeval x f ≤ x ^ e := ⟨_, le_rfl, fun _ h => by linarith [(matrix_linear_eq_lem_8402 f h).1]⟩
theorem card_norm_le_of_coeff_lem (f : ℕ[X]) {T : ℕ} {x : ℝ} (h : T ≤ x) : f.eval T ≤ aeval x f := by
  induction f using Polynomial.induction_on' with
  | add p q a b => rw [map_add, eval_add, Nat.cast_add]; exact add_le_add a b
  | monomial k a => rw [aeval_monomial, eval_monomial, eq_natCast]; push_cast; gcongr
theorem core_arithmetic_exists_lem_324 {f : ℕ → ℕ} (a : PureShimura.PolynomialRingsNs606.MatrixLinearNs1606.ArtinGaloisNs42 f) : ∃ c ≤ f 2, ∀ (T : ℕ) (s : ℝ), 0 ≤ s → T ≤ s + 1 → f T ≤ (s + 2) ^ c :=
  a.elim fun p a => ⟨_, le_rfl, fun T s o l => by
    rw [a, a]; linarith [card_norm_le_of_coeff_lem p (l.trans (by linarith : s + 1 ≤ s + 2)), (matrix_linear_eq_lem_8402 p (by linarith : 2 ≤ s + 2)).1]⟩
theorem core_arithmetic_le_lem_5628 (p : ℕ[X]) : ∃ c ≤ p.eval 2, ∀ T : ℕ, p.eval T ≤ (T + 2) ^ c :=
  (core_arithmetic_exists_lem_324 ⟨p, fun _ => rfl⟩).imp fun _ h => ⟨h.1, fun T => by exact_mod_cast h.2 T T T.cast_nonneg (by linarith)⟩
end PureShimuraBounds.ArtinGaloisNs2270
