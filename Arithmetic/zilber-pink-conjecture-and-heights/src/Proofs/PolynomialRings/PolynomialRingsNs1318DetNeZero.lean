import Proofs.PolynomialRings.PolynomialRingsNs882MatrixEq1302
import Proofs.CoreArithmetic.KPolynomialRingsNs1906

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
open PureShimura PureShimuraBounds.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : ContainsSpecialLinear Z) {P : MvPolynomial σ ℂ}
include z
theorem det_ne_zero_of_mvpoly_poly_lem_8 (l : Fintype.card σ ≤ Z) (p : PolynomialRingsNs8 Z P) {x : σ → ℂ} (s : ∀ i, PolynomialRingsNs410 Z (x i)) : PolynomialRingsNs410 (A 1 Z) (eval x P) := by
  classical
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) (Fintype.card σ) 0 := ⟨l⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) x 0 := ⟨fun i => s i.1⟩
  have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 z) p
  exact matrix_linear_le_lem_554 (K.core_arithmetic_le_lem (K := ℂ) (witt_subspace_le_lem_560 z) 99 (b := eval x P) (by decide) ()) (polynomial_rings_le_lem_248 z 99)
theorem deriv_prod_le_lem (p : PolynomialRingsNs8 Z P) (o : σ) : PolynomialRingsNs8 (A 1 Z) (pderiv o P) :=
  PolynomialRingsNs274.polynomial_rings_eq_lem_1320 (PolynomialRingsNs1080.deriv_supp_mem_of_mvpoly_poly_lem_2 p (le_trans (by decide) z) o) (((witt_subspace_le_lem_560 z).matrix_linear_le_lem_32 0 4).trans (polynomial_rings_le_lem_248 z 1))
theorem prod_eq_lem_274 (l : n ≤ Z) (l' : w ≤ Z) {b : Fin n → ℂ} (s : ∀ i, PolynomialRingsNs410 Z (b i)) : PolynomialRingsNs410 (A 1 Z) ((∏ i, (0 - b i)) ^ w) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) n 0 := ⟨l⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) w 0 := ⟨l'⟩
  have : ∀ i, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) (b i) 0 := fun i => ⟨fun _ => s i⟩
  exact matrix_linear_le_lem_554 (K.core_arithmetic_le_lem (K := ℂ) (witt_subspace_le_lem_560 z) 99 (b := (∏ i, (0 - b i)) ^ w) (by decide) ()) (polynomial_rings_le_lem_248 z 99)
theorem det_eq_of_matrix_lem_116 (l : n ≤ Z) (l' : w ≤ Z) {a : Matrix (Fin n) (Fin n) ℂ} (s : ∀ i k, PolynomialRingsNs410 Z (a i k)) : PolynomialRingsNs410 (A 1 Z) (a.det ^ w) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) n 0 := ⟨l⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) w 0 := ⟨l'⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) a 0 := ⟨fun i => s i.1 i.2.1⟩
  exact matrix_linear_le_lem_554 (K.core_arithmetic_le_lem (K := ℂ) (witt_subspace_le_lem_560 z) 99 (b := a.det ^ w) (by decide) ()) (polynomial_rings_le_lem_248 z 99)
theorem poly_coeff_eq_zero_lem_24 (p : 0 < w) (l : w ≤ Z) {t u : ℂ} (s : PolynomialRingsNs410 Z u) (e : t ^ w = u) : PolynomialRingsNs410 (A 2 Z) t := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) w 0 := ⟨l⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) u 0 := ⟨fun _ => s⟩
  have core_arithmetic_eq_lem_16174 : MatrixLinearNs2040 ℂ ((witt_subspace_le_lem_560 z).convex_measure_le_lem_54 99) fun p : Unit × ℂ => p.2 ^ w - u := mvpoly_poly_coeff_ne_zero_lem _ 99
  have n : ∃ t : ℂ, t ^ w - u ≠ 0 := (eq_or_ne u 0).elim (fun q => ⟨1, by simp [q]⟩) fun q => ⟨0, by simp [q, p.ne']⟩
  exact matrix_linear_le_lem_554 (CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit ℂ _ ((witt_subspace_le_lem_560 z).abs_lt_lem_418 99) (Nat.zero_le _) (absDef _ _ 99) () t (·.elim) (polynomial_rings_eq_lem_2100 core_arithmetic_eq_lem_16174 (sub_eq_zero.2 e) n) ())
    ((mono_le_lem_88 1 (polynomial_rings_le_lem_248 z 99)).trans_eq (mono_eq_lem_66 1 1 Z))
omit [Fintype κ] in
theorem artin_galois_le_lem_1690 (l : w ≤ Z) {x : κ → ℂ} (h : PolynomialRingsNs402 Z x) : PolynomialRingsNs402 (A 1 Z) fun i => x i ^ w :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => eq_zero_of_pow_eq_zero (congrFun e i)), s ^ w, pow_ne_zero _ a, fun i => by
    have := det_eq_of_matrix_lem_116 z (n := 1) (le_trans (by decide) z) l (a := of fun _ _ => s * x i) fun _ _ => b i
    rwa [det_fin_one, of_apply, mul_pow] at this⟩
end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
