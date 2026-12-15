import Proofs.PolynomialRings.PolynomialRingsNs1664ArtinGaloisEqPart2

noncomputable section
namespace ExplicitBounds.CurveHeights.PolynomialRingsNs1664
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

private theorem mvpoly_poly_deriv_eq_lem_104 (i : Fin 2) (G : (ArtinGaloisNs1316 F)[X]) (n : ℕ) :
    (val_iff_lem_160 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  by_cases h : G.coeff n = 0 <;> simp [val_iff_lem_160, Polynomial.coeff_monomial, h]

private theorem matrix_eq_lem_1552 (i : Fin 2) (G H : (ArtinGaloisNs1316 F)[X]) : val_iff_lem_160 i (G + H) = val_iff_lem_160 i G + val_iff_lem_160 i H := by
  ext1 n
  simp [mvpoly_poly_deriv_eq_lem_104]

private theorem witt_subspace_ne_zero_lem_262 (i : Fin 2) (G H : (ArtinGaloisNs1316 F)[X]) : val_iff_lem_160 i (G * H) = val_iff_lem_160 i G * H + G * val_iff_lem_160 i H := by
  ext1 n
  simp only [mvpoly_poly_deriv_eq_lem_104, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum, Derivation.leibniz,
      smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mvpoly_poly_eq_zero_lem_136 (i : Fin 2) (a : ArtinGaloisNs1316 F) : val_iff_lem_160 i (Polynomial.C a) =
    Polynomial.C (MvPolynomial.pderiv i a) := by
  ext1 n
  by_cases hn : n = 0 <;> simp [mvpoly_poly_deriv_eq_lem_104, Polynomial.coeff_C, hn]

private theorem deriv_eq_lem_666 (i : Fin 2) : val_iff_lem_160 i (Polynomial.X : (ArtinGaloisNs1316 F)[X]) = 0 := by
  ext1 n
  by_cases hn : n = 1 <;> simp [mvpoly_poly_deriv_eq_lem_104, Polynomial.coeff_X, hn, eq_comm]

private theorem log_card_sum_le_lem (u v : F) (δ : (ArtinGaloisNs1316 F)[X] → (ArtinGaloisNs1316 F)[X]) (matrix_linear_le_lem_250 : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hC : ∀ c : F, δ (Polynomial.C (MvPolynomial.C c)) = 0)
    (Q : MvPolynomial (Fin 3) F) :
    δ (artin_galois_eq_lem_7100 u v Q) =
      ∑ j, artin_galois_eq_lem_7100 u v (MvPolynomial.pderiv j Q) * δ (artin_galois_eq_lem_7100 u v (MvPolynomial.X j)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => simp only [map_add, matrix_linear_le_lem_250, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, hmul, hp]
    fin_cases n <;>
      simp [Fin.sum_univ_three, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

private theorem mvpoly_poly_eq_lem_616 (u v : F) :
    artin_galois_eq_lem_7100 u v (MvPolynomial.X 0) =
      Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X := by
  simp [artin_galois_eq_lem_7100]

private theorem mvpoly_poly_eq_lem_300 (u v : F) : artin_galois_eq_lem_7100 u v (MvPolynomial.X 1) = Polynomial.X := by
  simp [artin_galois_eq_lem_7100]

private theorem mvpoly_poly_eq_lem_274 (u v : F) :
    artin_galois_eq_lem_7100 u v (MvPolynomial.X 2) =
      Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X := by
  simp [artin_galois_eq_lem_7100]

private theorem mvpoly_poly_deriv_eq_lem_250 (u v : F) (Q : MvPolynomial (Fin 3) F) :
    val_iff_lem_160 0 (artin_galois_eq_lem_7100 u v Q) = artin_galois_eq_lem_7100 u v (MvPolynomial.pderiv 0 Q) := by
  rw [log_card_sum_le_lem u v (val_iff_lem_160 0) (matrix_eq_lem_1552 0) (witt_subspace_ne_zero_lem_262 0) (fun c => by simp [mvpoly_poly_eq_zero_lem_136]),
    Fin.sum_univ_three, mvpoly_poly_eq_lem_616, mvpoly_poly_eq_lem_300, mvpoly_poly_eq_lem_274]
  simp [matrix_eq_lem_1552, witt_subspace_ne_zero_lem_262, mvpoly_poly_eq_zero_lem_136, deriv_eq_lem_666, MvPolynomial.pderiv_X]

private theorem mvpoly_poly_deriv_eq_lem_284 (u v : F) (Q : MvPolynomial (Fin 3) F) :
    val_iff_lem_160 1 (artin_galois_eq_lem_7100 u v Q) = artin_galois_eq_lem_7100 u v (MvPolynomial.pderiv 2 Q) := by
  rw [log_card_sum_le_lem u v (val_iff_lem_160 1) (matrix_eq_lem_1552 1) (witt_subspace_ne_zero_lem_262 1) (fun c => by simp [mvpoly_poly_eq_zero_lem_136]),
    Fin.sum_univ_three, mvpoly_poly_eq_lem_616, mvpoly_poly_eq_lem_300, mvpoly_poly_eq_lem_274]
  simp [matrix_eq_lem_1552, witt_subspace_ne_zero_lem_262, mvpoly_poly_eq_zero_lem_136, deriv_eq_lem_666, MvPolynomial.pderiv_X]

private theorem mvpoly_poly_deriv_eq_lem_158 (u v : F) (Q : MvPolynomial (Fin 3) F) :
    derivative (artin_galois_eq_lem_7100 u v Q) = Polynomial.C (MvPolynomial.C u) * artin_galois_eq_lem_7100 u v
        (MvPolynomial.pderiv 0 Q) +
      artin_galois_eq_lem_7100 u v (MvPolynomial.pderiv 1 Q) + Polynomial.C (MvPolynomial.C v) * artin_galois_eq_lem_7100 u v
          (MvPolynomial.pderiv 2 Q) := by
  rw [log_card_sum_le_lem u v derivative (fun a b => derivative_add) (fun a b => derivative_mul)
      (fun c => derivative_C),
    Fin.sum_univ_three, mvpoly_poly_eq_lem_616, mvpoly_poly_eq_lem_300, mvpoly_poly_eq_lem_274]
  simp
  ring

private theorem mvpoly_poly_eq_lem_2134 (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    value_2 (lift L (artin_galois_eq_lem_7100 u v P)) x y z =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  unfold value_2 lift
  induction P using MvPolynomial.induction_on with
  | C a => simp [artin_galois_eq_lem_7100, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [artin_galois_eq_lem_7100]

private theorem mvpoly_poly_eq_lem_634 (L : Type) [Field L] [Algebra F L] (k : F) (H : (ArtinGaloisNs1316 F)[X])
    (x y z : L) :
    value_2 (lift L (Polynomial.C (MvPolynomial.C k) * H)) x y z =
        algebraMap F L k * value_2 (lift L H) x y z := by
  unfold value_2 lift
  simp [Polynomial.map_mul, Polynomial.eval₂_mul]

private theorem polynomial_rings_eq_lem_3820 (L : Type) [Field L] [Algebra F L] (A B : (ArtinGaloisNs1316 F)[X]) (x y z : L) :
    value_2 (lift L (A + B)) x y z = value_2 (lift L A) x y z + value_2 (lift L B) x y z := by
  unfold value_2 lift
  simp [Polynomial.map_add, Polynomial.eval₂_add]

theorem deriv_ne_zero_of_mvpoly_poly_lem_8 {N : ℕ} {G : MvPolynomial (Fin 3) F} (hS : Smooth2 N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) {x y z : AlgebraicClosure F}
    (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    value_2 (lift _ (val_iff_lem_160 0 (IsSumEqZeroPred6 G u v))) x y z ≠ 0 ∨ value_2 (lift _ (val_iff_lem_160 1 (IsSumEqZeroPred6 G u v))) x y z ≠ 0 ∨
      value_2 (lift _ (derivative (IsSumEqZeroPred6 G u v))) x y z ≠ 0 := by
  obtain ⟨P, h_step_hyp_50862⟩ : ∃ P : Fin 3 → AlgebraicClosure F,
      P = ![x + algebraMap F _ u * y, y, z + algebraMap F _ v * y] := ⟨_, rfl⟩
  have hk : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G)⁻¹ ≠ 0 := by
    rw [map_inv₀]
    exact inv_ne_zero ((_root_.map_ne_zero _).2 hc)
  have h_step_hyp_42908 : ∀ i : Fin 2, val_iff_lem_160 i (IsSumEqZeroPred6 G u v) =
      Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * val_iff_lem_160 i (artin_galois_eq_lem_7100 u v G) := by
    intro i
    rw [IsSumEqZeroPred6, witt_subspace_ne_zero_lem_262, mvpoly_poly_eq_zero_lem_136, MvPolynomial.pderiv_C]
    simp
  have hP : P ≠ 0 := by
    intro h
    have hy : y = 0 := by simpa [h_step_hyp_50862] using congrFun h 1
    have hx : x = 0 := by simpa [h_step_hyp_50862, hy] using congrFun h 0
    have hz : z = 0 := by simpa [h_step_hyp_50862, hy] using congrFun h 2
    rcases hp with hp | hp | hp
    exacts [hp hx, hp hy, hp hz]
  obtain ⟨i, hi⟩ := hS.2 P hP
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hi
  by_contra coeff_ne_zero_of_val_lem
  simp only [not_or, not_not] at coeff_ne_zero_of_val_lem
  obtain ⟨e0, e1, e2⟩ := coeff_ne_zero_of_val_lem
  rw [h_step_hyp_42908, mvpoly_poly_eq_lem_634, mvpoly_poly_deriv_eq_lem_250, mvpoly_poly_eq_lem_2134, ← h_step_hyp_50862, mul_eq_zero,
      or_iff_right hk] at e0
  rw [h_step_hyp_42908, mvpoly_poly_eq_lem_634, mvpoly_poly_deriv_eq_lem_284, mvpoly_poly_eq_lem_2134, ← h_step_hyp_50862, mul_eq_zero,
      or_iff_right hk] at e1
  rw [IsSumEqZeroPred6, derivative_mul, derivative_C, zero_mul, zero_add, mvpoly_poly_eq_lem_634, mvpoly_poly_deriv_eq_lem_158,
    polynomial_rings_eq_lem_3820, polynomial_rings_eq_lem_3820, mvpoly_poly_eq_lem_634, mvpoly_poly_eq_lem_634, mvpoly_poly_eq_lem_2134,
        mvpoly_poly_eq_lem_2134,
    mvpoly_poly_eq_lem_2134, ← h_step_hyp_50862, mul_eq_zero, or_iff_right hk, e0, e1] at e2
  simp only [mul_zero, add_zero, zero_add] at e2
  have core_arithmetic_eq_lem_7230 : ∀ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j G) = 0 := by
    intro j
    fin_cases j
    exacts [e0, e2, e1]
  exact hi (core_arithmetic_eq_lem_7230 i)

end ExplicitBounds.CurveHeights.PolynomialRingsNs1664
