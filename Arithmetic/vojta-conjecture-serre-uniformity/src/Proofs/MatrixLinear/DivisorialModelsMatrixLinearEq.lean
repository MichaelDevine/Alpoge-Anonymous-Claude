module
public import Proofs.PolynomialRings.DivisorialModelsRing
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open Arithmetic2.CompleteVarieties MvPolynomial

namespace MatrixLinearNs2156

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem matrix_linear_eq_lem_5594 {d : Fin n → Derivation ℚ K K} {u : Fin n → K} (h : IsPolynomialRingsEqPred858 d u) (i : Fin n) (x : K) :
    matrix_linear_eq_lem_128 d (Function.update u i x) = d i x := by
  classical
  have hM : (Matrix.of fun a b => d b (Function.update u i x a)) =
      ((1 : Matrix (Fin n) (Fin n) K).updateCol i fun b => d b x).transpose := by
    ext a b
    by_cases ha : a = i
    · subst ha
      simp
    · simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.updateCol_apply, Function.update_of_ne ha,
        if_neg ha, Matrix.one_apply, h b a]
  rw [matrix_linear_eq_lem_128, hM, Matrix.det_transpose, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

theorem deriv_eq_of_mvpoly_poly_lem_214 (δ : Derivation ℚ K K) (u : Fin n → K) (P : MvPolynomial (Fin n) ℚ) :
    δ (aeval u P) = ∑ i, aeval u (pderiv i P) * δ (u i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using δ.map_algebraMap a
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p j hp =>
    have hX : ∑ i, aeval u p * aeval u (pderiv i (X j : MvPolynomial (Fin n) ℚ)) * δ (u i) =
        aeval u p * δ (u j) := by
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [pderiv_X_of_ne (Ne.symm hij)]; simp)
        (by simp)]
      simp
    have h_abs_hyp_36 : ∀ i, aeval u (pderiv i (p * X j)) * δ (u i) =
        u j * (aeval u (pderiv i p) * δ (u i)) +
          aeval u p * aeval u (pderiv i (X j : MvPolynomial (Fin n) ℚ)) * δ (u i) := by
      intro i
      rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      ring
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul,
      Finset.sum_congr rfl fun i _ => h_abs_hyp_36 i, Finset.sum_add_distrib, hX, Finset.mul_sum]
    ring

theorem matrix_linear_prop_lem_112 {d : Fin n → Derivation ℚ K K} {u : Fin n → K} (h : matrix_linear_eq_lem_128 d u ≠ 0) :
    AlgebraicIndependent ℚ u := by
  classical
  have h_mem_hyp_3676 : ∀ P : MvPolynomial (Fin n) ℚ, aeval u P = 0 → ∀ i, aeval u (pderiv i P) = 0 := by
    intro P hP
    by_contra coeff_ne_zero_of_val_lem
    push_neg at coeff_ne_zero_of_val_lem
    obtain ⟨i, hi⟩ := coeff_ne_zero_of_val_lem
    apply h
    rw [matrix_linear_eq_lem_128, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun i => aeval u (pderiv i P), fun h0 => hi (congrFun h0 i), funext fun k => ?_⟩
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← deriv_eq_of_mvpoly_poly_lem_214, hP, map_zero]
  rw [algebraicIndependent_iff]
  intro P hP
  induction hm : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ m ih =>
  by_contra hP0
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0, totalDegree_eq_zero_iff_eq_C] at hm
    rw [hm, aeval_C, map_eq_zero_iff _ (algebraMap ℚ K).injective] at hP
    exact hP0 (by rw [hm, hP, map_zero])
  · obtain ⟨s, hs, h_deg_hyp_4⟩ := Finset.exists_mem_eq_sup P.support
      (Finset.nonempty_of_ne_empty (mt support_eq_empty.mp hP0)) fun s => s.sum fun _ e => e
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (s.sum fun _ e => e) = m := by rw [← h_deg_hyp_4]; exact hm
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push_neg at core_arithmetic_eq_lem_7230
      have : s = 0 := Finsupp.ext core_arithmetic_eq_lem_7230
      rw [this, Finsupp.sum_zero_index] at polynomial_rings_eq_of_mvpoly_poly_lem_560
      omega
    have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hcoeff : (pderiv i P).coeff (s - Finsupp.single i 1) ≠ 0 := by
      rw [coeff_pderiv, tsub_add_cancel_of_le hle]
      exact mul_ne_zero (mem_support_iff.mp hs) (Nat.cast_add_one_ne_zero _)
    have hlt : (pderiv i P).totalDegree < m := by
      rw [totalDegree, Finset.sup_lt_iff (by simpa using hpos)]
      intro t ht
      have ht' : P.coeff (t + Finsupp.single i 1) ≠ 0 := by
        intro h0
        rw [mem_support_iff, coeff_pderiv, h0, zero_mul] at ht
        exact ht rfl
      have := le_totalDegree (mem_support_iff.mpr ht')
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        hm] at this
      omega
    exact hcoeff (by rw [ih _ hlt (pderiv i P) (h_mem_hyp_3676 P hP i) rfl]; simp)

theorem polynomial_rings_eq_lem_2502 {d : Fin n → Derivation ℚ K K} {u : Fin n → K} (h : matrix_linear_eq_lem_128 d u ≠ 0) :
    ∃ D : Fin n → Derivation ℚ K K, IsPolynomialRingsEqPred858 D u ∧ ∀ u', matrix_linear_eq_lem_128 d u' = matrix_linear_eq_lem_128 D u' * matrix_linear_eq_lem_128 d u := by
  classical
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => d b (u a) with h_step_hyp_22732
  have hU : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  let D : Fin n → Derivation ℚ K K := fun j => ∑ k, M⁻¹ k j • d k
  have hD : ∀ j x, D j x = ∑ k, d k x * M⁻¹ k j := by
    intro j x
    simp [D, Derivation.coe_sum_linearMap, mul_comm]
  refine ⟨D, fun i j => ?_, fun u' => ?_⟩
  · have := congrFun (congrFun (Matrix.mul_nonsing_inv M hU) j) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [hD, eq_comm]
    simpa [M, eq_comm] using this.symm
  · have mvpoly_poly_tot_deg_le_lem_206 : (Matrix.of fun a b => D b (u' a)) = (Matrix.of fun a b => d b (u' a)) * M⁻¹ := by
      ext a b
      simp [hD, Matrix.mul_apply]
    show (Matrix.of fun a b => d b (u' a)).det = (Matrix.of fun a b => D b (u' a)).det * M.det
    have hinv := Matrix.det_nonsing_inv_mul_det M hU
    rw [mvpoly_poly_tot_deg_le_lem_206, Matrix.det_mul]
    linear_combination (-(Matrix.of fun a b => d b (u' a)).det) * hinv

end MatrixLinearNs2156

public theorem matrix_linear_eq_lem_7576 : MatrixLinearNs2156 := fun _ _ _ _ _ _ =>
  ⟨fun h i x => MatrixLinearNs2156.matrix_linear_eq_lem_5594 h i x,
    fun h => ⟨MatrixLinearNs2156.matrix_linear_prop_lem_112 h, MatrixLinearNs2156.polynomial_rings_eq_lem_2502 h⟩⟩

end Arithmetic2.DivisorialModels
