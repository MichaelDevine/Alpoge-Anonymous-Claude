import Proofs.WittSubspace.IntegralPointsWittSubspace888
import Proofs.CoreArithmetic.DCoreArithmeticEqPart7
import Proofs.WittSubspace.DWeightedHomogIff
import Proofs.WittSubspace.DRenameWittSubspaceEq
import Proofs.WittSubspace.DWittSubspaceLe

noncomputable section
namespace Arithmetic2.IntegralPoints
open MvPolynomial D

namespace WittSubspaceNs440
variable {K : Type} [Field K]

theorem weighted_homog_eq_lem_16 {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {u : CoreArithmeticNs626 K} {n : ℤ}
    (hu : u.IsWeightedHomogeneous (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ)) n) :
    (mvpolyPolyDerivDef_46 p K u).IsWeightedHomogeneous (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ)) (n - ω 1) := by
  have e0 : ((core_arithmetic_eq_of_matrix_lem_476 ω p ((1 : Fin 3), (0 : Fin 2)) : ℕ) : ℤ) = ω 1 := by simp [core_arithmetic_eq_of_matrix_lem_476]
  have e1 : ((core_arithmetic_eq_of_matrix_lem_476 ω p ((1 : Fin 3), (1 : Fin 2)) : ℕ) : ℤ) = p * ω 1 := by simp [core_arithmetic_eq_of_matrix_lem_476]
  have h0 := weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hu ((1 : Fin 3), (1 : Fin 2))
  have hX := MvPolynomial.isWeightedHomogeneous_X K (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ)) ((1 : Fin 3), (0 : Fin 2))
  have h2 := (hX.pow (p - 1)).mul h1
  rw [e0] at h0 h2
  rw [e1] at h2
  rw [mvpoly_poly_deriv_eq_lem_64]
  refine weighted_homog_prop_of_mvpoly_poly_lem_8 h0 ?_
  convert h2 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

theorem weighted_homog_eq_lem_8 {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g u : CoreArithmeticNs626 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ)) e) (j : ℕ) :
    (idealSumDef (mvpolyPolyDerivDef_46 p K) g u (j + 1)).IsWeightedHomogeneous (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ))
      (e + (j : ℤ) * eg - ((j : ℤ) + 1) * (ω 1 : ℤ)) := by
  induction j with
  | zero =>
    have h := weighted_homog_eq_lem_16 (K := K) hp ω hu
    show (mvpolyPolyDerivDef_46 p K u).IsWeightedHomogeneous _ _
    convert h using 1
    push_cast
    ring
  | succ j ih =>
    have hng := weighted_homog_eq_lem_16 hp ω hg
    have h1 := hg.mul (weighted_homog_eq_lem_16 hp ω ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ)) ((2 * j + 1 : ℕ) : K)).mul (hng.mul ih)
    rw [map_natCast] at h2
    show (g * mvpolyPolyDerivDef_46 p K (idealSumDef (mvpolyPolyDerivDef_46 p K) g u (j + 1)) -
      ((2 * j + 1 : ℕ) : CoreArithmeticNs626 K) * (mvpolyPolyDerivDef_46 p K g * idealSumDef (mvpolyPolyDerivDef_46 p K) g u (j + 1))).IsWeightedHomogeneous _ _
    refine weighted_homog_prop_of_mvpoly_poly_lem_8 ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem weighted_homog_eq_lem {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g polynomial_rings_lt_lem_158 u : CoreArithmeticNs626 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ)) eg)
    (hw : polynomial_rings_lt_lem_158.IsWeightedHomogeneous (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ)) (eg + ω 1))
    (hu : u.IsWeightedHomogeneous (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ)) e) :
    (proj p (mvpolyPolyDerivDef_46 p K) g polynomial_rings_lt_lem_158 u).IsWeightedHomogeneous (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ)) (e + 2 * p * eg) := by
  unfold proj
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
  · convert (hg.pow (2 * p)).mul hu using 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  · refine weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h := ((((mvpoly_poly_weighted_homog_prop_lem_10 hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ)) (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (weighted_homog_eq_lem_8 hp ω hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 2 * (k + 1) ≤ 2 * p + 1)]
    push_cast
    ring

end WittSubspaceNs440

theorem witt_subspace_eq_lem_460 : WittSubspaceNs440 := by
  intro p _ K _ _ ω eg D κ δ T e polynomial_rings_lt_lem_158 abelianHeightsDef_260 Q abelianHeightsDef_396 hω hg hw1 h_step_hyp_46626 hw0 h_weighted_homog_hyp_10 hQ hΔ hmem hle
  obtain ⟨matrixLinearDef_1242, matrix_linear_le_lem_250, hdiff, h_ideal_norm_ideal_le_hyp_10⟩ := ideal_eq_lem_276 p K (CoreArithmeticNs626 K) (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 abelianHeightsDef_260 hg rfl hw1
  have hX : ∀ k : ℕ, mvpolyPolyDerivDef_46 p K (X ((2 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    rw [Derivation.leibniz_pow, mvpoly_poly_deriv_eq_zero_lem_36 p K 2 (by decide), smul_zero, smul_zero]
  have h_eq_hyp_998 : (proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ T)).IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 ω p) (T * D + 2 * p * eg) := by
    have h_lt_hyp_1028 := (weighted_homog_iff_of_mvpoly_poly_lem_6 (core_arithmetic_eq_of_matrix_lem_476 ω p) _ _).2 h_step_hyp_46626
    have h_eq_hyp_1500 := (weighted_homog_iff_of_mvpoly_poly_lem_6 (core_arithmetic_eq_of_matrix_lem_476 ω p) _ _).2 hw0
    rw [Nat.cast_add] at h_eq_hyp_1500
    have h_eq_hyp_6798 := (weighted_homog_iff_of_mvpoly_poly_lem_6 (core_arithmetic_eq_of_matrix_lem_476 ω p) _ _).2 (weighted_homog_prop_of_mvpoly_poly_lem_36 hQ T)
    have h := WittSubspaceNs440.weighted_homog_eq_lem (Fact.out : p.Prime).one_lt.le ω h_lt_hyp_1028 h_eq_hyp_1500 h_eq_hyp_6798
    refine (weighted_homog_iff_of_mvpoly_poly_lem_6 (core_arithmetic_eq_of_matrix_lem_476 ω p) _ _).1 ?_
    convert h using 1
    push_cast
    ring
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ polynomial_rings_lt_lem_158 = 0 →
      eval ξ (proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ T)) =
        eval ξ (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) ^ (2 * p) * eval ξ Q ^ T := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ T))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, h_step_hyp_20712⟩ := Ideal.mem_span_insert.1 hmem
  have h_step_hyp_34432 : (abelianHeightsDef_396 ^ p * Q) ^ T -
      (α * X ((2 : Fin 3), (0 : Fin 2)) ^ (D + κ)) ^ T ∈ Ideal.span {polynomial_rings_lt_lem_158, abelianHeightsDef_260} := by
    rw [← Ideal.Quotient.eq, h_step_hyp_20712]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', h_step_hyp_45422⟩ := Ideal.mem_span_pair.1 h_step_hyp_34432
  have hc : mvpolyPolyDerivDef_46 p K (abelianHeightsDef_396 ^ (p * T)) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_mul, CharP.cast_eq_zero (CoreArithmeticNs626 K) p, zero_mul, zero_mul]
  have h_eq_hyp_322 : abelianHeightsDef_396 ^ (p * T) * proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ T) =
      X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (α ^ T) +
        (proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (polynomial_rings_lt_lem_158 * E) + proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (abelianHeightsDef_260 * E')) := by
    rw [← matrixLinearDef_1242 _ _ hc]
    have e' : abelianHeightsDef_396 ^ (p * T) * Q ^ T =
        X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * α ^ T + (polynomial_rings_lt_lem_158 * E + abelianHeightsDef_260 * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -h_step_hyp_45422
    rw [e', matrix_linear_le_lem_250, matrix_linear_le_lem_250, matrixLinearDef_1242 _ _ (hX _)]
  rw [mul_comm] at hle
  have h_step_hyp_44910 : abelianHeightsDef_396 ^ (p * T) * proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ T) ∈
      Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260]) := by
    have hsub : Ideal.span {polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260} ≤
        Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [h_eq_hyp_322]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (h_ideal_norm_ideal_le_hyp_10 E).1) (hsub (h_ideal_norm_ideal_le_hyp_10 E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have h_ideal_mem_hyp_38 : ∀ i, (![X ((2 : Fin 3), (0 : Fin 2)) ^ e, polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260] i).IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 ω p)
      (![e, p * (eg + ω 1), p * (eg + ω 1)] i) := by
    intro i
    fin_cases i
    · have h := weighted_homog_prop_of_mvpoly_poly_lem_36 (isWeightedHomogeneous_X K (core_arithmetic_eq_of_matrix_lem_476 ω p) ((2 : Fin 3), (0 : Fin 2)))
        e
      simpa [core_arithmetic_eq_of_matrix_lem_476, hω] using h
    · exact weighted_homog_prop_of_mvpoly_poly_lem_36 hw0 p
    · exact h_weighted_homog_hyp_10
  have hPe := (weighted_homog_prop_of_mvpoly_poly_lem_36 hΔ (p * T)).mul h_eq_hyp_998
  obtain ⟨c, hc, h_step_hyp_22396⟩ := witt_subspace_eq_lem_2474 K (core_arithmetic_eq_of_matrix_lem_476 ω p) _ _ _ _ h_ideal_mem_hyp_38 hPe h_step_hyp_44910
  refine ⟨proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ T), c 0, c 1, c 2, h_eq_hyp_998, matrix_linear_eq_of_mvpoly_poly_lem_12, ?_, (h_step_hyp_22396 0).1, (h_step_hyp_22396 1).1,
    (h_step_hyp_22396 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end Arithmetic2.IntegralPoints
