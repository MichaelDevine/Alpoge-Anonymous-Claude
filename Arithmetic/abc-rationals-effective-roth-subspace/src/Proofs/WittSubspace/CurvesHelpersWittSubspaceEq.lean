import Proofs.WittSubspace.CurvesWittSubspace290
import Proofs.CoreArithmetic.CurvesCoreArithmeticEqPart8
import Proofs.WittSubspace.CurvesMvpolyPolyDeriv
import Proofs.WittSubspace.ExplicitBoundsWittSubspaceLe

noncomputable section
namespace ExplicitBounds.Curves
open MvPolynomial

section Helpers
variable {K : Type} [Field K]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_150 (Δ : MvPolynomial (Fin 2) K) :
    IsWittSubspaceLtPred K (rename ![(0 : Fin 3), 2] Δ) =
      rename (fun i => (![(0 : Fin 3), 2] i, (0 : Fin 2))) Δ := by
  change rename (fun j => (j, (0 : Fin 2))) (rename ![(0 : Fin 3), 2] Δ) = _
  rw [rename_rename]
  rfl

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_28 (p : ℕ) (Δ : MvPolynomial (Fin 2) K) :
    wittMvpolyPolyDef_28 p K (IsWittSubspaceLtPred K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  classical
  refine derivation_eq_zero_of_forall_mem_vars fun v core_arithmetic_eq_lem_15176 => ?_
  rw [witt_subspace_eq_of_mvpoly_poly_lem_150] at core_arithmetic_eq_lem_15176
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ core_arithmetic_eq_lem_15176)
  fin_cases i <;> simp [mvpoly_poly_deriv_eq_lem_46, pderiv_X]

private theorem weighted_homog_prop_of_mvpoly_poly_lem_78 (a p : ℕ) {Δ : MvPolynomial (Fin 2) K}
    {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (IsWittSubspaceLtPred K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) δ := by
  classical
  rw [witt_subspace_eq_of_mvpoly_poly_lem_150]
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← hΔ hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun v c => c • mvpolyPolyDef_1180 a p v)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun i _ => ?_
  fin_cases i <;> simp [mvpolyPolyDef_1180, wittSubspaceDef_870]

end Helpers

private theorem witt_subspace_le_lem_230 (p a M : ℕ) (ha : 1 ≤ a) :
    p * (polynomialRingsDef_894 a (M + 1) + 1) ≤
      (polynomialRingsDef_322 p a (M + 1) + polynomialRingsDef_1078 p (M + 1)) *
        polynomialRingsDef_200 a (M + 1) := by
  have hk : p ≤ 4 * (M + 1) * polynomialRingsDef_1078 p (M + 1) := by
    have h := Nat.lt_div_mul_add (a := p + 4 * (M + 1) - 1) (show 0 < 4 * (M + 1) by omega)
    rw [polynomialRingsDef_1078]
    generalize (p + 4 * (M + 1) - 1) / (4 * (M + 1)) = q at h ⊢
    generalize hs : q * (4 * (M + 1)) = s at h
    rw [mul_comm, hs]
    omega
  simp only [polynomialRingsDef_894, polynomialRingsDef_322, polynomialRingsDef_200, Nat.add_sub_cancel]
  nlinarith [Nat.mul_le_mul_right (2 * a * (M + 1)) hk]

theorem witt_subspace_prop_of_mvpoly_poly_lem_364 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N δ : ℕ}
    {polynomial_rings_lt_lem_158 abelianHeightsDef_260 Q : wittMvpolyDef_18 K} {Δ : MvPolynomial (Fin 2) K} (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hg : wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158 ≠ 0) (hw1 : wittMvpolyPolyDef_28 p K abelianHeightsDef_260 = -(polynomial_rings_lt_lem_158 ^ (p - 1) * wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158))
    (h_step_hyp_46626 : (wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158).IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) (a * (N - 1)))
    (h_weighted_homog_hyp_6 : polynomial_rings_lt_lem_158.IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) (a * N))
    (h_weighted_homog_hyp_10 : abelianHeightsDef_260.IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) (p * (a * N)))
    (hQ : Q.IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) (polynomialRingsDef_322 p a N))
    (hΔ : Δ.IsHomogeneous δ)
    (hmem : IsWittSubspaceLtPred K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (polynomialRingsDef_322 p a N + polynomialRingsDef_1078 p N), polynomial_rings_lt_lem_158,
        abelianHeightsDef_260}) :
    ∃ P A PolynomialRingsNs1206 CoreArithmeticNs3744 : wittMvpolyDef_18 K, P.IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) (p
      * polynomialRingsDef_894 a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ polynomial_rings_lt_lem_158 = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158) ^ (2 * p) *
          MvPolynomial.eval ξ Q ^ polynomialRingsDef_200 a N) ∧
      IsWittSubspaceLtPred K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * polynomialRingsDef_200 a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (polynomialRingsDef_894 a N + 1)) + PolynomialRingsNs1206 * polynomial_rings_lt_lem_158 ^ p + CoreArithmeticNs3744 * abelianHeightsDef_260 ∧
      A.IsWeightedHomogeneous (mvpolyPolyDef_1180 a p)
        (p * (polynomialRingsDef_200 a N * δ + polynomialRingsDef_894 a N) - p * (polynomialRingsDef_894 a N + 1)) ∧
      PolynomialRingsNs1206.IsWeightedHomogeneous (mvpolyPolyDef_1180 a p)
        (p * (polynomialRingsDef_200 a N * δ + polynomialRingsDef_894 a N) - p * (a * N)) ∧
      CoreArithmeticNs3744.IsWeightedHomogeneous (mvpolyPolyDef_1180 a p)
        (p * (polynomialRingsDef_200 a N * δ + polynomialRingsDef_894 a N) - p * (a * N)) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hL : wittMvpolyPolyDef_28 p K (IsWittSubspaceLtPred K (rename ![(0 : Fin 3), 2] Δ) ^
      (p * polynomialRingsDef_200 a (M + 1))) = 0 := by
    rw [Derivation.leibniz_pow, witt_subspace_eq_zero_of_mvpoly_poly_lem_28, smul_zero, smul_zero]
  have hX : ∀ k, wittMvpolyPolyDef_28 p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    simp [Derivation.leibniz_pow, mvpoly_poly_deriv_eq_lem_46, pderiv_X]
  have h_eq_hyp_998 : (ideal_eq_lem_276 p (wittMvpolyPolyDef_28 p K) (wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158
      (Q ^ polynomialRingsDef_200 a (M + 1))).IsWeightedHomogeneous (mvpolyPolyDef_1180 a p)
        (p * polynomialRingsDef_894 a (M + 1)) := by
    have h_weighted_homog_hyp_8 : polynomial_rings_lt_lem_158.IsWeightedHomogeneous (fun v => (mvpolyPolyDef_1180 a p v : ℤ))
        (((a * (M + 1 - 1) : ℕ) : ℤ) + a) := by
      convert (weighted_homog_iff_of_mvpoly_poly_lem_8 _ _ _).2 h_weighted_homog_hyp_6 using 1
      push_cast [Nat.add_sub_cancel]
      ring
    have h := weighted_homog_eq_lem_10 hp a ((weighted_homog_iff_of_mvpoly_poly_lem_8 _ _ _).2 h_step_hyp_46626)
      h_weighted_homog_hyp_8 ((weighted_homog_iff_of_mvpoly_poly_lem_8 _ _ _).2 (hQ.pow (polynomialRingsDef_200 a (M + 1))))
    rw [← weighted_homog_iff_of_mvpoly_poly_lem_8]
    convert h using 1
    simp only [polynomialRingsDef_894, polynomialRingsDef_322, smul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ polynomial_rings_lt_lem_158 = 0 →
      eval ξ (ideal_eq_lem_276 p (wittMvpolyPolyDef_28 p K) (wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ polynomialRingsDef_200 a (M + 1))) =
        eval ξ (wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158) ^ (2 * p) * eval ξ Q ^ polynomialRingsDef_200 a (M + 1) := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1
      (ideal_mem_lem_252 (wittMvpolyPolyDef_28 p K) p (wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ polynomialRingsDef_200 a (M + 1)))
    have h := congrArg (eval ξ) hr
    simp only [map_mul, map_sub, map_pow, hξ, mul_zero] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, h_step_hyp_20712⟩ := Ideal.mem_span_insert.1 hmem
  have hdiff : (IsWittSubspaceLtPred K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ polynomialRingsDef_200 a (M + 1) -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (polynomialRingsDef_322 p a (M + 1) +
        polynomialRingsDef_1078 p (M + 1))) ^ polynomialRingsDef_200 a (M + 1) ∈ Ideal.span {polynomial_rings_lt_lem_158, abelianHeightsDef_260} :=
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) (by rwa [h_step_hyp_20712, add_sub_cancel_left])
  obtain ⟨PolynomialRingsNs1206, CoreArithmeticNs3744, hE⟩ := Ideal.mem_span_pair.1 hdiff
  have h_eq_hyp_322 : IsWittSubspaceLtPred K (rename ![(0 : Fin 3), 2] Δ) ^ (p * polynomialRingsDef_200 a (M + 1)) *
      ideal_eq_lem_276 p (wittMvpolyPolyDef_28 p K) (wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ polynomialRingsDef_200 a (M + 1)) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((polynomialRingsDef_322 p a (M + 1) +
        polynomialRingsDef_1078 p (M + 1)) * polynomialRingsDef_200 a (M + 1)) *
          ideal_eq_lem_276 p (wittMvpolyPolyDef_28 p K) (wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (α ^ polynomialRingsDef_200 a (M + 1)) +
        (ideal_eq_lem_276 p (wittMvpolyPolyDef_28 p K) (wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (polynomial_rings_lt_lem_158 * PolynomialRingsNs1206) +
          ideal_eq_lem_276 p (wittMvpolyPolyDef_28 p K) (wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (abelianHeightsDef_260 * CoreArithmeticNs3744)) := by
    rw [← core_arithmetic_eq_lem_13256 _ _ _ _ hL, ← core_arithmetic_eq_lem_13256 _ _ _ _ (hX _),
      ← core_arithmetic_eq_lem_13268, ← core_arithmetic_eq_lem_13268]
    congr 1
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    linear_combination -hE
  set I := Ideal.span (Set.range
    ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (polynomialRingsDef_894 a (M + 1) + 1)), polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260])
  have h0 : X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (polynomialRingsDef_894 a (M + 1) + 1)) ∈ I :=
    Ideal.subset_span ⟨0, rfl⟩
  have h1 : Ideal.span {polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260} ≤ I :=
    Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨Ideal.subset_span ⟨1, rfl⟩,
      Set.singleton_subset_iff.2 (Ideal.subset_span ⟨2, rfl⟩)⟩)
  have h_step_hyp_44910 : IsWittSubspaceLtPred K (rename ![(0 : Fin 3), 2] Δ) ^ (p * polynomialRingsDef_200 a (M + 1)) *
      ideal_eq_lem_276 p (wittMvpolyPolyDef_28 p K) (wittMvpolyPolyDef_28 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ polynomialRingsDef_200 a (M + 1)) ∈ I := by
    rw [h_eq_hyp_322]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _
      (witt_subspace_le_lem_230 p a M ha)) h0)) (add_mem ?_ (h1 ?_))
    · exact h1 (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
        (ideal_mem_of_prime_lem_4 _ p _ polynomial_rings_lt_lem_158 PolynomialRingsNs1206 rfl))
    · exact ideal_mem_lem_148 _ p _ polynomial_rings_lt_lem_158 abelianHeightsDef_260 CoreArithmeticNs3744 hw1
  have h_ideal_mem_hyp_38 : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (polynomialRingsDef_894 a (M + 1) + 1)),
      polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260] i).IsWeightedHomogeneous (mvpolyPolyDef_1180 a p)
        (![p * (polynomialRingsDef_894 a (M + 1) + 1), p * (a * (M + 1)), p * (a * (M + 1))] i) := by
    intro i
    fin_cases i
    · simpa [mvpolyPolyDef_1180, wittSubspaceDef_870] using
        (isWeightedHomogeneous_X K (mvpolyPolyDef_1180 a p) ((0 : Fin 3), (0 : Fin 2))).pow
          (p * (polynomialRingsDef_894 a (M + 1) + 1))
    · simpa using h_weighted_homog_hyp_6.pow p
    · exact h_weighted_homog_hyp_10
  have hLP := ((weighted_homog_prop_of_mvpoly_poly_lem_78 a p hΔ).pow
    (p * polynomialRingsDef_200 a (M + 1))).mul h_eq_hyp_998
  rw [smul_eq_mul, mul_assoc, ← mul_add] at hLP
  obtain ⟨c, hc, h_step_hyp_22396⟩ := mvpoly_poly_weighted_homog_eq_zero_lem_6 _ _ _ h_ideal_mem_hyp_38 hLP h_step_hyp_44910
  refine ⟨_, c 0, c 1, c 2, h_eq_hyp_998, matrix_linear_eq_of_mvpoly_poly_lem_12, ?_, (h_step_hyp_22396 0).1, (h_step_hyp_22396 1).1, (h_step_hyp_22396 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end ExplicitBounds.Curves
