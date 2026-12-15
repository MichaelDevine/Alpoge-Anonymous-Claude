import Proofs.WittSubspace.DWittSubspace716

noncomputable section
namespace Arithmetic2.D
open MvPolynomial

section Rename
variable {K : Type} [CommRing K] {σ τ : Type}

theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_8 (D : Derivation K (MvPolynomial τ K) (MvPolynomial τ K)) (f : σ → τ)
    (h : ∀ i, D (X (f i)) = 0) (φ : MvPolynomial σ K) : D (rename f φ) = 0 := by
  induction φ using MvPolynomial.induction_on
  · rename_i c
    rw [rename_C]
    exact MvPolynomial.derivation_C D c
  · rename_i hφ hψ
    rw [map_add, map_add, hφ, hψ, add_zero]
  · rename_i φ i hφ
    rw [map_mul, rename_X, Derivation.leibniz, hφ, h, smul_zero, smul_zero, add_zero]

theorem witt_subspace_eq_lem_140 (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ) (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  refine Finsupp.induction_linear d ?_ ?_ ?_
  · simp
  · intro d e hd he
    rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

theorem WittSubspaceRenameNs.weighted_homog_prop_of_mvpoly_poly_lem_42 {w : σ → ℕ} {w' : τ → ℕ} (f : σ → τ) (hw : ∀ i, w' (f i) = w i)
    {φ : MvPolynomial σ K} {m : ℕ} (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [witt_subspace_eq_lem_140 w w' f hw, hφ (mem_support_iff.1 hd)]

end Rename

section CoreArithmeticNs626
variable (p : ℕ) (K : Type) [Field K]

theorem mvpoly_poly_deriv_eq_zero_lem_36 (j : Fin 3) (hj : j ≠ 1) : mvpolyPolyDerivDef_46 p K (X (j, 0)) = 0 := by
  classical
  simp [mvpolyPolyDerivDef_46, pderiv_X, hj]

theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_20 (Δ : MvPolynomial (Fin 2) K) :
    mvpolyPolyDerivDef_46 p K (mvpolyPolyDef_518 K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  have : mvpolyPolyDef_518 K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [mvpolyPolyDef_518, rename_rename]
    rfl
  rw [this]
  refine witt_subspace_eq_zero_of_mvpoly_poly_lem_8 _ _ (fun i => ?_) Δ
  fin_cases i
  · exact mvpoly_poly_deriv_eq_zero_lem_36 p K 0 (by decide)
  · exact mvpoly_poly_deriv_eq_zero_lem_36 p K 2 (by decide)

theorem mvpoly_poly_weighted_homog_eq_zero_lem_2 (k : ℕ) : mvpolyPolyDerivDef_46 p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := by
  rw [Derivation.leibniz_pow, mvpoly_poly_deriv_eq_zero_lem_36 p K 0 (by decide), smul_zero, smul_zero]

theorem weighted_homog_prop_of_mvpoly_poly_lem_24 (a : ℕ) {Δ : MvPolynomial (Fin 2) K} {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (mvpolyPolyDef_518 K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (mvpolyPolyDef_388 a p) δ := by
  have : mvpolyPolyDef_518 K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [mvpolyPolyDef_518, rename_rename]
    rfl
  rw [this]
  refine WittSubspaceRenameNs.weighted_homog_prop_of_mvpoly_poly_lem_42 _ (fun i => ?_) hΔ
  fin_cases i <;> simp [mvpolyPolyDef_388, complexAnalyticDef_128]

end CoreArithmeticNs626

section Arithmetic

theorem witt_subspace_le_lem_264 (p N : ℕ) (hN : 1 ≤ N) : p ≤ 4 * N * linear_recurrence_eq_lem_486 p N := by
  unfold linear_recurrence_eq_lem_486
  have hpos : 0 < 4 * N := by omega
  have h1 := Nat.div_add_mod (p + 4 * N - 1) (4 * N)
  have h2 := Nat.mod_lt (p + 4 * N - 1) hpos
  generalize 4 * N * ((p + 4 * N - 1) / (4 * N)) = s at h1 ⊢
  generalize (p + 4 * N - 1) % (4 * N) = r at h1 h2
  omega

theorem witt_subspace_le_lem_814 (p a N : ℕ) (ha : 1 ≤ a) (hN : 1 ≤ N) :
    p * (polynomial_rings_ne_zero_lem_12 a N + 1) ≤ (PolynomialRingsNs1498 p a N + linear_recurrence_eq_lem_486 p N) * MatrixLinearNs1090 a N := by
  have hk := witt_subspace_le_lem_264 p N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize linear_recurrence_eq_lem_486 p (M + 1) = k at hk ⊢
  simp only [polynomial_rings_ne_zero_lem_12, PolynomialRingsNs1498, MatrixLinearNs1090, Nat.add_sub_cancel]
  have h2 : p * (2 * a * M + 1) ≤ k * (8 * a * (M + 1) ^ 2) := by
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (4 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = k * (8 * a * (M + 1) ^ 2) := by ring
  nlinarith [h2]

theorem witt_subspace_eq_lem_1130 (p a N : ℕ) (hN : 1 ≤ N) :
    MatrixLinearNs1090 a N * PolynomialRingsNs1498 p a N + 2 * p * (a * (N - 1)) = p * polynomial_rings_ne_zero_lem_12 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [polynomial_rings_ne_zero_lem_12, PolynomialRingsNs1498, Nat.add_sub_cancel]
  ring

end Arithmetic

theorem weighted_homog_iff_of_mvpoly_poly_lem_6 {R σ : Type} [CommRing R] (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

theorem weighted_homog_prop_of_mvpoly_poly_lem_36 {R σ : Type} [CommRing R] {w : σ → ℕ} {φ : MvPolynomial σ R} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) (n : ℕ) : (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  simpa [smul_eq_mul] using hφ.pow n

theorem witt_subspace_eq_lem_3562 : IsMvpolyPolyWeightedHomogNeZeroPred := by
  intro p _ K _ _ a N δ polynomial_rings_lt_lem_158 abelianHeightsDef_260 Q Δ h_step_hyp_48100 h_step_hyp_52850 h_step_hyp_13094 ha hN hg hw1 h_step_hyp_46626 hw0 h_weighted_homog_hyp_10 hQ hΔ hmem
  obtain ⟨matrixLinearDef_1242, matrix_linear_le_lem_250, hdiff, h_ideal_norm_ideal_le_hyp_10⟩ := h_step_hyp_48100 p K (CoreArithmeticNs626 K) (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 abelianHeightsDef_260 hg rfl hw1
  have h_eq_hyp_998 : (proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ MatrixLinearNs1090 a N)).IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (p * polynomial_rings_ne_zero_lem_12 a N) := by
    have h_weighted_homog_hyp_8 : polynomial_rings_lt_lem_158.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (a * (N - 1) + a) := by
      have e : a * (N - 1) + a = a * N := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      rw [e]
      exact hw0
    have h_lt_hyp_1028 := (weighted_homog_iff_of_mvpoly_poly_lem_6 (mvpolyPolyDef_388 a p) _ _).2 h_step_hyp_46626
    have h_eq_hyp_1500 := (weighted_homog_iff_of_mvpoly_poly_lem_6 (mvpolyPolyDef_388 a p) _ _).2 h_weighted_homog_hyp_8
    rw [Nat.cast_add] at h_eq_hyp_1500
    have h_eq_hyp_6798 := (weighted_homog_iff_of_mvpoly_poly_lem_6 (mvpolyPolyDef_388 a p) _ _).2 (weighted_homog_prop_of_mvpoly_poly_lem_36 hQ (MatrixLinearNs1090 a N))
    have h := h_step_hyp_52850 p K a _ _ _ polynomial_rings_lt_lem_158 _ h_lt_hyp_1028 h_eq_hyp_1500 h_eq_hyp_6798
    have e : ((MatrixLinearNs1090 a N * PolynomialRingsNs1498 p a N : ℕ) : ℤ) + 2 * p * ((a * (N - 1) : ℕ) : ℤ) = ((p * polynomial_rings_ne_zero_lem_12 a N : ℕ) : ℤ) := by
      rw [← witt_subspace_eq_lem_1130 p a N hN]
      push_cast
      ring
    rw [e] at h
    exact (weighted_homog_iff_of_mvpoly_poly_lem_6 (mvpolyPolyDef_388 a p) _ _).1 h
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ polynomial_rings_lt_lem_158 = 0 →
      eval ξ (proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ MatrixLinearNs1090 a N)) =
        eval ξ (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) ^ (2 * p) * eval ξ Q ^ MatrixLinearNs1090 a N := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ MatrixLinearNs1090 a N))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, h_step_hyp_20712⟩ := Ideal.mem_span_insert.1 hmem
  have h_step_hyp_34432 : (mvpolyPolyDef_518 K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ MatrixLinearNs1090 a N -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (PolynomialRingsNs1498 p a N + linear_recurrence_eq_lem_486 p N)) ^ MatrixLinearNs1090 a N ∈ Ideal.span {polynomial_rings_lt_lem_158, abelianHeightsDef_260} := by
    rw [← Ideal.Quotient.eq, h_step_hyp_20712]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', h_step_hyp_45422⟩ := Ideal.mem_span_pair.1 h_step_hyp_34432
  have hc : mvpolyPolyDerivDef_46 p K (mvpolyPolyDef_518 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * MatrixLinearNs1090 a N)) = 0 := by
    rw [Derivation.leibniz_pow, witt_subspace_eq_zero_of_mvpoly_poly_lem_20, smul_zero, smul_zero]
  have h_eq_hyp_322 : mvpolyPolyDef_518 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * MatrixLinearNs1090 a N) * proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ MatrixLinearNs1090 a N) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((PolynomialRingsNs1498 p a N + linear_recurrence_eq_lem_486 p N) * MatrixLinearNs1090 a N) * proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (α ^ MatrixLinearNs1090 a N) +
        (proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (polynomial_rings_lt_lem_158 * E) + proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (abelianHeightsDef_260 * E')) := by
    rw [← matrixLinearDef_1242 _ _ hc]
    have e : mvpolyPolyDef_518 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * MatrixLinearNs1090 a N) * Q ^ MatrixLinearNs1090 a N =
        X ((0 : Fin 3), (0 : Fin 2)) ^ ((PolynomialRingsNs1498 p a N + linear_recurrence_eq_lem_486 p N) * MatrixLinearNs1090 a N) * α ^ MatrixLinearNs1090 a N + (polynomial_rings_lt_lem_158 * E + abelianHeightsDef_260 * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -h_step_hyp_45422
    rw [e, matrix_linear_le_lem_250, matrix_linear_le_lem_250, matrixLinearDef_1242 _ _ (mvpoly_poly_weighted_homog_eq_zero_lem_2 p K _)]
  have hle := witt_subspace_le_lem_814 p a N ha hN
  have h_step_hyp_44910 : mvpolyPolyDef_518 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * MatrixLinearNs1090 a N) * proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ MatrixLinearNs1090 a N) ∈
      Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (polynomial_rings_ne_zero_lem_12 a N + 1)), polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260]) := by
    have hsub : Ideal.span {polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260} ≤
        Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (polynomial_rings_ne_zero_lem_12 a N + 1)), polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [h_eq_hyp_322]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (h_ideal_norm_ideal_le_hyp_10 E).1) (hsub (h_ideal_norm_ideal_le_hyp_10 E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have h_ideal_mem_hyp_38 : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (polynomial_rings_ne_zero_lem_12 a N + 1)), polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260] i).IsWeightedHomogeneous (mvpolyPolyDef_388 a p)
      (![p * (polynomial_rings_ne_zero_lem_12 a N + 1), p * (a * N), p * (a * N)] i) := by
    intro i
    fin_cases i
    · have h := weighted_homog_prop_of_mvpoly_poly_lem_36 (isWeightedHomogeneous_X K (mvpolyPolyDef_388 a p) ((0 : Fin 3), (0 : Fin 2)))
        (p * (polynomial_rings_ne_zero_lem_12 a N + 1))
      simpa [mvpolyPolyDef_388, complexAnalyticDef_128] using h
    · exact weighted_homog_prop_of_mvpoly_poly_lem_36 hw0 p
    · exact h_weighted_homog_hyp_10
  have hPe : (mvpolyPolyDef_518 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * MatrixLinearNs1090 a N) * proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ MatrixLinearNs1090 a N)).IsWeightedHomogeneous
      (mvpolyPolyDef_388 a p) (p * (MatrixLinearNs1090 a N * δ + polynomial_rings_ne_zero_lem_12 a N)) := by
    have h := (weighted_homog_prop_of_mvpoly_poly_lem_36 (weighted_homog_prop_of_mvpoly_poly_lem_24 p K a hΔ) (p * MatrixLinearNs1090 a N)).mul h_eq_hyp_998
    have e : p * (MatrixLinearNs1090 a N * δ + polynomial_rings_ne_zero_lem_12 a N) = p * MatrixLinearNs1090 a N * δ + p * polynomial_rings_ne_zero_lem_12 a N := by ring
    rw [e]
    exact h
  obtain ⟨c, hc, h_step_hyp_22396⟩ := h_step_hyp_13094 K (mvpolyPolyDef_388 a p) _ _ _ _ h_ideal_mem_hyp_38 hPe h_step_hyp_44910
  refine ⟨proj p (mvpolyPolyDerivDef_46 p K) (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 (Q ^ MatrixLinearNs1090 a N), c 0, c 1, c 2, h_eq_hyp_998, matrix_linear_eq_of_mvpoly_poly_lem_12, ?_, (h_step_hyp_22396 0).1, (h_step_hyp_22396 1).1,
    (h_step_hyp_22396 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end Arithmetic2.D
