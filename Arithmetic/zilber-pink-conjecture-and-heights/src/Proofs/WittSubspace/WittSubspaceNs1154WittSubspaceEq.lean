import Proofs.WittSubspace.WittSubspaceNs1154WittSubspace1048

noncomputable section

namespace Arithmetic2.AbelianHeights.WittSubspaceNs1154

open Complex Matrix CoreArithmeticNs1168.K CoreArithmeticNs2522 MvPolynomial

theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_4 (g N k : ℕ) (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ) (hτ : Siegel τ) (hG : G.IsHomogeneous k)
    (h_mem_hyp_1406 : ∀ p q, eval (matrixMatrixDef_128 N τ (polynomialRingsDef_88 τ (N * k.factorial) p q)) G = 0) (z : Fin g → ℂ) :
    eval (matrixMatrixDef_128 N τ z) G = 0 := by
  have h : MatrixLinearNs1282 τ := hτ
  by_contra hz
  set G' : MvPolynomial (CoreArithmeticNs3768 g N) ℂ :=
    bind₁ (fun c => C (ex (wittSubspaceDef_1048 N c ⬝ᵥ matrixDef_66 N c)) * X c) G with h_step_hyp_26486
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (wittSubspaceDef_1048 N c ⬝ᵥ matrixDef_66 N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (core_arithmetic_nonempty_lem N τ a) G' =
      ex (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 τ a) ^ k * eval (matrixMatrixDef_128 N τ (convex_measure_exists_lem_240 τ a)) G := by
    intro a
    rw [← mvpoly_poly_eq_lem_864 hG, h_step_hyp_26486]
    change eval₂Hom (RingHom.id ℂ) (core_arithmetic_nonempty_lem N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (core_arithmetic_nonempty_lem N τ a)
      (C (ex (wittSubspaceDef_1048 N c ⬝ᵥ matrixDef_66 N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, matrixMatrixDef_128, matrix_linear_eq_lem_9638 h,
      ← mul_assoc, ← matrix_linear_eq_lem_4958]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := polynomial_rings_exists_lem_716 h z
  set H : MvPolynomial (Fin 1 × MatrixLinearNs1568 (Fin g) N) ℂ := rename (fun c : CoreArithmeticNs3768 g N => ((0 : Fin 1), c)) G'
    with h_step_hyp_47006
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × MatrixLinearNs1568 (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := witt_subspace_exists_lem_28 g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' h_lt_hyp_1960
      rw [Finset.mem_singleton] at h_lt_hyp_1960
      subst h_lt_hyp_1960
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [h_step_hyp_47006, eval_rename]
      change eval (core_arithmetic_nonempty_lem N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (matrix_linear_ne_zero_lem_362 _)) hz)
  have h_ne_zero_hyp_608 := hl H (Finset.mem_singleton_self _)
  rw [h_step_hyp_47006, eval_rename] at h_ne_zero_hyp_608
  change eval (core_arithmetic_nonempty_lem N τ (core_arithmetic_eq_lem_118 (N * k.factorial) (l 0))) G' ≠ 0 at h_ne_zero_hyp_608
  rw [ev, witt_subspace_eq_of_matrix_lem_144, h_mem_hyp_1406, mul_zero] at h_ne_zero_hyp_608
  exact h_ne_zero_hyp_608 rfl

end Arithmetic2.AbelianHeights.WittSubspaceNs1154

