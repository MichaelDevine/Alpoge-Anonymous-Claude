import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

namespace MatrixLinearNs2372

open Complex Matrix

variable {g : ℕ}

private lemma artin_galois_exists_lem_928 (n : ℤ) : ex (n : ℂ) = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by ring⟩

private lemma artin_galois_eq_lem_3794 {M : ℕ} (hM : 0 < M) {k : ℤ}
    (h : ex (1 / (2 * M ^ 2)) = ex (k / (2 * M ^ 2))) : ∃ n : ℤ, k = 1 + 2 * M ^ 2 * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨-n, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : (k : ℂ) = 1 + 2 * M ^ 2 * (-n : ℤ) := by
    field_simp at hn
    push_cast
    linear_combination -hn
  exact_mod_cast hk

private lemma artin_galois_lt_lem_734 {M : ℕ} (hM : 0 < M) : hasDerivDef_8 M ∈ F.AlgebraicNumbers := by
  show hasDerivDef_8 M ∈ algebraicClosure ℚ ℂ
  rw [mem_algebraicClosure_iff']
  have hn : 0 < 2 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : hasDerivDef_8 M ^ (2 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    unfold hasDerivDef_8 ex
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; field_simp⟩
  rw [h1]
  exact isIntegral_one

private lemma abs_eq_lem_886 : Countable F.AlgebraicNumbers := by
  have : (F.AlgebraicNumbers : Set ℂ) = {x : ℂ | IsAlgebraic ℚ x} := by
    ext x
    exact mem_algebraicClosure_iff
  exact Set.Countable.to_subtype (this ▸ Algebraic.countable ℚ ℂ)

private lemma artin_galois_mem_lem_954 {x : ℂ} (hx : IsAlgebraic F.AlgebraicNumbers x) : x ∈ F.AlgebraicNumbers := by
  have hx' : x ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 hx
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at hx'
  obtain ⟨y, rfl⟩ := hx'
  exact y.2

end MatrixLinearNs2372

theorem MatrixLinearNs2372.PolynomialRingsNs642.artin_galois_exists_lem_260 : MatrixLinearNs2372.IsAbsEqZeroPred16 → MatrixLinearNs2372.IsSumLePred106 → MatrixLinearNs2372.CoreArithmeticNs2540 → MatrixLinearNs2372.F.IsAbsExistsPred170 → MatrixLinearNs2372.MatrixLinearNs2180 := by
  intro h_step_hyp_48648 h_step_hyp_18688 h_step_hyp_12142 h_step_hyp_9818 g M hM h_step_hyp_23448
  have key : ∀ σ : ℂ ≃+* ℂ, σ (MatrixLinearNs2372.hasDerivDef_8 M) = MatrixLinearNs2372.hasDerivDef_8 M → ∀ p ∈ MatrixLinearNs2372.absDef_314 g, ∃ p' u, MatrixLinearNs2372.SchemesCurvesNs244 σ p p' u ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c, σ (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M p c) = κ * MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M p' c := by
    intro σ hσ p hp
    obtain ⟨p', u, artin_galois_eq_lem_782, k, hu, hk⟩ := h_step_hyp_23448 σ p hp
    refine ⟨p', u, artin_galois_eq_lem_782, ?_⟩
    obtain ⟨n, rfl⟩ := MatrixLinearNs2372.artin_galois_eq_lem_3794 hM (hσ.symm.trans hk)
    obtain ⟨κ, hκ, core_arithmetic_eq_lem_15176⟩ := artin_galois_eq_lem_782.val
    refine ⟨κ, hκ, fun c => ?_⟩
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    let y : MatrixLinearNs2372.artinGaloisDef_1040 g → ℤ := fun i => ((c i : ℕ) : ℤ)
    let m : MatrixLinearNs2372.artinGaloisDef_1040 g → ℤ := Sum.elim (fun j => 2 * (M : ℤ) * n * y (.inl j)) fun _ => 0
    have h1 := core_arithmetic_eq_lem_15176 M (2 * M ^ 2) (by positivity) dvd_rfl y
    have hy : (fun i => ((y i : ℤ) : ℚ) / M) = fun i => ((c i : ℕ) : ℚ) / M := by
      funext i; simp [y]
    have hw : (fun i => ((Matrix.mulVec (u (2 * M ^ 2)) y i : ℤ) : ℚ) / M) =
        fun i => ((c i : ℕ) : ℚ) / M + m i := by
      funext i
      rw [hu]
      rcases i with j | j
      · simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul, m, y, Function.comp_apply]
        push_cast
        field_simp
      · simp [m, y, Matrix.fromBlocks_mulVec]
    have h2 := (h_step_hyp_18688 g).1 p' (fun i => ((c i : ℕ) : ℚ) / M) m
    have h3 : ((∑ j : Fin g, (((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inr j) : ℂ) -
        ((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inl j) : ℂ) +
        (m (.inl j) : ℂ) * (m (.inr j) : ℂ))) / 2) =
        ((-∑ j : Fin g, n * y (.inr j) * y (.inl j) : ℤ) : ℂ) := by
      have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      simp only [m, y, Sum.elim_inl, Sum.elim_inr]
      push_cast
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
      ring
    rw [h3, MatrixLinearNs2372.artin_galois_exists_lem_928, one_mul] at h2
    rw [hy, hw] at h1
    unfold MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124
    rw [h1, h2]
  refine ⟨fun σ hσ p hp => ?_, fun p hp c₀ c => ?_⟩
  · obtain ⟨p', u, artin_galois_eq_lem_782, κ, hκ, core_arithmetic_eq_lem_15176⟩ := key σ hσ p hp
    refine ⟨p', u, artin_galois_eq_lem_782, hp, artin_galois_eq_lem_782.tgt, κ⁻¹, inv_ne_zero hκ, ?_⟩
    funext c
    simp [core_arithmetic_eq_lem_15176 c, hκ]
  · have hE := MatrixLinearNs2372.abs_eq_lem_886
    refine MatrixLinearNs2372.artin_galois_mem_lem_954 ((h_step_hyp_9818 MatrixLinearNs2372.F.AlgebraicNumbers hE).2.1 _ ?_)
    refine ((h_step_hyp_48648 g).1.image fun q => MatrixLinearNs2372.artin_galois_eq_lem_56 M c₀ q c).mono ?_
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨p', u, artin_galois_eq_lem_782, κ, hκ, core_arithmetic_eq_lem_15176⟩ := key σ (hσ _ (MatrixLinearNs2372.artin_galois_lt_lem_734 hM)) p hp.1
    refine ⟨p', h_step_hyp_12142 g σ p p' u artin_galois_eq_lem_782 hp, ?_⟩
    simp only [MatrixLinearNs2372.artin_galois_eq_lem_56, map_div₀, core_arithmetic_eq_lem_15176]
    rw [mul_div_mul_left _ _ hκ]
