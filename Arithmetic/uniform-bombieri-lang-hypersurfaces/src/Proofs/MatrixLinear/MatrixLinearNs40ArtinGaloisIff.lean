import Proofs.MatrixLinear.HyperbolicClassesDerivSumEq

noncomputable section

open Filter Topology

namespace Arithmetic2.Hyperbolic.MatrixLinearNs40

private lemma artin_galois_iff_of_mvpoly_poly_lem_64 {k N : ℕ} (g : Fin k → Space2 N) (V : Space2 N) :
    V ∈ LinearMap.ker (Matrix.of g).mulVecLin ↔ ∀ a, g a ⬝ᵥ V = 0 := by
  simp [funext_iff, Matrix.mulVec]

private lemma finrank_matrix_eq_of_lin_indep_lem_2 {k N : ℕ} (g : Fin k → Space2 N) (hg : LinearIndependent ℂ g) :
    Module.finrank ℂ (LinearMap.range (Matrix.of g).mulVecLin) = k := by
  have h := LinearIndependent.rank_matrix (M := Matrix.of g) hg
  simpa [Matrix.rank] using h

theorem matrix_surj_prop_of_lin_indep_lem_2 {k N : ℕ} (g : Fin k → Space2 N) (hg : LinearIndependent ℂ g) :
    Function.Surjective (Matrix.of g).mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_matrix_eq_of_lin_indep_lem_2 g hg, Module.finrank_fin_fun]

theorem finrank_matrix_eq_of_lin_indep_lem {k N : ℕ} (g : Fin k → Space2 N) (hg : LinearIndependent ℂ g) :
    Module.finrank ℂ (LinearMap.ker (Matrix.of g).mulVecLin) = N - k := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.of g).mulVecLin
  rw [finrank_matrix_eq_of_lin_indep_lem_2 g hg, Module.finrank_fin_fun] at h
  omega

theorem matrix_det_ne_zero_lem_44 {k N : ℕ} (g : Fin k → Space2 N) (hg : LinearIndependent ℂ g) :
    ∃ β : Fin k → Fin N, (Matrix.of fun a b => g a (β b)).det ≠ 0 := by
  let c : Fin N → Fin k → ℂ := fun l a => g a l
  have h_mem_hyp_2074 : Submodule.span ℂ (Set.range c) = ⊤ := by
    rw [eq_top_iff]
    rintro w -
    obtain ⟨v, rfl⟩ := matrix_surj_prop_of_lin_indep_lem_2 g hg w
    have : (Matrix.of g).mulVecLin v = ∑ l, v l • c l := by
      ext a
      simp [Matrix.mulVec, dotProduct, c, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨κ, a, -, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' ℂ c
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    rw [← finrank_span_eq_card hli, mvpoly_poly_submodule_exists_lem_6, h_mem_hyp_2074, finrank_top, Module.finrank_fin_fun]
  let e : κ ≃ Fin k := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hcols : LinearIndependent ℂ (Matrix.of fun a' b => g a' ((a ∘ e.symm) b)).col := by
    have := hli.comp e.symm e.symm.injective
    convert this using 1
    funext b a'
    rfl
  rw [Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hcols
  exact hcols

theorem lin_indep_prop_of_matrix_det_lem {k N : ℕ} (g : Fin k → Space2 N) (β : Fin k → Fin N)
    (h : (Matrix.of fun a b => g a (β b)).det ≠ 0) : LinearIndependent ℂ g := by
  have hrows : LinearIndependent ℂ (Matrix.of fun a b => g a (β b)).row := by
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact h
  apply LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ β)
  convert hrows using 1
  funext a b
  rfl

variable {N n : ℕ} (C : Cone N n)

theorem mvpoly_poly_lin_indep_eventually_lem {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) : ∃ μ : Fin C.val_fld_3402 → Fin C.count,
    LinearIndependent ℂ (fun a => deriv_sum_eq_lem_42 (C.eqn (μ a)) y) ∧
    ∀ᶠ z in 𝓝 y, (∀ a, MvPolynomial.eval z (C.eqn (μ a)) = 0) → z ∈ C.matrix_linear_nonempty_lem_12 := by
  obtain ⟨μ, hμ, h, hh, h_ideal_norm_ideal_le_hyp_10⟩ := C.smooth y hy.1 hy.2
  refine ⟨μ, hμ, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 y, MvPolynomial.eval z h ≠ 0 :=
    ((MvPolynomial.continuous_eval h).continuousAt).eventually_ne hh
  have h2 : ∀ᶠ z in 𝓝 y, z ≠ 0 := continuousAt_id.eventually_ne hy.1
  filter_upwards [h1, h2] with z hz h_step_hyp_21172 witt_subspace_eq_zero_lem_174
  refine ⟨h_step_hyp_21172, fun j => ?_⟩
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (h_ideal_norm_ideal_le_hyp_10 j)
  have := congrArg (MvPolynomial.eval z) hc
  simp only [map_mul, map_sum, witt_subspace_eq_zero_lem_174, mul_zero, Finset.sum_const_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hz

private lemma sum_eq_of_lin_indep_lem_4 {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) : ∃ μ : Fin C.val_fld_3402 → Fin C.count,
    LinearIndependent ℂ (fun a => deriv_sum_eq_lem_42 (C.eqn (μ a)) y) ∧ ∀ j, ∃ c : Fin C.val_fld_3402 → ℂ,
      deriv_sum_eq_lem_42 (C.eqn j) y = ∑ a, c a • deriv_sum_eq_lem_42 (C.eqn (μ a)) y := by
  obtain ⟨μ, hμ, h, hh, h_ideal_norm_ideal_le_hyp_10⟩ := C.smooth y hy.1 hy.2
  refine ⟨μ, hμ, fun j => ?_⟩
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (h_ideal_norm_ideal_le_hyp_10 j)
  refine ⟨fun a => (MvPolynomial.eval y h)⁻¹ * MvPolynomial.eval y (c a), ?_⟩
  ext i
  have := congrArg (fun p => MvPolynomial.eval y (MvPolynomial.pderiv i p)) hc
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hy.2, zero_mul,
    add_zero] at this
  simp only [deriv_sum_eq_lem_42, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, this, inv_mul_cancel_left₀ hh]

private lemma lin_indep_matrix_eq_lem_10 {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) : ∃ μ : Fin C.val_fld_3402 → Fin C.count,
    LinearIndependent ℂ (fun a => deriv_sum_eq_lem_42 (C.eqn (μ a)) y) ∧
    LinearMap.ker (Matrix.of fun j => deriv_sum_eq_lem_42 (C.eqn j) y).mulVecLin =
      LinearMap.ker (Matrix.of fun a => deriv_sum_eq_lem_42 (C.eqn (μ a)) y).mulVecLin := by
  obtain ⟨μ, hμ, hc⟩ := sum_eq_of_lin_indep_lem_4 C hy
  refine ⟨μ, hμ, le_antisymm ?_ ?_⟩
  · intro V hV
    rw [artin_galois_iff_of_mvpoly_poly_lem_64] at hV ⊢
    exact fun a => hV (μ a)
  · intro V hV
    rw [artin_galois_iff_of_mvpoly_poly_lem_64] at hV ⊢
    intro j
    obtain ⟨c, hcj⟩ := hc j
    simp [hcj, sum_dotProduct, smul_dotProduct, hV]

theorem finrank_eq_lem_124 {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    Module.finrank ℂ (LinearMap.ker (Matrix.of fun j => deriv_sum_eq_lem_42 (C.eqn j) y).mulVecLin) = n + 1 := by
  obtain ⟨μ, hμ, heq⟩ := lin_indep_matrix_eq_lem_10 C hy
  rw [heq, finrank_matrix_eq_of_lin_indep_lem _ hμ]
  have := C.dim
  omega

theorem matrix_linear_iff_of_lin_indep_lem {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (μ : Fin C.val_fld_3402 → Fin C.count)
    (hμ : LinearIndependent ℂ fun a => deriv_sum_eq_lem_42 (C.eqn (μ a)) y) (V : Space2 N) :
    C.ConvexMeasureConeNs6 y V ↔ ∀ a, deriv_sum_eq_lem_42 (C.eqn (μ a)) y ⬝ᵥ V = 0 := by
  have hle : LinearMap.ker (Matrix.of fun j => deriv_sum_eq_lem_42 (C.eqn j) y).mulVecLin ≤
      LinearMap.ker (Matrix.of fun a => deriv_sum_eq_lem_42 (C.eqn (μ a)) y).mulVecLin := by
    intro W hW
    rw [artin_galois_iff_of_mvpoly_poly_lem_64] at hW ⊢
    exact fun a => hW (μ a)
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_eq_lem_124 C hy, finrank_matrix_eq_of_lin_indep_lem _ hμ]
    have := C.dim
    omega)
  constructor
  · intro hV a
    exact hV (μ a)
  · intro hV
    have hmem : V ∈ LinearMap.ker (Matrix.of fun a => deriv_sum_eq_lem_42 (C.eqn (μ a)) y).mulVecLin := (artin_galois_iff_of_mvpoly_poly_lem_64 _ V).2 hV
    rw [← heq, artin_galois_iff_of_mvpoly_poly_lem_64] at hmem
    exact hmem

end Arithmetic2.Hyperbolic.MatrixLinearNs40
