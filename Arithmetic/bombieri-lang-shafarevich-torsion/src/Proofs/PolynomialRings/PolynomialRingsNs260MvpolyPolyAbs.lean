module
public import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs260

theorem mvpoly_poly_abs_ne_zero_lem_22 {N : Type*} [Fintype N] {δ : MvPolynomial N ℂ} (hδ : δ ≠ 0) :
    IsConnected {w : N → ℂ | MvPolynomial.eval w δ ≠ 0} := by
  classical
  have coeff_ne_zero_of_val_lem : {w : N → ℂ | MvPolynomial.eval w δ ≠ 0}.Nonempty := by
    by_contra h
    apply hδ
    apply MvPolynomial.funext
    intro x
    simp only [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq,
      not_not] at h
    simp [h x]
  refine IsPathConnected.isConnected (isPathConnected_iff.2 ⟨coeff_ne_zero_of_val_lem, fun u hu v core_arithmetic_eq_lem_15176 => ?_⟩)
  set L : ℂ → N → ℂ := fun s => u + s • (v - u) with hL
  set g : N → Polynomial ℂ := fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i - u i)
  set q : Polynomial ℂ := MvPolynomial.aeval g δ
  have hq : ∀ s : ℂ, q.eval s = MvPolynomial.eval (L s) δ := by
    intro s
    have h : (Polynomial.evalRingHom s).comp (MvPolynomial.aeval g).toRingHom =
        MvPolynomial.eval (L s) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · intro i
        simp [g, L]
    exact DFunLike.congr_fun h δ
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    intro h0
    apply hu
    have := hq 0
    simpa [h0, L] using this.symm
  have IsConvexMeasureExistsPred82 : ({s : ℂ | q.IsRoot s}).Countable := (Polynomial.finite_setOfPred_isRoot polynomial_rings_eq_lem_1442).countable
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have hpc := IsConvexMeasureExistsPred82.isPathConnected_compl_of_one_lt_rank hrank
  have h0 : (0 : ℂ) ∈ {s : ℂ | q.IsRoot s}ᶜ := by
    simpa [Polynomial.IsRoot, hq, L] using hu
  have h1 : (1 : ℂ) ∈ {s : ℂ | q.IsRoot s}ᶜ := by
    simpa [Polynomial.IsRoot, hq, L] using core_arithmetic_eq_lem_15176
  have matrix_eq_zero_lem_168 := (hpc.joinedIn 0 h0 1 h1).map (f := L) (by fun_prop)
  have h_le_hyp_4022 : L 0 = u := by simp [L]
  have val_fld_5668 : L 1 = v := by simp [L]
  rw [h_le_hyp_4022, val_fld_5668] at matrix_eq_zero_lem_168
  refine matrix_eq_zero_lem_168.mono ?_
  rintro _ ⟨s, hs, rfl⟩
  simpa [Polynomial.IsRoot, hq] using hs

end Arithmetic2.PolynomialRingsNs260
