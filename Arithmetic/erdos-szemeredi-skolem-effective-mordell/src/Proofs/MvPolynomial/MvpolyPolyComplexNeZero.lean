module
public import Mathlib

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxStruct51

theorem mvpoly_eval_ne_zero_of_complex_lem_11 {N : Type*} [Fintype N] {δ : MvPolynomial N ℂ} (hδ : δ ≠ 0) :
    IsConnected {w : N → ℂ | MvPolynomial.eval w δ ≠ 0} := by
  classical
  have aux_sym_8036 : {w : N → ℂ | MvPolynomial.eval w δ ≠ 0}.Nonempty := by
    by_contra h
    apply hδ
    apply MvPolynomial.funext
    intro x
    simp only [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq,
      not_not] at h
    simp [h x]
  refine IsPathConnected.isConnected (isPathConnected_iff.2 ⟨aux_sym_8036, fun u hu v aux_sym_6589 => ?_⟩)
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
  have aux_sym_2439 : q ≠ 0 := by
    intro h0
    apply hu
    have := hq 0
    simpa [h0, L] using this.symm
  have aux_sym_5944 : ({s : ℂ | q.IsRoot s}).Countable := (Polynomial.finite_setOfPred_isRoot aux_sym_2439).countable
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have hpc := aux_sym_5944.isPathConnected_compl_of_one_lt_rank hrank
  have h0 : (0 : ℂ) ∈ {s : ℂ | q.IsRoot s}ᶜ := by
    simpa [Polynomial.IsRoot, hq, L] using hu
  have h1 : (1 : ℂ) ∈ {s : ℂ | q.IsRoot s}ᶜ := by
    simpa [Polynomial.IsRoot, hq, L] using aux_sym_6589
  have aux_sym_5952 := (hpc.joinedIn 0 h0 1 h1).map (f := L) (by fun_prop)
  have h_step_14704 : L 0 = u := by simp [L]
  have aux_sym_9303 : L 1 = v := by simp [L]
  rw [h_step_14704, aux_sym_9303] at aux_sym_5952
  refine aux_sym_5952.mono ?_
  rintro _ ⟨s, hs, rfl⟩
  simpa [Polynomial.IsRoot, hq] using hs

end aux_sym_5167.AuxStruct51
