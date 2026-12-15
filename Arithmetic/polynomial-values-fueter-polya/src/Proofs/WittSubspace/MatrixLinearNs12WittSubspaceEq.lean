module
public import Proofs.WittSubspace.MatrixLinearNs12MvpolyPolySupp

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open MvPolynomial UpperHalfPlane

namespace WittSubspaceNs1168

theorem witt_subspace_eq_of_mvpoly_poly_lem_228 {d : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsWeightedHomogeneous ![4, 6] d)
    (a : Fin 2 → ℂ) (μ : ℂ) :
    eval (fun i => μ ^ (![4, 6] : Fin 2 → ℕ) i * a i) P = μ ^ d * eval a P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, (![4, 6] : Fin 2 → ℕ) i * m i = d := by
    rw [← hP (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul, mul_comm]
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem mvpoly_poly_eq_lem_1842 (P : MvPolynomial (Fin 2) ℂ) (x : ℍ × ℂ) :
    aeval ![mvpolyPolySuppDef_28 4 ModularForm.E₄, mvpolyPolySuppDef_28 6 ModularForm.E₆] P x =
      eval (fun i => (![mvpolyPolySuppDef_28 4 ModularForm.E₄, mvpolyPolySuppDef_28 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) P := by
  change Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) x (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval, ← coe_aeval_eq_eval]
  rfl

theorem witt_subspace_eq_of_mvpoly_poly_lem_286 {w : ℕ} {f : ℍ → ℂ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsWeightedHomogeneous ![4, 6] w)
    (hf : ∀ τ, f τ = eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P) :
    mvpolyPolySuppDef_28 w f = aeval ![mvpolyPolySuppDef_28 4 ModularForm.E₄, mvpolyPolySuppDef_28 6 ModularForm.E₆] P := by
  funext x
  have core_arithmetic_eq_lem_15176 : (fun i => (![mvpolyPolySuppDef_28 4 ModularForm.E₄, mvpolyPolySuppDef_28 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) =
      fun i => x.2 ^ (![4, 6] : Fin 2 → ℕ) i * ![ModularForm.E₄ x.1, ModularForm.E₆ x.1] i := by
    funext i
    fin_cases i <;> rfl
  rw [mvpoly_poly_eq_lem_1842, core_arithmetic_eq_lem_15176, witt_subspace_eq_of_mvpoly_poly_lem_228 hP, mvpolyPolySuppDef_28, hf]

end WittSubspaceNs1168

open WittSubspaceNs1168 in
theorem witt_subspace_eq_lem_714 : WittSubspaceNs1168 := by
  intro hLP h_le_hyp_2146 N ι _ k g hN F hF hinv
  obtain ⟨W, f, hFf⟩ := h_le_hyp_2146 N ι k g hN F hF hinv
  have h_norm_lt_hyp_86 : F = ∑ w ∈ Finset.range (W + 1), mvpolyPolySuppDef_28 w (f w) := by
    funext x
    rw [hFf x, Finset.sum_apply]
    rfl
  rw [h_norm_lt_hyp_86, ← Matrix.range_cons_cons_empty (mvpolyPolySuppDef_28 4 ModularForm.E₄) (mvpolyPolySuppDef_28 6 ModularForm.E₆) ![],
    Algebra.adjoin_range_eq_range_aeval]
  refine Subalgebra.sum_mem _ fun w _ => ?_
  obtain ⟨P, hP, hPf⟩ := hLP w (f w)
  exact ⟨P, (witt_subspace_eq_of_mvpoly_poly_lem_286 hP hPf).symm⟩

end Arithmetic2.Variants.MatrixLinearNs12
