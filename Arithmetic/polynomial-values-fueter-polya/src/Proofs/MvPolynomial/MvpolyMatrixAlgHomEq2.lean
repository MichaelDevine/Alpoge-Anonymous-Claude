module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule46

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open MvPolynomial UpperHalfPlane

namespace AuxNs6706

theorem eval_eq_of_mvpoly_complex_lem_17 {d : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsWeightedHomogeneous ![4, 6] d)
    (a : Fin 2 → ℂ) (μ : ℂ) :
    eval (fun i => μ ^ (![4, 6] : Fin 2 → ℕ) i * a i) P = μ ^ d * eval a P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, (![4, 6] : Fin 2 → ℕ) i * m i = d := by
    rw [← hP (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul, mul_comm]
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem aeval_of_complex_lem_2 (P : MvPolynomial (Fin 2) ℂ) (x : ℍ × ℂ) :
    aeval ![aux_decl_587 4 ModularForm.E₄, aux_decl_587 6 ModularForm.E₆] P x =
      eval (fun i => (![aux_decl_587 4 ModularForm.E₄, aux_decl_587 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) P := by
  change Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) x (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval, ← coe_aeval_eq_eval]
  rfl

theorem aeval_eq_of_mvpoly_complex_lem_12 {w : ℕ} {f : ℍ → ℂ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsWeightedHomogeneous ![4, 6] w)
    (hf : ∀ τ, f τ = eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P) :
    aux_decl_587 w f = aeval ![aux_decl_587 4 ModularForm.E₄, aux_decl_587 6 ModularForm.E₆] P := by
  funext x
  have aux_sym_6589 : (fun i => (![aux_decl_587 4 ModularForm.E₄, aux_decl_587 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) =
      fun i => x.2 ^ (![4, 6] : Fin 2 → ℕ) i * ![ModularForm.E₄ x.1, ModularForm.E₆ x.1] i := by
    funext i
    fin_cases i <;> rfl
  rw [aeval_of_complex_lem_2, aux_sym_6589, eval_eq_of_mvpoly_complex_lem_17 hP, aux_decl_587, hf]

end AuxNs6706

open AuxNs6706 in
theorem aux_lem_6906 : AuxNs6706 := by
  intro hLP h_step_7875 N ι _ k g hN F hF hinv
  obtain ⟨W, f, hFf⟩ := h_step_7875 N ι k g hN F hF hinv
  have h_step_47360 : F = ∑ w ∈ Finset.range (W + 1), aux_decl_587 w (f w) := by
    funext x
    rw [hFf x, Finset.sum_apply]
    rfl
  rw [h_step_47360, ← Matrix.range_cons_cons_empty (aux_decl_587 4 ModularForm.E₄) (aux_decl_587 6 ModularForm.E₆) ![],
    Algebra.adjoin_range_eq_range_aeval]
  refine Subalgebra.sum_mem _ fun w _ => ?_
  obtain ⟨P, hP, hPf⟩ := hLP w (f w)
  exact ⟨P, (aeval_eq_of_mvpoly_complex_lem_12 hP hPf).symm⟩

end aux_sym_5167.AuxNs105.aux_sym_66
