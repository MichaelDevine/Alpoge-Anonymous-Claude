module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518

namespace AuxNs5513

open MvPolynomial

theorem mvpoly_coeff_lem_13 (n : ℕ) (F : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ) :
    ∃ r : ℝ, r ≠ 0 ∧ ((pderiv 0)^[n] F).coeff m = F.coeff (m + Finsupp.single 0 n) * r := by
  induction n generalizing F with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, hcoeff⟩ := ih (pderiv 0 F)
    refine ⟨((((m + Finsupp.single 0 n : Fin 2 →₀ ℕ) 0 : ℕ) : ℝ) + 1) * r,
      mul_ne_zero (by positivity) hr, ?_⟩
    rw [Function.iterate_succ_apply, hcoeff, coeff_pderiv, add_assoc, ← Finsupp.single_add]
    ring

theorem eval_sum_eq_lem (h : MvPolynomial (Fin 2) ℝ) (s t : ℝ) :
    eval ![s, t] h = ∑ m ∈ h.support, h.coeff m * s ^ m 0 * t ^ m 1 := by
  rw [eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem eval_of_mvpoly_lem_9 (h : MvPolynomial (Fin 2) ℝ) {m₀ : Fin 2 →₀ ℕ} (hm₀ : m₀ ∈ h.support) (s t : ℝ) :
    eval ![s, t] h = h.coeff m₀ * s ^ m₀ 0 * t ^ m₀ 1 +
      ∑ m ∈ (h.support.erase m₀).filter (fun m => m 0 = 0), h.coeff m * t ^ m 1 +
      ∑ m ∈ (h.support.erase m₀).filter (fun m => ¬ m 0 = 0), h.coeff m * s ^ m 0 * t ^ m 1 := by
  have h_step_27863 : ∑ m ∈ (h.support.erase m₀).filter (fun m => m 0 = 0),
      h.coeff m * s ^ m 0 * t ^ m 1 =
      ∑ m ∈ (h.support.erase m₀).filter (fun m => m 0 = 0), h.coeff m * t ^ m 1 :=
    Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2, pow_zero, mul_one]
  rw [eval_sum_eq_lem, ← Finset.add_sum_erase _ _ hm₀,
    ← Finset.sum_filter_add_sum_filter_not _ (fun m => m 0 = 0), h_step_27863, add_assoc]

end AuxNs5513

end aux_sym_5167.AuxNs288.AuxNs4518
