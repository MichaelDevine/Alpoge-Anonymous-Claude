import Proofs.MvPolynomial.MvpolyPrimeLog7

section

namespace aux_sym_4781.AuxNs6682
open aux_sym_5167 aux_sym_5167.AuxNs191

theorem le_of_mvpoly_lem_173 {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ aux_sym_9593 F := by
  obtain ⟨m, hm⟩ : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hF (MvPolynomial.support_eq_empty.mp h)
  have hc : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hc
  unfold aux_sym_9593
  exact h1.trans
      (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

end aux_sym_4781.AuxNs6682
