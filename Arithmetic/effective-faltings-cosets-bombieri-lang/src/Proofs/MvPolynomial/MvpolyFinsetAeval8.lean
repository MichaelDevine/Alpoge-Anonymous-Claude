module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs8
import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open MvPolynomial

theorem aeval_sum_lem_10 {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {h_step_17734 : Type}
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} {deg : h_step_17734 → ℕ}
    (h_step_9996 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : AuxNs2798 ρ) (z : Fin (r + 1) → F) (o b : Fin (r + 1)) (h_step_49849 : z o = 1) (hzb : z b ≠ 0)
    (y : Fin (r + 1) → F) (hy : aux_sym_5167.AuxNs3151.AuxNs332 ρ z y) (a : Fin ω.g) :
    ∑ l, aeval z (ω.c a o l) * y l =
      ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) := by
  have hq : (fun j => z j / z b) = fun j => (z b)⁻¹ * z j := funext fun j => div_eq_inv_mul _ _
  have h_step_45611 : aux_sym_5167.AuxNs3151.AuxNs332 ρ z z := by
    refine ⟨hy.1, fun i => ⟨(hy.2 i).1, ?_⟩⟩
    have h := congrArg (aeval z) (h_step_9996 i).sum_X_mul_pderiv
    simpa [map_sum, (hy.2 i).1] using h
  have hsep : ∑ l, aeval z (ω.c a b l) * z l = 0 :=
    (ω.aux_sym_6958 F z z h_step_45611).2 ⟨1, by simp⟩ a b
  have h_step_3722 := ω.glue F z y hy a b o
  rw [h_step_49849, one_pow, one_mul] at h_step_3722
  have hL : ∑ l, aeval z (ω.c a o l) * y l =
      (∑ l, aeval z (ω.c a b l) * y l) / z b ^ (ω.M + 1) := by
    rw [h_step_3722, mul_div_cancel_left₀ _ (pow_ne_zero _ hzb)]
  have hR : ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) =
      ((z b)⁻¹ ^ ω.M / z b) * ∑ l, aeval z (ω.c a b l) * y l -
        ((z b)⁻¹ ^ ω.M / z b / z b * y b) * ∑ l, aeval z (ω.c a b l) * z l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(ω.homogeneous a b l).aeval_eq_of_mvpoly_lem_2]
    ring
  rw [hL, hR, hsep, mul_zero, sub_zero]
  field_simp
  rw [one_div, inv_pow, pow_succ]
  field_simp

end AuxNs3019.AuxNs4389.AuxNs5524
