import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

theorem core_arithmetic_eq_lem_20872 : IsCoreArithmeticEqPred1342 := by
  intro h_step_hyp_61088 h_prod_ne_zero_hyp_6 h_eq_hyp_1522 h_step_hyp_40528 L K _ _ _ _ p m ω f hX coeff_ne_zero_of_val_lem diff_on_diff_exists_lem_8 hind
  have : CharZero L := (algebraMap L ℂ).charZero
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := by
    intro h
    apply coeff_ne_zero_of_val_lem
    simp [poly_eq_lem_2, h]
  rcases m with _ | m
  · have h1 := h_prod_ne_zero_hyp_6 L K p ω (f (Fin.succ 0)) (diff_on_diff_exists_lem_8 _)
    have h0 := h_prod_ne_zero_hyp_6 L K p ω (f 0) (diff_on_diff_exists_lem_8 0)
    have hq : IsAlgebraic L (f (Fin.succ 0) / f 0) := by
      rw [div_eq_mul_inv]
      exact h1.mul h0.inv
    exact hind.transcendental 0 hq
  · obtain ⟨t, c, y, rfl⟩ := (h_step_hyp_61088 L K p).1 ω
    have hs : ∀ i : Fin (p + 1),
        sum_eq_lem_32 L c (fun a => (Fin.cons (f i.succ / f 0) (y a) : Fin (p + 1) → K)) = 0 := by
      intro i
      refine h_eq_hyp_1522 L K p (m + 1) t c y (f 0) (f i.succ / f 0) hX core_arithmetic_eq_zero_lem_46
        (fun O hO => ⟨diff_on_diff_exists_lem_8 0 O hO, ?_⟩)
      rw [div_mul_cancel₀ _ core_arithmetic_eq_zero_lem_46]
      exact diff_on_diff_exists_lem_8 i.succ O hO
    have hz := (h_step_hyp_40528 L K p t c y hX).2 _ hind hs
    apply coeff_ne_zero_of_val_lem
    simp only [poly_eq_lem_2, hz]
    rw [MultilinearMap.map_coord_zero _ (0 : Fin (m + 1)) rfl, smul_zero]

end Arithmetic2.PolynomialRingsNs1682
