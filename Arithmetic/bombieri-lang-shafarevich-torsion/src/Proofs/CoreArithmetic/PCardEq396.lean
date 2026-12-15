import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.MatrixLinear.MatrixLinearNs390MatrixLinearLe
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open Matrix MatrixLinearNs390
open Fintype (card)

theorem card_eq_lem_396 (hk : IsMatrixLinearExistsPred430) : MatrixPrimeStruct := by
  intro ι T _ _ x L k l b h_step_hyp_11688 matrix_linear_eq_lem_2250 inj hl matrix_linear_eq_lem_4104 lb hζ h_step_hyp_41874 hL hb
  choose P hP e using fun p : Fin (l * card ι + 1) × ι × Fin l => matrixLinearDef_1116 matrix_linear_eq_lem_2250 hL hb hl.pos lb p.1 p.2.1 (inv_mem (pow_mem h_step_hyp_41874 p.2.2.1))
  refine ⟨_, fun j => P ((Fintype.equivFin _).symm j), ?_, fun j => hP _, fun a => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm (card ι), pow_succ', sq]
    exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (Nat.le_mul_self _))
  · obtain ⟨c, i, r, abelianHeightsDef_526, h1, h2, h3⟩ := ideal_exists_of_prime_lem matrix_linear_eq_lem_2250 hk inj hl matrix_linear_eq_lem_4104 lb hζ a
    have pr : IsPrimitiveRoot (h_step_hyp_11688 ^ r.1) l := hζ.pow_of_coprime _ ((hl.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt abelianHeightsDef_526 r.2)).symm)
    have s : ∀ m : ℕ, a + b + m • b = a + (m + 1) • b := fun m => by rw [succ_nsmul', add_assoc]
    refine ⟨Fintype.equivFin _ (c, i, r), _, h_step_hyp_11688 ^ r.1, h2, pr, ?_, ?_, h3⟩
    · simp only [Equiv.symm_apply_apply]
      exact e (c, i, r) a h1
    · have := e (c, i, r) (a + b) fun m => by rw [s]; exact h1 _
      simp only [s] at this
      rw [sum_mem_lem_1990 (pr.ne_zero hl.ne_zero) pr.pow_eq_one (fun m => x (a + m • b) i / lam ι c ⬝ᵥ x (a + m • b)) (by rw [lb, zero_nsmul])] at this
      simp only [Equiv.symm_apply_apply]
      exact this

end CanonicalHeights.P
