import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.Polynomial.PolyMatrixSubmoduleMem
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P
open Matrix PolyMatrixNs4
open Fintype (card)

theorem aux_sym_6359 (hk : aux_sym_7685) : matrixPrimeCardDef := by
  intro ι T _ _ x L k l b h_step_10285 aux_sym_1945 inj hl aux_sym_3389 lb hζ h_step_36945 hL hb
  choose P hP e using fun p : Fin (l * card ι + 1) × ι × Fin l => aux_sym_7649 aux_sym_1945 hL hb hl.pos lb p.1 p.2.1 (inv_mem (pow_mem h_step_36945 p.2.2.1))
  refine ⟨_, fun j => P ((Fintype.equivFin _).symm j), ?_, fun j => hP _, fun a => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm (card ι), pow_succ', sq]
    exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (Nat.le_mul_self _))
  · obtain ⟨c, i, r, aux_sym_6612, h1, h2, h3⟩ := aux_decl_21 aux_sym_1945 hk inj hl aux_sym_3389 lb hζ a
    have pr : IsPrimitiveRoot (h_step_10285 ^ r.1) l := hζ.pow_of_coprime _ ((hl.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt aux_sym_6612 r.2)).symm)
    have s : ∀ m : ℕ, a + b + m • b = a + (m + 1) • b := fun m => by rw [succ_nsmul', add_assoc]
    refine ⟨Fintype.equivFin _ (c, i, r), _, h_step_10285 ^ r.1, h2, pr, ?_, ?_, h3⟩
    · simp only [Equiv.symm_apply_apply]
      exact e (c, i, r) a h1
    · have := e (c, i, r) (a + b) fun m => by rw [s]; exact h1 _
      simp only [s] at this
      rw [aux_decl_967 (pr.ne_zero hl.ne_zero) pr.pow_eq_one (fun m => x (a + m • b) i / lam ι c ⬝ᵥ x (a + m • b)) (by rw [lb, zero_nsmul])] at this
      simp only [Equiv.symm_apply_apply]
      exact this

end aux_sym_3085.P
