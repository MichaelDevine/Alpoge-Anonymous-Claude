import Proofs.MvPolynomial.MvpolyMatrixFinrank40
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq16

set_option autoImplicit false
namespace aux_sym_4729.U
open aux_sym_6671

theorem aux_sym_9569 : aux_sym_1448 := fun D j => by
  obtain ⟨E, e, h⟩ := AuxNs3972.aux_sym_9569 D j
  refine ⟨E, e, h, fun R ⟨b, s, a⟩ l => ?_⟩
  have r : R ≤ R * R := Nat.le_mul_self R
  have r' : (R : ℤ) ≤ (R * R : ℕ) := Nat.cast_le.2 r
  refine ⟨le_trans b r, ⟨?_, fun k l m => ?_⟩, fun k => ?_⟩
  · have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
    exact this.ge.trans (Nat.mul_le_mul l s.1)
  · rcases h.c e k l m with o | ⟨a, b, d, o⟩ <;> rw [o]
    exacts [Nat.cast_nonneg _, (s.2 a b d).trans r']
  · obtain ⟨P, p, q, t, u⟩ := a ((e.symm k.1).2, ())
    exact ⟨P, p, q.trans r, fun i => (t i).trans r', by rw [h.2.2]; exact u⟩
theorem aux_sym_10402 (ch : N.aux_sym_8136) (cn : aux_sym_10665.auxDef_10560) (lv : F.aux_sym_3085) (base : auxDef_369) (aux_sym_1389 : auxDef_4396) (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) : auxDef_4279 :=
  fun _ _ _ _ C h => AuxNs3972.aux_sym_10402 ch cn lv dvd_rfl base aux_sym_1389 dq three_pos C h

end aux_sym_4729.U
