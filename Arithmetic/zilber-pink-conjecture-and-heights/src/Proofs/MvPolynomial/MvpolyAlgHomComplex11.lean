import Proofs.MvPolynomial.MvpolyPolyIdealLe10
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero15

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Z.AuxNs2740
open MvPolynomial aux_sym_6671.Z
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
theorem aux_lem_7609 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (f1 : aux_sym_9078.F.aux_sym_918) (p1 : aux_sym_9078.aux_sym_3096.aux_sym_918) : auxDef_6351 := fun s κ _ η I R _ n pre a b C o g => by
  have c : (aux_sym_4014 : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ m => mem_algebraicClosure_iff.1 m
  have l : (2 * R ^ R + 1) * (R + 1) ^ 4 ≤ A 2 R := by
    have := aux_sym_9569 (a := R) (b := R) (k := R) (by omega) (by omega)
    have := aux_sym_9569 (a := R + 1) (b := R) (k := 2) (by omega) (by omega)
    refine le_trans ?_ (aux_sym_9569 (a := A 1 R + 3) (b := A 1 R) (k := 4) le_rfl (by nlinarith))
    rw [show (R + 1) ^ 4 = ((R + 1) ^ 2) ^ 2 by ring, pow_add _ 2 2]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨a', b', u, v, w⟩ := @aux_sym_138 _ _ _ _ R n I _ ((f1 κ aux_sym_4014 η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))) _ c
    (fun _ h => h.1) (fun E e => (aux_sym_1524 E e).2 s) (fun t i => ((a2 aux_sym_4014 c.to_subtype).1 s _ _ pre.1.algebraicClosure i.algebraicClosure).elim
      fun τ h => ⟨τ ∘ η, mvpoly_aeval_iff_lem_12.2 fun Q e => (comp_aeval_apply η (⟨τ.toRingHom, fun z => h.1 _ z.2⟩ : ℂ →ₐ[aux_sym_4014] ℂ) Q).symm.trans
        (by rw [e, map_zero]), funext h.2⟩)
    (fun j => (pre.2 j).imp fun Q q => ⟨fun z => q.2.2 (by rw [z, map_zero, map_zero]), (p1 _ Q _ _ q.1).1,
      fun m => by rw [coeff_map]; exact intCast_mem aux_sym_4014 _, by
        rw [eval_map, eval₂_rename, ← q.2.1]
        exact congrArg (eval₂ _ · Q) (funext fun o => by cases o <;> rfl)⟩) a b C o g
  exact ⟨a', b', u.trans l, v.trans l, w⟩
end aux_sym_4729.Z.AuxNs2740
