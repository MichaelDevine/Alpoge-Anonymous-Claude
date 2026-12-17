import Proofs.IntermediateField.IntermediateFieldMvpolyPoly120
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEqZero9
set_option autoImplicit false
namespace AuxNs2186.AuxNs1759.S
open MvPolynomial
theorem aux_sym_6970 (iso : AuxNs2186.S.auxDef_388) : AuxNs2186.S.mvpolyIdealOptionDef_3 := by
  intro k _ _ _ L _ _ N δ X ξ ⟨T, aux_sym_3391, aux_sym_4936⟩ h top c l σ _ a b w aux_sym_572 aux_sym_3338 ind n
  subst aux_sym_4936
  have H := aux_decl_21 (c := c + 1) (B := (c + 1 + 1) ^ Fintype.card (Fin N)) (T := T) (ξ := ξ) (fun Ω _ _ _ T' d => iso Ω (Fin N) (c + 1) T' d)
    (fun A m => (aux_sym_3391 A m).trans (Nat.le_succ_of_le l)) h top (Nat.le_add_left 1 c) (w := w) (fun i => by
      by_cases z : aeval ξ b = 0
      · exact ⟨0, 1, by simp, by simp, by simp, by simp [w, z]⟩
      · exact ⟨a i, b, (aux_sym_572 i).trans c.le_succ, aux_sym_3338.trans c.le_succ, z, rfl⟩) ind n
  rw [Fintype.card_fin] at H
  exact H
end AuxNs2186.AuxNs1759.S
