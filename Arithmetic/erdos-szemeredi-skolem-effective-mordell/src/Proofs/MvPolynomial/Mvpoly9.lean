module
public import Proofs.NumberField.NumberFieldDerivationMvpoly21
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037

public theorem aux_lem_28030 : mvpolyAevalDef_68 := by
  intro G E s s' ι _ w T off F _ x hG hS aux_sym_10797 hy hoff hw hx h0
  have hmono : ∀ {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ}, e ≤ e' → aux_sym_388 e P → aux_sym_388 e' P :=
    fun he hP => ⟨hP.1.trans he, hP.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩
  have hw' : ∀ l, aux_sym_9536 (s + s') E.y (w l) := fun l => by
    obtain ⟨H, hH, hb, h⟩ := aux_sym_10797.2.2 l
    exact ⟨H, hH, hmono (Nat.le_add_right _ _) hb, h⟩
  obtain ⟨H, hH, hb, aux_sym_6647⟩ := hS.1.2.2.2.2.2.2.2.2.1 E (s + s') ι w T off hy hw'
    (hmono (Nat.le_add_left _ _) hoff) hw
  exact ⟨H, hH, hmono (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl) hb, aux_sym_6647 F x hx h0⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656
