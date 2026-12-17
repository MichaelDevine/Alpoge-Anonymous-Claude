module
public import Proofs.MvPolynomial.MvpolyMatrixDet143
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3
public import Proofs.General.AuxLemmas951

@[expose] public section

namespace AuxNs3019.AuxNs4389.AuxNs5524
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem aeval_ne_zero_of_mvpoly_lem_12 {G : ℕ → ℕ} (h_step_48755 : aux_sym_8606 G) (h_step_51424 : AuxNs32.auxDef_13 G) (E : AuxNs1828)
    {ι κ : Type} (W : ι → E.K) (aux_sym_2997 : E.τ → ι) (hτ : W ∘ aux_sym_2997 = E.y) (a : κ → E.K) (m : ℕ)
    (hW : ∀ l, aux_sym_9536 (aux_sym_7037.auxDef_10692 G m) E.y (W l))
    (ha : ∀ j, aux_sym_9536 (aux_sym_7037.auxDef_10692 G m) E.y (a j))
    (A : MvPolynomial κ ℤ) (hA : aux_sym_388 (aux_sym_7037.auxDef_10692 G m) A) (h_step_37854 : aeval a A ≠ 0)
    {F : Type} [Field F] (x : ι → F) (b : κ → F) (hspec : AuxNs3351 (Sum.elim W a) (Sum.elim x b))
    (aux_sym_2099 : ¬ aux_sym_6190 (G (aux_sym_7037.aux_sym_3567 G m)) (x ∘ aux_sym_2997)) : aeval b A ≠ 0 := by
  intro hb
  have hτ' : Sum.elim W a ∘ (Sum.inl ∘ aux_sym_2997) = E.y := hτ
  have aux_sym_9871 : ∀ l, aux_sym_9536 (aux_sym_7037.auxDef_10692 G m) E.y (Sum.elim W a l) := by
    rintro (l | j)
    exacts [hW l, ha j]
  have aux_sym_8036 : aeval (Sum.elim W a) (rename Sum.inr A) ≠ 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  obtain ⟨H, h_step_8519, h_step_53716, h_step_49496⟩ := h_step_51424 E (aux_sym_7037.auxDef_10692 G m) (ι ⊕ κ) (Sum.elim W a) (Sum.inl ∘ aux_sym_2997)
    (rename Sum.inr A) hτ' aux_sym_9871 (aux_sym_388.rename Sum.inr hA) aux_sym_8036
  have aux_sym_6647 : aeval (Sum.elim x b) (rename Sum.inr A) = 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  have hle : aux_sym_7037.auxDef_10692 G m ≤ aux_sym_7037.aux_sym_3567 G m :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h_step_51441 : G (aux_sym_7037.auxDef_10692 G m) ≤ G (aux_sym_7037.aux_sym_3567 G m) := h_step_48755.1 hle
  exact aux_sym_2099 ⟨H, h_step_8519, h_step_53716.mono h_step_51441, h_step_49496 F (Sum.elim x b) hspec aux_sym_6647⟩

end AuxNs3019.AuxNs4389.AuxNs5524
