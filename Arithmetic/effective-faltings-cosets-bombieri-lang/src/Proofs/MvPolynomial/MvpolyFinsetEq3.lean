import Proofs.NumberField.NumberFieldMvpolyFinset15

namespace aux_sym_5167.AuxNs409.AuxNs279
open MvPolynomial

namespace AuxNs6149

theorem aux_eq_lem_7889 (e : ℕ → ℕ) (U j : ℕ) : auxDef_12808 e U (j + 1) = aux_sym_6938 e (auxDef_12808 e U j) :=
  Function.iterate_succ_apply' _ _ _

theorem aux_le_lem_8266 (e : ℕ → ℕ) (U j : ℕ) : auxDef_12808 e U j ≤ auxDef_12808 e U (j + 1) := by
  rw [aux_eq_lem_7889]
  exact Nat.le_add_right _ _

theorem aux_le_lem_5542 (e : ℕ → ℕ) (U : ℕ) : ∀ j, U ≤ auxDef_12808 e U j
  | 0 => le_rfl
  | j + 1 => (aux_le_lem_5542 e U j).trans (aux_le_lem_8266 e U j)

theorem aux_lem_30828 {ι B : Type} [DecidableEq B] {β : ι → B} {n n' : ℕ} {G : MvPolynomial ι ℤ} (h : n ≤ n')
    (hG : AuxNs2565.aux_sym_270 β n G) : AuxNs2565.aux_sym_270 β n' G :=
  ⟨hG.1, hG.2.1.trans h, fun α => (hG.2.2 α).trans h⟩

end AuxNs6149

open AuxNs6149 in
theorem aux_lem_2599 : AuxNs6149 := by
  intro hAdd h_step_14043 τ F _ _ _ _ β x e U j S v ι ρ aux_sym_6589 hcard hmax h_step_41736 aux_sym_6647
  refine ⟨fun s hs hβ i => ?_, ?_⟩
  · by_contra aux_sym_8036
    obtain ⟨S', hS'⟩ := hAdd τ F β x _ _ S v (ρ i) s aux_sym_6589 (aux_le_lem_8266 e U j)
      (aux_lem_30828 (aux_le_lem_5542 e U (j + 1)) (h_step_41736 i)) (aux_sym_6647 i) hs aux_sym_8036 (fun h => by simp [hβ] at h)
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])
  · rintro ⟨H, hH, hHs, h_step_49496, h_step_39941⟩
    obtain ⟨s, hs, S', hS'⟩ := h_step_14043 τ F β x _ _ S v H aux_sym_6589 hH hHs h_step_49496 h_step_39941
    rw [aux_eq_lem_7889] at hmax
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])

end aux_sym_5167.AuxNs409.AuxNs279
