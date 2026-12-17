import Proofs.General.AuxLemmas921
import Proofs.General.AuxLemmas883
import Proofs.General.AuxLemmas962
import Proofs.General.AuxLemmas706
import Proofs.Computability.Computable53
import Proofs.IntermediateField.IntermediateFieldMvpolyFinsetNeZero2
import Proofs.NumberField.NumberFieldMvpolyFinrank99
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix49
import Proofs.NumberField.NumberFieldMvpolyFinrank106
import Proofs.NumberField.NumberFieldMvpolyPolyEq32
import Proofs.NumberField.NumberFieldDerivationMvpoly53

namespace aux_sym_5167.AuxNs228

open V.aux_sym_7037 aux_sym_7962 aux_sym_7962.AuxNs2938

theorem aux_sym_9494 {G₀ G : ℕ → ℕ} (h₀ : aux_sym_8606 G) (h_step_44909 : ∀ b, G₀ b ≤ G b) (v : aux_sym_6159.auxDef_9033 G₀) :
    AuxNs5983 (aux_sym_1727^[11] G) fun H => numberFieldMvpolyFinrankDef_5 H ∧ numberFieldMvpolyFinrankDef_30 H := by
  have t := aux_lem_27563 (h₀.aux_sym_9103 3) fun _ h => aux_lem_22941 _ _ ⟨h₀, h⟩
  have le := fun b => ((h_step_44909 b).trans (h₀.aux_sym_4452 0 3 b)).trans ((h₀.aux_sym_9103 3).aux_sym_5424 b)
  have h_step_17387 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [h_step_17387]
  generalize aux_sym_1727 (aux_sym_1727^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.aux_sym_1727.aux_sym_1727.aux_sym_1727.aux_sym_1727
  have up := fun b => (((h₄.aux_sym_5424 b).trans (h₄.aux_sym_1727.aux_sym_5424 b)).trans (h₄.aux_sym_1727.aux_sym_1727.aux_sym_5424 b)).trans
    (h₄.aux_sym_1727.aux_sym_1727.aux_sym_1727.aux_sym_5424 b)
  have small := Cone.aux_lem_1679 t AuxNs2938.aux_sym_7389 Cone.aux_sym_7389
  have aux_sym_8186 := (((t.aux_sym_8186.next h₄).next h₄.aux_sym_1727).next h₄.aux_sym_1727.aux_sym_1727).next h₄.aux_sym_1727.aux_sym_1727.aux_sym_1727
  generalize aux_sym_1727 (aux_sym_1727 (aux_sym_1727 (aux_sym_1727 H))) = K at h₈ up small aux_sym_8186
  have aux_sym_2891 := h₈.aux_lem_28837 0 fun _ h => aux_lem_17664 G₀ _ _ (fun b => (le b).trans (up b)) h (aux_sym_8186.at h₈ 0) v
  have aux_sym_10448 := h₈.aux_lem_28837 1 fun _ h => aux_lem_9039 _ _ h (aux_sym_8186.at h₈ 1) (small.at h₈ 1)
  have aux_sym_6602 := (h₈.aux_lem_28837 2 fun _ h => aux_lem_32262 _ _ h (aux_sym_2891.at h₈ 2) (aux_sym_10448.at h₈ 2)).next h₈
  have h₉ := h₈.aux_sym_1727
  have h_step_49079 := (aux_sym_8186.next h₈).at h₉ 0
  have tr := h₉.aux_sym_1727.aux_lem_28837 0 fun _ h => aux_lem_25524 _ _ _ h₉ h h_step_49079
    (AuxNs2582 _ _ (AuxNs3905 t.lift t.etale t.dual t.ext _ h₉ h_step_49079)) (aux_sym_6602.at h₉ 0)
  exact fun H' h => ⟨((aux_sym_6602.next h₉).next h₉.aux_sym_1727) H' h, (tr.next h₉.aux_sym_1727) H' h⟩

theorem aux_decl_435 : AuxNs3439 := by
  have eq : const = aux_sym_1727^[11] aux_sym_6159.auxDef_10187 := by
    rw [const, aux_sym_6159.auxDef_10187, V.AuxNs1934.auxDef_12757, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (aux_sym_1727^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact aux_sym_1529 _ ih
  have h := aux_sym_9494 (G := aux_sym_6159.auxDef_10187) (AuxNs105.AuxNs2938.AuxNs3168.aux_sym_4663.1.aux_sym_9103 3) (fun _ => le_rfl)
    aux_sym_6159.aux_decl_435.2.2.1
  rw [AuxNs3439, eq]
  exact ⟨all _ aux_sym_6159.aux_decl_435.2.1 11, h _ fun _ => le_rfl⟩

end aux_sym_5167.AuxNs228
