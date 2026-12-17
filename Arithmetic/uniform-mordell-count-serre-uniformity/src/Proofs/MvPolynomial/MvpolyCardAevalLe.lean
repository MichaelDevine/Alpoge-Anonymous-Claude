module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation28

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field
open Fintype (card)

namespace MvpolyCardNs

theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have aux_sym_8526 : id ≤ G := fun b =>
    calc b ≤ b + 2 := Nat.le_add_right b 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G b := hG.2 b
  exact Function.monotone_iterate_of_id_le aux_sym_8526 hij b

theorem aux_sym_6714 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : aux_sym_388 e P) :
    aux_sym_388 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end MvpolyCardNs

open MvpolyCardNs in
theorem aux_lem_32634 : auxDef_302 := by
  intro G hG aux_sym_8186 g σ ν F _ _ _ _ _ S X c' x' c x hS aux_sym_2720 h_step_32633
  let E : AuxNs1828 := ⟨X.K, S.U ⊕ S.T, S.aux_decl_202 c' (x' ∘ .inl), hS.indep⟩
  have aux_sym_9871 : E.AuxStruct302 (G g) (x' ∘ .inl) := by
    refine ⟨?_, ?_, fun l => hS.size.2.1 (.inl l)⟩
    · have := hS.card_le
      change card (S.U ⊕ S.T) ≤ G g
      omega
    · have h1 : card σ ≤ card (σ ⊕ ν) := by rw [Fintype.card_sum]; omega
      have := hS.card_le
      omega
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := aux_sym_8186.2.2.1 E (G g) σ (x' ∘ .inl) aux_sym_9871 h_step_32633
  refine ⟨H, h_step_8519, aux_sym_6714 (aux_le_lem_5421 hG (by norm_num : 2 ≤ 10) g) h_step_53716, ?_⟩
  have h' : aeval (Sum.elim c' x') (rename (Sum.inr ∘ Sum.inl : σ → S.γ ⊕ (σ ⊕ ν)) H) = 0 := by
    rw [aeval_rename]
    exact h_step_39941
  have := aux_sym_2720 _ h'
  rw [aeval_rename] at this
  exact this

end aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
