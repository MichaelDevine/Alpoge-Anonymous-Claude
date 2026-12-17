import Proofs.General.AuxLemmas921
import Proofs.General.AuxLeLemmas82
import Proofs.NumberField.NumberFieldPlaceMvpoly27

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

theorem aux_le_lem_9721 (g : ℕ) : AuxNs1303.auxDef_9291 g ≤ (ack 4)^[5] g := by
  refine (aux_le_lem_10278 5 _).trans ?_
  have aux_sym_9019 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, 4 * 2 ^ x ≤ f x) → f (5 + 10 ^ 8 * (g + 1) ^ 3) ≤ f^[5] g := by
    intro f hf h
    have lt : ∀ x, 4 * (x + 1) ≤ f x := fun x => (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self).trans (h x)
    refine hf (show _ ≤ f (f (f (f g))) from le_trans ?_ (h _))
    have h₁ := lt g
    have h₂ := lt (f g)
    have h₃ := lt (f (f g))
    have a : (g + 1) ^ 3 ≤ (2 ^ g) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self 3
    have b : 2 ^ (g * 3 + 27) ≤ 2 ^ f (f (f g)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ g.succ_pos
    rw [pow_add, pow_mul] at b
    nlinarith
  exact aux_sym_9019 _ (ack_mono_right 4) aux_le_lem_9497

theorem aux_lem_2148 (e : AuxNs2938.AuxNs5867) (p : Cone.AuxNs5867) (frames : AuxNs1303.auxDef_12403) :
    auxDef_14184 fun s => ack 18 (s + 5) :=
  aux_lem_21376 e p aux_lem_3093 aux_le_lem_9721 frames.1 _ fun g =>
    ((aux_lem_3093.aux_sym_4452 10 1 g).trans (aux_le_lem_5988 g)).trans (ack_mono_left _ (by norm_num))

end aux_sym_5167.aux_sym_7962.Cone
