import Proofs.General.AuxDefs30
import Proofs.General.AuxLemmas849
import Proofs.Computability.Computable53
import Proofs.Kaehler.KaehlerMatrixDet2
import Proofs.NumberField.NumberFieldDerivationKaehlerEqZero
import Proofs.NumberField.NumberFieldDerivationKaehlerEqZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldEq

namespace aux_sym_5167.AuxNs416
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956

theorem aux_sym_6007 : AuxStruct341 where
  wedge := aux_lem_17589
  evaluation := aux_lem_2308
  basis := aux_lem_2576
  aux_sym_2013 := aux_lem_31357
  dual := AuxNs5957.aux_lem_7385
  aux_sym_9085 := AuxNs228.aux_lem_30814
  transfer := AuxNs228.aux_lem_16204
  sections := V.aux_sym_388.AuxNs3439.aux_lem_1539
  aux_sym_7016 := aux_sym_1529

theorem aux_lem_2521 (s : AuxNs1675) : AuxNs3439 :=
  aux_lem_1697 aux_sym_6007 s AuxNs105.AuxNs2938.AuxNs3168.aux_sym_7928 AuxNs105.AuxNs2938.AuxNs3168.aux_sym_4663

theorem aux_le_lem_10117 (g : ℕ) : auxDef_13708 g ≤ ack 16 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have aux_sym_9019 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ i b, aux_sym_1727^[i] AuxNs1934.auxDef_13708 b ≤ (ack (13 + i))^[5] b := fun i => by
    induction i with
    | zero => exact aux_sym_9019 _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact aux_le_lem_2857 (by omega) ih
  rw [Nat.add_comm g]
  exact (all 2 g).trans (aux_le_lem_1409 15 5 g)

end aux_sym_5167.AuxNs416
