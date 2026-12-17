import Proofs.General.AuxLemmas902
import Proofs.Valuation.ValuationDerivationMatrixEq3
import Proofs.NumberField.NumberFieldPlaceMvpoly75
import Proofs.MvPolynomial.MvpolyAeval2
import Proofs.NumberField.NumberFieldMvpolyFinrankLe37
import Proofs.NumberField.NumberFieldMvpolyFinrank80
import Proofs.NumberField.NumberFieldFinsetLe3
import Proofs.NumberField.NumberFieldMvpolyFinrankEq15
import Proofs.NumberField.NumberFieldMvpolyFinrank82
import Proofs.General.AuxLemmas849
import Proofs.General.AuxLemmas836

namespace aux_sym_5167.AuxNs1280
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs2660 aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168

theorem aux_sym_6007 : AuxNs2660.AuxStruct341 where
  pole := AuxNs5957.aux_lem_28544
  dual := AuxNs5957.aux_lem_7385
  ext := AuxNs5957.aux_lem_4631
  aux_sym_9085 := AuxNs228.aux_lem_30814
  root := AuxNs228.aux_lem_19657
  minpoly := AuxNs228.aux_lem_1378
  factor := AuxNs228.aux_lem_10342
  aux_sym_4310 := AuxNs228.aux_lem_14257 AuxNs289.aux_sym_10260 AuxNs289.aux_lem_27291 AuxNs289.aux_decl_940
  aux_sym_7016 := aux_sym_1529

theorem aux_le_lem_2202 (i g : ℕ) : aux_sym_1727^[i] auxDef_13708 g ≤ ack (14 + i) (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have aux_sym_9019 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ b, aux_sym_1727^[i] auxDef_13708 b ≤ (ack (13 + i))^[5] b := by
    induction i with
    | zero => exact aux_sym_9019 _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact aux_le_lem_2857 (by omega) ih
  rw [Nat.add_comm g, show 14 + i = 13 + i + 1 by omega]
  exact (all g).trans (aux_le_lem_1409 _ 5 g)

theorem aux_le_lem_214 (g : ℕ) : auxDef_1305 g ≤ ack 17 (g + 5) := aux_le_lem_2202 3 g

theorem aux_le_lem_4619 (g : ℕ) : auxDef_12424 g ≤ ack 18 (g + 5) := by
  have h := aux_le_lem_2202 (3 + 1) g
  rw [Function.iterate_succ_apply'] at h
  exact h

open AuxNs890 in
theorem aux_lem_17370 (s : AuxNs5867) : AuxNs2660.AuxNs3439 ∧ computableDef_139 :=
  have l := aux_sym_229 AuxNs228.aux_lem_30814 AuxNs228.aux_lem_16204 V.aux_sym_388.AuxNs3439.aux_lem_1539 aux_sym_1529
    aux_lem_32288 aux_lem_15536 aux_sym_3606 aux_sym_9745 aux_lem_14774 aux_lem_28194 aux_lem_31608
  have h := aux_lem_1697 aux_sym_6007 s (l.1 aux_sym_7928) (l.2 aux_sym_4663) aux_sym_7928 aux_sym_4663
  ⟨h, aux_lem_31741 aux_sym_7928 aux_sym_4663 h⟩

theorem aux_lem_24618 (h : AuxNs2660.AuxNs3439) : aux_sym_4157.auxDef_9005 ∧ aux_sym_4157.auxDef_11775 ∧ aux_sym_4157.numberFieldFinrankAlgHomDef_18 :=
  ⟨aux_lem_11423 _ h.1.2.2.1, aux_lem_18582 _ h.2.2.1, aux_lem_27935 _ h.1.2.2.2⟩

end aux_sym_5167.AuxNs1280
