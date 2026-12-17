module
public import Proofs.Finset.FinsetCardSumDefs4
public import Proofs.Finset.ExpFinsetCardLe5
public import Proofs.Finset.FinsetCardSum78
public import Proofs.ZMod.ZmodFinsetCardLe13
import Proofs.Finset.FinsetCardOption74
import Proofs.Matrix.MatrixZmodLog2
import Proofs.Finset.FinsetCard41

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

private theorem aux_sym_3630 : AuxNs1120.cardDef_48 := by
  intro J AuxStruct224 Kg _ _ _ σ η aux_sym_5952 hη
  obtain ⟨col, hf, h⟩ := AuxNs135.aux_sym_5742 (J := J) (AuxStruct224 := AuxStruct224) (Kg := Kg) aux_sym_5952 η
  exact ⟨col, AuxNs135.aux_lem_17531 hf (AuxNs135.aux_le_lem_9273 hη), h⟩

theorem card_lem_140 (T η : ℕ) (Q J AuxStruct224 Kv : Type) [Fintype Q] [Fintype J] [Fintype AuxStruct224] [Fintype Kv]
    (aux_sym_5952 : card J ≤ 2 ^ (2 * η)) :
    AuxNs5492 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card AuxStruct224 + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card AuxStruct224 + η + 1)) (prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (prodDef_5 (Q := Q × Bool × zmodDef η) (J := Fin 3 × zmodDef η) (AuxStruct224 := Fin η) (Kv := Kv)) :=
  AuxNs1120.card_lem_106 aux_sym_3630 T η Q J AuxStruct224 Kv aux_sym_5952

theorem card_lem_45 (T N : ℕ) (J AuxStruct224 Kv : Type) [Fintype J] [Fintype AuxStruct224] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (aux_sym_5952 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card AuxStruct224 + T) ^ 8 ≤ 2 ^ T) :
    AuxNs5492 (100 * N * (card Kv + (card AuxStruct224 + T) ^ 12)) (N * (card AuxStruct224 + T) ^ 10) (100 * N * (card Kv + card AuxStruct224 + T))
      (auxDef_5452 (T := T) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (prodDef_5 (Q := Fin 3) (J := Fin (16 * N)) (AuxStruct224 := Fin T) (Kv := Kv)) :=
  AuxNs1120.card_lem_44 aux_sym_3630 T N J AuxStruct224 Kv hT aux_sym_5952 h1 h2

end
end aux_sym_4249.AuxNs385
