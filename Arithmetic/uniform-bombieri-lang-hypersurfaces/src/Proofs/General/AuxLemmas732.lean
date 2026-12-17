import Proofs.General.AuxDefs42
import Proofs.General.Comap
import Proofs.General.AuxLemmas963
import Proofs.Kaehler.KaehlerMvpolyPoly
import Proofs.NumberField.NumberFieldDerivationKaehlerEqZero3

namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168

theorem aux_lem_293 : AuxStruct184 where
  aux_sym_4310 := AuxNs289.aux_lem_29315 AuxNs289.aux_sym_10260 AuxNs289.aux_lem_27291 AuxNs289.aux_decl_940
  closure := AuxNs289.aux_lem_5944
  dual := AuxNs5957.aux_sym_1777
  monic := aux_sym_7037.Field.aux_lem_23329
  count := AuxNs6103.aux_lem_6597
  trdeg := aux_lem_2389
  basis := aux_lem_19259
  evaluation := aux_lem_22658

theorem aux_lem_17370 (p : AuxNs5867) : AuxNs3439 :=
  aux_lem_1697 AuxNs416.aux_sym_6007 AuxNs1280.aux_sym_6007 AuxNs2660.aux_sym_7389 AuxNs416.aux_decl_72 AuxNs416.AuxNs4368.aux_lem_29992 aux_lem_293 p
    aux_sym_7928 aux_sym_4663

theorem aux_le_lem_10117 (g : ℕ) : auxDef_13708 g ≤ ack 17 (g + 5) := AuxNs1280.aux_le_lem_2202 3 g

theorem aux_lem_17764 {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (h : AuxNs890.auxDef_5547 P m k u f) (i : Fin N) : aevalDef_11 P m k (f i) := fun O b hO hx =>
  have ⟨I, h₁, h₂, h₃⟩ := h O b (fun q => hO.1 q) hx
  ⟨u ∘ I, h₁, h₂ i, h₃⟩

theorem aux_lem_23257 {P : Pair} {m k : ℕ} {f : P.K} (h : P.prodDef_20 m k f) :
    aevalDef_11 P m k f :=
  have ⟨_, _, _, _, _, _, _, hu⟩ := AuxNs890.aux_lem_2811 P m k 1 (fun _ => f) fun _ => h
  aux_lem_17764 hu 0

end aux_sym_5167.aux_sym_6159
