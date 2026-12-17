module

public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

def auxDef_9934 (O : WittListStruct X) (v : AuxNs5926 p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | AuxNs6004 1 0 N} y ∧
    (y ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j))) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0)) = O.pt ((p : AuxNs265 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0))

def auxDef_2442 (g : aux_sym_2902 p m) (i : ℕ) : Prop := ∀ l, g.1 (aux_sym_253 l) = aux_sym_253 (Equiv.swap 0 i l)

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
