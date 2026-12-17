module
public import Proofs.Finset.FinsetSum12

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs3439

def auxDef_3830 (k b : ℕ) : ℕ := (fun x => 2 ^ x)^[k] (b + 1)

def auxDef_4749 (b : ℕ) : ℕ := auxDef_3830 3 b
def auxDef_6211 (b : ℕ) : ℕ := auxDef_3830 8 b
def auxDef_8008 (b : ℕ) : ℕ := auxDef_3830 60 b
def auxDef_1202 (b : ℕ) : ℕ := auxDef_3830 4 b

def finsetSumDef_66 (aux_sym_10288 : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (aux_sym_10288 (aux_sym_7746 i) + auxDef_8008 i + auxDef_1202 i + auxDef_2302 i + 100 * (i + 1) ^ 5)

def auxDef_587 (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  auxDef_2885 (finsetSumDef_66 aux_sym_10288) (fun b m => 2 * aux_sym_5167.aux_sym_10678.AuxNs239.auxDef_7485 aux_sym_7746 aux_sym_7575 b m) d n

end aux_sym_5167.aux_sym_10678.AuxNs3439
