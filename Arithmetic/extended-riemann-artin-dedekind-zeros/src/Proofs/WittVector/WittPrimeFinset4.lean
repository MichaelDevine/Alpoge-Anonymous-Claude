module

public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def wittPrimeFinsetDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : AuxNs265 p), ∃ t : ℕ → aux_sym_7932 p,
  (p : AuxNs265 p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : AuxNs265 p) ^ c * WittVector.teichmuller p (t c)

end aux_sym_10207.AuxNs2450.AuxNs4129
