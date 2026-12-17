import Proofs.WittVector.WittMatrixDet10

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def wittPrimeFinsetDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : AuxNs265 p), ∃ t : ℕ → aux_sym_7932 p,
  (p : AuxNs265 p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : AuxNs265 p) ^ c * WittVector.teichmuller p (t c)

end aux_sym_5167.aux_sym_10058.AuxNs4129
