module
public import Proofs.General.AuxLemmas1255
public import Proofs.Norm.ComplexNormFinset5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs771
open aux_sym_5167.AuxNs6785.aux_sym_5642

theorem aux_lem_31653 (hQ : complexDef_111) (hD : AuxNs252) (hC : auxDef_67) (hS : AuxNs3123)
    (hT : complexDef_420) (hU : complexDef_545) (hP : AuxNs3600) (hM : AuxNs1268) (K : ℕ → ℕ)
    (hK : finsetCardDef_66 K) :
    complexNormFinsetDef fun n => ⌈3 + 3 * (K ⌈1 / (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * 4 ^ (1 / ((n : ℝ) + 1))⌉₊ :=
  hM _ (aux_lem_16727 hQ hD hC hS hT hU _ (hP K hK))

end aux_sym_5167.AuxNs6785.AuxNs771
