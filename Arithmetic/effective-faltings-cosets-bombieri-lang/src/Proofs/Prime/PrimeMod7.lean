module
public import Proofs.Prime.PrimeMod5

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Core
open aux_sym_5167

theorem of_prime_lem_151 {aux_sym_5464 : ℕ → ℕ} (hM : auxDef_195) (hC : cardListDef aux_sym_5464)
    (h_step_9363 : cardDef_133) (h_step_23585 : auxDef_11507) (h_step_41842 : auxDef_11614)
    (h_step_14103 : aux_sym_5167.aux_sym_10678.AuxNs243.AuxNs210) (hAlg : aux_sym_5167.aux_sym_10678.AuxNs243.auxDef_10144) (h_step_28358 : aux_sym_5167.aux_sym_10678.AuxNs243.auxDef_11634)
    (h_step_50015 : aux_sym_5167.aux_sym_10678.AuxNs243.auxDef_10201) (h_step_39131 : auxDef_6032)
    (h_step_32164 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs2379 p K)
    (h_step_9898 : primeDef_66) (h_step_32439 : AuxNs4687) : aux_sym_4157.auxDef_2601 :=
  h_step_32439 (h_step_9898 h_step_32164 (h_step_39131 (h_step_50015 h_step_14103 (h_step_28358 (aux_lem_16365 hM hC) (h_step_41842 (h_step_23585 h_step_9363)) h_step_14103 (hAlg h_step_14103)))))

end aux_sym_5167.aux_sym_10678.Core
