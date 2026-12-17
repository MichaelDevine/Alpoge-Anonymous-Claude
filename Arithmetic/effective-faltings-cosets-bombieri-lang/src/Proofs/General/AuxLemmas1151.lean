module
public import Proofs.Computability.Computable88

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607.AuxNs3439

open aux_sym_5167.AuxNs1607

namespace AuxNs5579

variable {F : Type} [Field F] {δ : ℕ}

theorem aux_lem_17095 {f : AuxNs2124 F δ} {B C : ℕ} (h : f.auxDef_2468 B) (hBC : B ≤ C) : f.auxDef_2468 C :=
  le_trans h (by exact_mod_cast hBC)

end AuxNs5579

open AuxNs5579 in
theorem aux_lem_837 : AuxNs5579 := by
  intro h_step_15261 hMin F _ _ B hB δ hδ f
  by_cases h2 : f.auxDef_2468 2
  · exact aux_lem_17095 h2 (by omega)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact aux_lem_17095 ((h_step_15261 F δ f g M (B δ) hfg).mp (hB δ hδ g hg)) (by omega)

end aux_sym_5167.AuxNs1607.AuxNs3439
