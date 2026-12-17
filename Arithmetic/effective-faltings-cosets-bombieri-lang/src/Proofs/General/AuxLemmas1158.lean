module
public import Proofs.NumberField.NumberFieldMvpoly6

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

namespace AuxNs4292

variable {F : Type} [Field F] {δ : ℕ}

theorem aux_lem_17095 {f : AuxNs2124 F δ} {B C : ℕ} (h : f.auxDef_2468 B) (hBC : B ≤ C) : f.auxDef_2468 C :=
  le_trans h (by exact_mod_cast hBC)

end AuxNs4292

open AuxNs4292 in
theorem aux_lem_26576 : AuxNs4292 := by
  intro h_step_15261 hMin F _ _ H δ hδ
  obtain ⟨B, hB⟩ := H δ hδ
  refine ⟨max B 2, fun f => ?_⟩
  by_cases h2 : f.auxDef_2468 2
  · exact aux_lem_17095 h2 (le_max_right B 2)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact aux_lem_17095 ((h_step_15261 F δ f g M B hfg).mp (hB g hg)) (le_max_left B 2)

end aux_sym_5167.AuxNs1607
