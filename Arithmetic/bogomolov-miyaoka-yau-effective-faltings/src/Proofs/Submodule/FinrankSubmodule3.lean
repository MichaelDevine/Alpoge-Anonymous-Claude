import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

namespace aux_sym_5167.AuxNs6291

open Module

theorem aux_lem_2708 : auxDef_4057 := by
  intro _ hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W hν hν'
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, aux_sym_2720⟩ := submodule_lin_indep_eq_lem_5 W
  have h_step_37846 : AuxNs1126 ν (Submodule.span Ω (Set.range (aux_sym_363 W))) := by rw [aux_sym_2720]; exact hν
  have h_step_54275 : AuxNs1126 ν' (Submodule.span Ω (Set.range (aux_sym_363 W))) := by rw [aux_sym_2720]; exact hν'
  have h1 := hB L Ω t hb V V' V'' ν (finrank Ω W) (aux_sym_363 W) h_step_37846 hi
  have h2 := hB L Ω t hb V V' V'' ν' (finrank Ω W) (aux_sym_363 W) h_step_54275 hi
  have hML := hM L Ω t hb
  refine ⟨AuxNs46.map₂ hML.both (fun x y => x - y) (by simp) h1.1 h2.1, ?_⟩
  unfold aux_sym_2348
  rw [← hML.fld_1035.aux_sym_60 hML.both h1.1 h2.1]
  rfl

end aux_sym_5167.AuxNs6291
