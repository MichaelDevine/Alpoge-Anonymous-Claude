import Proofs.Polynomial.PolyLaurentSubmodule8
import Proofs.Polynomial.PolyLaurentSubmodule3
import Proofs.Polynomial.PolyLaurentSubalgebraMem
import Proofs.Polynomial.PolyLaurentLocalizationIff

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_lem_21444 : auxDef_10691 := by
  refine fun hL => ⟨fun g C hC => of_complex_lem_105 hL hC, fun A γ h => ⟨fun j hj => h.aux_lem_5575 hj, ?_, ?_, ?_⟩⟩
  · rintro rfl
    exact h.aux_eq_lem_1507
  · intro A' hle δ hδ
    refine ⟨h.of_laurent_subalgebra_lem_5 hle hδ, fun y _ => ?_⟩
    obtain ⟨y', hy', hp⟩ := (h.of_laurent_subalgebra_lem_5 hle hδ).mem_of_laurent_complex_lem y
    exact ⟨y', hy', fun n hn => hp n (by push_cast at hn ⊢; omega)⟩
  · obtain ⟨B, hB⟩ := aux_exists_lem_424 A
    obtain ⟨γ', hγ⟩ := hB.aux_exists_lem_438 h
    exact ⟨B, γ', hB, hB.le, hγ, hB.aux_lem_19, hB.aux_iff_lem_17⟩

end aux_sym_5167.aux_sym_7962.AuxNs5282
