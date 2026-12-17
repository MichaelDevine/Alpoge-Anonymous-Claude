import Proofs.Scheme.MeasureSchemeNumberFieldDefs
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq2
noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open Module NumberField KaehlerDifferential AuxNs2369
open Scheme (aux_sym_8954)
open scoped ENNReal NNReal
theorem aux_lem_25012 : auxDef_3941 := by
  intro _ hM hC E K _ _ _ _ hK d t m ht d1 hd hm σ n s
  obtain ⟨h1, h2, h3⟩ := hC E K hK d t m ht d1 hd hm σ n s
  refine ⟨h1, h2, fun hs => h3 hs.1 fun j => hM E K hK d t m ht d1 hd hm σ _ fun W hW => ?_⟩
  obtain ⟨z, hz, c, hc, h⟩ := (hs.2 (s j)).2 (Submodule.subset_span ⟨j, rfl⟩) W hW
  rw [h, mul_smul, ← Scheme.AuxNs2892.aux_eq_lem_3543, ← hd z]
  exact Submodule.subset_span ⟨c, hc, fun _ => z, fun _ => hz, rfl⟩
end aux_sym_5167.AuxNs6225.aux_sym_956
