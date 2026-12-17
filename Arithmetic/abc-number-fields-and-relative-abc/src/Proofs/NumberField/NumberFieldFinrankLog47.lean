import Proofs.WittVector.WittNumberFieldMvpoly65
import Proofs.NumberField.NumberFieldPlaceMatrix59

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module aux_sym_349

def aux_sym_7889 (F : Type) [Field F] [NumberField F] : ℝ :=
  1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F

def AuxNs866 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : Finset ι)
    (x : ι → F),
  ∃ (m : 𝓞 F) (y : ι → 𝓞 F), m ≠ 0 ∧ aux_sym_2211 m ≤ ∑ i ∈ s, aux_sym_4157.ht (x i) + 2 * aux_sym_7889 F ∧
    ∀ i ∈ s, (y i : F) = m * x i ∧ aux_sym_2211 (y i) ≤ ∑ i ∈ s, aux_sym_4157.ht (x i) + 2 * aux_sym_7889 F

def auxDef_12030 : Prop := numberFieldPlaceProdDef_3 → AuxNs866

end aux_sym_5167.aux_sym_10058
