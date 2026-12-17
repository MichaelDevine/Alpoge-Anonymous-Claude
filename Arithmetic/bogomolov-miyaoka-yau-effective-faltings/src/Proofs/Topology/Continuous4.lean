import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation26
import Proofs.General.AuxLemmas941

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open aux_sym_279
open AuxNs5459 (AuxStruct22)

def auxDef_163 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (y : X → AuxStruct22 (d + 2))
  (b : Fin n → Fin (d + 2)) (Λ : X → ℝ), U.auxDef_10289 → U.continuousDef_25 y → U.Indep (fun i x => y x (b i)) 1 →
    ContinuousOn Λ U.Ω → U.aux_sym_7037 Λ → ∃ g ∈ U.aux_decl_76 (Λ + (n + 1 : ℝ) • aux_sym_18 y), g ≠ 0

def auxDef_84 : Prop := ∀ (n d e : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (y : X → AuxStruct22 (d + 2))
  (κ : X → ℝ) (b : Fin n → Fin (d + 2)), U.auxDef_10289 → U.continuousDef_25 y → U.Indep (fun i x => y x (b i)) 1 →
  U.AuxNs3658 y κ → (∀ ε > (0 : ℝ), U.aux_sym_7037 (κ - aux_sym_18 y + ε • U.α)) → U.aux_sym_7037 ((e : ℝ) • aux_sym_18 y - U.α) →
    ∀ j : ℕ, ∃ h ∈ U.aux_decl_379 ((j + n + 3 : ℝ) • κ - (j : ℝ) • aux_sym_18 y), h ≠ 0

def auxDef_10923 : Prop := subalgebraComplexDef_6 fun {_ K} _ _ _ _ {_ _ y _} A U c => ∀ m j : ℕ,
  (∃ h ∈ U.aux_decl_379 ((m : ℝ) • A.aux_sym_257 U c - (j : ℝ) • aux_sym_18 (aux_sym_7939.aux_sym_317 y)), h ≠ 0) → ∃ f : K, f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ a,
      O.valuation (y a ^ j * f) ≤ O.valuation (A.auxDef_8304 b) ^ m

def auxDef_3051 : Prop := AuxNs263 → auxDef_8153 → measureComplexNhdsDef → auxDef_163
def auxDef_2096 : Prop := AuxNs263 → auxDef_163 → auxDef_84
def auxDef_10902 : Prop := AuxNs263 → continuousDef_15 → auxDef_7516 → auxDef_13183 → auxDef_10923
def auxDef_1747 : Prop := derivationDef_119 → auxDef_8338 → AuxNs1830 → aux_sym_6058 → AuxNs6901 → derivationSubalgebraComplexDef_4 → AuxNs318 → auxDef_7516 →
  auxDef_13183 → auxDef_10923 → auxDef_84 → AuxNs98 → AuxNs80 → intermediateFieldDerivationAlgHomDef

end aux_sym_5167.aux_sym_7962.AuxNs2938
