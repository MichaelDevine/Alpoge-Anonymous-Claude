import Proofs.Matrix.MatrixSubgroupComplex9
import Proofs.Matrix.MatrixRingHomComplex14
import Proofs.Matrix.MatrixFinrankComplex5
import Proofs.NumberField.NumberFieldDerivationMvpoly66

set_option autoImplicit false
noncomputable section
namespace AuxNs5875
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218
open aux_sym_4729 (aux_sym_6058 AuxStruct114 aux_decl_957 aux_sym_8270 aux_sym_2788 AuxNs34)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 aux_sym_7418 complexDef_221)
def intermediateFieldNumberFieldFinrankDef_14 : Prop := ∀ (K k : AuxStruct297) [NumberField K] [NumberField k] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = aux_sym_2832.aux_sym_7288.aux_sym_8668 K ξ \ {ξ} →
  (∀ aux_sym_444 ∈ T, ∀ (k' : AuxStruct297) [NumberField k'], k ≤ k' → (∀ i, aux_sym_444 i ∈ k') → aux_sym_7418 k' (complexDef_221 ξ aux_sym_444) (lam aux_sym_444)) →
    finrankLogDef_3 k ≤ finrankLogDef_3 K + 2 * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ aux_sym_444 ∈ T, lam aux_sym_444
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def numberFieldComplexDef_2 : Prop := ∀ D M R, aux_sym_2788 D R → AuxNs34 M R → ∀ y ∈ D.X, ∀ (k : AuxStruct297) [NumberField k] (η : Fin ((S.C D).r M) × Fin ((S.C D).r M) → k),
  (S.C D).ζ 3 ∈ k → (S.C D).ζ M ∈ k → (∀ i, (η i : ℂ) = aux_sym_638 ((S.C D).θ M y) i) →
  (∃ ξ, complexDef_542 (S.C D) y k ξ ∧ ht η ≤ F R * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation ((F R).factorial : ℂ) = 1 →
    complexDef_221 (aux_sym_638 ((S.C D).θ M y)) (aux_sym_638 ((S.C D).θ M y')) O → complexDef_221 (aux_sym_638 ((S.C D).θ 3 y)) (aux_sym_638 ((S.C D).θ 3 y')) O ∧
      (¬ H.aux_sym_9380 (S.C D) y O → y' ∈ aux_sym_6671.aux_sym_1032 (D.aux_sym_5807 3) {y} → y' ∈ aux_sym_6671.aux_sym_1032 (D.aux_sym_5807 M) {y})
def auxDef_3848 : Prop := ∀ D R, aux_sym_2788 D R → ∃ c, aux_sym_4729.Z.aux_decl_639 (S.C D) c F (F R)
def auxDef_6127 : Prop := ∀ F S, aux_decl_957 F → aux_sym_4729.AuxNs3439 F S → auxDef_3848 F S → numberFieldComplexDef_2 (aux_sym_8270 F) S
def auxDef_5894 : Prop := intermediateFieldNumberFieldFinrankDef_14 → ∀ F S, aux_decl_957 F → aux_sym_4729.AuxNs3439 F S → auxDef_3848 F S → auxDef_7254 (aux_sym_4729.aux_sym_17 (aux_sym_8270 (aux_sym_8270 F))) S
def auxDef_1923 : Prop := intermediateFieldNumberFieldFinrankDef_14 → auxDef_3133
def auxDef_2546 : Prop := intermediateFieldNumberFieldFinrankDef_14 → ∀ F S, aux_sym_703 F S → aux_sym_4729.aux_sym_3388.auxDef_11151 F → auxDef_4151 F S → auxDef_7254 F S → numberFieldFinrankDef_106 (aux_sym_4729.aux_sym_17 (aux_sym_8270 F)) S
def auxDef_8853 : Prop := intermediateFieldNumberFieldFinrankDef_14 → aux_sym_10509 (fun F S => auxDef_7493 F S ∧ ringHomComplexDef_37 F S ∧ numberFieldComplexDef_2 F S ∧ finsetCardDef_3 F S ∧ auxDef_4151 F S ∧ auxDef_7254 F S ∧ numberFieldFinrankDef_106 F S) fun F S => auxDef_10423 F S ∧ auxDef_1058 F S
def auxDef_12832 : Prop := complexDef_563 → complexProdDef_22 → aux_sym_4376 → ∀ F S, aux_sym_703 F S → auxDef_6716 F S → auxDef_2178 F S → auxDef_3325 (aux_sym_4729.aux_sym_17 (aux_sym_8270 F)) S
def auxDef_7821 : Prop := aux_sym_10509 (fun F S => aux_sym_4729.auxDef_13442 F ∧ auxDef_6716 F S) auxDef_10464
end AuxNs5875
