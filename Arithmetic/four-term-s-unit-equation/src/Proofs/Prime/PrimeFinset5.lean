import Proofs.IntermediateField.IntermediateFieldValuationMvpoly62
import Proofs.Valuation.ValuationDerivationFinset5

noncomputable section
namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

def aux_sym_142 : Prop := ∀ M : ℕ, Odd M → {s : Fin 4 → ℤ | auxDef_210 s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def auxDef_883 : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | auxDef_210 s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∃ i, k i ≠ 8) ∨ ∀ i, Odd (c i))}.Finite

def auxDef_440 : Prop := polyDef_132 fun u => AuxNs381 u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ aux_sym_9908 u {s | auxDef_210 s ∧ ∃ i j k, i ≠ j ∧ 2 ^ 7 ∣ s i ∧ 2 ^ 7 ∣ s j ∧ Odd (s k)}
def auxDef_9050 : Prop := polyDef_132 fun u => ∀ T, Cone T → AuxNs381 u T →
  aux_sym_9908 u {s | auxDef_210 s ∧ ∃ i j k, i ≠ j ∧ Even (s i) ∧ Even (s j) ∧ Odd (s k)} → ∀ i, 8 ∈ T i

def auxDef_11416 : Prop := auxDef_9509 → auxDef_10977 → auxDef_440
def auxDef_2901 : Prop := auxDef_9509 → sumDef_83 → auxDef_9050
def auxDef_12555 : Prop := AuxNs1909 → auxDef_8665 → AuxNs6470 → auxDef_13269 → auxDef_440 → aux_sym_142
def auxDef_6279 : Prop := AuxNs1909 → auxDef_8665 → AuxNs6470 → auxDef_13269 → auxDef_9050 → aux_sym_142 → auxDef_883

end aux_sym_5167.aux_sym_6426
