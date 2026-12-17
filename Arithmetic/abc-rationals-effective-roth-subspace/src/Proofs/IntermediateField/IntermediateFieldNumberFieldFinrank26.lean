import Proofs.NumberField.NumberFieldFinrankPrime2
import Proofs.NumberField.NumberFieldPlacePoly39
import Proofs.WittVector.WittNumberFieldMvpoly55

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxNs6373
open aux_sym_5167 aux_sym_5167.AuxNs105 aux_sym_5167.AuxNs105.AuxNs3439 aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219 NumberField Module

def intermediateFieldNumberFieldFinrankDef_49 (c : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ)
  (m : ℕ), finrank ℚ K = n + 1 → (∀ x, AuxNs2405.polyPrimeComplexDef m (σ x)) → ∃ α : (Fin (n + 1) →
      Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, AuxNs2405.aux_decl_161 m π z ∧ ‖z‖ ≤ Real.exp (c n * (1 + Real.log |(discr K : ℝ)|)) ∧ z
          0 = σ (α π)

def complexNormExpDef_21 (J₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n c g : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ),
  (J₀ n c g : ℝ) ≤ J → ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, AuxNs2405.aux_decl_161 m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ)
        ≤
        Real.exp (J / (g + 1))

def auxDef_7172 (n : ℕ) : ℕ := 2 * (n + 1) + AuxNs4956.auxDef_2466 (n + 1)

def auxDef_2054 (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  2 ^ d ^ d * 3 ^ (J₀ (d - 1) (c (d - 1)) (d ^ d * (g + 1) - 1) + 1)

def auxDef_12396 : Prop := ∀ (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ), AuxNs2405.numberFieldRingHomPrimeDef_2 →
  intermediateFieldNumberFieldFinrankDef_49 c → complexNormExpDef_21 J₀ → finrankPrimeDef (auxDef_2054 c J₀)

end aux_sym_4781.aux_sym_2335.AuxNs6373
