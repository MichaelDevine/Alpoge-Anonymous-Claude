import Proofs.NumberField.NumberFieldFinrankPrime5
import Proofs.General.AuxModule141
import Mathlib.Computability.Partrec

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219
open NumberField Module AuxNs5023

def finrankPrimeDef (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m M : ℕ, 0 < m → m ≤ M →
  AtMostInternal {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (M : ℝ) ^ (1 / (g + 1 : ℝ)))

def finrankPrimeDef_4 (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m : ℕ, 0 < m →
  AtMostInternal {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))

def finrankDef_57 (C : ℕ → ℕ → ℕ) : Prop := ∀ d g D : ℕ, 0 < D →
  AtMostInternal {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C d g * (D : ℝ) ^ (1 / (g + 1 : ℝ)))

def finrankDef_14 (C : ℕ → ℕ → ℕ) : Prop := ∀ (d g : ℕ) (X : ℝ), 1 ≤ X →
  AtMostInternal {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C d g * X ^ (1 + 1 / (g + 1 : ℝ)))

def finrankDef_74 (C : ℕ → ℕ → ℕ) : Prop := ∀ d a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
  AtMostInternal {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C d g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))

def numberFieldFinrankPrimeDef_11 (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l → ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K = d → 0 < m → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ AuxNs1361.numberFieldDef_184 m l (z i)) → (∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C d l g * (m : ℝ) ^ (1 / (g + 1 : ℝ))

def numberFieldFinrankCardDef (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C d l g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))

def auxDef_14010 (C : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := C d ((d ^ 2 + 1) * (g + 1) - 1)

def finsetSumDef_47 (C : ℕ → ℕ → ℕ) (d l g : ℕ) : ℕ := l ^ l * l * ∑ j ∈ Finset.range (l + 1), C (d * j) g

def computableDef_167 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, Computable₂ C → Computable₂ (auxDef_14010 C)

def computableDef_15 : Prop := ∀ C : ℕ → ℕ → ℕ, Computable₂ C →
  Computable fun p : ℕ × ℕ × ℕ => finsetSumDef_47 C p.1 p.2.1 p.2.2

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219
