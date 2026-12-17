module
public import Mathlib

@[expose] public section

namespace AuxNs3019.AuxNs3808

def prodDef_47 : Prop :=
  ∃ B : ℕ, ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
    {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def auxDef_3314 : Prop :=
  ∃ B : ℕ, ∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ B

def auxDef_6246 : Prop :=
  ∃ B : ℕ, ∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) →
    A'.encard ≤ B

def auxDef_6058 : Prop :=
  ∃ B : ℕ, ∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ B

def finsetSumDef_108 : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D →
    Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
      ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def auxDef_9987 : Prop :=
  ∃ B : ℕ, ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) →
    {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def auxDef_435 : Prop := prodDef_47 → auxDef_3314

def auxDef_8216 : Prop := prodDef_47 → auxDef_6246

def auxDef_11127 : Prop := prodDef_47 → auxDef_6058

def auxDef_11409 : Prop := prodDef_47 → finsetSumDef_108

def auxDef_12313 : Prop := prodDef_47 → auxDef_9987

def auxDef_11867 : Prop := auxDef_6246 → auxDef_6058

def auxDef_2890 : Prop := auxDef_6246 → finsetSumDef_108

end AuxNs3019.AuxNs3808
