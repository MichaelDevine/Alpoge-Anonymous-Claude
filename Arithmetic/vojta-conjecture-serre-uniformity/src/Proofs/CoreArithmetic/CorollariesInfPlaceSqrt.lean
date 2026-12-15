module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

noncomputable def IsInfPlaceSqrtLePred (D : ℕ) : ℝ :=
  Real.sqrt (1 + (NumberField.hermiteTheorem.boundOfDiscBdd D : ℝ) ^ 2)

noncomputable def IsIdealNormIdealFinrankExistsPred (d : ℕ) (S₀ B : ℝ) : ℕ :=
  (3 * ⌈1000 * d * S₀ ^ 2 + 2 * B⌉₊) ^ d

def IdealNormIdealDiscrStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset ℕ) (S₀ : ℝ), (∀ l ∈ S, l.Prime) → 1 ≤ S₀ →
    ∑ l ∈ S, Real.log l ≤ S₀ →
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧
      l ≤ IsIdealNormIdealFinrankExistsPred (finrank ℚ K)
        (S₀ + finrank ℚ K ^ 2 * Real.log (2 * IsInfPlaceSqrtLePred (discr K).natAbs))
        (IsInfPlaceSqrtLePred (discr K).natAbs) ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l

end Corollaries
