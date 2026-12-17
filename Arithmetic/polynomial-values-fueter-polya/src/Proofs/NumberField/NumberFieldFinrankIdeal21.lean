module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly12

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

noncomputable def numberFieldSqrtDef (D : ℕ) : ℝ :=
  Real.sqrt (1 + (NumberField.hermiteTheorem.boundOfDiscBdd D : ℝ) ^ 2)

noncomputable def auxDef_585 (d : ℕ) (S₀ B : ℝ) : ℕ :=
  (3 * ⌈1000 * d * S₀ ^ 2 + 2 * B⌉₊) ^ d

def numberFieldFinrankIdealDef_8 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset ℕ) (S₀ : ℝ), (∀ l ∈ S, l.Prime) → 1 ≤ S₀ →
    ∑ l ∈ S, Real.log l ≤ S₀ →
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧
      l ≤ auxDef_585 (finrank ℚ K)
        (S₀ + finrank ℚ K ^ 2 * Real.log (2 * numberFieldSqrtDef (discr K).natAbs))
        (numberFieldSqrtDef (discr K).natAbs) ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l

end AuxNs3019
