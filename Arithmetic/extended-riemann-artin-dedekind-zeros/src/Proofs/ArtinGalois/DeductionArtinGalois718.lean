import Mathlib
import Proofs.CoreArithmetic.DeductionArithmeticAction

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

def artinGaloisDef_718 (j : ℤ) : WithZero (Multiplicative ℤ) :=
  ((Multiplicative.ofAdd (-j) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))

noncomputable def polynomial_rings_ne_zero_of_matrix_abs_lem (α : M) (j : ℤ) : AddSubgroup (v.adicCompletion K ⊗[K] M) :=
  AddSubgroup.closure {x | ∃ (c : v.adicCompletion K) (τ : Gal(M/K)), Valued.v c ≤ artinGaloisDef_718 j ∧
    x = c ⊗ₜ[K] τ α}

noncomputable def submoduleMatrixDef_18 (α : M) (j : ℤ) : Subgroup (v.adicCompletion K ⊗[K] M)ˣ :=
  Subgroup.closure {u | (u : v.adicCompletion K ⊗[K] M) - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j}

noncomputable def IsAbsExistsPred168 [FiniteDimensional K M] : Subgroup (v.adicCompletion K)ˣ :=
  Subgroup.closure {x | ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
    algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x =
      norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) u}

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
