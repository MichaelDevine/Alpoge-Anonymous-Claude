import Mathlib
import Proofs.ArtinGalois.DeductionAbsIdealExists

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

open NumberField

variable (K : Type) [Field K] [NumberField K]

noncomputable def IsAbsPrimeSpectrumLePred (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) : Subgroup (v.adicCompletion K)ˣ :=
  Subgroup.closure {u | Valued.v (u : v.adicCompletion K) = 1 ∧
    Valued.v ((u : v.adicCompletion K) - 1) ≤
      ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))}

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
