import Mathlib
import Proofs.Galois.GaloisNumberFieldPlace25

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

open NumberField

variable (K : Type) [Field K] [NumberField K]

noncomputable def valuationSubgroupDef (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) : Subgroup (v.adicCompletion K)ˣ :=
  Subgroup.closure {u | Valued.v (u : v.adicCompletion K) = 1 ∧
    Valued.v ((u : v.adicCompletion K) - 1) ≤
      ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))}

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
