module
public import Proofs.ArtinGalois.ArtinGaloisNs2170DerivCoeffExists

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

def absDef_48 (P : CoreArithmeticNs226 k F) (g : F) : ℕ → F
  | 0 => g
  | n + 1 => (absDef_48 P g n - algebraMap k F (P.ev (absDef_48 P g n))) / P.u

def artinGaloisDef_790 (P : CoreArithmeticNs226 k F) (g : F) : k :=
  let N : ℕ := (-P.nat_deg_exists_lem g).toNat + 1
  P.ev (absDef_48 P (g * P.u ^ N) (N - 1))

variable (k) in
def combinatoricsGraphDef_30 (x : F) (P : CoreArithmeticNs226 k F) (h : F) : k := artinGaloisDef_790 P (h * matrixLinearDef_196 k P.u x)

end ArtinGaloisNs2170
