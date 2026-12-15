module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart9

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
open Classical in
def IsSumExistsPred152 (x h : F) : Fin p → F :=
  if hu : ∃! c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ) then hu.exists.choose else 0

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
def primeDef_122 (x h : F) : F := IsSumExistsPred152 p x h ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩

end ArtinGaloisNs2170
