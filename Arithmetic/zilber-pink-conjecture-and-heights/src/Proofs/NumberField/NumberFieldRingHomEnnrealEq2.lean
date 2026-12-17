module
public import Proofs.Galois.GaloisNumberFieldMatrixDefs2
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace AuxNs3692
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : aux_sym_279} (aux_sym_6979 : AuxNs3692 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* aux_sym_7243 P)

theorem aux_eq_lem_14574 (g : aux_sym_4202 aux_sym_247) (S : aux_sym_6979.W.M.Sub κ) :
    aux_sym_6979.ringHomDef_154 ω ι ((aux_sym_6979.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (aux_sym_6979.ringHomDef_154 ω ι S) := by
  simp only [AuxNs3692.ringHomDef_154]
  rw [aux_sym_6979.aux_sym_10225, A.aux_sym_510, ((A.res P).act.hom g).aux_sym_2216]

end AuxNs3692

end aux_sym_9833.Field
