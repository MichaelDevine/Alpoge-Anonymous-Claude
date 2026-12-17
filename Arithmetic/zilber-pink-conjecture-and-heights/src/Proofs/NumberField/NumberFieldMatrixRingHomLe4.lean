module
public import Proofs.NumberField.NumberFieldRingHomEnnrealEq2
public import Proofs.NumberField.NumberFieldRingHomEnnrealLe2
public import Proofs.NumberField.NumberFieldMatrixRingHomEq14
public import Proofs.NumberField.NumberFieldMatrixSubmoduleEq13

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

theorem matrix_le_of_ring_hom_lem (hb : ∀ j, b j = (ω j : L)) (P : Nat.Primes) (ι : 𝓞 L →+* aux_sym_7243 P) :
    (∀ (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] [DecidableEq κ] (S : aux_sym_6979.W.M.Sub κ),
      aux_sym_6979.ringHomDef_154 ω ι ((aux_sym_6979.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (aux_sym_6979.ringHomDef_154 ω ι S)) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : aux_sym_6979.W.M.Sub κ)
      (S' : aux_sym_6979.W.M.Sub κ'), aux_sym_6979.ringHomDef_154 ω ι (S.aux_sym_6126 S') = (aux_sym_6979.ringHomDef_154 ω ι S).aux_sym_6126 (aux_sym_6979.ringHomDef_154 ω ι S')) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
      (S : aux_sym_6979.W.M.Sub κ), (aux_sym_6979.ringHomDef_154 ω ι S).map (t.map ι) ≤ aux_sym_6979.ringHomDef_154 ω ι (S.map (toF t))) ∧
    ∀ U : A.M.Sub Unit, aux_sym_6979.ringHomDef_154 ω ι (aux_sym_6979.ext Unit U) = A.red P U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g κ _ _ S
    exact aux_sym_6979.aux_eq_lem_14574 ω ι g S
  · intro κ κ' _ _ _ _ S S'
    exact aux_sym_6979.aux_eq_lem_16614 ω ι hb S S'
  · intro κ κ' _ _ _ _ t S
    exact aux_sym_6979.le_of_matrix_lem_184 ω ι hb t S
  · intro U
    exact aux_sym_6979.aux_eq_lem_11693 ω ι U

end AuxNs3692

end aux_sym_9833.Field
