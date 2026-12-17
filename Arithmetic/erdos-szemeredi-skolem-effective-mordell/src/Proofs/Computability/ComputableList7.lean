import Proofs.Computability.ExpComputable
import Proofs.General.AuxLemmas1000
import Proofs.General.AuxLemmas967

namespace aux_sym_5167.AuxNs191.AuxNs380

noncomputable def auxDef_4957 (k H : ℕ) : ℕ := finsetDef_329 auxDef_12247 auxDef_9329 k H

noncomputable def auxDef_13702 (k H : ℕ) : ℕ := finsetDef_59 auxDef_12247 auxDef_9329 k H

private theorem computable_lem_554 : Computable fun q : ℕ × ℕ => auxDef_9329 q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [auxDef_9329]; ring

theorem aux_lem_28437 : PositivityThresholdWithInternal auxDef_4957 :=
  (aux_lem_28335 _ _ aux_lem_22823 aux_lem_19024).1

theorem aux_lem_32887 : PositivityFiniteWithInternal auxDef_13702 :=
  (aux_lem_28335 _ _ aux_lem_22823 aux_lem_19024).2

theorem computable_exists_lem_9 :
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ PositivityThresholdWithInternal N ∧
      PositivityFiniteWithInternal N' :=
  aux_lem_16337 aux_lem_18742 _ computable_lem_554 aux_lem_19024

theorem positivityDecisionInternal :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleListInternal a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ aux_sym_9754 a init m) :=
  aux_lem_13652 aux_lem_18742 _ computable_lem_554 aux_lem_19024

end aux_sym_5167.AuxNs191.AuxNs380
