import Proofs.WittVector.WittMvpolyMatrix61
import Proofs.Finset.EnnrealNnrealFinsetEq3
import Proofs.WittVector.WittMvpolySubmoduleEq44

namespace aux_sym_4781.aux_sym_9190.AuxNs896

theorem of_prime_lem_94 (p : ℕ) [Fact p.Prime] : ennrealFinsuppDef_2 p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hx⟩ := AuxNs3761.ennreal_nnreal_lt_lem_4
    (N := p ^ 2 ^ l) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_step_1054, h_step_15310⟩ := AuxNs3761.ne_zero_of_ennreal_nnreal_lem p (s := s) (m := 2 ^ l) hx1
  exact ⟨x, hx0, hx1, hx, h_step_1054, h_step_15310, fun i y =>
    ⟨AuxNs3761.finsupp_le_of_ennreal_nnreal_lem_2 p s l hx i y,
      AuxNs3761.finsupp_le_of_ennreal_nnreal_lem p s l hl hx1 hx i y⟩⟩

theorem of_prime_lem_56 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    wittSubmoduleRingHomDef p K :=
  AuxNs3761.witt_submodule_eq_of_prime_lem p K

end aux_sym_4781.aux_sym_9190.AuxNs896
