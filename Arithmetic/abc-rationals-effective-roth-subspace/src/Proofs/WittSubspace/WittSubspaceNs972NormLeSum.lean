import Proofs.WittSubspace.WittSubspaceNs972WittSubspaceEq
import Proofs.WittSubspace.WittSubspaceNs972WittSubspaceLe
import Proofs.WittSubspace.WittSubspaceNs972ExpansionWittEqMvpoly
import Proofs.WittSubspace.WittSubspaceNs972WittSubspaceExists
import Proofs.WittSubspace.WittSubspaceNs972Prime100
import Proofs.WittSubspace.WittSubspaceNs972GradingWeightedHomog

namespace ExplicitBounds.WittSubspaceNs972

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem norm_le_of_sum_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
    [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) : WittSubspaceNs940.ArtinGaloisStruct92 p K n den num := by
  intro c t hn ht hden hnum h_step_hyp_40868
  exact ⟨wittSubspaceDef_1024 p K n den num t, fun N A => witt_subspace_eq_lem_3174 den num t N A,
    witt_subspace_eq_lem_2234 den num hn ht,
    fun τ t₀ γ A h0 hτ hA => witt_subspace_mem_of_tot_deg_lem_4 den num hn hden hnum h0 hτ hA,
    fun b A hb hA hV => witt_subspace_prop_of_tot_deg_lem den num hn ht hden hnum h_step_hyp_40868 hb hA hV⟩

theorem core_arithmetic_eq_lem_14920 : WittSubspaceNs940.IsWittMvpolyPolyEqPred := fun p _ K _ _ n =>
  ⟨fun α β _ _ den num => norm_le_of_sum_lem p K n α β den num, submodule_prime_eq_lem p K n, prime_prop_lem_20 p K n,
    prime_prop_lem_34 p K n, clear p K n⟩

end ExplicitBounds.WittSubspaceNs972
