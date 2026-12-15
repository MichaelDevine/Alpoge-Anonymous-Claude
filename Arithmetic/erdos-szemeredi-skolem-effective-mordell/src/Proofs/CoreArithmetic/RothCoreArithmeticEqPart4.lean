module
public import Proofs.WittSubspace.RothFinrankNcardEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth

theorem core_arithmetic_eq_lem_9568 (hC : IsPrimeNcardLePred) : IsWittSubspaceLePred26 := fun n d e ν hn he hν hc =>
  witt_subspace_prop_of_prime_ncard_lem n d e ν fun p _ => hC p n d e ν hn he hν hc

end Arithmetic2.Roth
