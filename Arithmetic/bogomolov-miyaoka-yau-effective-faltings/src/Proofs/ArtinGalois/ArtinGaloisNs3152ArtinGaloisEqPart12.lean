import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_3034 : IsArtinGaloisEqPred706 := fun hA L Ω _ _ _ t ht b =>
  ⟨ht.char, ht.val_fld_5836, ht.closed, b.2.1, (hA.mean L Ω t ht).residue b, b.witt_subspace_exists_of_log_prime_lem⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
