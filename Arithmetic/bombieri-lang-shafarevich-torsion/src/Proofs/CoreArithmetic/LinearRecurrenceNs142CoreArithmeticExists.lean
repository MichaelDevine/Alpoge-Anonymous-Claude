import Proofs.LinearRecurrence.LinearRecurrenceNs142LinearRecurrenceIff
import Proofs.TensorLiouville.TensorLiouvilleNs198ComputableSurjCoeff
import Proofs.TensorLiouville.TensorLiouvilleNs198TensorLiouvilleIff
import Proofs.LinearRecurrence.LinearRecurrenceNs142CoreArithmeticExists
import Proofs.ArtinGalois.LinearRecurrenceNs142ProdEqZero

namespace LinearRecurrenceNs142

theorem core_arithmetic_exists_lem_1246 : ∃ (_ : Primcodable AlgebraicNumbers) (_ : LinearRecurrenceNatNs8.ComputableTypeclass) (e : WittSubspaceNs360) (ε : AlgebraicNumbers →+* ℂ),
    EffectiveForm e ∧ CoreArithmeticNs2664 ε := by
  obtain ⟨_, h⟩ := tensor_liouville_eq_lem_906 linear_recurrence_eq_lem_624
  obtain ⟨e, he⟩ := coprime_exists_of_sum_lem linear_recurrence_eq_lem_624 artin_galois_eq_lem_8308
  obtain ⟨ε, hε⟩ := core_arithmetic_exists_lem_738
  exact ⟨_, h, e, ε, ⟨h.add, h.mul, artin_galois_eq_lem_8308, he⟩, hε⟩

end LinearRecurrenceNs142
