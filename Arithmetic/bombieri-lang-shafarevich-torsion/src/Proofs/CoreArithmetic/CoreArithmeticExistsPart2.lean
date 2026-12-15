import Proofs.CoreArithmetic.CoreArithmeticEqPart36
import Proofs.CoreArithmetic.LinearRecurrenceNs142CoreArithmeticExists

theorem ArtinGaloisNs790.core_arithmetic_exists_of_computable_lem [Primcodable ArtinGaloisNs790.AlgebraicNumbers] (add : Computable₂ fun a b : ArtinGaloisNs790.AlgebraicNumbers => a + b)
    (mul : Computable₂ fun a b : ArtinGaloisNs790.AlgebraicNumbers => a * b) : ∃ e, ArtinGaloisNs790.LinearRecurrenceNs26 e := by
  have : LinearRecurrenceNs142.LinearRecurrenceNatNs8.ComputableTypeclass := ⟨add, mul⟩
  obtain ⟨e, he⟩ := LinearRecurrenceNs142.coprime_exists_of_sum_lem LinearRecurrenceNs142.linear_recurrence_eq_lem_624 LinearRecurrenceNs142.artin_galois_eq_lem_8308
  exact ⟨e, LinearRecurrenceNs142.EffectiveForm.core_arithmetic_eq_lem_15000 (by first | exact he | exact ⟨add, mul, LinearRecurrenceNs142.artin_galois_eq_lem_8308, he⟩)⟩
