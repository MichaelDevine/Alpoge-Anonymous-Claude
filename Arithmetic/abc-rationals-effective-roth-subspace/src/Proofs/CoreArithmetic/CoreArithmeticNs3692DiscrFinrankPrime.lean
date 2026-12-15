import Proofs.CoreArithmetic.CoreArithmeticNs3692CoreArithmeticEq

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs3692
open NumberField Module CountingFields

namespace CoreArithmeticNs136

theorem discr_finrank_prime_subset_lem (d D : ℕ) :
    {K : Subfields | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} ⊆
      {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ D} := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

end CoreArithmeticNs136

theorem core_arithmetic_eq_lem_6352 : IsCoreArithmeticEqPred1974 := by
  intro C hC d g D hD
  obtain ⟨hfin, hcard⟩ := hC d g D hD
  have hsub := CoreArithmeticNs136.discr_finrank_prime_subset_lem d D
  exact ⟨hfin.subset hsub, le_trans (Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)) hcard⟩

end ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs3692
