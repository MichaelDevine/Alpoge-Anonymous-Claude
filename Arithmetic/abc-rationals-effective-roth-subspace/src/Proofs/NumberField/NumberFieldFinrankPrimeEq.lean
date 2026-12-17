import Proofs.General.AuxLemmas1318

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxNs6373
open NumberField Module AuxNs5023

namespace AuxNs275

theorem finrank_prime_eq_lem (d D : ℕ) :
    {K : SubfieldsInternal | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} ⊆
      {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ D} := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

end AuxNs275

theorem aux_lem_8221 : auxDef_9324 := by
  intro C hC d g D hD
  obtain ⟨hfin, hcard⟩ := hC d g D hD
  have hsub := AuxNs275.finrank_prime_eq_lem d D
  exact ⟨hfin.subset hsub, le_trans (Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)) hcard⟩

end aux_sym_4781.aux_sym_2335.AuxNs6373
