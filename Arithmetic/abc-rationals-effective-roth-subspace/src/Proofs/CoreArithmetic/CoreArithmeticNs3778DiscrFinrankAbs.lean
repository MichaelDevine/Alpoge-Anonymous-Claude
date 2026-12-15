import Proofs.ArtinGalois.ArtinGaloisNs48ArtinGalois812
import Mathlib.Data.Set.Card.Arithmetic

section

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1054.ArtinGaloisNs48.CoreArithmeticNs3778
open CountingFields NumberField Module

def discrFinrankAbsDef_2 (d D : ℕ) : Set Subfields := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}

def core_arithmetic_prop_lem_3418 (d m : ℕ) : Set Subfields :=
  {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}

theorem discr_finrank_abs_le_lem (d D : ℕ) : discrFinrankAbsDef_2 d D ⊆ core_arithmetic_prop_lem_3418 d D := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

theorem discr_finrank_abs_le_lem_2 (d : ℕ) (X : ℝ) :
    {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆ ⋃ D ∈ Finset.Icc 1 ⌊X⌋₊,
        discrFinrankAbsDef_2 d D := by
  rintro K ⟨hd, hX⟩
  have h0 : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K.1)
  have hcast : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨_, ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (hcast ▸ hX)⟩, hd, rfl⟩

end ExplicitBounds.ArtinGaloisNs1054.ArtinGaloisNs48.CoreArithmeticNs3778
