import Proofs.Galois.GaloisIntermediateFieldNumberField39
import Mathlib.Data.Set.Card.Arithmetic

section

noncomputable section
namespace aux_sym_4781.AuxNs2405.AuxNs247.AuxNs6514
open AuxNs5023 NumberField Module

def finrankDef_62 (d D : ℕ) : Set SubfieldsInternal := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}

def aux_decl_942 (d m : ℕ) : Set SubfieldsInternal :=
  {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}

theorem aux_subset_lem_20 (d D : ℕ) : finrankDef_62 d D ⊆ aux_decl_942 d D := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

theorem finrank_finset_le_lem (d : ℕ) (X : ℝ) :
    {K : SubfieldsInternal | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆ ⋃ D ∈ Finset.Icc 1 ⌊X⌋₊,
        finrankDef_62 d D := by
  rintro K ⟨hd, hX⟩
  have h0 : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K.1)
  have hcast : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨_, ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (hcast ▸ hX)⟩, hd, rfl⟩

end aux_sym_4781.AuxNs2405.AuxNs247.AuxNs6514
