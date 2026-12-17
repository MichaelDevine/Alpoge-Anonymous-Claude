import Proofs.NumberField.NumberFieldPlacePoly39
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace aux_sym_4781.AuxNs2405.AuxNs4657
open NumberField Module AuxNs5023

def algHomComplexDef_2 : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift

def aux_decl_105 (K : SubfieldsInternal) : K.1 →+* ℂ := algHomComplexDef_2.toRingHom.comp K.1.val.toRingHom

theorem aux_eq_lem_1507 (K : SubfieldsInternal) {ι : Type} (α : ι → K.1)
    (h : IntermediateField.adjoin ℚ (Set.range α) = ⊤) :
    K.1 = IntermediateField.adjoin ℚ (Set.range fun i => (α i : AlgebraicClosure ℚ)) := by
  calc K.1 = IntermediateField.lift (⊤ : IntermediateField ℚ K.1) :=
        (IntermediateField.lift_top (K := K.1)).symm
    _ = IntermediateField.lift (IntermediateField.adjoin ℚ (Set.range α)) := by rw [h]
    _ = IntermediateField.adjoin ℚ (Subtype.val '' Set.range α) :=
        IntermediateField.lift_adjoin (K := K.1) (S := Set.range α)
    _ = _ := by rw [← Set.range_comp]; rfl

theorem of_finset_card_lem_4 {S : Set SubfieldsInternal} {B : ℝ}
    (h : ∀ t : Finset SubfieldsInternal, ↑t ⊆ S → (t.card : ℝ) ≤ B) :
    AtMostInternal S B := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊B⌋₊ + 1)
    have h1 := h t ht
    rw [hcard] at h1
    have h2 : (0 : ℝ) ≤ B := le_trans (Nat.cast_nonneg _) h1
    have h3 := Nat.lt_floor_add_one B
    push_cast at h1
    linarith
  refine ⟨hfin, ?_⟩
  have := h hfin.toFinset (by simp)
  rwa [Set.ncard_eq_toFinset_card S hfin]

theorem aux_le_lem_7352 (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := discr_ne_zero K
  have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs h
  exact_mod_cast this

end aux_sym_4781.AuxNs2405.AuxNs4657
