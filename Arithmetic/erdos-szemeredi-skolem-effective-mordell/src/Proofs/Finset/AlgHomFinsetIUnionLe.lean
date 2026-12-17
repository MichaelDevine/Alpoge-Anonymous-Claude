module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank20
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Module

namespace AuxNs4552

theorem i_union_le_lem_2 {ι α : Type*} (Z : Set ι) (s : ι → Set α) (n : ℕ)
    (hs : ∀ a ∈ Z, (s a).encard ≤ n) : (⋃ a ∈ Z, s a).encard ≤ n * Z.encard := by
  rcases Z.finite_or_infinite with aux_sym_5944 | aux_sym_5944
  · obtain ⟨t, rfl⟩ := aux_sym_5944.exists_finset_coe
    calc (⋃ a ∈ (t : Set ι), s a).encard = (⋃ a ∈ t, s a).encard := by simp
      _ ≤ ∑ a ∈ t, (s a).encard := t.set_encard_biUnion_le s
      _ ≤ ∑ _a ∈ t, (n : ℕ∞) := Finset.sum_le_sum fun a ha => hs a (by simpa using ha)
      _ = n * (t : Set ι).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hempty : (⋃ a ∈ Z, s a) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp hx
        have h0 := hs a ha
        simp only [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero] at h0
        simp [h0] at hx
      simp [hempty]
    · rw [Set.encard_eq_top_iff.mpr aux_sym_5944, ENat.mul_top (by exact_mod_cast hn.ne')]
      exact le_top

end AuxNs4552

theorem aux_lem_13771 : AuxNs4552 := by
  intro hP F K _ _ _ hK t n ht hn Z
  refine le_trans (Set.encard_le_encard ?_) (AuxNs4552.i_union_le_lem_2 Z
    (fun a => {O ∈ aux_decl_802 F K | t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}) n
    fun a _ => (hP F K hK t ht a).trans (by exact_mod_cast hn))
  rintro O ⟨hO, a, ha, h_step_38711, aux_sym_1515⟩
  exact Set.mem_biUnion ha ⟨hO, h_step_38711, aux_sym_1515⟩

end aux_sym_5167.aux_sym_9420
