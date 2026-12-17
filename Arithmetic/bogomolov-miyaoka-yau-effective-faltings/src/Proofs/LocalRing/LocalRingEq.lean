module
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs4270

variable {E : Type} [Field E] (O : ValuationSubring E)

open Classical in
def reduce (a : E) : IsLocalRing.ResidueField O :=
  if h : a ∈ O then IsLocalRing.residue O ⟨a, h⟩ else 0

theorem aux_eq_lem_542 {a : E} (h : a ∈ O) : reduce O a = IsLocalRing.residue O ⟨a, h⟩ := by
  unfold reduce
  rw [dif_pos h]

theorem aux_lem_25203 (a : O) : reduce O a = IsLocalRing.residue O a := aux_eq_lem_542 O a.2

theorem aux_eq_lem_16068 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a + b) = reduce O a + reduce O b := by
  rw [aux_eq_lem_542 O (add_mem ha hb), aux_eq_lem_542 O ha, aux_eq_lem_542 O hb, ← map_add]
  rfl

theorem aux_eq_lem_11917 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a - b) = reduce O a - reduce O b := by
  rw [aux_eq_lem_542 O (sub_mem ha hb), aux_eq_lem_542 O ha, aux_eq_lem_542 O hb, ← map_sub]
  rfl

theorem aux_lem_17956 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a * b) = reduce O a * reduce O b := by
  rw [aux_eq_lem_542 O (mul_mem ha hb), aux_eq_lem_542 O ha, aux_eq_lem_542 O hb, ← map_mul]
  rfl

theorem aux_lem_18831 {a : E} (ha : a ∈ O) (n : ℕ) : reduce O (a ^ n) = reduce O a ^ n := by
  rw [aux_eq_lem_542 O (pow_mem ha n), aux_eq_lem_542 O ha, ← map_pow]
  rfl

theorem aux_iff_lem_1298 {a : E} (ha : a ∈ O) : reduce O a = 0 ↔ O.valuation a < 1 := by
  rw [aux_eq_lem_542 O ha, IsLocalRing.residue_eq_zero_iff]
  exact ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩

theorem aux_iff_lem_982 {a b : E} (ha : a ∈ O) (hb : b ∈ O) :
    reduce O a = reduce O b ↔ O.valuation (a - b) < 1 := by
  rw [← sub_eq_zero, ← aux_eq_lem_11917 O ha hb, aux_iff_lem_1298 O (sub_mem ha hb)]

theorem eq_of_local_ring_lem_12 {c : IsLocalRing.ResidueField O} (hc : c ≠ 0) :
    ∃ u : E, O.valuation u = 1 ∧ reduce O u = c := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨a, (ValuationSubring.valuation_eq_one_iff O a).1 ((IsLocalRing.residue_ne_zero_iff_isUnit a).1 hc),
    aux_lem_25203 O a⟩

end AuxNs4270
end AuxNs3019.AuxNs3294
