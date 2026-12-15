module
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace CoreArithmeticNs2500

variable {E : Type} [Field E] (O : ValuationSubring E)

open Classical in
def reduce (a : E) : IsLocalRing.ResidueField O :=
  if h : a ∈ O then IsLocalRing.residue O ⟨a, h⟩ else 0

theorem core_arithmetic_eq_lem_694 {a : E} (h : a ∈ O) : reduce O a = IsLocalRing.residue O ⟨a, h⟩ := by
  unfold reduce
  rw [dif_pos h]

theorem val_eq_lem_346 (a : O) : reduce O a = IsLocalRing.residue O a := core_arithmetic_eq_lem_694 O a.2

theorem core_arithmetic_eq_lem_24928 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a + b) = reduce O a + reduce O b := by
  rw [core_arithmetic_eq_lem_694 O (add_mem ha hb), core_arithmetic_eq_lem_694 O ha, core_arithmetic_eq_lem_694 O hb, ← map_add]
  rfl

theorem core_arithmetic_eq_lem_18418 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a - b) = reduce O a - reduce O b := by
  rw [core_arithmetic_eq_lem_694 O (sub_mem ha hb), core_arithmetic_eq_lem_694 O ha, core_arithmetic_eq_lem_694 O hb, ← map_sub]
  rfl

theorem matrix_linear_mem_of_mvpoly_poly_lem_108 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a * b) = reduce O a * reduce O b := by
  rw [core_arithmetic_eq_lem_694 O (mul_mem ha hb), core_arithmetic_eq_lem_694 O ha, core_arithmetic_eq_lem_694 O hb, ← map_mul]
  rfl

theorem val_iff_lem_296 {a : E} (ha : a ∈ O) (n : ℕ) : reduce O (a ^ n) = reduce O a ^ n := by
  rw [core_arithmetic_eq_lem_694 O (pow_mem ha n), core_arithmetic_eq_lem_694 O ha, ← map_pow]
  rfl

theorem mvpoly_poly_val_iff_lem_4 {a : E} (ha : a ∈ O) : reduce O a = 0 ↔ O.valuation a < 1 := by
  rw [core_arithmetic_eq_lem_694 O ha, IsLocalRing.residue_eq_zero_iff]
  exact ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩

theorem core_arithmetic_iff_lem_520 {a b : E} (ha : a ∈ O) (hb : b ∈ O) :
    reduce O a = reduce O b ↔ O.valuation (a - b) < 1 := by
  rw [← sub_eq_zero, ← core_arithmetic_eq_lem_18418 O ha hb, mvpoly_poly_val_iff_lem_4 O (sub_mem ha hb)]

theorem val_eq_lem_382 {c : IsLocalRing.ResidueField O} (hc : c ≠ 0) :
    ∃ u : E, O.valuation u = 1 ∧ reduce O u = c := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨a, (ValuationSubring.valuation_eq_one_iff O a).1 ((IsLocalRing.residue_ne_zero_iff_isUnit a).1 hc),
    val_eq_lem_346 O a⟩

end CoreArithmeticNs2500
end Corollaries.LogCotangent
