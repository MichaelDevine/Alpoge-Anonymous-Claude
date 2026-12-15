module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154TendstoLogPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

namespace CombinatoricsGraphNs208

theorem prime_card_abs_le_lem (z : ℕ) : 1 ≤ zetaLseriesDef_20 z :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (primorial_pos z).ne')

theorem prime_card_abs_mem_lem (f : ℤ[X]) (z X : ℕ) :
    ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % zetaLseriesDef_20 z ∈ matrix_eq_of_norm_lem f z}.card : ℝ) =
      ∑ a ∈ matrix_eq_of_norm_lem f z,
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % zetaLseriesDef_20 z = a % zetaLseriesDef_20 z}.card : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := (· % zetaLseriesDef_20 z)) (t := matrix_eq_of_norm_lem f z)
    (fun p hp => (Finset.mem_filter.mp hp).2.2)]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have h_le_hyp_7376 : a % zetaLseriesDef_20 z = a :=
    Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  congr 2
  ext p
  simp only [Finset.mem_filter, h_le_hyp_7376]
  constructor
  · rintro ⟨⟨hp, hpr, -⟩, h⟩
    exact ⟨hp, hpr, h⟩
  · rintro ⟨hp, hpr, h⟩
    exact ⟨⟨hp, hpr, by rw [h]; exact ha⟩, h⟩

end CombinatoricsGraphNs208

theorem combinatorics_graph_eq_lem_578 : CombinatoricsGraphNs208 := by
  intro h_step_hyp_52874 f z
  have hQ := CombinatoricsGraphNs208.prime_card_abs_le_lem z
  have hlim : Filter.Tendsto (fun X : ℕ => ∑ a ∈ matrix_eq_of_norm_lem f z,
      ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % zetaLseriesDef_20 z = a % zetaLseriesDef_20 z}.card : ℝ) *
        Real.log X / X)
      Filter.atTop (nhds (∑ _a ∈ matrix_eq_of_norm_lem f z, 1 / ((zetaLseriesDef_20 z).totient : ℝ))) :=
    tendsto_finsetSum _ fun a ha => h_step_hyp_52874 _ a hQ (Finset.mem_filter.mp ha).2.1
  have hsum : ∑ _a ∈ matrix_eq_of_norm_lem f z, 1 / ((zetaLseriesDef_20 z).totient : ℝ) = cardDef_32 f z := by
    rw [Finset.sum_const, nsmul_eq_mul, cardDef_32, mul_one_div]
  rw [← hsum]
  refine hlim.congr fun X => ?_
  rw [CombinatoricsGraphNs208.prime_card_abs_mem_lem, Finset.sum_mul, Finset.sum_div]

end Arithmetic2.LinearRecurrenceNs154
