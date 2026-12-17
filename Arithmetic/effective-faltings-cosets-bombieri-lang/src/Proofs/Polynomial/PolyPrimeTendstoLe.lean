module
public import Proofs.Polynomial.PolyPrimeCoprime2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

namespace AuxNs1562

theorem aux_le_lem_3574 (z : ℕ) : 1 ≤ auxDef_13184 z :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (primorial_pos z).ne')

theorem prime_finset_eq_of_poly_lem (f : ℤ[X]) (z X : ℕ) :
    ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % auxDef_13184 z ∈ aux_decl_59 f z}.card : ℝ) =
      ∑ a ∈ aux_decl_59 f z,
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % auxDef_13184 z = a % auxDef_13184 z}.card : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := (· % auxDef_13184 z)) (t := aux_decl_59 f z)
    (fun p hp => (Finset.mem_filter.mp hp).2.2)]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have h_step_26397 : a % auxDef_13184 z = a :=
    Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  congr 2
  ext p
  simp only [Finset.mem_filter, h_step_26397]
  constructor
  · rintro ⟨⟨hp, hpr, -⟩, h⟩
    exact ⟨hp, hpr, h⟩
  · rintro ⟨hp, hpr, h⟩
    exact ⟨⟨hp, hpr, by rw [h]; exact ha⟩, h⟩

end AuxNs1562

theorem aux_lem_3542 : AuxNs1562 := by
  intro h_step_46808 f z
  have hQ := AuxNs1562.aux_le_lem_3574 z
  have hlim : Filter.Tendsto (fun X : ℕ => ∑ a ∈ aux_decl_59 f z,
      ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % auxDef_13184 z = a % auxDef_13184 z}.card : ℝ) *
        Real.log X / X)
      Filter.atTop (nhds (∑ _a ∈ aux_decl_59 f z, 1 / ((auxDef_13184 z).totient : ℝ))) :=
    tendsto_finsetSum _ fun a ha => h_step_46808 _ a hQ (Finset.mem_filter.mp ha).2.1
  have hsum : ∑ _a ∈ aux_decl_59 f z, 1 / ((auxDef_13184 z).totient : ℝ) = polyCardDef f z := by
    rw [Finset.sum_const, nsmul_eq_mul, polyCardDef, mul_one_div]
  rw [← hsum]
  refine hlim.congr fun X => ?_
  rw [AuxNs1562.prime_finset_eq_of_poly_lem, Finset.sum_mul, Finset.sum_div]

end aux_sym_5167.AuxNs6011
