module
public import Proofs.TorusFourier.AbelianHeightsNs338MultiTorusFourier
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

public section

namespace Arithmetic2.TorusFourierNs28.AbelianHeightsNs338

namespace CoreArithmeticNs1534

open Arithmetic2.TorusFourierNs28 Finset

private def cardSumDef_4 (n : ℕ) (v : Fin 4 → ℤ) : ℕ :=
  ((coreArithmeticDef_496 4 n ×ˢ coreArithmeticDef_496 4 n).filter fun q => q.1 + q.2 = v).card

private def sumDef_432 (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (coreArithmeticDef_496 4 n ×ˢ coreArithmeticDef_496 4 n).image fun q => q.1 + q.2

private theorem sum_mem_lem_88 (n : ℕ) :
    ∑ v ∈ sumDef_432 n, cardSumDef_4 n v ^ 2 =
      ∑ p ∈ coreArithmeticDef_496 4 n ×ˢ coreArithmeticDef_496 4 n, cardSumDef_4 n (p.1 + p.2) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => p.1 + p.2)
    (t := sumDef_432 n) (fun p hp => mem_image_of_mem _ hp)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const, smul_eq_mul, sq]
  rfl

private theorem sum_mem_lem_1422 (n : ℕ) :
    derivIntegralDef 4 n (fun _ => 1) = ((∑ v ∈ sumDef_432 n, cardSumDef_4 n v ^ 2 : ℕ) : ℝ) := by
  rw [sum_mem_lem_88]
  simp only [derivIntegralDef, coreArithmeticDef_2580, norm_one, mul_one, cardSumDef_4, card_filter, sum_product]
  push_cast
  refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => sum_congr rfl fun x₃ _ =>
    sum_congr rfl fun x₄ _ => ?_
  by_cases h : x₁ + x₂ = x₃ + x₄ <;> simp [h, eq_comm]

private theorem card_sum_mem_lem_24 (n : ℕ) :
    (coreArithmeticDef_496 4 n).card ^ 2 = ∑ v ∈ sumDef_432 n, cardSumDef_4 n v := by
  rw [sq, ← card_product]
  exact card_eq_sum_card_image _ _

private theorem core_arithmetic_le_lem_542 {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ coreArithmeticDef_496 4 n) (i : Fin 4) :
    (x i).natAbs ≤ Nat.sqrt n := by
  have h : x i * x i ≤ (n : ℤ) := by
    rw [← (mem_filter.1 hx).2, coreArithmeticDef_812, dotProduct]
    exact single_le_sum (fun j _ => mul_self_nonneg (x j)) (mem_univ i)
  have h' : (((x i).natAbs * (x i).natAbs : ℕ) : ℤ) ≤ n := by
    push_cast
    rw [abs_mul_abs_self]
    exact h
  exact Nat.le_sqrt.2 (by exact_mod_cast h')

private theorem card_le_lem_386 (n : ℕ) : (sumDef_432 n).card ≤ (4 * Nat.sqrt n + 1) ^ 4 := by
  have hsub : sumDef_432 n ⊆ Fintype.piFinset fun _ : Fin 4 =>
      Icc (-(2 * (Nat.sqrt n : ℤ))) (2 * Nat.sqrt n) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 core_arithmetic_eq_lem_15176
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    dsimp only at hx hy
    rw [Fintype.mem_piFinset]
    intro i
    have h₁ := core_arithmetic_le_lem_542 hx i
    have h₂ := core_arithmetic_le_lem_542 hy i
    simp only [Pi.add_apply, mem_Icc]
    omega
  calc (sumDef_432 n).card ≤ _ := card_le_card hsub
    _ = (4 * Nat.sqrt n + 1) ^ 4 := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega

private theorem artin_galois_le_of_nat_deg_lem (n : ℕ) (hn : 1 ≤ n) : (4 * Nat.sqrt n + 1) ^ 4 ≤ 625 * n ^ 2 := by
  have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by simpa using hn)
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h3 : (4 * Nat.sqrt n + 1) ^ 2 ≤ 25 * n := by nlinarith
  calc (4 * Nat.sqrt n + 1) ^ 4 = ((4 * Nat.sqrt n + 1) ^ 2) ^ 2 := by ring
    _ ≤ (25 * n) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = 625 * n ^ 2 := by ring

end CoreArithmeticNs1534

open CoreArithmeticNs1534 Finset in
theorem card_sum_le_lem_126 : CoreArithmeticNs1534 := by
  intro n hn
  have hcs : ((coreArithmeticDef_496 4 n).card ^ 2) ^ 2 ≤ (sumDef_432 n).card * ∑ v ∈ sumDef_432 n, cardSumDef_4 n v ^ 2 := by
    rw [card_sum_mem_lem_24]
    exact sq_sum_le_card_mul_sum_sq
  have log_height_abs_le_lem : (coreArithmeticDef_496 4 n).card ^ 4 ≤ 625 * n ^ 2 * ∑ v ∈ sumDef_432 n, cardSumDef_4 n v ^ 2 := by
    calc (coreArithmeticDef_496 4 n).card ^ 4 = ((coreArithmeticDef_496 4 n).card ^ 2) ^ 2 := by ring
      _ ≤ _ := hcs
      _ ≤ 625 * n ^ 2 * ∑ v ∈ sumDef_432 n, cardSumDef_4 n v ^ 2 :=
        Nat.mul_le_mul_right _ ((card_le_lem_386 n).trans (artin_galois_le_of_nat_deg_lem n hn))
  rw [sum_mem_lem_1422]
  exact_mod_cast log_height_abs_le_lem

end Arithmetic2.TorusFourierNs28.AbelianHeightsNs338
