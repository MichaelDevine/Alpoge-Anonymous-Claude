module
public import Proofs.Measure.MeasureIntegralComplex15
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

public section

namespace aux_sym_5167.AuxNs6785.AuxNs4048

namespace AuxNs2656

open aux_sym_5167.AuxNs6785 Finset

private def aux_sym_3460 (n : ℕ) (v : Fin 4 → ℤ) : ℕ :=
  ((finsetDef_77 4 n ×ˢ finsetDef_77 4 n).filter fun q => q.1 + q.2 = v).card

private def finsetDef_293 (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (finsetDef_77 4 n ×ˢ finsetDef_77 4 n).image fun q => q.1 + q.2

private theorem sum_mem_lem_4 (n : ℕ) :
    ∑ v ∈ finsetDef_293 n, aux_sym_3460 n v ^ 2 =
      ∑ p ∈ finsetDef_77 4 n ×ˢ finsetDef_77 4 n, aux_sym_3460 n (p.1 + p.2) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => p.1 + p.2)
    (t := finsetDef_293 n) (fun p hp => mem_image_of_mem _ hp)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const, smul_eq_mul, sq]
  rfl

private theorem sum_eq_lem_619 (n : ℕ) :
    aux_sym_1195 4 n (fun _ => 1) = ((∑ v ∈ finsetDef_293 n, aux_sym_3460 n v ^ 2 : ℕ) : ℝ) := by
  rw [sum_mem_lem_4]
  simp only [aux_sym_1195, complexNormSumDef_9, norm_one, mul_one, aux_sym_3460, card_filter, sum_product]
  push_cast
  refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => sum_congr rfl fun x₃ _ =>
    sum_congr rfl fun x₄ _ => ?_
  by_cases h : x₁ + x₂ = x₃ + x₄ <;> simp [h, eq_comm]

private theorem card_sum_eq_lem_10 (n : ℕ) :
    (finsetDef_77 4 n).card ^ 2 = ∑ v ∈ finsetDef_293 n, aux_sym_3460 n v := by
  rw [sq, ← card_product]
  exact card_eq_sum_card_image _ _

private theorem sqrt_le_lem_5 {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ finsetDef_77 4 n) (i : Fin 4) :
    (x i).natAbs ≤ Nat.sqrt n := by
  have h : x i * x i ≤ (n : ℤ) := by
    rw [← (mem_filter.1 hx).2, aux_sym_3072, dotProduct]
    exact single_le_sum (fun j _ => mul_self_nonneg (x j)) (mem_univ i)
  have h' : (((x i).natAbs * (x i).natAbs : ℕ) : ℤ) ≤ n := by
    push_cast
    rw [abs_mul_abs_self]
    exact h
  exact Nat.le_sqrt.2 (by exact_mod_cast h')

private theorem sqrt_card_le_lem_3 (n : ℕ) : (finsetDef_293 n).card ≤ (4 * Nat.sqrt n + 1) ^ 4 := by
  have hsub : finsetDef_293 n ⊆ Fintype.piFinset fun _ : Fin 4 =>
      Icc (-(2 * (Nat.sqrt n : ℤ))) (2 * Nat.sqrt n) := by
    intro v aux_sym_6589
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 aux_sym_6589
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    dsimp only at hx hy
    rw [Fintype.mem_piFinset]
    intro i
    have h₁ := sqrt_le_lem_5 hx i
    have h₂ := sqrt_le_lem_5 hy i
    simp only [Pi.add_apply, mem_Icc]
    omega
  calc (finsetDef_293 n).card ≤ _ := card_le_card hsub
    _ = (4 * Nat.sqrt n + 1) ^ 4 := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega

private theorem aux_sym_32 (n : ℕ) (hn : 1 ≤ n) : (4 * Nat.sqrt n + 1) ^ 4 ≤ 625 * n ^ 2 := by
  have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by simpa using hn)
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h3 : (4 * Nat.sqrt n + 1) ^ 2 ≤ 25 * n := by nlinarith
  calc (4 * Nat.sqrt n + 1) ^ 4 = ((4 * Nat.sqrt n + 1) ^ 2) ^ 2 := by ring
    _ ≤ (25 * n) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = 625 * n ^ 2 := by ring

end AuxNs2656

open AuxNs2656 Finset in
theorem aux_lem_22209 : AuxNs2656 := by
  intro n hn
  have hcs : ((finsetDef_77 4 n).card ^ 2) ^ 2 ≤ (finsetDef_293 n).card * ∑ v ∈ finsetDef_293 n, aux_sym_3460 n v ^ 2 := by
    rw [card_sum_eq_lem_10]
    exact sq_sum_le_card_mul_sum_sq
  have aux_sym_1276 : (finsetDef_77 4 n).card ^ 4 ≤ 625 * n ^ 2 * ∑ v ∈ finsetDef_293 n, aux_sym_3460 n v ^ 2 := by
    calc (finsetDef_77 4 n).card ^ 4 = ((finsetDef_77 4 n).card ^ 2) ^ 2 := by ring
      _ ≤ _ := hcs
      _ ≤ 625 * n ^ 2 * ∑ v ∈ finsetDef_293 n, aux_sym_3460 n v ^ 2 :=
        Nat.mul_le_mul_right _ ((sqrt_card_le_lem_3 n).trans (aux_sym_32 n hn))
  rw [sum_eq_lem_619]
  exact_mod_cast aux_sym_1276

end aux_sym_5167.AuxNs6785.AuxNs4048
