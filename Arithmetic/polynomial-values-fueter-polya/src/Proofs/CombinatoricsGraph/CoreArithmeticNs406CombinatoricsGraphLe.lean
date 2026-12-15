module
public import Proofs.CoreArithmetic.CoreArithmeticNs406CardAbsExists

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs406
open Arithmetic2.TorusFourierNs28 Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

namespace CombinatoricsGraphNs550

theorem combinatorics_graph_le_lem_762 (x : Fin 4 → ℤ) (i : Fin 4) : x i ^ 2 ≤ coreArithmeticDef_812 x := by
  unfold coreArithmeticDef_812 dotProduct
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)

theorem sqrt_abs_le_lem_18 {B : ℕ} {x : Fin 4 → ℤ} (h : coreArithmeticDef_812 x ≤ B) (i : Fin 4) :
    |(x i : ℝ)| ≤ Real.sqrt B := by
  apply Real.abs_le_sqrt
  exact_mod_cast (combinatorics_graph_le_lem_762 x i).trans h

theorem card_ncard_le_lem_14 (y : Fin 4 → ℤ) : y = coreArithmeticDef_150 y • coreArithmeticDef_130 y := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, coreArithmeticDef_130]
  exact (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm

theorem ncard_le_of_card_lem_8 {S : Set (Fin 4 → ℤ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ hS : S.Finite, (hS.toFinset.card : ℝ) ≤ c) : (S.ncard : ℝ) ≤ c := by
  by_cases hS : S.Finite
  · rw [Set.ncard_eq_toFinset_card S hS]
    exact h hS
  · rw [Set.Infinite.ncard hS]
    simpa using hc

theorem sqrt_le_lem_114 {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 1 ≤ B) :
    Real.sqrt B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ)) ≤ B ^ ε := by
  have hn : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < (⌈1 / ε⌉₊ : ℕ) + 1 := by positivity
  have matrix_linear_eq_lem_5150 : 1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ) ≤ ε := by
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ hε] at hn
    nlinarith
  have hsq : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  calc Real.sqrt B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ))
      ≤ B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ)) :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq (by positivity)
    _ ≤ B ^ ε := Real.rpow_le_rpow_of_exponent_le hB matrix_linear_eq_lem_5150

end CombinatoricsGraphNs550

open CombinatoricsGraphNs550 in
theorem combinatorics_graph_le_lem_1338 : CombinatoricsGraphNs550 := by
  intro K hK ε hε B e z hB he heB h_step_hyp_35344
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine ncard_le_of_card_lem_8 (by positivity) fun hS => ?_
  rcases hS.toFinset.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨-, -, h₁, h₂, -, -, -⟩ := hS.mem_toFinset.mp hy₀
  have h_norm_hyp_18 : e ⬝ᵥ z = 0 := by
    have : e ⬝ᵥ z = e ⬝ᵥ y₀ + e ⬝ᵥ (z - y₀) := by rw [← dotProduct_add, add_sub_cancel]
    rw [this, h₁, h₂, add_zero]
  have hX : (1 : ℝ) ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB'
  have hT := hK ⌈1 / ε⌉₊ (Real.sqrt B) hX e z hS.toFinset he h_norm_hyp_18
    (fun i => ⟨sqrt_abs_le_lem_18 heB i, sqrt_abs_le_lem_18 h_step_hyp_35344 i⟩) (fun y hy => by
      obtain ⟨-, -, hy₁, -, h_ne_zero_hyp_1500, h_step_hyp_61204, -⟩ := hS.mem_toFinset.mp hy
      exact ⟨hy₁, h_ne_zero_hyp_1500, coreArithmeticDef_150 y, coreArithmeticDef_130 y, card_ncard_le_lem_14 y, h_step_hyp_61204⟩)
  exact hT.trans (mul_le_mul_of_nonneg_left (sqrt_le_lem_114 hε hB') (Nat.cast_nonneg _))

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs406
