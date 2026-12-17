module
public import Proofs.Norm.ComplexNormFinset5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs771
open aux_sym_5167.AuxNs6785 aux_sym_5167.AuxNs6785.aux_sym_5642

namespace AuxNs3600

theorem aux_le_lem_2635 (x : Fin 4 → ℤ) (i : Fin 4) : x i ^ 2 ≤ aux_sym_3072 x := by
  unfold aux_sym_3072 dotProduct
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)

theorem sqrt_le_lem_97 {B : ℕ} {x : Fin 4 → ℤ} (h : aux_sym_3072 x ≤ B) (i : Fin 4) :
    |(x i : ℝ)| ≤ Real.sqrt B := by
  apply Real.abs_le_sqrt
  exact_mod_cast (aux_le_lem_2635 x i).trans h

theorem aux_eq_lem_13246 (y : Fin 4 → ℤ) : y = aux_sym_552 y • aux_sym_497 y := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, aux_sym_497]
  exact (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm

theorem le_of_card_lem_14 {S : Set (Fin 4 → ℤ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ hS : S.Finite, (hS.toFinset.card : ℝ) ≤ c) : (S.ncard : ℝ) ≤ c := by
  by_cases hS : S.Finite
  · rw [Set.ncard_eq_toFinset_card S hS]
    exact h hS
  · rw [Set.Infinite.ncard hS]
    simpa using hc

theorem sqrt_le_lem_56 {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 1 ≤ B) :
    Real.sqrt B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ)) ≤ B ^ ε := by
  have hn : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < (⌈1 / ε⌉₊ : ℕ) + 1 := by positivity
  have aux_sym_4200 : 1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ) ≤ ε := by
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ hε] at hn
    nlinarith
  have hsq : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  calc Real.sqrt B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ))
      ≤ B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ)) :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq (by positivity)
    _ ≤ B ^ ε := Real.rpow_le_rpow_of_exponent_le hB aux_sym_4200

end AuxNs3600

open AuxNs3600 in
theorem aux_lem_14632 : AuxNs3600 := by
  intro K hK ε hε B e z hB he heB h_step_31160
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine le_of_card_lem_14 (by positivity) fun hS => ?_
  rcases hS.toFinset.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨-, -, h₁, h₂, -, -, -⟩ := hS.mem_toFinset.mp hy₀
  have h_step_7548 : e ⬝ᵥ z = 0 := by
    have : e ⬝ᵥ z = e ⬝ᵥ y₀ + e ⬝ᵥ (z - y₀) := by rw [← dotProduct_add, add_sub_cancel]
    rw [this, h₁, h₂, add_zero]
  have hX : (1 : ℝ) ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB'
  have hT := hK ⌈1 / ε⌉₊ (Real.sqrt B) hX e z hS.toFinset he h_step_7548
    (fun i => ⟨sqrt_le_lem_97 heB i, sqrt_le_lem_97 h_step_31160 i⟩) (fun y hy => by
      obtain ⟨-, -, hy₁, -, h_step_41241, h_step_54157, -⟩ := hS.mem_toFinset.mp hy
      exact ⟨hy₁, h_step_41241, aux_sym_552 y, aux_sym_497 y, aux_eq_lem_13246 y, h_step_54157⟩)
  exact hT.trans (mul_le_mul_of_nonneg_left (sqrt_le_lem_56 hε hB') (Nat.cast_nonneg _))

end aux_sym_5167.AuxNs6785.AuxNs771
