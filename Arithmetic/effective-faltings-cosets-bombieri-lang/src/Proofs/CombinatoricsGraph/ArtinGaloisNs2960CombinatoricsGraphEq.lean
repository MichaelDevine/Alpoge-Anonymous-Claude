module
public import Proofs.LinearRecurrence.ArtinGaloisNs2960SymbolsMvpolyPolySupp

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

theorem combinatorics_graph_eq_lem_5340 {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h := pow_card_eq_one (G := Equiv.Perm (Fin d)) (x := π)
  rwa [Fintype.card_perm, Fintype.card_fin] at h

theorem sum_lt_lem_4 {L : Type} [Field L] [NumberField L] (γ : L ≃ₐ[ℚ] L) (c : Fin 3) (z : L) :
    γ (linearRecurrenceDef_50 c z) = linearRecurrenceDef_50 c (γ z) := by
  fin_cases c <;> simp [linearRecurrenceDef_50, map_sub, map_one, map_inv₀]

theorem sum_mem_lem_142 {L : Type} [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (c : Fin 3) (i₀ : Fin d) (k : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : IsCoreArithmeticPropPred12 ζ x γ π) :
    ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * linearRecurrenceDef_50 c (x ((π ^ j) i₀))) =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * linearRecurrenceDef_50 c (x ((π ^ j) i₀)) := by
  set f : ℕ → L := fun j => ζ ^ (j * k) * linearRecurrenceDef_50 c (x ((π ^ j) i₀)) with hf
  have hp : ∀ j : ℕ, (π ^ (j + 1)) i₀ = π ((π ^ j) i₀) := fun j => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have h_step_hyp_11924 : ∀ j, ζ ^ k * γ (f j) = f (j + 1) := by
    intro j
    simp only [hf, map_mul, map_pow, hγ.1, sum_lt_lem_4, hγ.2, hp]
    ring
  have hfN : f d.factorial = f 0 := by
    simp only [hf, combinatorics_graph_eq_lem_5340, pow_mul, hζ.pow_eq_one, one_pow, zero_mul, pow_zero,
      Equiv.Perm.one_apply]
  have h1 := Finset.sum_range_succ' f d.factorial
  have h2 := Finset.sum_range_succ f d.factorial
  calc ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, f j)
      = ∑ j ∈ Finset.range d.factorial, ζ ^ k * γ (f j) := by rw [map_sum, Finset.mul_sum]
    _ = ∑ j ∈ Finset.range d.factorial, f (j + 1) := Finset.sum_congr rfl fun j _ => h_step_hyp_11924 j
    _ = ∑ j ∈ Finset.range d.factorial, f j := by linear_combination -h1 + h2 + hfN

theorem combinatorics_graph_eq_lem_3546 : LinearRecurrenceStruct4 := by
  intro L _ _ d ζ x γ b hζ h_step_hyp_4362 hγ
  have hsum := sum_mem_lem_142 ζ x γ b.perm b.coord b.start (b.sumDef_184 : ℕ) hζ hγ
  have hb : b.ArtinGaloisStruct12 ζ x = (∑ j ∈ Finset.range d.factorial,
      ζ ^ (j * (b.sumDef_184 : ℕ)) * linearRecurrenceDef_50 b.coord (x ((b.perm ^ j) b.start))) +
      (if b.shift then 1 else 0) := rfl
  cases hs : b.shift
  · simp only [LinearRecurrenceSymbolsNs.val, hb, hs, Bool.false_eq_true, if_false, add_zero, map_pow]
    conv_rhs => rw [← hsum, mul_pow, ← pow_mul, mul_comm (b.sumDef_184 : ℕ), pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  · have hk : (b.sumDef_184 : ℕ) = 0 := h_step_hyp_4362 hs
    rw [hk, pow_zero, one_mul] at hsum
    simp only [LinearRecurrenceSymbolsNs.val, hb, hs, if_true, map_pow, map_add, map_one, hk, hsum]
end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
