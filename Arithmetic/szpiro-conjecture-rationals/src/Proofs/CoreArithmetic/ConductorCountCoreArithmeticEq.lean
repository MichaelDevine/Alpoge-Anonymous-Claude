module
public import Proofs.ConvexMeasure.ConductorCountNcardAbsLe

@[expose] public section

namespace Corollaries.ConductorCount

private theorem core_arithmetic_eq_of_abs_sum_lem (m k : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j i, g (m * j + i) = g i) :
    ∑ i ∈ Finset.range (m * k), g i = k * ∑ i ∈ Finset.range m, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [hg k]
    push_cast
    ring

private theorem core_arithmetic_eq_lem_5234 (m j i : ℕ) : ((m * j + i : ℕ) : ℤ) ≡ i [ZMOD m] :=
  Int.modEq_iff_dvd.2 ⟨-(j : ℤ), by push_cast; ring⟩

theorem sum_mem_lem_2064 : CoreArithmeticNs3324 := by
  intro m k l φ hφ
  have inner (a : ℤ) : ∑ b ∈ Finset.range (m * l), φ a b = l * ∑ b ∈ Finset.range m, φ a b :=
    core_arithmetic_eq_of_abs_sum_lem m l (fun b => φ a b)
      fun j i => hφ _ _ _ _ rfl (core_arithmetic_eq_lem_5234 m j i)
  simp only [inner, ← Finset.mul_sum]
  rw [core_arithmetic_eq_of_abs_sum_lem m k (fun a => ∑ b ∈ Finset.range m, φ a b)
    fun j i => Finset.sum_congr rfl fun b _ => hφ _ _ _ _ (core_arithmetic_eq_lem_5234 m j i) rfl]
  ring

end Corollaries.ConductorCount
