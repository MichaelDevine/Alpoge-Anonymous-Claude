module
public import Proofs.Measure.MeasurePrimeCoprime3

@[expose] public section

namespace AuxNs3019.AuxNs531

private theorem finset_sum_eq_lem_34 (m k : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j i, g (m * j + i) = g i) :
    ∑ i ∈ Finset.range (m * k), g i = k * ∑ i ∈ Finset.range m, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [hg k]
    push_cast
    ring

private theorem aux_lem_6795 (m j i : ℕ) : ((m * j + i : ℕ) : ℤ) ≡ i [ZMOD m] :=
  Int.modEq_iff_dvd.2 ⟨-(j : ℤ), by push_cast; ring⟩

theorem aux_lem_31655 : AuxNs5659 := by
  intro m k l φ hφ
  have inner (a : ℤ) : ∑ b ∈ Finset.range (m * l), φ a b = l * ∑ b ∈ Finset.range m, φ a b :=
    finset_sum_eq_lem_34 m l (fun b => φ a b)
      fun j i => hφ _ _ _ _ rfl (aux_lem_6795 m j i)
  simp only [inner, ← Finset.mul_sum]
  rw [finset_sum_eq_lem_34 m k (fun a => ∑ b ∈ Finset.range m, φ a b)
    fun j i => Finset.sum_congr rfl fun b _ => hφ _ _ _ _ (aux_lem_6795 m j i) rfl]
  ring

end AuxNs3019.AuxNs531
