module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Trunc

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

namespace AnalyticZeroFree

variable {g : CoreArithmeticNs2422} {Lp : ℕ}

theorem TowerConstants.core_arithmetic_le_lem_320 (t : TowerConstants g Lp) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ t.n) :
    ∃ l : ℕ, (∀ i, l ≤ i → i < l + Lp → (t.trunc r).f i = (t.trunc (r - 1)).f i + 1) ∧
      ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc r).f i = (t.trunc (r - 1)).f i := by
  classical
  have hex : ∃ i, t.scheme_eq_lem_284 i < r := ⟨g.K, by rw [t.zero g.K le_rfl]; omega⟩
  have hlt : ∀ i, i < Nat.find hex → r ≤ t.scheme_eq_lem_284 i := fun i hi => not_lt.mp (Nat.find_min hex hi)
  have IsSumExistsPred28 : ∀ i, Nat.find hex ≤ i → t.scheme_eq_lem_284 i < r := fun i hi =>
    lt_of_le_of_lt (t.anti hi) (Nat.find_spec hex)
  have hn : t.n = t.scheme_eq_lem_284 0 := rfl
  have hLp : Lp ≤ Nat.find hex := by
    by_contra h
    push_neg at h
    have h1 := IsSumExistsPred28 (Nat.find hex) le_rfl
    have h2 := t.flat (Nat.find hex) h
    omega
  refine ⟨Nat.find hex - Lp, fun i h1 h2 => ?_, fun i h => ?_⟩
  · have a1 := hlt i (by omega)
    have a2 := IsSumExistsPred28 (i + Lp) (by omega)
    simp only [TowerConstants.trunc, Nat.min_def]
    split_ifs <;> omega
  · rcases h with h | h
    · have a1 := hlt i (by omega)
      have a2 := hlt (i + Lp) (by omega)
      simp only [TowerConstants.trunc, Nat.min_def]
      split_ifs <;> omega
    · have a1 := IsSumExistsPred28 i (by omega)
      have a2 : t.scheme_eq_lem_284 (i + Lp) ≤ t.scheme_eq_lem_284 i := t.anti (by omega)
      simp only [TowerConstants.trunc, Nat.min_def]
      split_ifs <;> omega

theorem TowerConstants.core_arithmetic_eq_zero_lem_486 (t : TowerConstants g Lp) (r i : ℕ) : (t.trunc r).f i ≤ r := by
  simp only [TowerConstants.trunc]
  omega

theorem TowerConstants.core_arithmetic_eq_zero_lem_130 (t : TowerConstants g Lp) (i : ℕ) : (t.trunc 0).f i = 0 := by
  simp only [TowerConstants.trunc]
  omega

end AnalyticZeroFree
