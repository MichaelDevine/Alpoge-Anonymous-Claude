module
public import Proofs.ArtinGalois.Subspace2SkolemZerosPeriodic

@[expose] public section

namespace Arithmetic2.Roth.Subspace2

private theorem core_arithmetic_exists_lem_820 {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hf : ZerosPeriodicFrom f L B) {k : ℕ} (hk : f k = 0) : ∃ k' ≤ B + L, f k' = 0 := by
  by_cases hkle : k ≤ B + L
  · exact ⟨k, hkle, hk⟩
  · have absDef_164 := Nat.mod_lt (k - (B + 1)) hL
    refine ⟨B + 1 + (k - (B + 1)) % L, by omega, ?_⟩
    refine (hf _ _ (by omega) (by omega) ?_).2 hk
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : B + 1 ≤ k)]

theorem core_arithmetic_eq_lem_21210 : IsArtinGaloisEqPred436 := by
  intro P B hper N M c u0 hc hu ⟨k, hk⟩
  obtain ⟨hP, IsConvexMeasureExistsPred82⟩ := hper N M c u0 hc hu
  exact core_arithmetic_exists_lem_820 hP IsConvexMeasureExistsPred82 hk

end Arithmetic2.Roth.Subspace2
