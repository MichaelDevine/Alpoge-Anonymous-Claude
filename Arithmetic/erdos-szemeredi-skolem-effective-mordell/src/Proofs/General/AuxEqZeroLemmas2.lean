module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

private theorem aux_eq_zero_lem_1290 {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hf : ZerosPeriodicFromInternal f L B) {k : ℕ} (hk : f k = 0) : ∃ k' ≤ B + L, f k' = 0 := by
  by_cases hkle : k ≤ B + L
  · exact ⟨k, hkle, hk⟩
  · have aux_sym_3024 := Nat.mod_lt (k - (B + 1)) hL
    refine ⟨B + 1 + (k - (B + 1)) % L, by omega, ?_⟩
    refine (hf _ _ (by omega) (by omega) ?_).2 hk
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : B + 1 ≤ k)]

theorem aux_lem_27414 : auxDef_2802 := by
  intro P B hper N M c u0 hc hu ⟨k, hk⟩
  obtain ⟨hP, aux_sym_5944⟩ := hper N M c u0 hc hu
  exact aux_eq_zero_lem_1290 hP aux_sym_5944 hk

end aux_sym_5167.AuxNs191.AuxNs380
